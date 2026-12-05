import OMAReductions.R_OeisA189409_conjecture_2_R1
import Mathlib

namespace A189409H1

theorem modular_chain (m g e v : ℕ)
    (chk : ((List.range (e.log2+1)).reverse.foldl (fun st i : _ =>
      if e.testBit i then (2*st.1+1,(st.2*st.2*g)%m) else (2*st.1,(st.2*st.2)%m))
        (0,1) : ℕ × ℕ) = (e,v)) : (g:ZMod m)^e=(v:ℕ) := by
  let step (st : ℕ × ℕ) (i : ℕ) :=
    if e.testBit i then (2*st.1+1,(st.2*st.2*g)%m) else (2*st.1,(st.2*st.2)%m)
  have fold (is : List ℕ) (a b : ℕ) (h : (g:ZMod m)^a=(b:ℕ)) :
      (g:ZMod m)^(is.foldl step (a,b)).1=((is.foldl step (a,b)).2:ℕ) := by
    induction is generalizing a b with
    | nil => exact h
    | cons i is ih =>
      simp only [List.foldl_cons,step]
      split
      · apply ih
        simp only [two_mul,pow_succ,pow_add,h,ZMod.natCast_mod,Nat.cast_mul]
      · apply ih
        simp only [two_mul,pow_add,h,ZMod.natCast_mod,Nat.cast_mul]
  have result := fold (List.range (e.log2+1)).reverse 0 1 (by simp)
  change (List.range (e.log2+1)).reverse.foldl step (0,1) = (e,v) at chk
  rw [chk] at result
  exact result

private theorem mem_of_prime_dvd_prod {q : ℕ} (hq : q.Prime) (l : List ℕ)
    (primes : ∀ x ∈ l, Nat.Prime x) (hd : q ∣ l.prod) : q ∈ l := by
  induction l with
  | nil => exact (hq.not_dvd_one (by simpa using hd)).elim
  | cons a l ih =>
    rcases hq.dvd_mul.mp (show q ∣ a * l.prod from hd) with left | right
    · have eq := ((Nat.dvd_prime (primes a List.mem_cons_self)).mp left).resolve_left hq.ne_one
      exact List.mem_cons.mpr (Or.inl eq)
    · exact List.mem_cons_of_mem _ (ih (fun x h => primes x (List.mem_cons_of_mem _ h)) right)

private def primes248 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem primes248_prime : ∀ x ∈ primes248, x.Prime := by
  intro x hx
  unfold primes248 at hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num1

private abbrev C := Nat.count Nat.Prime
private theorem csf {n c : ℕ} (h : Nat.count Nat.Prime n = c) (hp : ¬ Nat.Prime n) :
    Nat.count Nat.Prime (n+1) = c := by
  rw [Nat.count_succ,h]; simp [hp]
private theorem cst {n c : ℕ} (h : Nat.count Nat.Prime n = c) (hp : Nat.Prime n) :
    Nat.count Nat.Prime (n+1) = c + 1 := by
  rw [Nat.count_succ,h]; simp [hp]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem primorial16_248 :
    Nat.kthPrimorial 16 = 32589158477190044730 ∧ Nat.kthPrimorial 248 = 5019619443662325158940461897778893131365267259684742934965875403789407863980090822077583087433384869499961778819074322240261655016692139778621579192923896761113955923773476740429273797448944941286857907496134951125290964865956683767557870495663788292416125461383315576822589485753035010738515031199284340580793471640641045411573892054848567545139702438523853414750224590382781733462954908337582991307312114161337562602112481081958194620722653180040367156065341369035954698650545035878992796726982009699473452034401774905789838592790817779297796981564307517303664063136914514237133083198385307577556743390995445148619912015701434410880977030412087831235484350911670 := by
  have c0:C 0=0:=by simp[C,Nat.count]
  have c1:C 1=0:=csf c0 (by norm_num)
  have c2:C 2=0:=csf c1 (by norm_num)
  have c3:C 3=1:=cst c2 (by norm_num)
  have c4:C 4=2:=cst c3 (by norm_num)
  have c5:C 5=2:=csf c4 (by norm_num)
  have c6:C 6=3:=cst c5 (by norm_num)
  have c7:C 7=3:=csf c6 (by norm_num)
  have c8:C 8=4:=cst c7 (by norm_num)
  have c9:C 9=4:=csf c8 (by norm_num)
  have c10:C 10=4:=csf c9 (by norm_num)
  have c11:C 11=4:=csf c10 (by norm_num)
  have c12:C 12=5:=cst c11 (by norm_num)
  have c13:C 13=5:=csf c12 (by norm_num)
  have c14:C 14=6:=cst c13 (by norm_num)
  have c15:C 15=6:=csf c14 (by norm_num)
  have c16:C 16=6:=csf c15 (by norm_num)
  have c17:C 17=6:=csf c16 (by norm_num)
  have c18:C 18=7:=cst c17 (by norm_num)
  have c19:C 19=7:=csf c18 (by norm_num)
  have c20:C 20=8:=cst c19 (by norm_num)
  have c21:C 21=8:=csf c20 (by norm_num)
  have c22:C 22=8:=csf c21 (by norm_num)
  have c23:C 23=8:=csf c22 (by norm_num)
  have c24:C 24=9:=cst c23 (by norm_num)
  have c25:C 25=9:=csf c24 (by norm_num)
  have c26:C 26=9:=csf c25 (by norm_num)
  have c27:C 27=9:=csf c26 (by norm_num)
  have c28:C 28=9:=csf c27 (by norm_num)
  have c29:C 29=9:=csf c28 (by norm_num)
  have c30:C 30=10:=cst c29 (by norm_num)
  have c31:C 31=10:=csf c30 (by norm_num)
  have c32:C 32=11:=cst c31 (by norm_num)
  have c33:C 33=11:=csf c32 (by norm_num)
  have c34:C 34=11:=csf c33 (by norm_num)
  have c35:C 35=11:=csf c34 (by norm_num)
  have c36:C 36=11:=csf c35 (by norm_num)
  have c37:C 37=11:=csf c36 (by norm_num)
  have c38:C 38=12:=cst c37 (by norm_num)
  have c39:C 39=12:=csf c38 (by norm_num)
  have c40:C 40=12:=csf c39 (by norm_num)
  have c41:C 41=12:=csf c40 (by norm_num)
  have c42:C 42=13:=cst c41 (by norm_num)
  have c43:C 43=13:=csf c42 (by norm_num)
  have c44:C 44=14:=cst c43 (by norm_num)
  have c45:C 45=14:=csf c44 (by norm_num)
  have c46:C 46=14:=csf c45 (by norm_num)
  have c47:C 47=14:=csf c46 (by norm_num)
  have c48:C 48=15:=cst c47 (by norm_num)
  have c49:C 49=15:=csf c48 (by norm_num)
  have c50:C 50=15:=csf c49 (by norm_num)
  have c51:C 51=15:=csf c50 (by norm_num)
  have c52:C 52=15:=csf c51 (by norm_num)
  have c53:C 53=15:=csf c52 (by norm_num)
  have c54:C 54=16:=cst c53 (by norm_num)
  have c55:C 55=16:=csf c54 (by norm_num)
  have c56:C 56=16:=csf c55 (by norm_num)
  have c57:C 57=16:=csf c56 (by norm_num)
  have c58:C 58=16:=csf c57 (by norm_num)
  have c59:C 59=16:=csf c58 (by norm_num)
  have c60:C 60=17:=cst c59 (by norm_num)
  have c61:C 61=17:=csf c60 (by norm_num)
  have c62:C 62=18:=cst c61 (by norm_num)
  have c63:C 63=18:=csf c62 (by norm_num)
  have c64:C 64=18:=csf c63 (by norm_num)
  have c65:C 65=18:=csf c64 (by norm_num)
  have c66:C 66=18:=csf c65 (by norm_num)
  have c67:C 67=18:=csf c66 (by norm_num)
  have c68:C 68=19:=cst c67 (by norm_num)
  have c69:C 69=19:=csf c68 (by norm_num)
  have c70:C 70=19:=csf c69 (by norm_num)
  have c71:C 71=19:=csf c70 (by norm_num)
  have c72:C 72=20:=cst c71 (by norm_num)
  have c73:C 73=20:=csf c72 (by norm_num)
  have c74:C 74=21:=cst c73 (by norm_num)
  have c75:C 75=21:=csf c74 (by norm_num)
  have c76:C 76=21:=csf c75 (by norm_num)
  have c77:C 77=21:=csf c76 (by norm_num)
  have c78:C 78=21:=csf c77 (by norm_num)
  have c79:C 79=21:=csf c78 (by norm_num)
  have c80:C 80=22:=cst c79 (by norm_num)
  have c81:C 81=22:=csf c80 (by norm_num)
  have c82:C 82=22:=csf c81 (by norm_num)
  have c83:C 83=22:=csf c82 (by norm_num)
  have c84:C 84=23:=cst c83 (by norm_num)
  have c85:C 85=23:=csf c84 (by norm_num)
  have c86:C 86=23:=csf c85 (by norm_num)
  have c87:C 87=23:=csf c86 (by norm_num)
  have c88:C 88=23:=csf c87 (by norm_num)
  have c89:C 89=23:=csf c88 (by norm_num)
  have c90:C 90=24:=cst c89 (by norm_num)
  have c91:C 91=24:=csf c90 (by norm_num)
  have c92:C 92=24:=csf c91 (by norm_num)
  have c93:C 93=24:=csf c92 (by norm_num)
  have c94:C 94=24:=csf c93 (by norm_num)
  have c95:C 95=24:=csf c94 (by norm_num)
  have c96:C 96=24:=csf c95 (by norm_num)
  have c97:C 97=24:=csf c96 (by norm_num)
  have c98:C 98=25:=cst c97 (by norm_num)
  have c99:C 99=25:=csf c98 (by norm_num)
  have c100:C 100=25:=csf c99 (by norm_num)
  have c101:C 101=25:=csf c100 (by norm_num)
  have c102:C 102=26:=cst c101 (by norm_num)
  have c103:C 103=26:=csf c102 (by norm_num)
  have c104:C 104=27:=cst c103 (by norm_num)
  have c105:C 105=27:=csf c104 (by norm_num)
  have c106:C 106=27:=csf c105 (by norm_num)
  have c107:C 107=27:=csf c106 (by norm_num)
  have c108:C 108=28:=cst c107 (by norm_num)
  have c109:C 109=28:=csf c108 (by norm_num)
  have c110:C 110=29:=cst c109 (by norm_num)
  have c111:C 111=29:=csf c110 (by norm_num)
  have c112:C 112=29:=csf c111 (by norm_num)
  have c113:C 113=29:=csf c112 (by norm_num)
  have c114:C 114=30:=cst c113 (by norm_num)
  have c115:C 115=30:=csf c114 (by norm_num)
  have c116:C 116=30:=csf c115 (by norm_num)
  have c117:C 117=30:=csf c116 (by norm_num)
  have c118:C 118=30:=csf c117 (by norm_num)
  have c119:C 119=30:=csf c118 (by norm_num)
  have c120:C 120=30:=csf c119 (by norm_num)
  have c121:C 121=30:=csf c120 (by norm_num)
  have c122:C 122=30:=csf c121 (by norm_num)
  have c123:C 123=30:=csf c122 (by norm_num)
  have c124:C 124=30:=csf c123 (by norm_num)
  have c125:C 125=30:=csf c124 (by norm_num)
  have c126:C 126=30:=csf c125 (by norm_num)
  have c127:C 127=30:=csf c126 (by norm_num)
  have c128:C 128=31:=cst c127 (by norm_num)
  have c129:C 129=31:=csf c128 (by norm_num)
  have c130:C 130=31:=csf c129 (by norm_num)
  have c131:C 131=31:=csf c130 (by norm_num)
  have c132:C 132=32:=cst c131 (by norm_num)
  have c133:C 133=32:=csf c132 (by norm_num)
  have c134:C 134=32:=csf c133 (by norm_num)
  have c135:C 135=32:=csf c134 (by norm_num)
  have c136:C 136=32:=csf c135 (by norm_num)
  have c137:C 137=32:=csf c136 (by norm_num)
  have c138:C 138=33:=cst c137 (by norm_num)
  have c139:C 139=33:=csf c138 (by norm_num)
  have c140:C 140=34:=cst c139 (by norm_num)
  have c141:C 141=34:=csf c140 (by norm_num)
  have c142:C 142=34:=csf c141 (by norm_num)
  have c143:C 143=34:=csf c142 (by norm_num)
  have c144:C 144=34:=csf c143 (by norm_num)
  have c145:C 145=34:=csf c144 (by norm_num)
  have c146:C 146=34:=csf c145 (by norm_num)
  have c147:C 147=34:=csf c146 (by norm_num)
  have c148:C 148=34:=csf c147 (by norm_num)
  have c149:C 149=34:=csf c148 (by norm_num)
  have c150:C 150=35:=cst c149 (by norm_num)
  have c151:C 151=35:=csf c150 (by norm_num)
  have c152:C 152=36:=cst c151 (by norm_num)
  have c153:C 153=36:=csf c152 (by norm_num)
  have c154:C 154=36:=csf c153 (by norm_num)
  have c155:C 155=36:=csf c154 (by norm_num)
  have c156:C 156=36:=csf c155 (by norm_num)
  have c157:C 157=36:=csf c156 (by norm_num)
  have c158:C 158=37:=cst c157 (by norm_num)
  have c159:C 159=37:=csf c158 (by norm_num)
  have c160:C 160=37:=csf c159 (by norm_num)
  have c161:C 161=37:=csf c160 (by norm_num)
  have c162:C 162=37:=csf c161 (by norm_num)
  have c163:C 163=37:=csf c162 (by norm_num)
  have c164:C 164=38:=cst c163 (by norm_num)
  have c165:C 165=38:=csf c164 (by norm_num)
  have c166:C 166=38:=csf c165 (by norm_num)
  have c167:C 167=38:=csf c166 (by norm_num)
  have c168:C 168=39:=cst c167 (by norm_num)
  have c169:C 169=39:=csf c168 (by norm_num)
  have c170:C 170=39:=csf c169 (by norm_num)
  have c171:C 171=39:=csf c170 (by norm_num)
  have c172:C 172=39:=csf c171 (by norm_num)
  have c173:C 173=39:=csf c172 (by norm_num)
  have c174:C 174=40:=cst c173 (by norm_num)
  have c175:C 175=40:=csf c174 (by norm_num)
  have c176:C 176=40:=csf c175 (by norm_num)
  have c177:C 177=40:=csf c176 (by norm_num)
  have c178:C 178=40:=csf c177 (by norm_num)
  have c179:C 179=40:=csf c178 (by norm_num)
  have c180:C 180=41:=cst c179 (by norm_num)
  have c181:C 181=41:=csf c180 (by norm_num)
  have c182:C 182=42:=cst c181 (by norm_num)
  have c183:C 183=42:=csf c182 (by norm_num)
  have c184:C 184=42:=csf c183 (by norm_num)
  have c185:C 185=42:=csf c184 (by norm_num)
  have c186:C 186=42:=csf c185 (by norm_num)
  have c187:C 187=42:=csf c186 (by norm_num)
  have c188:C 188=42:=csf c187 (by norm_num)
  have c189:C 189=42:=csf c188 (by norm_num)
  have c190:C 190=42:=csf c189 (by norm_num)
  have c191:C 191=42:=csf c190 (by norm_num)
  have c192:C 192=43:=cst c191 (by norm_num)
  have c193:C 193=43:=csf c192 (by norm_num)
  have c194:C 194=44:=cst c193 (by norm_num)
  have c195:C 195=44:=csf c194 (by norm_num)
  have c196:C 196=44:=csf c195 (by norm_num)
  have c197:C 197=44:=csf c196 (by norm_num)
  have c198:C 198=45:=cst c197 (by norm_num)
  have c199:C 199=45:=csf c198 (by norm_num)
  have c200:C 200=46:=cst c199 (by norm_num)
  have c201:C 201=46:=csf c200 (by norm_num)
  have c202:C 202=46:=csf c201 (by norm_num)
  have c203:C 203=46:=csf c202 (by norm_num)
  have c204:C 204=46:=csf c203 (by norm_num)
  have c205:C 205=46:=csf c204 (by norm_num)
  have c206:C 206=46:=csf c205 (by norm_num)
  have c207:C 207=46:=csf c206 (by norm_num)
  have c208:C 208=46:=csf c207 (by norm_num)
  have c209:C 209=46:=csf c208 (by norm_num)
  have c210:C 210=46:=csf c209 (by norm_num)
  have c211:C 211=46:=csf c210 (by norm_num)
  have c212:C 212=47:=cst c211 (by norm_num)
  have c213:C 213=47:=csf c212 (by norm_num)
  have c214:C 214=47:=csf c213 (by norm_num)
  have c215:C 215=47:=csf c214 (by norm_num)
  have c216:C 216=47:=csf c215 (by norm_num)
  have c217:C 217=47:=csf c216 (by norm_num)
  have c218:C 218=47:=csf c217 (by norm_num)
  have c219:C 219=47:=csf c218 (by norm_num)
  have c220:C 220=47:=csf c219 (by norm_num)
  have c221:C 221=47:=csf c220 (by norm_num)
  have c222:C 222=47:=csf c221 (by norm_num)
  have c223:C 223=47:=csf c222 (by norm_num)
  have c224:C 224=48:=cst c223 (by norm_num)
  have c225:C 225=48:=csf c224 (by norm_num)
  have c226:C 226=48:=csf c225 (by norm_num)
  have c227:C 227=48:=csf c226 (by norm_num)
  have c228:C 228=49:=cst c227 (by norm_num)
  have c229:C 229=49:=csf c228 (by norm_num)
  have c230:C 230=50:=cst c229 (by norm_num)
  have c231:C 231=50:=csf c230 (by norm_num)
  have c232:C 232=50:=csf c231 (by norm_num)
  have c233:C 233=50:=csf c232 (by norm_num)
  have c234:C 234=51:=cst c233 (by norm_num)
  have c235:C 235=51:=csf c234 (by norm_num)
  have c236:C 236=51:=csf c235 (by norm_num)
  have c237:C 237=51:=csf c236 (by norm_num)
  have c238:C 238=51:=csf c237 (by norm_num)
  have c239:C 239=51:=csf c238 (by norm_num)
  have c240:C 240=52:=cst c239 (by norm_num)
  have c241:C 241=52:=csf c240 (by norm_num)
  have c242:C 242=53:=cst c241 (by norm_num)
  have c243:C 243=53:=csf c242 (by norm_num)
  have c244:C 244=53:=csf c243 (by norm_num)
  have c245:C 245=53:=csf c244 (by norm_num)
  have c246:C 246=53:=csf c245 (by norm_num)
  have c247:C 247=53:=csf c246 (by norm_num)
  have c248:C 248=53:=csf c247 (by norm_num)
  have c249:C 249=53:=csf c248 (by norm_num)
  have c250:C 250=53:=csf c249 (by norm_num)
  have c251:C 251=53:=csf c250 (by norm_num)
  have c252:C 252=54:=cst c251 (by norm_num)
  have c253:C 253=54:=csf c252 (by norm_num)
  have c254:C 254=54:=csf c253 (by norm_num)
  have c255:C 255=54:=csf c254 (by norm_num)
  have c256:C 256=54:=csf c255 (by norm_num)
  have c257:C 257=54:=csf c256 (by norm_num)
  have c258:C 258=55:=cst c257 (by norm_num)
  have c259:C 259=55:=csf c258 (by norm_num)
  have c260:C 260=55:=csf c259 (by norm_num)
  have c261:C 261=55:=csf c260 (by norm_num)
  have c262:C 262=55:=csf c261 (by norm_num)
  have c263:C 263=55:=csf c262 (by norm_num)
  have c264:C 264=56:=cst c263 (by norm_num)
  have c265:C 265=56:=csf c264 (by norm_num)
  have c266:C 266=56:=csf c265 (by norm_num)
  have c267:C 267=56:=csf c266 (by norm_num)
  have c268:C 268=56:=csf c267 (by norm_num)
  have c269:C 269=56:=csf c268 (by norm_num)
  have c270:C 270=57:=cst c269 (by norm_num)
  have c271:C 271=57:=csf c270 (by norm_num)
  have c272:C 272=58:=cst c271 (by norm_num)
  have c273:C 273=58:=csf c272 (by norm_num)
  have c274:C 274=58:=csf c273 (by norm_num)
  have c275:C 275=58:=csf c274 (by norm_num)
  have c276:C 276=58:=csf c275 (by norm_num)
  have c277:C 277=58:=csf c276 (by norm_num)
  have c278:C 278=59:=cst c277 (by norm_num)
  have c279:C 279=59:=csf c278 (by norm_num)
  have c280:C 280=59:=csf c279 (by norm_num)
  have c281:C 281=59:=csf c280 (by norm_num)
  have c282:C 282=60:=cst c281 (by norm_num)
  have c283:C 283=60:=csf c282 (by norm_num)
  have c284:C 284=61:=cst c283 (by norm_num)
  have c285:C 285=61:=csf c284 (by norm_num)
  have c286:C 286=61:=csf c285 (by norm_num)
  have c287:C 287=61:=csf c286 (by norm_num)
  have c288:C 288=61:=csf c287 (by norm_num)
  have c289:C 289=61:=csf c288 (by norm_num)
  have c290:C 290=61:=csf c289 (by norm_num)
  have c291:C 291=61:=csf c290 (by norm_num)
  have c292:C 292=61:=csf c291 (by norm_num)
  have c293:C 293=61:=csf c292 (by norm_num)
  have c294:C 294=62:=cst c293 (by norm_num)
  have c295:C 295=62:=csf c294 (by norm_num)
  have c296:C 296=62:=csf c295 (by norm_num)
  have c297:C 297=62:=csf c296 (by norm_num)
  have c298:C 298=62:=csf c297 (by norm_num)
  have c299:C 299=62:=csf c298 (by norm_num)
  have c300:C 300=62:=csf c299 (by norm_num)
  have c301:C 301=62:=csf c300 (by norm_num)
  have c302:C 302=62:=csf c301 (by norm_num)
  have c303:C 303=62:=csf c302 (by norm_num)
  have c304:C 304=62:=csf c303 (by norm_num)
  have c305:C 305=62:=csf c304 (by norm_num)
  have c306:C 306=62:=csf c305 (by norm_num)
  have c307:C 307=62:=csf c306 (by norm_num)
  have c308:C 308=63:=cst c307 (by norm_num)
  have c309:C 309=63:=csf c308 (by norm_num)
  have c310:C 310=63:=csf c309 (by norm_num)
  have c311:C 311=63:=csf c310 (by norm_num)
  have c312:C 312=64:=cst c311 (by norm_num)
  have c313:C 313=64:=csf c312 (by norm_num)
  have c314:C 314=65:=cst c313 (by norm_num)
  have c315:C 315=65:=csf c314 (by norm_num)
  have c316:C 316=65:=csf c315 (by norm_num)
  have c317:C 317=65:=csf c316 (by norm_num)
  have c318:C 318=66:=cst c317 (by norm_num)
  have c319:C 319=66:=csf c318 (by norm_num)
  have c320:C 320=66:=csf c319 (by norm_num)
  have c321:C 321=66:=csf c320 (by norm_num)
  have c322:C 322=66:=csf c321 (by norm_num)
  have c323:C 323=66:=csf c322 (by norm_num)
  have c324:C 324=66:=csf c323 (by norm_num)
  have c325:C 325=66:=csf c324 (by norm_num)
  have c326:C 326=66:=csf c325 (by norm_num)
  have c327:C 327=66:=csf c326 (by norm_num)
  have c328:C 328=66:=csf c327 (by norm_num)
  have c329:C 329=66:=csf c328 (by norm_num)
  have c330:C 330=66:=csf c329 (by norm_num)
  have c331:C 331=66:=csf c330 (by norm_num)
  have c332:C 332=67:=cst c331 (by norm_num)
  have c333:C 333=67:=csf c332 (by norm_num)
  have c334:C 334=67:=csf c333 (by norm_num)
  have c335:C 335=67:=csf c334 (by norm_num)
  have c336:C 336=67:=csf c335 (by norm_num)
  have c337:C 337=67:=csf c336 (by norm_num)
  have c338:C 338=68:=cst c337 (by norm_num)
  have c339:C 339=68:=csf c338 (by norm_num)
  have c340:C 340=68:=csf c339 (by norm_num)
  have c341:C 341=68:=csf c340 (by norm_num)
  have c342:C 342=68:=csf c341 (by norm_num)
  have c343:C 343=68:=csf c342 (by norm_num)
  have c344:C 344=68:=csf c343 (by norm_num)
  have c345:C 345=68:=csf c344 (by norm_num)
  have c346:C 346=68:=csf c345 (by norm_num)
  have c347:C 347=68:=csf c346 (by norm_num)
  have c348:C 348=69:=cst c347 (by norm_num)
  have c349:C 349=69:=csf c348 (by norm_num)
  have c350:C 350=70:=cst c349 (by norm_num)
  have c351:C 351=70:=csf c350 (by norm_num)
  have c352:C 352=70:=csf c351 (by norm_num)
  have c353:C 353=70:=csf c352 (by norm_num)
  have c354:C 354=71:=cst c353 (by norm_num)
  have c355:C 355=71:=csf c354 (by norm_num)
  have c356:C 356=71:=csf c355 (by norm_num)
  have c357:C 357=71:=csf c356 (by norm_num)
  have c358:C 358=71:=csf c357 (by norm_num)
  have c359:C 359=71:=csf c358 (by norm_num)
  have c360:C 360=72:=cst c359 (by norm_num)
  have c361:C 361=72:=csf c360 (by norm_num)
  have c362:C 362=72:=csf c361 (by norm_num)
  have c363:C 363=72:=csf c362 (by norm_num)
  have c364:C 364=72:=csf c363 (by norm_num)
  have c365:C 365=72:=csf c364 (by norm_num)
  have c366:C 366=72:=csf c365 (by norm_num)
  have c367:C 367=72:=csf c366 (by norm_num)
  have c368:C 368=73:=cst c367 (by norm_num)
  have c369:C 369=73:=csf c368 (by norm_num)
  have c370:C 370=73:=csf c369 (by norm_num)
  have c371:C 371=73:=csf c370 (by norm_num)
  have c372:C 372=73:=csf c371 (by norm_num)
  have c373:C 373=73:=csf c372 (by norm_num)
  have c374:C 374=74:=cst c373 (by norm_num)
  have c375:C 375=74:=csf c374 (by norm_num)
  have c376:C 376=74:=csf c375 (by norm_num)
  have c377:C 377=74:=csf c376 (by norm_num)
  have c378:C 378=74:=csf c377 (by norm_num)
  have c379:C 379=74:=csf c378 (by norm_num)
  have c380:C 380=75:=cst c379 (by norm_num)
  have c381:C 381=75:=csf c380 (by norm_num)
  have c382:C 382=75:=csf c381 (by norm_num)
  have c383:C 383=75:=csf c382 (by norm_num)
  have c384:C 384=76:=cst c383 (by norm_num)
  have c385:C 385=76:=csf c384 (by norm_num)
  have c386:C 386=76:=csf c385 (by norm_num)
  have c387:C 387=76:=csf c386 (by norm_num)
  have c388:C 388=76:=csf c387 (by norm_num)
  have c389:C 389=76:=csf c388 (by norm_num)
  have c390:C 390=77:=cst c389 (by norm_num)
  have c391:C 391=77:=csf c390 (by norm_num)
  have c392:C 392=77:=csf c391 (by norm_num)
  have c393:C 393=77:=csf c392 (by norm_num)
  have c394:C 394=77:=csf c393 (by norm_num)
  have c395:C 395=77:=csf c394 (by norm_num)
  have c396:C 396=77:=csf c395 (by norm_num)
  have c397:C 397=77:=csf c396 (by norm_num)
  have c398:C 398=78:=cst c397 (by norm_num)
  have c399:C 399=78:=csf c398 (by norm_num)
  have c400:C 400=78:=csf c399 (by norm_num)
  have c401:C 401=78:=csf c400 (by norm_num)
  have c402:C 402=79:=cst c401 (by norm_num)
  have c403:C 403=79:=csf c402 (by norm_num)
  have c404:C 404=79:=csf c403 (by norm_num)
  have c405:C 405=79:=csf c404 (by norm_num)
  have c406:C 406=79:=csf c405 (by norm_num)
  have c407:C 407=79:=csf c406 (by norm_num)
  have c408:C 408=79:=csf c407 (by norm_num)
  have c409:C 409=79:=csf c408 (by norm_num)
  have c410:C 410=80:=cst c409 (by norm_num)
  have c411:C 411=80:=csf c410 (by norm_num)
  have c412:C 412=80:=csf c411 (by norm_num)
  have c413:C 413=80:=csf c412 (by norm_num)
  have c414:C 414=80:=csf c413 (by norm_num)
  have c415:C 415=80:=csf c414 (by norm_num)
  have c416:C 416=80:=csf c415 (by norm_num)
  have c417:C 417=80:=csf c416 (by norm_num)
  have c418:C 418=80:=csf c417 (by norm_num)
  have c419:C 419=80:=csf c418 (by norm_num)
  have c420:C 420=81:=cst c419 (by norm_num)
  have c421:C 421=81:=csf c420 (by norm_num)
  have c422:C 422=82:=cst c421 (by norm_num)
  have c423:C 423=82:=csf c422 (by norm_num)
  have c424:C 424=82:=csf c423 (by norm_num)
  have c425:C 425=82:=csf c424 (by norm_num)
  have c426:C 426=82:=csf c425 (by norm_num)
  have c427:C 427=82:=csf c426 (by norm_num)
  have c428:C 428=82:=csf c427 (by norm_num)
  have c429:C 429=82:=csf c428 (by norm_num)
  have c430:C 430=82:=csf c429 (by norm_num)
  have c431:C 431=82:=csf c430 (by norm_num)
  have c432:C 432=83:=cst c431 (by norm_num)
  have c433:C 433=83:=csf c432 (by norm_num)
  have c434:C 434=84:=cst c433 (by norm_num)
  have c435:C 435=84:=csf c434 (by norm_num)
  have c436:C 436=84:=csf c435 (by norm_num)
  have c437:C 437=84:=csf c436 (by norm_num)
  have c438:C 438=84:=csf c437 (by norm_num)
  have c439:C 439=84:=csf c438 (by norm_num)
  have c440:C 440=85:=cst c439 (by norm_num)
  have c441:C 441=85:=csf c440 (by norm_num)
  have c442:C 442=85:=csf c441 (by norm_num)
  have c443:C 443=85:=csf c442 (by norm_num)
  have c444:C 444=86:=cst c443 (by norm_num)
  have c445:C 445=86:=csf c444 (by norm_num)
  have c446:C 446=86:=csf c445 (by norm_num)
  have c447:C 447=86:=csf c446 (by norm_num)
  have c448:C 448=86:=csf c447 (by norm_num)
  have c449:C 449=86:=csf c448 (by norm_num)
  have c450:C 450=87:=cst c449 (by norm_num)
  have c451:C 451=87:=csf c450 (by norm_num)
  have c452:C 452=87:=csf c451 (by norm_num)
  have c453:C 453=87:=csf c452 (by norm_num)
  have c454:C 454=87:=csf c453 (by norm_num)
  have c455:C 455=87:=csf c454 (by norm_num)
  have c456:C 456=87:=csf c455 (by norm_num)
  have c457:C 457=87:=csf c456 (by norm_num)
  have c458:C 458=88:=cst c457 (by norm_num)
  have c459:C 459=88:=csf c458 (by norm_num)
  have c460:C 460=88:=csf c459 (by norm_num)
  have c461:C 461=88:=csf c460 (by norm_num)
  have c462:C 462=89:=cst c461 (by norm_num)
  have c463:C 463=89:=csf c462 (by norm_num)
  have c464:C 464=90:=cst c463 (by norm_num)
  have c465:C 465=90:=csf c464 (by norm_num)
  have c466:C 466=90:=csf c465 (by norm_num)
  have c467:C 467=90:=csf c466 (by norm_num)
  have c468:C 468=91:=cst c467 (by norm_num)
  have c469:C 469=91:=csf c468 (by norm_num)
  have c470:C 470=91:=csf c469 (by norm_num)
  have c471:C 471=91:=csf c470 (by norm_num)
  have c472:C 472=91:=csf c471 (by norm_num)
  have c473:C 473=91:=csf c472 (by norm_num)
  have c474:C 474=91:=csf c473 (by norm_num)
  have c475:C 475=91:=csf c474 (by norm_num)
  have c476:C 476=91:=csf c475 (by norm_num)
  have c477:C 477=91:=csf c476 (by norm_num)
  have c478:C 478=91:=csf c477 (by norm_num)
  have c479:C 479=91:=csf c478 (by norm_num)
  have c480:C 480=92:=cst c479 (by norm_num)
  have c481:C 481=92:=csf c480 (by norm_num)
  have c482:C 482=92:=csf c481 (by norm_num)
  have c483:C 483=92:=csf c482 (by norm_num)
  have c484:C 484=92:=csf c483 (by norm_num)
  have c485:C 485=92:=csf c484 (by norm_num)
  have c486:C 486=92:=csf c485 (by norm_num)
  have c487:C 487=92:=csf c486 (by norm_num)
  have c488:C 488=93:=cst c487 (by norm_num)
  have c489:C 489=93:=csf c488 (by norm_num)
  have c490:C 490=93:=csf c489 (by norm_num)
  have c491:C 491=93:=csf c490 (by norm_num)
  have c492:C 492=94:=cst c491 (by norm_num)
  have c493:C 493=94:=csf c492 (by norm_num)
  have c494:C 494=94:=csf c493 (by norm_num)
  have c495:C 495=94:=csf c494 (by norm_num)
  have c496:C 496=94:=csf c495 (by norm_num)
  have c497:C 497=94:=csf c496 (by norm_num)
  have c498:C 498=94:=csf c497 (by norm_num)
  have c499:C 499=94:=csf c498 (by norm_num)
  have c500:C 500=95:=cst c499 (by norm_num)
  have c501:C 501=95:=csf c500 (by norm_num)
  have c502:C 502=95:=csf c501 (by norm_num)
  have c503:C 503=95:=csf c502 (by norm_num)
  have c504:C 504=96:=cst c503 (by norm_num)
  have c505:C 505=96:=csf c504 (by norm_num)
  have c506:C 506=96:=csf c505 (by norm_num)
  have c507:C 507=96:=csf c506 (by norm_num)
  have c508:C 508=96:=csf c507 (by norm_num)
  have c509:C 509=96:=csf c508 (by norm_num)
  have c510:C 510=97:=cst c509 (by norm_num)
  have c511:C 511=97:=csf c510 (by norm_num)
  have c512:C 512=97:=csf c511 (by norm_num)
  have c513:C 513=97:=csf c512 (by norm_num)
  have c514:C 514=97:=csf c513 (by norm_num)
  have c515:C 515=97:=csf c514 (by norm_num)
  have c516:C 516=97:=csf c515 (by norm_num)
  have c517:C 517=97:=csf c516 (by norm_num)
  have c518:C 518=97:=csf c517 (by norm_num)
  have c519:C 519=97:=csf c518 (by norm_num)
  have c520:C 520=97:=csf c519 (by norm_num)
  have c521:C 521=97:=csf c520 (by norm_num)
  have c522:C 522=98:=cst c521 (by norm_num)
  have c523:C 523=98:=csf c522 (by norm_num)
  have c524:C 524=99:=cst c523 (by norm_num)
  have c525:C 525=99:=csf c524 (by norm_num)
  have c526:C 526=99:=csf c525 (by norm_num)
  have c527:C 527=99:=csf c526 (by norm_num)
  have c528:C 528=99:=csf c527 (by norm_num)
  have c529:C 529=99:=csf c528 (by norm_num)
  have c530:C 530=99:=csf c529 (by norm_num)
  have c531:C 531=99:=csf c530 (by norm_num)
  have c532:C 532=99:=csf c531 (by norm_num)
  have c533:C 533=99:=csf c532 (by norm_num)
  have c534:C 534=99:=csf c533 (by norm_num)
  have c535:C 535=99:=csf c534 (by norm_num)
  have c536:C 536=99:=csf c535 (by norm_num)
  have c537:C 537=99:=csf c536 (by norm_num)
  have c538:C 538=99:=csf c537 (by norm_num)
  have c539:C 539=99:=csf c538 (by norm_num)
  have c540:C 540=99:=csf c539 (by norm_num)
  have c541:C 541=99:=csf c540 (by norm_num)
  have c542:C 542=100:=cst c541 (by norm_num)
  have c543:C 543=100:=csf c542 (by norm_num)
  have c544:C 544=100:=csf c543 (by norm_num)
  have c545:C 545=100:=csf c544 (by norm_num)
  have c546:C 546=100:=csf c545 (by norm_num)
  have c547:C 547=100:=csf c546 (by norm_num)
  have c548:C 548=101:=cst c547 (by norm_num)
  have c549:C 549=101:=csf c548 (by norm_num)
  have c550:C 550=101:=csf c549 (by norm_num)
  have c551:C 551=101:=csf c550 (by norm_num)
  have c552:C 552=101:=csf c551 (by norm_num)
  have c553:C 553=101:=csf c552 (by norm_num)
  have c554:C 554=101:=csf c553 (by norm_num)
  have c555:C 555=101:=csf c554 (by norm_num)
  have c556:C 556=101:=csf c555 (by norm_num)
  have c557:C 557=101:=csf c556 (by norm_num)
  have c558:C 558=102:=cst c557 (by norm_num)
  have c559:C 559=102:=csf c558 (by norm_num)
  have c560:C 560=102:=csf c559 (by norm_num)
  have c561:C 561=102:=csf c560 (by norm_num)
  have c562:C 562=102:=csf c561 (by norm_num)
  have c563:C 563=102:=csf c562 (by norm_num)
  have c564:C 564=103:=cst c563 (by norm_num)
  have c565:C 565=103:=csf c564 (by norm_num)
  have c566:C 566=103:=csf c565 (by norm_num)
  have c567:C 567=103:=csf c566 (by norm_num)
  have c568:C 568=103:=csf c567 (by norm_num)
  have c569:C 569=103:=csf c568 (by norm_num)
  have c570:C 570=104:=cst c569 (by norm_num)
  have c571:C 571=104:=csf c570 (by norm_num)
  have c572:C 572=105:=cst c571 (by norm_num)
  have c573:C 573=105:=csf c572 (by norm_num)
  have c574:C 574=105:=csf c573 (by norm_num)
  have c575:C 575=105:=csf c574 (by norm_num)
  have c576:C 576=105:=csf c575 (by norm_num)
  have c577:C 577=105:=csf c576 (by norm_num)
  have c578:C 578=106:=cst c577 (by norm_num)
  have c579:C 579=106:=csf c578 (by norm_num)
  have c580:C 580=106:=csf c579 (by norm_num)
  have c581:C 581=106:=csf c580 (by norm_num)
  have c582:C 582=106:=csf c581 (by norm_num)
  have c583:C 583=106:=csf c582 (by norm_num)
  have c584:C 584=106:=csf c583 (by norm_num)
  have c585:C 585=106:=csf c584 (by norm_num)
  have c586:C 586=106:=csf c585 (by norm_num)
  have c587:C 587=106:=csf c586 (by norm_num)
  have c588:C 588=107:=cst c587 (by norm_num)
  have c589:C 589=107:=csf c588 (by norm_num)
  have c590:C 590=107:=csf c589 (by norm_num)
  have c591:C 591=107:=csf c590 (by norm_num)
  have c592:C 592=107:=csf c591 (by norm_num)
  have c593:C 593=107:=csf c592 (by norm_num)
  have c594:C 594=108:=cst c593 (by norm_num)
  have c595:C 595=108:=csf c594 (by norm_num)
  have c596:C 596=108:=csf c595 (by norm_num)
  have c597:C 597=108:=csf c596 (by norm_num)
  have c598:C 598=108:=csf c597 (by norm_num)
  have c599:C 599=108:=csf c598 (by norm_num)
  have c600:C 600=109:=cst c599 (by norm_num)
  have c601:C 601=109:=csf c600 (by norm_num)
  have c602:C 602=110:=cst c601 (by norm_num)
  have c603:C 603=110:=csf c602 (by norm_num)
  have c604:C 604=110:=csf c603 (by norm_num)
  have c605:C 605=110:=csf c604 (by norm_num)
  have c606:C 606=110:=csf c605 (by norm_num)
  have c607:C 607=110:=csf c606 (by norm_num)
  have c608:C 608=111:=cst c607 (by norm_num)
  have c609:C 609=111:=csf c608 (by norm_num)
  have c610:C 610=111:=csf c609 (by norm_num)
  have c611:C 611=111:=csf c610 (by norm_num)
  have c612:C 612=111:=csf c611 (by norm_num)
  have c613:C 613=111:=csf c612 (by norm_num)
  have c614:C 614=112:=cst c613 (by norm_num)
  have c615:C 615=112:=csf c614 (by norm_num)
  have c616:C 616=112:=csf c615 (by norm_num)
  have c617:C 617=112:=csf c616 (by norm_num)
  have c618:C 618=113:=cst c617 (by norm_num)
  have c619:C 619=113:=csf c618 (by norm_num)
  have c620:C 620=114:=cst c619 (by norm_num)
  have c621:C 621=114:=csf c620 (by norm_num)
  have c622:C 622=114:=csf c621 (by norm_num)
  have c623:C 623=114:=csf c622 (by norm_num)
  have c624:C 624=114:=csf c623 (by norm_num)
  have c625:C 625=114:=csf c624 (by norm_num)
  have c626:C 626=114:=csf c625 (by norm_num)
  have c627:C 627=114:=csf c626 (by norm_num)
  have c628:C 628=114:=csf c627 (by norm_num)
  have c629:C 629=114:=csf c628 (by norm_num)
  have c630:C 630=114:=csf c629 (by norm_num)
  have c631:C 631=114:=csf c630 (by norm_num)
  have c632:C 632=115:=cst c631 (by norm_num)
  have c633:C 633=115:=csf c632 (by norm_num)
  have c634:C 634=115:=csf c633 (by norm_num)
  have c635:C 635=115:=csf c634 (by norm_num)
  have c636:C 636=115:=csf c635 (by norm_num)
  have c637:C 637=115:=csf c636 (by norm_num)
  have c638:C 638=115:=csf c637 (by norm_num)
  have c639:C 639=115:=csf c638 (by norm_num)
  have c640:C 640=115:=csf c639 (by norm_num)
  have c641:C 641=115:=csf c640 (by norm_num)
  have c642:C 642=116:=cst c641 (by norm_num)
  have c643:C 643=116:=csf c642 (by norm_num)
  have c644:C 644=117:=cst c643 (by norm_num)
  have c645:C 645=117:=csf c644 (by norm_num)
  have c646:C 646=117:=csf c645 (by norm_num)
  have c647:C 647=117:=csf c646 (by norm_num)
  have c648:C 648=118:=cst c647 (by norm_num)
  have c649:C 649=118:=csf c648 (by norm_num)
  have c650:C 650=118:=csf c649 (by norm_num)
  have c651:C 651=118:=csf c650 (by norm_num)
  have c652:C 652=118:=csf c651 (by norm_num)
  have c653:C 653=118:=csf c652 (by norm_num)
  have c654:C 654=119:=cst c653 (by norm_num)
  have c655:C 655=119:=csf c654 (by norm_num)
  have c656:C 656=119:=csf c655 (by norm_num)
  have c657:C 657=119:=csf c656 (by norm_num)
  have c658:C 658=119:=csf c657 (by norm_num)
  have c659:C 659=119:=csf c658 (by norm_num)
  have c660:C 660=120:=cst c659 (by norm_num)
  have c661:C 661=120:=csf c660 (by norm_num)
  have c662:C 662=121:=cst c661 (by norm_num)
  have c663:C 663=121:=csf c662 (by norm_num)
  have c664:C 664=121:=csf c663 (by norm_num)
  have c665:C 665=121:=csf c664 (by norm_num)
  have c666:C 666=121:=csf c665 (by norm_num)
  have c667:C 667=121:=csf c666 (by norm_num)
  have c668:C 668=121:=csf c667 (by norm_num)
  have c669:C 669=121:=csf c668 (by norm_num)
  have c670:C 670=121:=csf c669 (by norm_num)
  have c671:C 671=121:=csf c670 (by norm_num)
  have c672:C 672=121:=csf c671 (by norm_num)
  have c673:C 673=121:=csf c672 (by norm_num)
  have c674:C 674=122:=cst c673 (by norm_num)
  have c675:C 675=122:=csf c674 (by norm_num)
  have c676:C 676=122:=csf c675 (by norm_num)
  have c677:C 677=122:=csf c676 (by norm_num)
  have c678:C 678=123:=cst c677 (by norm_num)
  have c679:C 679=123:=csf c678 (by norm_num)
  have c680:C 680=123:=csf c679 (by norm_num)
  have c681:C 681=123:=csf c680 (by norm_num)
  have c682:C 682=123:=csf c681 (by norm_num)
  have c683:C 683=123:=csf c682 (by norm_num)
  have c684:C 684=124:=cst c683 (by norm_num)
  have c685:C 685=124:=csf c684 (by norm_num)
  have c686:C 686=124:=csf c685 (by norm_num)
  have c687:C 687=124:=csf c686 (by norm_num)
  have c688:C 688=124:=csf c687 (by norm_num)
  have c689:C 689=124:=csf c688 (by norm_num)
  have c690:C 690=124:=csf c689 (by norm_num)
  have c691:C 691=124:=csf c690 (by norm_num)
  have c692:C 692=125:=cst c691 (by norm_num)
  have c693:C 693=125:=csf c692 (by norm_num)
  have c694:C 694=125:=csf c693 (by norm_num)
  have c695:C 695=125:=csf c694 (by norm_num)
  have c696:C 696=125:=csf c695 (by norm_num)
  have c697:C 697=125:=csf c696 (by norm_num)
  have c698:C 698=125:=csf c697 (by norm_num)
  have c699:C 699=125:=csf c698 (by norm_num)
  have c700:C 700=125:=csf c699 (by norm_num)
  have c701:C 701=125:=csf c700 (by norm_num)
  have c702:C 702=126:=cst c701 (by norm_num)
  have c703:C 703=126:=csf c702 (by norm_num)
  have c704:C 704=126:=csf c703 (by norm_num)
  have c705:C 705=126:=csf c704 (by norm_num)
  have c706:C 706=126:=csf c705 (by norm_num)
  have c707:C 707=126:=csf c706 (by norm_num)
  have c708:C 708=126:=csf c707 (by norm_num)
  have c709:C 709=126:=csf c708 (by norm_num)
  have c710:C 710=127:=cst c709 (by norm_num)
  have c711:C 711=127:=csf c710 (by norm_num)
  have c712:C 712=127:=csf c711 (by norm_num)
  have c713:C 713=127:=csf c712 (by norm_num)
  have c714:C 714=127:=csf c713 (by norm_num)
  have c715:C 715=127:=csf c714 (by norm_num)
  have c716:C 716=127:=csf c715 (by norm_num)
  have c717:C 717=127:=csf c716 (by norm_num)
  have c718:C 718=127:=csf c717 (by norm_num)
  have c719:C 719=127:=csf c718 (by norm_num)
  have c720:C 720=128:=cst c719 (by norm_num)
  have c721:C 721=128:=csf c720 (by norm_num)
  have c722:C 722=128:=csf c721 (by norm_num)
  have c723:C 723=128:=csf c722 (by norm_num)
  have c724:C 724=128:=csf c723 (by norm_num)
  have c725:C 725=128:=csf c724 (by norm_num)
  have c726:C 726=128:=csf c725 (by norm_num)
  have c727:C 727=128:=csf c726 (by norm_num)
  have c728:C 728=129:=cst c727 (by norm_num)
  have c729:C 729=129:=csf c728 (by norm_num)
  have c730:C 730=129:=csf c729 (by norm_num)
  have c731:C 731=129:=csf c730 (by norm_num)
  have c732:C 732=129:=csf c731 (by norm_num)
  have c733:C 733=129:=csf c732 (by norm_num)
  have c734:C 734=130:=cst c733 (by norm_num)
  have c735:C 735=130:=csf c734 (by norm_num)
  have c736:C 736=130:=csf c735 (by norm_num)
  have c737:C 737=130:=csf c736 (by norm_num)
  have c738:C 738=130:=csf c737 (by norm_num)
  have c739:C 739=130:=csf c738 (by norm_num)
  have c740:C 740=131:=cst c739 (by norm_num)
  have c741:C 741=131:=csf c740 (by norm_num)
  have c742:C 742=131:=csf c741 (by norm_num)
  have c743:C 743=131:=csf c742 (by norm_num)
  have c744:C 744=132:=cst c743 (by norm_num)
  have c745:C 745=132:=csf c744 (by norm_num)
  have c746:C 746=132:=csf c745 (by norm_num)
  have c747:C 747=132:=csf c746 (by norm_num)
  have c748:C 748=132:=csf c747 (by norm_num)
  have c749:C 749=132:=csf c748 (by norm_num)
  have c750:C 750=132:=csf c749 (by norm_num)
  have c751:C 751=132:=csf c750 (by norm_num)
  have c752:C 752=133:=cst c751 (by norm_num)
  have c753:C 753=133:=csf c752 (by norm_num)
  have c754:C 754=133:=csf c753 (by norm_num)
  have c755:C 755=133:=csf c754 (by norm_num)
  have c756:C 756=133:=csf c755 (by norm_num)
  have c757:C 757=133:=csf c756 (by norm_num)
  have c758:C 758=134:=cst c757 (by norm_num)
  have c759:C 759=134:=csf c758 (by norm_num)
  have c760:C 760=134:=csf c759 (by norm_num)
  have c761:C 761=134:=csf c760 (by norm_num)
  have c762:C 762=135:=cst c761 (by norm_num)
  have c763:C 763=135:=csf c762 (by norm_num)
  have c764:C 764=135:=csf c763 (by norm_num)
  have c765:C 765=135:=csf c764 (by norm_num)
  have c766:C 766=135:=csf c765 (by norm_num)
  have c767:C 767=135:=csf c766 (by norm_num)
  have c768:C 768=135:=csf c767 (by norm_num)
  have c769:C 769=135:=csf c768 (by norm_num)
  have c770:C 770=136:=cst c769 (by norm_num)
  have c771:C 771=136:=csf c770 (by norm_num)
  have c772:C 772=136:=csf c771 (by norm_num)
  have c773:C 773=136:=csf c772 (by norm_num)
  have c774:C 774=137:=cst c773 (by norm_num)
  have c775:C 775=137:=csf c774 (by norm_num)
  have c776:C 776=137:=csf c775 (by norm_num)
  have c777:C 777=137:=csf c776 (by norm_num)
  have c778:C 778=137:=csf c777 (by norm_num)
  have c779:C 779=137:=csf c778 (by norm_num)
  have c780:C 780=137:=csf c779 (by norm_num)
  have c781:C 781=137:=csf c780 (by norm_num)
  have c782:C 782=137:=csf c781 (by norm_num)
  have c783:C 783=137:=csf c782 (by norm_num)
  have c784:C 784=137:=csf c783 (by norm_num)
  have c785:C 785=137:=csf c784 (by norm_num)
  have c786:C 786=137:=csf c785 (by norm_num)
  have c787:C 787=137:=csf c786 (by norm_num)
  have c788:C 788=138:=cst c787 (by norm_num)
  have c789:C 789=138:=csf c788 (by norm_num)
  have c790:C 790=138:=csf c789 (by norm_num)
  have c791:C 791=138:=csf c790 (by norm_num)
  have c792:C 792=138:=csf c791 (by norm_num)
  have c793:C 793=138:=csf c792 (by norm_num)
  have c794:C 794=138:=csf c793 (by norm_num)
  have c795:C 795=138:=csf c794 (by norm_num)
  have c796:C 796=138:=csf c795 (by norm_num)
  have c797:C 797=138:=csf c796 (by norm_num)
  have c798:C 798=139:=cst c797 (by norm_num)
  have c799:C 799=139:=csf c798 (by norm_num)
  have c800:C 800=139:=csf c799 (by norm_num)
  have c801:C 801=139:=csf c800 (by norm_num)
  have c802:C 802=139:=csf c801 (by norm_num)
  have c803:C 803=139:=csf c802 (by norm_num)
  have c804:C 804=139:=csf c803 (by norm_num)
  have c805:C 805=139:=csf c804 (by norm_num)
  have c806:C 806=139:=csf c805 (by norm_num)
  have c807:C 807=139:=csf c806 (by norm_num)
  have c808:C 808=139:=csf c807 (by norm_num)
  have c809:C 809=139:=csf c808 (by norm_num)
  have c810:C 810=140:=cst c809 (by norm_num)
  have c811:C 811=140:=csf c810 (by norm_num)
  have c812:C 812=141:=cst c811 (by norm_num)
  have c813:C 813=141:=csf c812 (by norm_num)
  have c814:C 814=141:=csf c813 (by norm_num)
  have c815:C 815=141:=csf c814 (by norm_num)
  have c816:C 816=141:=csf c815 (by norm_num)
  have c817:C 817=141:=csf c816 (by norm_num)
  have c818:C 818=141:=csf c817 (by norm_num)
  have c819:C 819=141:=csf c818 (by norm_num)
  have c820:C 820=141:=csf c819 (by norm_num)
  have c821:C 821=141:=csf c820 (by norm_num)
  have c822:C 822=142:=cst c821 (by norm_num)
  have c823:C 823=142:=csf c822 (by norm_num)
  have c824:C 824=143:=cst c823 (by norm_num)
  have c825:C 825=143:=csf c824 (by norm_num)
  have c826:C 826=143:=csf c825 (by norm_num)
  have c827:C 827=143:=csf c826 (by norm_num)
  have c828:C 828=144:=cst c827 (by norm_num)
  have c829:C 829=144:=csf c828 (by norm_num)
  have c830:C 830=145:=cst c829 (by norm_num)
  have c831:C 831=145:=csf c830 (by norm_num)
  have c832:C 832=145:=csf c831 (by norm_num)
  have c833:C 833=145:=csf c832 (by norm_num)
  have c834:C 834=145:=csf c833 (by norm_num)
  have c835:C 835=145:=csf c834 (by norm_num)
  have c836:C 836=145:=csf c835 (by norm_num)
  have c837:C 837=145:=csf c836 (by norm_num)
  have c838:C 838=145:=csf c837 (by norm_num)
  have c839:C 839=145:=csf c838 (by norm_num)
  have c840:C 840=146:=cst c839 (by norm_num)
  have c841:C 841=146:=csf c840 (by norm_num)
  have c842:C 842=146:=csf c841 (by norm_num)
  have c843:C 843=146:=csf c842 (by norm_num)
  have c844:C 844=146:=csf c843 (by norm_num)
  have c845:C 845=146:=csf c844 (by norm_num)
  have c846:C 846=146:=csf c845 (by norm_num)
  have c847:C 847=146:=csf c846 (by norm_num)
  have c848:C 848=146:=csf c847 (by norm_num)
  have c849:C 849=146:=csf c848 (by norm_num)
  have c850:C 850=146:=csf c849 (by norm_num)
  have c851:C 851=146:=csf c850 (by norm_num)
  have c852:C 852=146:=csf c851 (by norm_num)
  have c853:C 853=146:=csf c852 (by norm_num)
  have c854:C 854=147:=cst c853 (by norm_num)
  have c855:C 855=147:=csf c854 (by norm_num)
  have c856:C 856=147:=csf c855 (by norm_num)
  have c857:C 857=147:=csf c856 (by norm_num)
  have c858:C 858=148:=cst c857 (by norm_num)
  have c859:C 859=148:=csf c858 (by norm_num)
  have c860:C 860=149:=cst c859 (by norm_num)
  have c861:C 861=149:=csf c860 (by norm_num)
  have c862:C 862=149:=csf c861 (by norm_num)
  have c863:C 863=149:=csf c862 (by norm_num)
  have c864:C 864=150:=cst c863 (by norm_num)
  have c865:C 865=150:=csf c864 (by norm_num)
  have c866:C 866=150:=csf c865 (by norm_num)
  have c867:C 867=150:=csf c866 (by norm_num)
  have c868:C 868=150:=csf c867 (by norm_num)
  have c869:C 869=150:=csf c868 (by norm_num)
  have c870:C 870=150:=csf c869 (by norm_num)
  have c871:C 871=150:=csf c870 (by norm_num)
  have c872:C 872=150:=csf c871 (by norm_num)
  have c873:C 873=150:=csf c872 (by norm_num)
  have c874:C 874=150:=csf c873 (by norm_num)
  have c875:C 875=150:=csf c874 (by norm_num)
  have c876:C 876=150:=csf c875 (by norm_num)
  have c877:C 877=150:=csf c876 (by norm_num)
  have c878:C 878=151:=cst c877 (by norm_num)
  have c879:C 879=151:=csf c878 (by norm_num)
  have c880:C 880=151:=csf c879 (by norm_num)
  have c881:C 881=151:=csf c880 (by norm_num)
  have c882:C 882=152:=cst c881 (by norm_num)
  have c883:C 883=152:=csf c882 (by norm_num)
  have c884:C 884=153:=cst c883 (by norm_num)
  have c885:C 885=153:=csf c884 (by norm_num)
  have c886:C 886=153:=csf c885 (by norm_num)
  have c887:C 887=153:=csf c886 (by norm_num)
  have c888:C 888=154:=cst c887 (by norm_num)
  have c889:C 889=154:=csf c888 (by norm_num)
  have c890:C 890=154:=csf c889 (by norm_num)
  have c891:C 891=154:=csf c890 (by norm_num)
  have c892:C 892=154:=csf c891 (by norm_num)
  have c893:C 893=154:=csf c892 (by norm_num)
  have c894:C 894=154:=csf c893 (by norm_num)
  have c895:C 895=154:=csf c894 (by norm_num)
  have c896:C 896=154:=csf c895 (by norm_num)
  have c897:C 897=154:=csf c896 (by norm_num)
  have c898:C 898=154:=csf c897 (by norm_num)
  have c899:C 899=154:=csf c898 (by norm_num)
  have c900:C 900=154:=csf c899 (by norm_num)
  have c901:C 901=154:=csf c900 (by norm_num)
  have c902:C 902=154:=csf c901 (by norm_num)
  have c903:C 903=154:=csf c902 (by norm_num)
  have c904:C 904=154:=csf c903 (by norm_num)
  have c905:C 905=154:=csf c904 (by norm_num)
  have c906:C 906=154:=csf c905 (by norm_num)
  have c907:C 907=154:=csf c906 (by norm_num)
  have c908:C 908=155:=cst c907 (by norm_num)
  have c909:C 909=155:=csf c908 (by norm_num)
  have c910:C 910=155:=csf c909 (by norm_num)
  have c911:C 911=155:=csf c910 (by norm_num)
  have c912:C 912=156:=cst c911 (by norm_num)
  have c913:C 913=156:=csf c912 (by norm_num)
  have c914:C 914=156:=csf c913 (by norm_num)
  have c915:C 915=156:=csf c914 (by norm_num)
  have c916:C 916=156:=csf c915 (by norm_num)
  have c917:C 917=156:=csf c916 (by norm_num)
  have c918:C 918=156:=csf c917 (by norm_num)
  have c919:C 919=156:=csf c918 (by norm_num)
  have c920:C 920=157:=cst c919 (by norm_num)
  have c921:C 921=157:=csf c920 (by norm_num)
  have c922:C 922=157:=csf c921 (by norm_num)
  have c923:C 923=157:=csf c922 (by norm_num)
  have c924:C 924=157:=csf c923 (by norm_num)
  have c925:C 925=157:=csf c924 (by norm_num)
  have c926:C 926=157:=csf c925 (by norm_num)
  have c927:C 927=157:=csf c926 (by norm_num)
  have c928:C 928=157:=csf c927 (by norm_num)
  have c929:C 929=157:=csf c928 (by norm_num)
  have c930:C 930=158:=cst c929 (by norm_num)
  have c931:C 931=158:=csf c930 (by norm_num)
  have c932:C 932=158:=csf c931 (by norm_num)
  have c933:C 933=158:=csf c932 (by norm_num)
  have c934:C 934=158:=csf c933 (by norm_num)
  have c935:C 935=158:=csf c934 (by norm_num)
  have c936:C 936=158:=csf c935 (by norm_num)
  have c937:C 937=158:=csf c936 (by norm_num)
  have c938:C 938=159:=cst c937 (by norm_num)
  have c939:C 939=159:=csf c938 (by norm_num)
  have c940:C 940=159:=csf c939 (by norm_num)
  have c941:C 941=159:=csf c940 (by norm_num)
  have c942:C 942=160:=cst c941 (by norm_num)
  have c943:C 943=160:=csf c942 (by norm_num)
  have c944:C 944=160:=csf c943 (by norm_num)
  have c945:C 945=160:=csf c944 (by norm_num)
  have c946:C 946=160:=csf c945 (by norm_num)
  have c947:C 947=160:=csf c946 (by norm_num)
  have c948:C 948=161:=cst c947 (by norm_num)
  have c949:C 949=161:=csf c948 (by norm_num)
  have c950:C 950=161:=csf c949 (by norm_num)
  have c951:C 951=161:=csf c950 (by norm_num)
  have c952:C 952=161:=csf c951 (by norm_num)
  have c953:C 953=161:=csf c952 (by norm_num)
  have c954:C 954=162:=cst c953 (by norm_num)
  have c955:C 955=162:=csf c954 (by norm_num)
  have c956:C 956=162:=csf c955 (by norm_num)
  have c957:C 957=162:=csf c956 (by norm_num)
  have c958:C 958=162:=csf c957 (by norm_num)
  have c959:C 959=162:=csf c958 (by norm_num)
  have c960:C 960=162:=csf c959 (by norm_num)
  have c961:C 961=162:=csf c960 (by norm_num)
  have c962:C 962=162:=csf c961 (by norm_num)
  have c963:C 963=162:=csf c962 (by norm_num)
  have c964:C 964=162:=csf c963 (by norm_num)
  have c965:C 965=162:=csf c964 (by norm_num)
  have c966:C 966=162:=csf c965 (by norm_num)
  have c967:C 967=162:=csf c966 (by norm_num)
  have c968:C 968=163:=cst c967 (by norm_num)
  have c969:C 969=163:=csf c968 (by norm_num)
  have c970:C 970=163:=csf c969 (by norm_num)
  have c971:C 971=163:=csf c970 (by norm_num)
  have c972:C 972=164:=cst c971 (by norm_num)
  have c973:C 973=164:=csf c972 (by norm_num)
  have c974:C 974=164:=csf c973 (by norm_num)
  have c975:C 975=164:=csf c974 (by norm_num)
  have c976:C 976=164:=csf c975 (by norm_num)
  have c977:C 977=164:=csf c976 (by norm_num)
  have c978:C 978=165:=cst c977 (by norm_num)
  have c979:C 979=165:=csf c978 (by norm_num)
  have c980:C 980=165:=csf c979 (by norm_num)
  have c981:C 981=165:=csf c980 (by norm_num)
  have c982:C 982=165:=csf c981 (by norm_num)
  have c983:C 983=165:=csf c982 (by norm_num)
  have c984:C 984=166:=cst c983 (by norm_num)
  have c985:C 985=166:=csf c984 (by norm_num)
  have c986:C 986=166:=csf c985 (by norm_num)
  have c987:C 987=166:=csf c986 (by norm_num)
  have c988:C 988=166:=csf c987 (by norm_num)
  have c989:C 989=166:=csf c988 (by norm_num)
  have c990:C 990=166:=csf c989 (by norm_num)
  have c991:C 991=166:=csf c990 (by norm_num)
  have c992:C 992=167:=cst c991 (by norm_num)
  have c993:C 993=167:=csf c992 (by norm_num)
  have c994:C 994=167:=csf c993 (by norm_num)
  have c995:C 995=167:=csf c994 (by norm_num)
  have c996:C 996=167:=csf c995 (by norm_num)
  have c997:C 997=167:=csf c996 (by norm_num)
  have c998:C 998=168:=cst c997 (by norm_num)
  have c999:C 999=168:=csf c998 (by norm_num)
  have c1000:C 1000=168:=csf c999 (by norm_num)
  have c1001:C 1001=168:=csf c1000 (by norm_num)
  have c1002:C 1002=168:=csf c1001 (by norm_num)
  have c1003:C 1003=168:=csf c1002 (by norm_num)
  have c1004:C 1004=168:=csf c1003 (by norm_num)
  have c1005:C 1005=168:=csf c1004 (by norm_num)
  have c1006:C 1006=168:=csf c1005 (by norm_num)
  have c1007:C 1007=168:=csf c1006 (by norm_num)
  have c1008:C 1008=168:=csf c1007 (by norm_num)
  have c1009:C 1009=168:=csf c1008 (by norm_num)
  have c1010:C 1010=169:=cst c1009 (by norm_num)
  have c1011:C 1011=169:=csf c1010 (by norm_num)
  have c1012:C 1012=169:=csf c1011 (by norm_num)
  have c1013:C 1013=169:=csf c1012 (by norm_num)
  have c1014:C 1014=170:=cst c1013 (by norm_num)
  have c1015:C 1015=170:=csf c1014 (by norm_num)
  have c1016:C 1016=170:=csf c1015 (by norm_num)
  have c1017:C 1017=170:=csf c1016 (by norm_num)
  have c1018:C 1018=170:=csf c1017 (by norm_num)
  have c1019:C 1019=170:=csf c1018 (by norm_num)
  have c1020:C 1020=171:=cst c1019 (by norm_num)
  have c1021:C 1021=171:=csf c1020 (by norm_num)
  have c1022:C 1022=172:=cst c1021 (by norm_num)
  have c1023:C 1023=172:=csf c1022 (by norm_num)
  have c1024:C 1024=172:=csf c1023 (by norm_num)
  have c1025:C 1025=172:=csf c1024 (by norm_num)
  have c1026:C 1026=172:=csf c1025 (by norm_num)
  have c1027:C 1027=172:=csf c1026 (by norm_num)
  have c1028:C 1028=172:=csf c1027 (by norm_num)
  have c1029:C 1029=172:=csf c1028 (by norm_num)
  have c1030:C 1030=172:=csf c1029 (by norm_num)
  have c1031:C 1031=172:=csf c1030 (by norm_num)
  have c1032:C 1032=173:=cst c1031 (by norm_num)
  have c1033:C 1033=173:=csf c1032 (by norm_num)
  have c1034:C 1034=174:=cst c1033 (by norm_num)
  have c1035:C 1035=174:=csf c1034 (by norm_num)
  have c1036:C 1036=174:=csf c1035 (by norm_num)
  have c1037:C 1037=174:=csf c1036 (by norm_num)
  have c1038:C 1038=174:=csf c1037 (by norm_num)
  have c1039:C 1039=174:=csf c1038 (by norm_num)
  have c1040:C 1040=175:=cst c1039 (by norm_num)
  have c1041:C 1041=175:=csf c1040 (by norm_num)
  have c1042:C 1042=175:=csf c1041 (by norm_num)
  have c1043:C 1043=175:=csf c1042 (by norm_num)
  have c1044:C 1044=175:=csf c1043 (by norm_num)
  have c1045:C 1045=175:=csf c1044 (by norm_num)
  have c1046:C 1046=175:=csf c1045 (by norm_num)
  have c1047:C 1047=175:=csf c1046 (by norm_num)
  have c1048:C 1048=175:=csf c1047 (by norm_num)
  have c1049:C 1049=175:=csf c1048 (by norm_num)
  have c1050:C 1050=176:=cst c1049 (by norm_num)
  have c1051:C 1051=176:=csf c1050 (by norm_num)
  have c1052:C 1052=177:=cst c1051 (by norm_num)
  have c1053:C 1053=177:=csf c1052 (by norm_num)
  have c1054:C 1054=177:=csf c1053 (by norm_num)
  have c1055:C 1055=177:=csf c1054 (by norm_num)
  have c1056:C 1056=177:=csf c1055 (by norm_num)
  have c1057:C 1057=177:=csf c1056 (by norm_num)
  have c1058:C 1058=177:=csf c1057 (by norm_num)
  have c1059:C 1059=177:=csf c1058 (by norm_num)
  have c1060:C 1060=177:=csf c1059 (by norm_num)
  have c1061:C 1061=177:=csf c1060 (by norm_num)
  have c1062:C 1062=178:=cst c1061 (by norm_num)
  have c1063:C 1063=178:=csf c1062 (by norm_num)
  have c1064:C 1064=179:=cst c1063 (by norm_num)
  have c1065:C 1065=179:=csf c1064 (by norm_num)
  have c1066:C 1066=179:=csf c1065 (by norm_num)
  have c1067:C 1067=179:=csf c1066 (by norm_num)
  have c1068:C 1068=179:=csf c1067 (by norm_num)
  have c1069:C 1069=179:=csf c1068 (by norm_num)
  have c1070:C 1070=180:=cst c1069 (by norm_num)
  have c1071:C 1071=180:=csf c1070 (by norm_num)
  have c1072:C 1072=180:=csf c1071 (by norm_num)
  have c1073:C 1073=180:=csf c1072 (by norm_num)
  have c1074:C 1074=180:=csf c1073 (by norm_num)
  have c1075:C 1075=180:=csf c1074 (by norm_num)
  have c1076:C 1076=180:=csf c1075 (by norm_num)
  have c1077:C 1077=180:=csf c1076 (by norm_num)
  have c1078:C 1078=180:=csf c1077 (by norm_num)
  have c1079:C 1079=180:=csf c1078 (by norm_num)
  have c1080:C 1080=180:=csf c1079 (by norm_num)
  have c1081:C 1081=180:=csf c1080 (by norm_num)
  have c1082:C 1082=180:=csf c1081 (by norm_num)
  have c1083:C 1083=180:=csf c1082 (by norm_num)
  have c1084:C 1084=180:=csf c1083 (by norm_num)
  have c1085:C 1085=180:=csf c1084 (by norm_num)
  have c1086:C 1086=180:=csf c1085 (by norm_num)
  have c1087:C 1087=180:=csf c1086 (by norm_num)
  have c1088:C 1088=181:=cst c1087 (by norm_num)
  have c1089:C 1089=181:=csf c1088 (by norm_num)
  have c1090:C 1090=181:=csf c1089 (by norm_num)
  have c1091:C 1091=181:=csf c1090 (by norm_num)
  have c1092:C 1092=182:=cst c1091 (by norm_num)
  have c1093:C 1093=182:=csf c1092 (by norm_num)
  have c1094:C 1094=183:=cst c1093 (by norm_num)
  have c1095:C 1095=183:=csf c1094 (by norm_num)
  have c1096:C 1096=183:=csf c1095 (by norm_num)
  have c1097:C 1097=183:=csf c1096 (by norm_num)
  have c1098:C 1098=184:=cst c1097 (by norm_num)
  have c1099:C 1099=184:=csf c1098 (by norm_num)
  have c1100:C 1100=184:=csf c1099 (by norm_num)
  have c1101:C 1101=184:=csf c1100 (by norm_num)
  have c1102:C 1102=184:=csf c1101 (by norm_num)
  have c1103:C 1103=184:=csf c1102 (by norm_num)
  have c1104:C 1104=185:=cst c1103 (by norm_num)
  have c1105:C 1105=185:=csf c1104 (by norm_num)
  have c1106:C 1106=185:=csf c1105 (by norm_num)
  have c1107:C 1107=185:=csf c1106 (by norm_num)
  have c1108:C 1108=185:=csf c1107 (by norm_num)
  have c1109:C 1109=185:=csf c1108 (by norm_num)
  have c1110:C 1110=186:=cst c1109 (by norm_num)
  have c1111:C 1111=186:=csf c1110 (by norm_num)
  have c1112:C 1112=186:=csf c1111 (by norm_num)
  have c1113:C 1113=186:=csf c1112 (by norm_num)
  have c1114:C 1114=186:=csf c1113 (by norm_num)
  have c1115:C 1115=186:=csf c1114 (by norm_num)
  have c1116:C 1116=186:=csf c1115 (by norm_num)
  have c1117:C 1117=186:=csf c1116 (by norm_num)
  have c1118:C 1118=187:=cst c1117 (by norm_num)
  have c1119:C 1119=187:=csf c1118 (by norm_num)
  have c1120:C 1120=187:=csf c1119 (by norm_num)
  have c1121:C 1121=187:=csf c1120 (by norm_num)
  have c1122:C 1122=187:=csf c1121 (by norm_num)
  have c1123:C 1123=187:=csf c1122 (by norm_num)
  have c1124:C 1124=188:=cst c1123 (by norm_num)
  have c1125:C 1125=188:=csf c1124 (by norm_num)
  have c1126:C 1126=188:=csf c1125 (by norm_num)
  have c1127:C 1127=188:=csf c1126 (by norm_num)
  have c1128:C 1128=188:=csf c1127 (by norm_num)
  have c1129:C 1129=188:=csf c1128 (by norm_num)
  have c1130:C 1130=189:=cst c1129 (by norm_num)
  have c1131:C 1131=189:=csf c1130 (by norm_num)
  have c1132:C 1132=189:=csf c1131 (by norm_num)
  have c1133:C 1133=189:=csf c1132 (by norm_num)
  have c1134:C 1134=189:=csf c1133 (by norm_num)
  have c1135:C 1135=189:=csf c1134 (by norm_num)
  have c1136:C 1136=189:=csf c1135 (by norm_num)
  have c1137:C 1137=189:=csf c1136 (by norm_num)
  have c1138:C 1138=189:=csf c1137 (by norm_num)
  have c1139:C 1139=189:=csf c1138 (by norm_num)
  have c1140:C 1140=189:=csf c1139 (by norm_num)
  have c1141:C 1141=189:=csf c1140 (by norm_num)
  have c1142:C 1142=189:=csf c1141 (by norm_num)
  have c1143:C 1143=189:=csf c1142 (by norm_num)
  have c1144:C 1144=189:=csf c1143 (by norm_num)
  have c1145:C 1145=189:=csf c1144 (by norm_num)
  have c1146:C 1146=189:=csf c1145 (by norm_num)
  have c1147:C 1147=189:=csf c1146 (by norm_num)
  have c1148:C 1148=189:=csf c1147 (by norm_num)
  have c1149:C 1149=189:=csf c1148 (by norm_num)
  have c1150:C 1150=189:=csf c1149 (by norm_num)
  have c1151:C 1151=189:=csf c1150 (by norm_num)
  have c1152:C 1152=190:=cst c1151 (by norm_num)
  have c1153:C 1153=190:=csf c1152 (by norm_num)
  have c1154:C 1154=191:=cst c1153 (by norm_num)
  have c1155:C 1155=191:=csf c1154 (by norm_num)
  have c1156:C 1156=191:=csf c1155 (by norm_num)
  have c1157:C 1157=191:=csf c1156 (by norm_num)
  have c1158:C 1158=191:=csf c1157 (by norm_num)
  have c1159:C 1159=191:=csf c1158 (by norm_num)
  have c1160:C 1160=191:=csf c1159 (by norm_num)
  have c1161:C 1161=191:=csf c1160 (by norm_num)
  have c1162:C 1162=191:=csf c1161 (by norm_num)
  have c1163:C 1163=191:=csf c1162 (by norm_num)
  have c1164:C 1164=192:=cst c1163 (by norm_num)
  have c1165:C 1165=192:=csf c1164 (by norm_num)
  have c1166:C 1166=192:=csf c1165 (by norm_num)
  have c1167:C 1167=192:=csf c1166 (by norm_num)
  have c1168:C 1168=192:=csf c1167 (by norm_num)
  have c1169:C 1169=192:=csf c1168 (by norm_num)
  have c1170:C 1170=192:=csf c1169 (by norm_num)
  have c1171:C 1171=192:=csf c1170 (by norm_num)
  have c1172:C 1172=193:=cst c1171 (by norm_num)
  have c1173:C 1173=193:=csf c1172 (by norm_num)
  have c1174:C 1174=193:=csf c1173 (by norm_num)
  have c1175:C 1175=193:=csf c1174 (by norm_num)
  have c1176:C 1176=193:=csf c1175 (by norm_num)
  have c1177:C 1177=193:=csf c1176 (by norm_num)
  have c1178:C 1178=193:=csf c1177 (by norm_num)
  have c1179:C 1179=193:=csf c1178 (by norm_num)
  have c1180:C 1180=193:=csf c1179 (by norm_num)
  have c1181:C 1181=193:=csf c1180 (by norm_num)
  have c1182:C 1182=194:=cst c1181 (by norm_num)
  have c1183:C 1183=194:=csf c1182 (by norm_num)
  have c1184:C 1184=194:=csf c1183 (by norm_num)
  have c1185:C 1185=194:=csf c1184 (by norm_num)
  have c1186:C 1186=194:=csf c1185 (by norm_num)
  have c1187:C 1187=194:=csf c1186 (by norm_num)
  have c1188:C 1188=195:=cst c1187 (by norm_num)
  have c1189:C 1189=195:=csf c1188 (by norm_num)
  have c1190:C 1190=195:=csf c1189 (by norm_num)
  have c1191:C 1191=195:=csf c1190 (by norm_num)
  have c1192:C 1192=195:=csf c1191 (by norm_num)
  have c1193:C 1193=195:=csf c1192 (by norm_num)
  have c1194:C 1194=196:=cst c1193 (by norm_num)
  have c1195:C 1195=196:=csf c1194 (by norm_num)
  have c1196:C 1196=196:=csf c1195 (by norm_num)
  have c1197:C 1197=196:=csf c1196 (by norm_num)
  have c1198:C 1198=196:=csf c1197 (by norm_num)
  have c1199:C 1199=196:=csf c1198 (by norm_num)
  have c1200:C 1200=196:=csf c1199 (by norm_num)
  have c1201:C 1201=196:=csf c1200 (by norm_num)
  have c1202:C 1202=197:=cst c1201 (by norm_num)
  have c1203:C 1203=197:=csf c1202 (by norm_num)
  have c1204:C 1204=197:=csf c1203 (by norm_num)
  have c1205:C 1205=197:=csf c1204 (by norm_num)
  have c1206:C 1206=197:=csf c1205 (by norm_num)
  have c1207:C 1207=197:=csf c1206 (by norm_num)
  have c1208:C 1208=197:=csf c1207 (by norm_num)
  have c1209:C 1209=197:=csf c1208 (by norm_num)
  have c1210:C 1210=197:=csf c1209 (by norm_num)
  have c1211:C 1211=197:=csf c1210 (by norm_num)
  have c1212:C 1212=197:=csf c1211 (by norm_num)
  have c1213:C 1213=197:=csf c1212 (by norm_num)
  have c1214:C 1214=198:=cst c1213 (by norm_num)
  have c1215:C 1215=198:=csf c1214 (by norm_num)
  have c1216:C 1216=198:=csf c1215 (by norm_num)
  have c1217:C 1217=198:=csf c1216 (by norm_num)
  have c1218:C 1218=199:=cst c1217 (by norm_num)
  have c1219:C 1219=199:=csf c1218 (by norm_num)
  have c1220:C 1220=199:=csf c1219 (by norm_num)
  have c1221:C 1221=199:=csf c1220 (by norm_num)
  have c1222:C 1222=199:=csf c1221 (by norm_num)
  have c1223:C 1223=199:=csf c1222 (by norm_num)
  have c1224:C 1224=200:=cst c1223 (by norm_num)
  have c1225:C 1225=200:=csf c1224 (by norm_num)
  have c1226:C 1226=200:=csf c1225 (by norm_num)
  have c1227:C 1227=200:=csf c1226 (by norm_num)
  have c1228:C 1228=200:=csf c1227 (by norm_num)
  have c1229:C 1229=200:=csf c1228 (by norm_num)
  have c1230:C 1230=201:=cst c1229 (by norm_num)
  have c1231:C 1231=201:=csf c1230 (by norm_num)
  have c1232:C 1232=202:=cst c1231 (by norm_num)
  have c1233:C 1233=202:=csf c1232 (by norm_num)
  have c1234:C 1234=202:=csf c1233 (by norm_num)
  have c1235:C 1235=202:=csf c1234 (by norm_num)
  have c1236:C 1236=202:=csf c1235 (by norm_num)
  have c1237:C 1237=202:=csf c1236 (by norm_num)
  have c1238:C 1238=203:=cst c1237 (by norm_num)
  have c1239:C 1239=203:=csf c1238 (by norm_num)
  have c1240:C 1240=203:=csf c1239 (by norm_num)
  have c1241:C 1241=203:=csf c1240 (by norm_num)
  have c1242:C 1242=203:=csf c1241 (by norm_num)
  have c1243:C 1243=203:=csf c1242 (by norm_num)
  have c1244:C 1244=203:=csf c1243 (by norm_num)
  have c1245:C 1245=203:=csf c1244 (by norm_num)
  have c1246:C 1246=203:=csf c1245 (by norm_num)
  have c1247:C 1247=203:=csf c1246 (by norm_num)
  have c1248:C 1248=203:=csf c1247 (by norm_num)
  have c1249:C 1249=203:=csf c1248 (by norm_num)
  have c1250:C 1250=204:=cst c1249 (by norm_num)
  have c1251:C 1251=204:=csf c1250 (by norm_num)
  have c1252:C 1252=204:=csf c1251 (by norm_num)
  have c1253:C 1253=204:=csf c1252 (by norm_num)
  have c1254:C 1254=204:=csf c1253 (by norm_num)
  have c1255:C 1255=204:=csf c1254 (by norm_num)
  have c1256:C 1256=204:=csf c1255 (by norm_num)
  have c1257:C 1257=204:=csf c1256 (by norm_num)
  have c1258:C 1258=204:=csf c1257 (by norm_num)
  have c1259:C 1259=204:=csf c1258 (by norm_num)
  have c1260:C 1260=205:=cst c1259 (by norm_num)
  have c1261:C 1261=205:=csf c1260 (by norm_num)
  have c1262:C 1262=205:=csf c1261 (by norm_num)
  have c1263:C 1263=205:=csf c1262 (by norm_num)
  have c1264:C 1264=205:=csf c1263 (by norm_num)
  have c1265:C 1265=205:=csf c1264 (by norm_num)
  have c1266:C 1266=205:=csf c1265 (by norm_num)
  have c1267:C 1267=205:=csf c1266 (by norm_num)
  have c1268:C 1268=205:=csf c1267 (by norm_num)
  have c1269:C 1269=205:=csf c1268 (by norm_num)
  have c1270:C 1270=205:=csf c1269 (by norm_num)
  have c1271:C 1271=205:=csf c1270 (by norm_num)
  have c1272:C 1272=205:=csf c1271 (by norm_num)
  have c1273:C 1273=205:=csf c1272 (by norm_num)
  have c1274:C 1274=205:=csf c1273 (by norm_num)
  have c1275:C 1275=205:=csf c1274 (by norm_num)
  have c1276:C 1276=205:=csf c1275 (by norm_num)
  have c1277:C 1277=205:=csf c1276 (by norm_num)
  have c1278:C 1278=206:=cst c1277 (by norm_num)
  have c1279:C 1279=206:=csf c1278 (by norm_num)
  have c1280:C 1280=207:=cst c1279 (by norm_num)
  have c1281:C 1281=207:=csf c1280 (by norm_num)
  have c1282:C 1282=207:=csf c1281 (by norm_num)
  have c1283:C 1283=207:=csf c1282 (by norm_num)
  have c1284:C 1284=208:=cst c1283 (by norm_num)
  have c1285:C 1285=208:=csf c1284 (by norm_num)
  have c1286:C 1286=208:=csf c1285 (by norm_num)
  have c1287:C 1287=208:=csf c1286 (by norm_num)
  have c1288:C 1288=208:=csf c1287 (by norm_num)
  have c1289:C 1289=208:=csf c1288 (by norm_num)
  have c1290:C 1290=209:=cst c1289 (by norm_num)
  have c1291:C 1291=209:=csf c1290 (by norm_num)
  have c1292:C 1292=210:=cst c1291 (by norm_num)
  have c1293:C 1293=210:=csf c1292 (by norm_num)
  have c1294:C 1294=210:=csf c1293 (by norm_num)
  have c1295:C 1295=210:=csf c1294 (by norm_num)
  have c1296:C 1296=210:=csf c1295 (by norm_num)
  have c1297:C 1297=210:=csf c1296 (by norm_num)
  have c1298:C 1298=211:=cst c1297 (by norm_num)
  have c1299:C 1299=211:=csf c1298 (by norm_num)
  have c1300:C 1300=211:=csf c1299 (by norm_num)
  have c1301:C 1301=211:=csf c1300 (by norm_num)
  have c1302:C 1302=212:=cst c1301 (by norm_num)
  have c1303:C 1303=212:=csf c1302 (by norm_num)
  have c1304:C 1304=213:=cst c1303 (by norm_num)
  have c1305:C 1305=213:=csf c1304 (by norm_num)
  have c1306:C 1306=213:=csf c1305 (by norm_num)
  have c1307:C 1307=213:=csf c1306 (by norm_num)
  have c1308:C 1308=214:=cst c1307 (by norm_num)
  have c1309:C 1309=214:=csf c1308 (by norm_num)
  have c1310:C 1310=214:=csf c1309 (by norm_num)
  have c1311:C 1311=214:=csf c1310 (by norm_num)
  have c1312:C 1312=214:=csf c1311 (by norm_num)
  have c1313:C 1313=214:=csf c1312 (by norm_num)
  have c1314:C 1314=214:=csf c1313 (by norm_num)
  have c1315:C 1315=214:=csf c1314 (by norm_num)
  have c1316:C 1316=214:=csf c1315 (by norm_num)
  have c1317:C 1317=214:=csf c1316 (by norm_num)
  have c1318:C 1318=214:=csf c1317 (by norm_num)
  have c1319:C 1319=214:=csf c1318 (by norm_num)
  have c1320:C 1320=215:=cst c1319 (by norm_num)
  have c1321:C 1321=215:=csf c1320 (by norm_num)
  have c1322:C 1322=216:=cst c1321 (by norm_num)
  have c1323:C 1323=216:=csf c1322 (by norm_num)
  have c1324:C 1324=216:=csf c1323 (by norm_num)
  have c1325:C 1325=216:=csf c1324 (by norm_num)
  have c1326:C 1326=216:=csf c1325 (by norm_num)
  have c1327:C 1327=216:=csf c1326 (by norm_num)
  have c1328:C 1328=217:=cst c1327 (by norm_num)
  have c1329:C 1329=217:=csf c1328 (by norm_num)
  have c1330:C 1330=217:=csf c1329 (by norm_num)
  have c1331:C 1331=217:=csf c1330 (by norm_num)
  have c1332:C 1332=217:=csf c1331 (by norm_num)
  have c1333:C 1333=217:=csf c1332 (by norm_num)
  have c1334:C 1334=217:=csf c1333 (by norm_num)
  have c1335:C 1335=217:=csf c1334 (by norm_num)
  have c1336:C 1336=217:=csf c1335 (by norm_num)
  have c1337:C 1337=217:=csf c1336 (by norm_num)
  have c1338:C 1338=217:=csf c1337 (by norm_num)
  have c1339:C 1339=217:=csf c1338 (by norm_num)
  have c1340:C 1340=217:=csf c1339 (by norm_num)
  have c1341:C 1341=217:=csf c1340 (by norm_num)
  have c1342:C 1342=217:=csf c1341 (by norm_num)
  have c1343:C 1343=217:=csf c1342 (by norm_num)
  have c1344:C 1344=217:=csf c1343 (by norm_num)
  have c1345:C 1345=217:=csf c1344 (by norm_num)
  have c1346:C 1346=217:=csf c1345 (by norm_num)
  have c1347:C 1347=217:=csf c1346 (by norm_num)
  have c1348:C 1348=217:=csf c1347 (by norm_num)
  have c1349:C 1349=217:=csf c1348 (by norm_num)
  have c1350:C 1350=217:=csf c1349 (by norm_num)
  have c1351:C 1351=217:=csf c1350 (by norm_num)
  have c1352:C 1352=217:=csf c1351 (by norm_num)
  have c1353:C 1353=217:=csf c1352 (by norm_num)
  have c1354:C 1354=217:=csf c1353 (by norm_num)
  have c1355:C 1355=217:=csf c1354 (by norm_num)
  have c1356:C 1356=217:=csf c1355 (by norm_num)
  have c1357:C 1357=217:=csf c1356 (by norm_num)
  have c1358:C 1358=217:=csf c1357 (by norm_num)
  have c1359:C 1359=217:=csf c1358 (by norm_num)
  have c1360:C 1360=217:=csf c1359 (by norm_num)
  have c1361:C 1361=217:=csf c1360 (by norm_num)
  have c1362:C 1362=218:=cst c1361 (by norm_num)
  have c1363:C 1363=218:=csf c1362 (by norm_num)
  have c1364:C 1364=218:=csf c1363 (by norm_num)
  have c1365:C 1365=218:=csf c1364 (by norm_num)
  have c1366:C 1366=218:=csf c1365 (by norm_num)
  have c1367:C 1367=218:=csf c1366 (by norm_num)
  have c1368:C 1368=219:=cst c1367 (by norm_num)
  have c1369:C 1369=219:=csf c1368 (by norm_num)
  have c1370:C 1370=219:=csf c1369 (by norm_num)
  have c1371:C 1371=219:=csf c1370 (by norm_num)
  have c1372:C 1372=219:=csf c1371 (by norm_num)
  have c1373:C 1373=219:=csf c1372 (by norm_num)
  have c1374:C 1374=220:=cst c1373 (by norm_num)
  have c1375:C 1375=220:=csf c1374 (by norm_num)
  have c1376:C 1376=220:=csf c1375 (by norm_num)
  have c1377:C 1377=220:=csf c1376 (by norm_num)
  have c1378:C 1378=220:=csf c1377 (by norm_num)
  have c1379:C 1379=220:=csf c1378 (by norm_num)
  have c1380:C 1380=220:=csf c1379 (by norm_num)
  have c1381:C 1381=220:=csf c1380 (by norm_num)
  have c1382:C 1382=221:=cst c1381 (by norm_num)
  have c1383:C 1383=221:=csf c1382 (by norm_num)
  have c1384:C 1384=221:=csf c1383 (by norm_num)
  have c1385:C 1385=221:=csf c1384 (by norm_num)
  have c1386:C 1386=221:=csf c1385 (by norm_num)
  have c1387:C 1387=221:=csf c1386 (by norm_num)
  have c1388:C 1388=221:=csf c1387 (by norm_num)
  have c1389:C 1389=221:=csf c1388 (by norm_num)
  have c1390:C 1390=221:=csf c1389 (by norm_num)
  have c1391:C 1391=221:=csf c1390 (by norm_num)
  have c1392:C 1392=221:=csf c1391 (by norm_num)
  have c1393:C 1393=221:=csf c1392 (by norm_num)
  have c1394:C 1394=221:=csf c1393 (by norm_num)
  have c1395:C 1395=221:=csf c1394 (by norm_num)
  have c1396:C 1396=221:=csf c1395 (by norm_num)
  have c1397:C 1397=221:=csf c1396 (by norm_num)
  have c1398:C 1398=221:=csf c1397 (by norm_num)
  have c1399:C 1399=221:=csf c1398 (by norm_num)
  have c1400:C 1400=222:=cst c1399 (by norm_num)
  have c1401:C 1401=222:=csf c1400 (by norm_num)
  have c1402:C 1402=222:=csf c1401 (by norm_num)
  have c1403:C 1403=222:=csf c1402 (by norm_num)
  have c1404:C 1404=222:=csf c1403 (by norm_num)
  have c1405:C 1405=222:=csf c1404 (by norm_num)
  have c1406:C 1406=222:=csf c1405 (by norm_num)
  have c1407:C 1407=222:=csf c1406 (by norm_num)
  have c1408:C 1408=222:=csf c1407 (by norm_num)
  have c1409:C 1409=222:=csf c1408 (by norm_num)
  have c1410:C 1410=223:=cst c1409 (by norm_num)
  have c1411:C 1411=223:=csf c1410 (by norm_num)
  have c1412:C 1412=223:=csf c1411 (by norm_num)
  have c1413:C 1413=223:=csf c1412 (by norm_num)
  have c1414:C 1414=223:=csf c1413 (by norm_num)
  have c1415:C 1415=223:=csf c1414 (by norm_num)
  have c1416:C 1416=223:=csf c1415 (by norm_num)
  have c1417:C 1417=223:=csf c1416 (by norm_num)
  have c1418:C 1418=223:=csf c1417 (by norm_num)
  have c1419:C 1419=223:=csf c1418 (by norm_num)
  have c1420:C 1420=223:=csf c1419 (by norm_num)
  have c1421:C 1421=223:=csf c1420 (by norm_num)
  have c1422:C 1422=223:=csf c1421 (by norm_num)
  have c1423:C 1423=223:=csf c1422 (by norm_num)
  have c1424:C 1424=224:=cst c1423 (by norm_num)
  have c1425:C 1425=224:=csf c1424 (by norm_num)
  have c1426:C 1426=224:=csf c1425 (by norm_num)
  have c1427:C 1427=224:=csf c1426 (by norm_num)
  have c1428:C 1428=225:=cst c1427 (by norm_num)
  have c1429:C 1429=225:=csf c1428 (by norm_num)
  have c1430:C 1430=226:=cst c1429 (by norm_num)
  have c1431:C 1431=226:=csf c1430 (by norm_num)
  have c1432:C 1432=226:=csf c1431 (by norm_num)
  have c1433:C 1433=226:=csf c1432 (by norm_num)
  have c1434:C 1434=227:=cst c1433 (by norm_num)
  have c1435:C 1435=227:=csf c1434 (by norm_num)
  have c1436:C 1436=227:=csf c1435 (by norm_num)
  have c1437:C 1437=227:=csf c1436 (by norm_num)
  have c1438:C 1438=227:=csf c1437 (by norm_num)
  have c1439:C 1439=227:=csf c1438 (by norm_num)
  have c1440:C 1440=228:=cst c1439 (by norm_num)
  have c1441:C 1441=228:=csf c1440 (by norm_num)
  have c1442:C 1442=228:=csf c1441 (by norm_num)
  have c1443:C 1443=228:=csf c1442 (by norm_num)
  have c1444:C 1444=228:=csf c1443 (by norm_num)
  have c1445:C 1445=228:=csf c1444 (by norm_num)
  have c1446:C 1446=228:=csf c1445 (by norm_num)
  have c1447:C 1447=228:=csf c1446 (by norm_num)
  have c1448:C 1448=229:=cst c1447 (by norm_num)
  have c1449:C 1449=229:=csf c1448 (by norm_num)
  have c1450:C 1450=229:=csf c1449 (by norm_num)
  have c1451:C 1451=229:=csf c1450 (by norm_num)
  have c1452:C 1452=230:=cst c1451 (by norm_num)
  have c1453:C 1453=230:=csf c1452 (by norm_num)
  have c1454:C 1454=231:=cst c1453 (by norm_num)
  have c1455:C 1455=231:=csf c1454 (by norm_num)
  have c1456:C 1456=231:=csf c1455 (by norm_num)
  have c1457:C 1457=231:=csf c1456 (by norm_num)
  have c1458:C 1458=231:=csf c1457 (by norm_num)
  have c1459:C 1459=231:=csf c1458 (by norm_num)
  have c1460:C 1460=232:=cst c1459 (by norm_num)
  have c1461:C 1461=232:=csf c1460 (by norm_num)
  have c1462:C 1462=232:=csf c1461 (by norm_num)
  have c1463:C 1463=232:=csf c1462 (by norm_num)
  have c1464:C 1464=232:=csf c1463 (by norm_num)
  have c1465:C 1465=232:=csf c1464 (by norm_num)
  have c1466:C 1466=232:=csf c1465 (by norm_num)
  have c1467:C 1467=232:=csf c1466 (by norm_num)
  have c1468:C 1468=232:=csf c1467 (by norm_num)
  have c1469:C 1469=232:=csf c1468 (by norm_num)
  have c1470:C 1470=232:=csf c1469 (by norm_num)
  have c1471:C 1471=232:=csf c1470 (by norm_num)
  have c1472:C 1472=233:=cst c1471 (by norm_num)
  have c1473:C 1473=233:=csf c1472 (by norm_num)
  have c1474:C 1474=233:=csf c1473 (by norm_num)
  have c1475:C 1475=233:=csf c1474 (by norm_num)
  have c1476:C 1476=233:=csf c1475 (by norm_num)
  have c1477:C 1477=233:=csf c1476 (by norm_num)
  have c1478:C 1478=233:=csf c1477 (by norm_num)
  have c1479:C 1479=233:=csf c1478 (by norm_num)
  have c1480:C 1480=233:=csf c1479 (by norm_num)
  have c1481:C 1481=233:=csf c1480 (by norm_num)
  have c1482:C 1482=234:=cst c1481 (by norm_num)
  have c1483:C 1483=234:=csf c1482 (by norm_num)
  have c1484:C 1484=235:=cst c1483 (by norm_num)
  have c1485:C 1485=235:=csf c1484 (by norm_num)
  have c1486:C 1486=235:=csf c1485 (by norm_num)
  have c1487:C 1487=235:=csf c1486 (by norm_num)
  have c1488:C 1488=236:=cst c1487 (by norm_num)
  have c1489:C 1489=236:=csf c1488 (by norm_num)
  have c1490:C 1490=237:=cst c1489 (by norm_num)
  have c1491:C 1491=237:=csf c1490 (by norm_num)
  have c1492:C 1492=237:=csf c1491 (by norm_num)
  have c1493:C 1493=237:=csf c1492 (by norm_num)
  have c1494:C 1494=238:=cst c1493 (by norm_num)
  have c1495:C 1495=238:=csf c1494 (by norm_num)
  have c1496:C 1496=238:=csf c1495 (by norm_num)
  have c1497:C 1497=238:=csf c1496 (by norm_num)
  have c1498:C 1498=238:=csf c1497 (by norm_num)
  have c1499:C 1499=238:=csf c1498 (by norm_num)
  have c1500:C 1500=239:=cst c1499 (by norm_num)
  have c1501:C 1501=239:=csf c1500 (by norm_num)
  have c1502:C 1502=239:=csf c1501 (by norm_num)
  have c1503:C 1503=239:=csf c1502 (by norm_num)
  have c1504:C 1504=239:=csf c1503 (by norm_num)
  have c1505:C 1505=239:=csf c1504 (by norm_num)
  have c1506:C 1506=239:=csf c1505 (by norm_num)
  have c1507:C 1507=239:=csf c1506 (by norm_num)
  have c1508:C 1508=239:=csf c1507 (by norm_num)
  have c1509:C 1509=239:=csf c1508 (by norm_num)
  have c1510:C 1510=239:=csf c1509 (by norm_num)
  have c1511:C 1511=239:=csf c1510 (by norm_num)
  have c1512:C 1512=240:=cst c1511 (by norm_num)
  have c1513:C 1513=240:=csf c1512 (by norm_num)
  have c1514:C 1514=240:=csf c1513 (by norm_num)
  have c1515:C 1515=240:=csf c1514 (by norm_num)
  have c1516:C 1516=240:=csf c1515 (by norm_num)
  have c1517:C 1517=240:=csf c1516 (by norm_num)
  have c1518:C 1518=240:=csf c1517 (by norm_num)
  have c1519:C 1519=240:=csf c1518 (by norm_num)
  have c1520:C 1520=240:=csf c1519 (by norm_num)
  have c1521:C 1521=240:=csf c1520 (by norm_num)
  have c1522:C 1522=240:=csf c1521 (by norm_num)
  have c1523:C 1523=240:=csf c1522 (by norm_num)
  have c1524:C 1524=241:=cst c1523 (by norm_num)
  have c1525:C 1525=241:=csf c1524 (by norm_num)
  have c1526:C 1526=241:=csf c1525 (by norm_num)
  have c1527:C 1527=241:=csf c1526 (by norm_num)
  have c1528:C 1528=241:=csf c1527 (by norm_num)
  have c1529:C 1529=241:=csf c1528 (by norm_num)
  have c1530:C 1530=241:=csf c1529 (by norm_num)
  have c1531:C 1531=241:=csf c1530 (by norm_num)
  have c1532:C 1532=242:=cst c1531 (by norm_num)
  have c1533:C 1533=242:=csf c1532 (by norm_num)
  have c1534:C 1534=242:=csf c1533 (by norm_num)
  have c1535:C 1535=242:=csf c1534 (by norm_num)
  have c1536:C 1536=242:=csf c1535 (by norm_num)
  have c1537:C 1537=242:=csf c1536 (by norm_num)
  have c1538:C 1538=242:=csf c1537 (by norm_num)
  have c1539:C 1539=242:=csf c1538 (by norm_num)
  have c1540:C 1540=242:=csf c1539 (by norm_num)
  have c1541:C 1541=242:=csf c1540 (by norm_num)
  have c1542:C 1542=242:=csf c1541 (by norm_num)
  have c1543:C 1543=242:=csf c1542 (by norm_num)
  have c1544:C 1544=243:=cst c1543 (by norm_num)
  have c1545:C 1545=243:=csf c1544 (by norm_num)
  have c1546:C 1546=243:=csf c1545 (by norm_num)
  have c1547:C 1547=243:=csf c1546 (by norm_num)
  have c1548:C 1548=243:=csf c1547 (by norm_num)
  have c1549:C 1549=243:=csf c1548 (by norm_num)
  have c1550:C 1550=244:=cst c1549 (by norm_num)
  have c1551:C 1551=244:=csf c1550 (by norm_num)
  have c1552:C 1552=244:=csf c1551 (by norm_num)
  have c1553:C 1553=244:=csf c1552 (by norm_num)
  have c1554:C 1554=245:=cst c1553 (by norm_num)
  have c1555:C 1555=245:=csf c1554 (by norm_num)
  have c1556:C 1556=245:=csf c1555 (by norm_num)
  have c1557:C 1557=245:=csf c1556 (by norm_num)
  have c1558:C 1558=245:=csf c1557 (by norm_num)
  have c1559:C 1559=245:=csf c1558 (by norm_num)
  have c1560:C 1560=246:=cst c1559 (by norm_num)
  have c1561:C 1561=246:=csf c1560 (by norm_num)
  have c1562:C 1562=246:=csf c1561 (by norm_num)
  have c1563:C 1563=246:=csf c1562 (by norm_num)
  have c1564:C 1564=246:=csf c1563 (by norm_num)
  have c1565:C 1565=246:=csf c1564 (by norm_num)
  have c1566:C 1566=246:=csf c1565 (by norm_num)
  have c1567:C 1567=246:=csf c1566 (by norm_num)
  have c1568:C 1568=247:=cst c1567 (by norm_num)
  have c1569:C 1569=247:=csf c1568 (by norm_num)
  have c1570:C 1570=247:=csf c1569 (by norm_num)
  have c1571:C 1571=247:=csf c1570 (by norm_num)
  have hn0 : Nat.nth Nat.Prime 0 = 2 := by
    rw [← c2]
    exact Nat.nth_count (show Nat.Prime 2 by norm_num)
  have hn1 : Nat.nth Nat.Prime 1 = 3 := by
    rw [← c3]
    exact Nat.nth_count (show Nat.Prime 3 by norm_num)
  have hn2 : Nat.nth Nat.Prime 2 = 5 := by
    rw [← c5]
    exact Nat.nth_count (show Nat.Prime 5 by norm_num)
  have hn3 : Nat.nth Nat.Prime 3 = 7 := by
    rw [← c7]
    exact Nat.nth_count (show Nat.Prime 7 by norm_num)
  have hn4 : Nat.nth Nat.Prime 4 = 11 := by
    rw [← c11]
    exact Nat.nth_count (show Nat.Prime 11 by norm_num)
  have hn5 : Nat.nth Nat.Prime 5 = 13 := by
    rw [← c13]
    exact Nat.nth_count (show Nat.Prime 13 by norm_num)
  have hn6 : Nat.nth Nat.Prime 6 = 17 := by
    rw [← c17]
    exact Nat.nth_count (show Nat.Prime 17 by norm_num)
  have hn7 : Nat.nth Nat.Prime 7 = 19 := by
    rw [← c19]
    exact Nat.nth_count (show Nat.Prime 19 by norm_num)
  have hn8 : Nat.nth Nat.Prime 8 = 23 := by
    rw [← c23]
    exact Nat.nth_count (show Nat.Prime 23 by norm_num)
  have hn9 : Nat.nth Nat.Prime 9 = 29 := by
    rw [← c29]
    exact Nat.nth_count (show Nat.Prime 29 by norm_num)
  have hn10 : Nat.nth Nat.Prime 10 = 31 := by
    rw [← c31]
    exact Nat.nth_count (show Nat.Prime 31 by norm_num)
  have hn11 : Nat.nth Nat.Prime 11 = 37 := by
    rw [← c37]
    exact Nat.nth_count (show Nat.Prime 37 by norm_num)
  have hn12 : Nat.nth Nat.Prime 12 = 41 := by
    rw [← c41]
    exact Nat.nth_count (show Nat.Prime 41 by norm_num)
  have hn13 : Nat.nth Nat.Prime 13 = 43 := by
    rw [← c43]
    exact Nat.nth_count (show Nat.Prime 43 by norm_num)
  have hn14 : Nat.nth Nat.Prime 14 = 47 := by
    rw [← c47]
    exact Nat.nth_count (show Nat.Prime 47 by norm_num)
  have hn15 : Nat.nth Nat.Prime 15 = 53 := by
    rw [← c53]
    exact Nat.nth_count (show Nat.Prime 53 by norm_num)
  have hn16 : Nat.nth Nat.Prime 16 = 59 := by
    rw [← c59]
    exact Nat.nth_count (show Nat.Prime 59 by norm_num)
  have hn17 : Nat.nth Nat.Prime 17 = 61 := by
    rw [← c61]
    exact Nat.nth_count (show Nat.Prime 61 by norm_num)
  have hn18 : Nat.nth Nat.Prime 18 = 67 := by
    rw [← c67]
    exact Nat.nth_count (show Nat.Prime 67 by norm_num)
  have hn19 : Nat.nth Nat.Prime 19 = 71 := by
    rw [← c71]
    exact Nat.nth_count (show Nat.Prime 71 by norm_num)
  have hn20 : Nat.nth Nat.Prime 20 = 73 := by
    rw [← c73]
    exact Nat.nth_count (show Nat.Prime 73 by norm_num)
  have hn21 : Nat.nth Nat.Prime 21 = 79 := by
    rw [← c79]
    exact Nat.nth_count (show Nat.Prime 79 by norm_num)
  have hn22 : Nat.nth Nat.Prime 22 = 83 := by
    rw [← c83]
    exact Nat.nth_count (show Nat.Prime 83 by norm_num)
  have hn23 : Nat.nth Nat.Prime 23 = 89 := by
    rw [← c89]
    exact Nat.nth_count (show Nat.Prime 89 by norm_num)
  have hn24 : Nat.nth Nat.Prime 24 = 97 := by
    rw [← c97]
    exact Nat.nth_count (show Nat.Prime 97 by norm_num)
  have hn25 : Nat.nth Nat.Prime 25 = 101 := by
    rw [← c101]
    exact Nat.nth_count (show Nat.Prime 101 by norm_num)
  have hn26 : Nat.nth Nat.Prime 26 = 103 := by
    rw [← c103]
    exact Nat.nth_count (show Nat.Prime 103 by norm_num)
  have hn27 : Nat.nth Nat.Prime 27 = 107 := by
    rw [← c107]
    exact Nat.nth_count (show Nat.Prime 107 by norm_num)
  have hn28 : Nat.nth Nat.Prime 28 = 109 := by
    rw [← c109]
    exact Nat.nth_count (show Nat.Prime 109 by norm_num)
  have hn29 : Nat.nth Nat.Prime 29 = 113 := by
    rw [← c113]
    exact Nat.nth_count (show Nat.Prime 113 by norm_num)
  have hn30 : Nat.nth Nat.Prime 30 = 127 := by
    rw [← c127]
    exact Nat.nth_count (show Nat.Prime 127 by norm_num)
  have hn31 : Nat.nth Nat.Prime 31 = 131 := by
    rw [← c131]
    exact Nat.nth_count (show Nat.Prime 131 by norm_num)
  have hn32 : Nat.nth Nat.Prime 32 = 137 := by
    rw [← c137]
    exact Nat.nth_count (show Nat.Prime 137 by norm_num)
  have hn33 : Nat.nth Nat.Prime 33 = 139 := by
    rw [← c139]
    exact Nat.nth_count (show Nat.Prime 139 by norm_num)
  have hn34 : Nat.nth Nat.Prime 34 = 149 := by
    rw [← c149]
    exact Nat.nth_count (show Nat.Prime 149 by norm_num)
  have hn35 : Nat.nth Nat.Prime 35 = 151 := by
    rw [← c151]
    exact Nat.nth_count (show Nat.Prime 151 by norm_num)
  have hn36 : Nat.nth Nat.Prime 36 = 157 := by
    rw [← c157]
    exact Nat.nth_count (show Nat.Prime 157 by norm_num)
  have hn37 : Nat.nth Nat.Prime 37 = 163 := by
    rw [← c163]
    exact Nat.nth_count (show Nat.Prime 163 by norm_num)
  have hn38 : Nat.nth Nat.Prime 38 = 167 := by
    rw [← c167]
    exact Nat.nth_count (show Nat.Prime 167 by norm_num)
  have hn39 : Nat.nth Nat.Prime 39 = 173 := by
    rw [← c173]
    exact Nat.nth_count (show Nat.Prime 173 by norm_num)
  have hn40 : Nat.nth Nat.Prime 40 = 179 := by
    rw [← c179]
    exact Nat.nth_count (show Nat.Prime 179 by norm_num)
  have hn41 : Nat.nth Nat.Prime 41 = 181 := by
    rw [← c181]
    exact Nat.nth_count (show Nat.Prime 181 by norm_num)
  have hn42 : Nat.nth Nat.Prime 42 = 191 := by
    rw [← c191]
    exact Nat.nth_count (show Nat.Prime 191 by norm_num)
  have hn43 : Nat.nth Nat.Prime 43 = 193 := by
    rw [← c193]
    exact Nat.nth_count (show Nat.Prime 193 by norm_num)
  have hn44 : Nat.nth Nat.Prime 44 = 197 := by
    rw [← c197]
    exact Nat.nth_count (show Nat.Prime 197 by norm_num)
  have hn45 : Nat.nth Nat.Prime 45 = 199 := by
    rw [← c199]
    exact Nat.nth_count (show Nat.Prime 199 by norm_num)
  have hn46 : Nat.nth Nat.Prime 46 = 211 := by
    rw [← c211]
    exact Nat.nth_count (show Nat.Prime 211 by norm_num)
  have hn47 : Nat.nth Nat.Prime 47 = 223 := by
    rw [← c223]
    exact Nat.nth_count (show Nat.Prime 223 by norm_num)
  have hn48 : Nat.nth Nat.Prime 48 = 227 := by
    rw [← c227]
    exact Nat.nth_count (show Nat.Prime 227 by norm_num)
  have hn49 : Nat.nth Nat.Prime 49 = 229 := by
    rw [← c229]
    exact Nat.nth_count (show Nat.Prime 229 by norm_num)
  have hn50 : Nat.nth Nat.Prime 50 = 233 := by
    rw [← c233]
    exact Nat.nth_count (show Nat.Prime 233 by norm_num)
  have hn51 : Nat.nth Nat.Prime 51 = 239 := by
    rw [← c239]
    exact Nat.nth_count (show Nat.Prime 239 by norm_num)
  have hn52 : Nat.nth Nat.Prime 52 = 241 := by
    rw [← c241]
    exact Nat.nth_count (show Nat.Prime 241 by norm_num)
  have hn53 : Nat.nth Nat.Prime 53 = 251 := by
    rw [← c251]
    exact Nat.nth_count (show Nat.Prime 251 by norm_num)
  have hn54 : Nat.nth Nat.Prime 54 = 257 := by
    rw [← c257]
    exact Nat.nth_count (show Nat.Prime 257 by norm_num)
  have hn55 : Nat.nth Nat.Prime 55 = 263 := by
    rw [← c263]
    exact Nat.nth_count (show Nat.Prime 263 by norm_num)
  have hn56 : Nat.nth Nat.Prime 56 = 269 := by
    rw [← c269]
    exact Nat.nth_count (show Nat.Prime 269 by norm_num)
  have hn57 : Nat.nth Nat.Prime 57 = 271 := by
    rw [← c271]
    exact Nat.nth_count (show Nat.Prime 271 by norm_num)
  have hn58 : Nat.nth Nat.Prime 58 = 277 := by
    rw [← c277]
    exact Nat.nth_count (show Nat.Prime 277 by norm_num)
  have hn59 : Nat.nth Nat.Prime 59 = 281 := by
    rw [← c281]
    exact Nat.nth_count (show Nat.Prime 281 by norm_num)
  have hn60 : Nat.nth Nat.Prime 60 = 283 := by
    rw [← c283]
    exact Nat.nth_count (show Nat.Prime 283 by norm_num)
  have hn61 : Nat.nth Nat.Prime 61 = 293 := by
    rw [← c293]
    exact Nat.nth_count (show Nat.Prime 293 by norm_num)
  have hn62 : Nat.nth Nat.Prime 62 = 307 := by
    rw [← c307]
    exact Nat.nth_count (show Nat.Prime 307 by norm_num)
  have hn63 : Nat.nth Nat.Prime 63 = 311 := by
    rw [← c311]
    exact Nat.nth_count (show Nat.Prime 311 by norm_num)
  have hn64 : Nat.nth Nat.Prime 64 = 313 := by
    rw [← c313]
    exact Nat.nth_count (show Nat.Prime 313 by norm_num)
  have hn65 : Nat.nth Nat.Prime 65 = 317 := by
    rw [← c317]
    exact Nat.nth_count (show Nat.Prime 317 by norm_num)
  have hn66 : Nat.nth Nat.Prime 66 = 331 := by
    rw [← c331]
    exact Nat.nth_count (show Nat.Prime 331 by norm_num)
  have hn67 : Nat.nth Nat.Prime 67 = 337 := by
    rw [← c337]
    exact Nat.nth_count (show Nat.Prime 337 by norm_num)
  have hn68 : Nat.nth Nat.Prime 68 = 347 := by
    rw [← c347]
    exact Nat.nth_count (show Nat.Prime 347 by norm_num)
  have hn69 : Nat.nth Nat.Prime 69 = 349 := by
    rw [← c349]
    exact Nat.nth_count (show Nat.Prime 349 by norm_num)
  have hn70 : Nat.nth Nat.Prime 70 = 353 := by
    rw [← c353]
    exact Nat.nth_count (show Nat.Prime 353 by norm_num)
  have hn71 : Nat.nth Nat.Prime 71 = 359 := by
    rw [← c359]
    exact Nat.nth_count (show Nat.Prime 359 by norm_num)
  have hn72 : Nat.nth Nat.Prime 72 = 367 := by
    rw [← c367]
    exact Nat.nth_count (show Nat.Prime 367 by norm_num)
  have hn73 : Nat.nth Nat.Prime 73 = 373 := by
    rw [← c373]
    exact Nat.nth_count (show Nat.Prime 373 by norm_num)
  have hn74 : Nat.nth Nat.Prime 74 = 379 := by
    rw [← c379]
    exact Nat.nth_count (show Nat.Prime 379 by norm_num)
  have hn75 : Nat.nth Nat.Prime 75 = 383 := by
    rw [← c383]
    exact Nat.nth_count (show Nat.Prime 383 by norm_num)
  have hn76 : Nat.nth Nat.Prime 76 = 389 := by
    rw [← c389]
    exact Nat.nth_count (show Nat.Prime 389 by norm_num)
  have hn77 : Nat.nth Nat.Prime 77 = 397 := by
    rw [← c397]
    exact Nat.nth_count (show Nat.Prime 397 by norm_num)
  have hn78 : Nat.nth Nat.Prime 78 = 401 := by
    rw [← c401]
    exact Nat.nth_count (show Nat.Prime 401 by norm_num)
  have hn79 : Nat.nth Nat.Prime 79 = 409 := by
    rw [← c409]
    exact Nat.nth_count (show Nat.Prime 409 by norm_num)
  have hn80 : Nat.nth Nat.Prime 80 = 419 := by
    rw [← c419]
    exact Nat.nth_count (show Nat.Prime 419 by norm_num)
  have hn81 : Nat.nth Nat.Prime 81 = 421 := by
    rw [← c421]
    exact Nat.nth_count (show Nat.Prime 421 by norm_num)
  have hn82 : Nat.nth Nat.Prime 82 = 431 := by
    rw [← c431]
    exact Nat.nth_count (show Nat.Prime 431 by norm_num)
  have hn83 : Nat.nth Nat.Prime 83 = 433 := by
    rw [← c433]
    exact Nat.nth_count (show Nat.Prime 433 by norm_num)
  have hn84 : Nat.nth Nat.Prime 84 = 439 := by
    rw [← c439]
    exact Nat.nth_count (show Nat.Prime 439 by norm_num)
  have hn85 : Nat.nth Nat.Prime 85 = 443 := by
    rw [← c443]
    exact Nat.nth_count (show Nat.Prime 443 by norm_num)
  have hn86 : Nat.nth Nat.Prime 86 = 449 := by
    rw [← c449]
    exact Nat.nth_count (show Nat.Prime 449 by norm_num)
  have hn87 : Nat.nth Nat.Prime 87 = 457 := by
    rw [← c457]
    exact Nat.nth_count (show Nat.Prime 457 by norm_num)
  have hn88 : Nat.nth Nat.Prime 88 = 461 := by
    rw [← c461]
    exact Nat.nth_count (show Nat.Prime 461 by norm_num)
  have hn89 : Nat.nth Nat.Prime 89 = 463 := by
    rw [← c463]
    exact Nat.nth_count (show Nat.Prime 463 by norm_num)
  have hn90 : Nat.nth Nat.Prime 90 = 467 := by
    rw [← c467]
    exact Nat.nth_count (show Nat.Prime 467 by norm_num)
  have hn91 : Nat.nth Nat.Prime 91 = 479 := by
    rw [← c479]
    exact Nat.nth_count (show Nat.Prime 479 by norm_num)
  have hn92 : Nat.nth Nat.Prime 92 = 487 := by
    rw [← c487]
    exact Nat.nth_count (show Nat.Prime 487 by norm_num)
  have hn93 : Nat.nth Nat.Prime 93 = 491 := by
    rw [← c491]
    exact Nat.nth_count (show Nat.Prime 491 by norm_num)
  have hn94 : Nat.nth Nat.Prime 94 = 499 := by
    rw [← c499]
    exact Nat.nth_count (show Nat.Prime 499 by norm_num)
  have hn95 : Nat.nth Nat.Prime 95 = 503 := by
    rw [← c503]
    exact Nat.nth_count (show Nat.Prime 503 by norm_num)
  have hn96 : Nat.nth Nat.Prime 96 = 509 := by
    rw [← c509]
    exact Nat.nth_count (show Nat.Prime 509 by norm_num)
  have hn97 : Nat.nth Nat.Prime 97 = 521 := by
    rw [← c521]
    exact Nat.nth_count (show Nat.Prime 521 by norm_num)
  have hn98 : Nat.nth Nat.Prime 98 = 523 := by
    rw [← c523]
    exact Nat.nth_count (show Nat.Prime 523 by norm_num)
  have hn99 : Nat.nth Nat.Prime 99 = 541 := by
    rw [← c541]
    exact Nat.nth_count (show Nat.Prime 541 by norm_num)
  have hn100 : Nat.nth Nat.Prime 100 = 547 := by
    rw [← c547]
    exact Nat.nth_count (show Nat.Prime 547 by norm_num)
  have hn101 : Nat.nth Nat.Prime 101 = 557 := by
    rw [← c557]
    exact Nat.nth_count (show Nat.Prime 557 by norm_num)
  have hn102 : Nat.nth Nat.Prime 102 = 563 := by
    rw [← c563]
    exact Nat.nth_count (show Nat.Prime 563 by norm_num)
  have hn103 : Nat.nth Nat.Prime 103 = 569 := by
    rw [← c569]
    exact Nat.nth_count (show Nat.Prime 569 by norm_num)
  have hn104 : Nat.nth Nat.Prime 104 = 571 := by
    rw [← c571]
    exact Nat.nth_count (show Nat.Prime 571 by norm_num)
  have hn105 : Nat.nth Nat.Prime 105 = 577 := by
    rw [← c577]
    exact Nat.nth_count (show Nat.Prime 577 by norm_num)
  have hn106 : Nat.nth Nat.Prime 106 = 587 := by
    rw [← c587]
    exact Nat.nth_count (show Nat.Prime 587 by norm_num)
  have hn107 : Nat.nth Nat.Prime 107 = 593 := by
    rw [← c593]
    exact Nat.nth_count (show Nat.Prime 593 by norm_num)
  have hn108 : Nat.nth Nat.Prime 108 = 599 := by
    rw [← c599]
    exact Nat.nth_count (show Nat.Prime 599 by norm_num)
  have hn109 : Nat.nth Nat.Prime 109 = 601 := by
    rw [← c601]
    exact Nat.nth_count (show Nat.Prime 601 by norm_num)
  have hn110 : Nat.nth Nat.Prime 110 = 607 := by
    rw [← c607]
    exact Nat.nth_count (show Nat.Prime 607 by norm_num)
  have hn111 : Nat.nth Nat.Prime 111 = 613 := by
    rw [← c613]
    exact Nat.nth_count (show Nat.Prime 613 by norm_num)
  have hn112 : Nat.nth Nat.Prime 112 = 617 := by
    rw [← c617]
    exact Nat.nth_count (show Nat.Prime 617 by norm_num)
  have hn113 : Nat.nth Nat.Prime 113 = 619 := by
    rw [← c619]
    exact Nat.nth_count (show Nat.Prime 619 by norm_num)
  have hn114 : Nat.nth Nat.Prime 114 = 631 := by
    rw [← c631]
    exact Nat.nth_count (show Nat.Prime 631 by norm_num)
  have hn115 : Nat.nth Nat.Prime 115 = 641 := by
    rw [← c641]
    exact Nat.nth_count (show Nat.Prime 641 by norm_num)
  have hn116 : Nat.nth Nat.Prime 116 = 643 := by
    rw [← c643]
    exact Nat.nth_count (show Nat.Prime 643 by norm_num)
  have hn117 : Nat.nth Nat.Prime 117 = 647 := by
    rw [← c647]
    exact Nat.nth_count (show Nat.Prime 647 by norm_num)
  have hn118 : Nat.nth Nat.Prime 118 = 653 := by
    rw [← c653]
    exact Nat.nth_count (show Nat.Prime 653 by norm_num)
  have hn119 : Nat.nth Nat.Prime 119 = 659 := by
    rw [← c659]
    exact Nat.nth_count (show Nat.Prime 659 by norm_num)
  have hn120 : Nat.nth Nat.Prime 120 = 661 := by
    rw [← c661]
    exact Nat.nth_count (show Nat.Prime 661 by norm_num)
  have hn121 : Nat.nth Nat.Prime 121 = 673 := by
    rw [← c673]
    exact Nat.nth_count (show Nat.Prime 673 by norm_num)
  have hn122 : Nat.nth Nat.Prime 122 = 677 := by
    rw [← c677]
    exact Nat.nth_count (show Nat.Prime 677 by norm_num)
  have hn123 : Nat.nth Nat.Prime 123 = 683 := by
    rw [← c683]
    exact Nat.nth_count (show Nat.Prime 683 by norm_num)
  have hn124 : Nat.nth Nat.Prime 124 = 691 := by
    rw [← c691]
    exact Nat.nth_count (show Nat.Prime 691 by norm_num)
  have hn125 : Nat.nth Nat.Prime 125 = 701 := by
    rw [← c701]
    exact Nat.nth_count (show Nat.Prime 701 by norm_num)
  have hn126 : Nat.nth Nat.Prime 126 = 709 := by
    rw [← c709]
    exact Nat.nth_count (show Nat.Prime 709 by norm_num)
  have hn127 : Nat.nth Nat.Prime 127 = 719 := by
    rw [← c719]
    exact Nat.nth_count (show Nat.Prime 719 by norm_num)
  have hn128 : Nat.nth Nat.Prime 128 = 727 := by
    rw [← c727]
    exact Nat.nth_count (show Nat.Prime 727 by norm_num)
  have hn129 : Nat.nth Nat.Prime 129 = 733 := by
    rw [← c733]
    exact Nat.nth_count (show Nat.Prime 733 by norm_num)
  have hn130 : Nat.nth Nat.Prime 130 = 739 := by
    rw [← c739]
    exact Nat.nth_count (show Nat.Prime 739 by norm_num)
  have hn131 : Nat.nth Nat.Prime 131 = 743 := by
    rw [← c743]
    exact Nat.nth_count (show Nat.Prime 743 by norm_num)
  have hn132 : Nat.nth Nat.Prime 132 = 751 := by
    rw [← c751]
    exact Nat.nth_count (show Nat.Prime 751 by norm_num)
  have hn133 : Nat.nth Nat.Prime 133 = 757 := by
    rw [← c757]
    exact Nat.nth_count (show Nat.Prime 757 by norm_num)
  have hn134 : Nat.nth Nat.Prime 134 = 761 := by
    rw [← c761]
    exact Nat.nth_count (show Nat.Prime 761 by norm_num)
  have hn135 : Nat.nth Nat.Prime 135 = 769 := by
    rw [← c769]
    exact Nat.nth_count (show Nat.Prime 769 by norm_num)
  have hn136 : Nat.nth Nat.Prime 136 = 773 := by
    rw [← c773]
    exact Nat.nth_count (show Nat.Prime 773 by norm_num)
  have hn137 : Nat.nth Nat.Prime 137 = 787 := by
    rw [← c787]
    exact Nat.nth_count (show Nat.Prime 787 by norm_num)
  have hn138 : Nat.nth Nat.Prime 138 = 797 := by
    rw [← c797]
    exact Nat.nth_count (show Nat.Prime 797 by norm_num)
  have hn139 : Nat.nth Nat.Prime 139 = 809 := by
    rw [← c809]
    exact Nat.nth_count (show Nat.Prime 809 by norm_num)
  have hn140 : Nat.nth Nat.Prime 140 = 811 := by
    rw [← c811]
    exact Nat.nth_count (show Nat.Prime 811 by norm_num)
  have hn141 : Nat.nth Nat.Prime 141 = 821 := by
    rw [← c821]
    exact Nat.nth_count (show Nat.Prime 821 by norm_num)
  have hn142 : Nat.nth Nat.Prime 142 = 823 := by
    rw [← c823]
    exact Nat.nth_count (show Nat.Prime 823 by norm_num)
  have hn143 : Nat.nth Nat.Prime 143 = 827 := by
    rw [← c827]
    exact Nat.nth_count (show Nat.Prime 827 by norm_num)
  have hn144 : Nat.nth Nat.Prime 144 = 829 := by
    rw [← c829]
    exact Nat.nth_count (show Nat.Prime 829 by norm_num)
  have hn145 : Nat.nth Nat.Prime 145 = 839 := by
    rw [← c839]
    exact Nat.nth_count (show Nat.Prime 839 by norm_num)
  have hn146 : Nat.nth Nat.Prime 146 = 853 := by
    rw [← c853]
    exact Nat.nth_count (show Nat.Prime 853 by norm_num)
  have hn147 : Nat.nth Nat.Prime 147 = 857 := by
    rw [← c857]
    exact Nat.nth_count (show Nat.Prime 857 by norm_num)
  have hn148 : Nat.nth Nat.Prime 148 = 859 := by
    rw [← c859]
    exact Nat.nth_count (show Nat.Prime 859 by norm_num)
  have hn149 : Nat.nth Nat.Prime 149 = 863 := by
    rw [← c863]
    exact Nat.nth_count (show Nat.Prime 863 by norm_num)
  have hn150 : Nat.nth Nat.Prime 150 = 877 := by
    rw [← c877]
    exact Nat.nth_count (show Nat.Prime 877 by norm_num)
  have hn151 : Nat.nth Nat.Prime 151 = 881 := by
    rw [← c881]
    exact Nat.nth_count (show Nat.Prime 881 by norm_num)
  have hn152 : Nat.nth Nat.Prime 152 = 883 := by
    rw [← c883]
    exact Nat.nth_count (show Nat.Prime 883 by norm_num)
  have hn153 : Nat.nth Nat.Prime 153 = 887 := by
    rw [← c887]
    exact Nat.nth_count (show Nat.Prime 887 by norm_num)
  have hn154 : Nat.nth Nat.Prime 154 = 907 := by
    rw [← c907]
    exact Nat.nth_count (show Nat.Prime 907 by norm_num)
  have hn155 : Nat.nth Nat.Prime 155 = 911 := by
    rw [← c911]
    exact Nat.nth_count (show Nat.Prime 911 by norm_num)
  have hn156 : Nat.nth Nat.Prime 156 = 919 := by
    rw [← c919]
    exact Nat.nth_count (show Nat.Prime 919 by norm_num)
  have hn157 : Nat.nth Nat.Prime 157 = 929 := by
    rw [← c929]
    exact Nat.nth_count (show Nat.Prime 929 by norm_num)
  have hn158 : Nat.nth Nat.Prime 158 = 937 := by
    rw [← c937]
    exact Nat.nth_count (show Nat.Prime 937 by norm_num)
  have hn159 : Nat.nth Nat.Prime 159 = 941 := by
    rw [← c941]
    exact Nat.nth_count (show Nat.Prime 941 by norm_num)
  have hn160 : Nat.nth Nat.Prime 160 = 947 := by
    rw [← c947]
    exact Nat.nth_count (show Nat.Prime 947 by norm_num)
  have hn161 : Nat.nth Nat.Prime 161 = 953 := by
    rw [← c953]
    exact Nat.nth_count (show Nat.Prime 953 by norm_num)
  have hn162 : Nat.nth Nat.Prime 162 = 967 := by
    rw [← c967]
    exact Nat.nth_count (show Nat.Prime 967 by norm_num)
  have hn163 : Nat.nth Nat.Prime 163 = 971 := by
    rw [← c971]
    exact Nat.nth_count (show Nat.Prime 971 by norm_num)
  have hn164 : Nat.nth Nat.Prime 164 = 977 := by
    rw [← c977]
    exact Nat.nth_count (show Nat.Prime 977 by norm_num)
  have hn165 : Nat.nth Nat.Prime 165 = 983 := by
    rw [← c983]
    exact Nat.nth_count (show Nat.Prime 983 by norm_num)
  have hn166 : Nat.nth Nat.Prime 166 = 991 := by
    rw [← c991]
    exact Nat.nth_count (show Nat.Prime 991 by norm_num)
  have hn167 : Nat.nth Nat.Prime 167 = 997 := by
    rw [← c997]
    exact Nat.nth_count (show Nat.Prime 997 by norm_num)
  have hn168 : Nat.nth Nat.Prime 168 = 1009 := by
    rw [← c1009]
    exact Nat.nth_count (show Nat.Prime 1009 by norm_num)
  have hn169 : Nat.nth Nat.Prime 169 = 1013 := by
    rw [← c1013]
    exact Nat.nth_count (show Nat.Prime 1013 by norm_num)
  have hn170 : Nat.nth Nat.Prime 170 = 1019 := by
    rw [← c1019]
    exact Nat.nth_count (show Nat.Prime 1019 by norm_num)
  have hn171 : Nat.nth Nat.Prime 171 = 1021 := by
    rw [← c1021]
    exact Nat.nth_count (show Nat.Prime 1021 by norm_num)
  have hn172 : Nat.nth Nat.Prime 172 = 1031 := by
    rw [← c1031]
    exact Nat.nth_count (show Nat.Prime 1031 by norm_num)
  have hn173 : Nat.nth Nat.Prime 173 = 1033 := by
    rw [← c1033]
    exact Nat.nth_count (show Nat.Prime 1033 by norm_num)
  have hn174 : Nat.nth Nat.Prime 174 = 1039 := by
    rw [← c1039]
    exact Nat.nth_count (show Nat.Prime 1039 by norm_num)
  have hn175 : Nat.nth Nat.Prime 175 = 1049 := by
    rw [← c1049]
    exact Nat.nth_count (show Nat.Prime 1049 by norm_num)
  have hn176 : Nat.nth Nat.Prime 176 = 1051 := by
    rw [← c1051]
    exact Nat.nth_count (show Nat.Prime 1051 by norm_num)
  have hn177 : Nat.nth Nat.Prime 177 = 1061 := by
    rw [← c1061]
    exact Nat.nth_count (show Nat.Prime 1061 by norm_num)
  have hn178 : Nat.nth Nat.Prime 178 = 1063 := by
    rw [← c1063]
    exact Nat.nth_count (show Nat.Prime 1063 by norm_num)
  have hn179 : Nat.nth Nat.Prime 179 = 1069 := by
    rw [← c1069]
    exact Nat.nth_count (show Nat.Prime 1069 by norm_num)
  have hn180 : Nat.nth Nat.Prime 180 = 1087 := by
    rw [← c1087]
    exact Nat.nth_count (show Nat.Prime 1087 by norm_num)
  have hn181 : Nat.nth Nat.Prime 181 = 1091 := by
    rw [← c1091]
    exact Nat.nth_count (show Nat.Prime 1091 by norm_num)
  have hn182 : Nat.nth Nat.Prime 182 = 1093 := by
    rw [← c1093]
    exact Nat.nth_count (show Nat.Prime 1093 by norm_num)
  have hn183 : Nat.nth Nat.Prime 183 = 1097 := by
    rw [← c1097]
    exact Nat.nth_count (show Nat.Prime 1097 by norm_num)
  have hn184 : Nat.nth Nat.Prime 184 = 1103 := by
    rw [← c1103]
    exact Nat.nth_count (show Nat.Prime 1103 by norm_num)
  have hn185 : Nat.nth Nat.Prime 185 = 1109 := by
    rw [← c1109]
    exact Nat.nth_count (show Nat.Prime 1109 by norm_num)
  have hn186 : Nat.nth Nat.Prime 186 = 1117 := by
    rw [← c1117]
    exact Nat.nth_count (show Nat.Prime 1117 by norm_num)
  have hn187 : Nat.nth Nat.Prime 187 = 1123 := by
    rw [← c1123]
    exact Nat.nth_count (show Nat.Prime 1123 by norm_num)
  have hn188 : Nat.nth Nat.Prime 188 = 1129 := by
    rw [← c1129]
    exact Nat.nth_count (show Nat.Prime 1129 by norm_num)
  have hn189 : Nat.nth Nat.Prime 189 = 1151 := by
    rw [← c1151]
    exact Nat.nth_count (show Nat.Prime 1151 by norm_num)
  have hn190 : Nat.nth Nat.Prime 190 = 1153 := by
    rw [← c1153]
    exact Nat.nth_count (show Nat.Prime 1153 by norm_num)
  have hn191 : Nat.nth Nat.Prime 191 = 1163 := by
    rw [← c1163]
    exact Nat.nth_count (show Nat.Prime 1163 by norm_num)
  have hn192 : Nat.nth Nat.Prime 192 = 1171 := by
    rw [← c1171]
    exact Nat.nth_count (show Nat.Prime 1171 by norm_num)
  have hn193 : Nat.nth Nat.Prime 193 = 1181 := by
    rw [← c1181]
    exact Nat.nth_count (show Nat.Prime 1181 by norm_num)
  have hn194 : Nat.nth Nat.Prime 194 = 1187 := by
    rw [← c1187]
    exact Nat.nth_count (show Nat.Prime 1187 by norm_num)
  have hn195 : Nat.nth Nat.Prime 195 = 1193 := by
    rw [← c1193]
    exact Nat.nth_count (show Nat.Prime 1193 by norm_num)
  have hn196 : Nat.nth Nat.Prime 196 = 1201 := by
    rw [← c1201]
    exact Nat.nth_count (show Nat.Prime 1201 by norm_num)
  have hn197 : Nat.nth Nat.Prime 197 = 1213 := by
    rw [← c1213]
    exact Nat.nth_count (show Nat.Prime 1213 by norm_num)
  have hn198 : Nat.nth Nat.Prime 198 = 1217 := by
    rw [← c1217]
    exact Nat.nth_count (show Nat.Prime 1217 by norm_num)
  have hn199 : Nat.nth Nat.Prime 199 = 1223 := by
    rw [← c1223]
    exact Nat.nth_count (show Nat.Prime 1223 by norm_num)
  have hn200 : Nat.nth Nat.Prime 200 = 1229 := by
    rw [← c1229]
    exact Nat.nth_count (show Nat.Prime 1229 by norm_num)
  have hn201 : Nat.nth Nat.Prime 201 = 1231 := by
    rw [← c1231]
    exact Nat.nth_count (show Nat.Prime 1231 by norm_num)
  have hn202 : Nat.nth Nat.Prime 202 = 1237 := by
    rw [← c1237]
    exact Nat.nth_count (show Nat.Prime 1237 by norm_num)
  have hn203 : Nat.nth Nat.Prime 203 = 1249 := by
    rw [← c1249]
    exact Nat.nth_count (show Nat.Prime 1249 by norm_num)
  have hn204 : Nat.nth Nat.Prime 204 = 1259 := by
    rw [← c1259]
    exact Nat.nth_count (show Nat.Prime 1259 by norm_num)
  have hn205 : Nat.nth Nat.Prime 205 = 1277 := by
    rw [← c1277]
    exact Nat.nth_count (show Nat.Prime 1277 by norm_num)
  have hn206 : Nat.nth Nat.Prime 206 = 1279 := by
    rw [← c1279]
    exact Nat.nth_count (show Nat.Prime 1279 by norm_num)
  have hn207 : Nat.nth Nat.Prime 207 = 1283 := by
    rw [← c1283]
    exact Nat.nth_count (show Nat.Prime 1283 by norm_num)
  have hn208 : Nat.nth Nat.Prime 208 = 1289 := by
    rw [← c1289]
    exact Nat.nth_count (show Nat.Prime 1289 by norm_num)
  have hn209 : Nat.nth Nat.Prime 209 = 1291 := by
    rw [← c1291]
    exact Nat.nth_count (show Nat.Prime 1291 by norm_num)
  have hn210 : Nat.nth Nat.Prime 210 = 1297 := by
    rw [← c1297]
    exact Nat.nth_count (show Nat.Prime 1297 by norm_num)
  have hn211 : Nat.nth Nat.Prime 211 = 1301 := by
    rw [← c1301]
    exact Nat.nth_count (show Nat.Prime 1301 by norm_num)
  have hn212 : Nat.nth Nat.Prime 212 = 1303 := by
    rw [← c1303]
    exact Nat.nth_count (show Nat.Prime 1303 by norm_num)
  have hn213 : Nat.nth Nat.Prime 213 = 1307 := by
    rw [← c1307]
    exact Nat.nth_count (show Nat.Prime 1307 by norm_num)
  have hn214 : Nat.nth Nat.Prime 214 = 1319 := by
    rw [← c1319]
    exact Nat.nth_count (show Nat.Prime 1319 by norm_num)
  have hn215 : Nat.nth Nat.Prime 215 = 1321 := by
    rw [← c1321]
    exact Nat.nth_count (show Nat.Prime 1321 by norm_num)
  have hn216 : Nat.nth Nat.Prime 216 = 1327 := by
    rw [← c1327]
    exact Nat.nth_count (show Nat.Prime 1327 by norm_num)
  have hn217 : Nat.nth Nat.Prime 217 = 1361 := by
    rw [← c1361]
    exact Nat.nth_count (show Nat.Prime 1361 by norm_num)
  have hn218 : Nat.nth Nat.Prime 218 = 1367 := by
    rw [← c1367]
    exact Nat.nth_count (show Nat.Prime 1367 by norm_num)
  have hn219 : Nat.nth Nat.Prime 219 = 1373 := by
    rw [← c1373]
    exact Nat.nth_count (show Nat.Prime 1373 by norm_num)
  have hn220 : Nat.nth Nat.Prime 220 = 1381 := by
    rw [← c1381]
    exact Nat.nth_count (show Nat.Prime 1381 by norm_num)
  have hn221 : Nat.nth Nat.Prime 221 = 1399 := by
    rw [← c1399]
    exact Nat.nth_count (show Nat.Prime 1399 by norm_num)
  have hn222 : Nat.nth Nat.Prime 222 = 1409 := by
    rw [← c1409]
    exact Nat.nth_count (show Nat.Prime 1409 by norm_num)
  have hn223 : Nat.nth Nat.Prime 223 = 1423 := by
    rw [← c1423]
    exact Nat.nth_count (show Nat.Prime 1423 by norm_num)
  have hn224 : Nat.nth Nat.Prime 224 = 1427 := by
    rw [← c1427]
    exact Nat.nth_count (show Nat.Prime 1427 by norm_num)
  have hn225 : Nat.nth Nat.Prime 225 = 1429 := by
    rw [← c1429]
    exact Nat.nth_count (show Nat.Prime 1429 by norm_num)
  have hn226 : Nat.nth Nat.Prime 226 = 1433 := by
    rw [← c1433]
    exact Nat.nth_count (show Nat.Prime 1433 by norm_num)
  have hn227 : Nat.nth Nat.Prime 227 = 1439 := by
    rw [← c1439]
    exact Nat.nth_count (show Nat.Prime 1439 by norm_num)
  have hn228 : Nat.nth Nat.Prime 228 = 1447 := by
    rw [← c1447]
    exact Nat.nth_count (show Nat.Prime 1447 by norm_num)
  have hn229 : Nat.nth Nat.Prime 229 = 1451 := by
    rw [← c1451]
    exact Nat.nth_count (show Nat.Prime 1451 by norm_num)
  have hn230 : Nat.nth Nat.Prime 230 = 1453 := by
    rw [← c1453]
    exact Nat.nth_count (show Nat.Prime 1453 by norm_num)
  have hn231 : Nat.nth Nat.Prime 231 = 1459 := by
    rw [← c1459]
    exact Nat.nth_count (show Nat.Prime 1459 by norm_num)
  have hn232 : Nat.nth Nat.Prime 232 = 1471 := by
    rw [← c1471]
    exact Nat.nth_count (show Nat.Prime 1471 by norm_num)
  have hn233 : Nat.nth Nat.Prime 233 = 1481 := by
    rw [← c1481]
    exact Nat.nth_count (show Nat.Prime 1481 by norm_num)
  have hn234 : Nat.nth Nat.Prime 234 = 1483 := by
    rw [← c1483]
    exact Nat.nth_count (show Nat.Prime 1483 by norm_num)
  have hn235 : Nat.nth Nat.Prime 235 = 1487 := by
    rw [← c1487]
    exact Nat.nth_count (show Nat.Prime 1487 by norm_num)
  have hn236 : Nat.nth Nat.Prime 236 = 1489 := by
    rw [← c1489]
    exact Nat.nth_count (show Nat.Prime 1489 by norm_num)
  have hn237 : Nat.nth Nat.Prime 237 = 1493 := by
    rw [← c1493]
    exact Nat.nth_count (show Nat.Prime 1493 by norm_num)
  have hn238 : Nat.nth Nat.Prime 238 = 1499 := by
    rw [← c1499]
    exact Nat.nth_count (show Nat.Prime 1499 by norm_num)
  have hn239 : Nat.nth Nat.Prime 239 = 1511 := by
    rw [← c1511]
    exact Nat.nth_count (show Nat.Prime 1511 by norm_num)
  have hn240 : Nat.nth Nat.Prime 240 = 1523 := by
    rw [← c1523]
    exact Nat.nth_count (show Nat.Prime 1523 by norm_num)
  have hn241 : Nat.nth Nat.Prime 241 = 1531 := by
    rw [← c1531]
    exact Nat.nth_count (show Nat.Prime 1531 by norm_num)
  have hn242 : Nat.nth Nat.Prime 242 = 1543 := by
    rw [← c1543]
    exact Nat.nth_count (show Nat.Prime 1543 by norm_num)
  have hn243 : Nat.nth Nat.Prime 243 = 1549 := by
    rw [← c1549]
    exact Nat.nth_count (show Nat.Prime 1549 by norm_num)
  have hn244 : Nat.nth Nat.Prime 244 = 1553 := by
    rw [← c1553]
    exact Nat.nth_count (show Nat.Prime 1553 by norm_num)
  have hn245 : Nat.nth Nat.Prime 245 = 1559 := by
    rw [← c1559]
    exact Nat.nth_count (show Nat.Prime 1559 by norm_num)
  have hn246 : Nat.nth Nat.Prime 246 = 1567 := by
    rw [← c1567]
    exact Nat.nth_count (show Nat.Prime 1567 by norm_num)
  have hn247 : Nat.nth Nat.Prime 247 = 1571 := by
    rw [← c1571]
    exact Nat.nth_count (show Nat.Prime 1571 by norm_num)
  constructor
  · rw [Nat.kthPrimorial_succ 15, Nat.kthPrimorial_succ 14, Nat.kthPrimorial_succ 13, Nat.kthPrimorial_succ 12, Nat.kthPrimorial_succ 11, Nat.kthPrimorial_succ 10, Nat.kthPrimorial_succ 9, Nat.kthPrimorial_succ 8, Nat.kthPrimorial_succ 7, Nat.kthPrimorial_succ 6, Nat.kthPrimorial_succ 5, Nat.kthPrimorial_succ 4, Nat.kthPrimorial_succ 3, Nat.kthPrimorial_succ 2, Nat.kthPrimorial_succ 1, Nat.kthPrimorial_succ 0, Nat.kthPrimorial_zero, hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8, hn9, hn10, hn11, hn12, hn13, hn14, hn15]
  · rw [Nat.kthPrimorial_succ 247, Nat.kthPrimorial_succ 246, Nat.kthPrimorial_succ 245, Nat.kthPrimorial_succ 244, Nat.kthPrimorial_succ 243, Nat.kthPrimorial_succ 242, Nat.kthPrimorial_succ 241, Nat.kthPrimorial_succ 240, Nat.kthPrimorial_succ 239, Nat.kthPrimorial_succ 238, Nat.kthPrimorial_succ 237, Nat.kthPrimorial_succ 236, Nat.kthPrimorial_succ 235, Nat.kthPrimorial_succ 234, Nat.kthPrimorial_succ 233, Nat.kthPrimorial_succ 232, Nat.kthPrimorial_succ 231, Nat.kthPrimorial_succ 230, Nat.kthPrimorial_succ 229, Nat.kthPrimorial_succ 228, Nat.kthPrimorial_succ 227, Nat.kthPrimorial_succ 226, Nat.kthPrimorial_succ 225, Nat.kthPrimorial_succ 224, Nat.kthPrimorial_succ 223, Nat.kthPrimorial_succ 222, Nat.kthPrimorial_succ 221, Nat.kthPrimorial_succ 220, Nat.kthPrimorial_succ 219, Nat.kthPrimorial_succ 218, Nat.kthPrimorial_succ 217, Nat.kthPrimorial_succ 216, Nat.kthPrimorial_succ 215, Nat.kthPrimorial_succ 214, Nat.kthPrimorial_succ 213, Nat.kthPrimorial_succ 212, Nat.kthPrimorial_succ 211, Nat.kthPrimorial_succ 210, Nat.kthPrimorial_succ 209, Nat.kthPrimorial_succ 208, Nat.kthPrimorial_succ 207, Nat.kthPrimorial_succ 206, Nat.kthPrimorial_succ 205, Nat.kthPrimorial_succ 204, Nat.kthPrimorial_succ 203, Nat.kthPrimorial_succ 202, Nat.kthPrimorial_succ 201, Nat.kthPrimorial_succ 200, Nat.kthPrimorial_succ 199, Nat.kthPrimorial_succ 198, Nat.kthPrimorial_succ 197, Nat.kthPrimorial_succ 196, Nat.kthPrimorial_succ 195, Nat.kthPrimorial_succ 194, Nat.kthPrimorial_succ 193, Nat.kthPrimorial_succ 192, Nat.kthPrimorial_succ 191, Nat.kthPrimorial_succ 190, Nat.kthPrimorial_succ 189, Nat.kthPrimorial_succ 188, Nat.kthPrimorial_succ 187, Nat.kthPrimorial_succ 186, Nat.kthPrimorial_succ 185, Nat.kthPrimorial_succ 184, Nat.kthPrimorial_succ 183, Nat.kthPrimorial_succ 182, Nat.kthPrimorial_succ 181, Nat.kthPrimorial_succ 180, Nat.kthPrimorial_succ 179, Nat.kthPrimorial_succ 178, Nat.kthPrimorial_succ 177, Nat.kthPrimorial_succ 176, Nat.kthPrimorial_succ 175, Nat.kthPrimorial_succ 174, Nat.kthPrimorial_succ 173, Nat.kthPrimorial_succ 172, Nat.kthPrimorial_succ 171, Nat.kthPrimorial_succ 170, Nat.kthPrimorial_succ 169, Nat.kthPrimorial_succ 168, Nat.kthPrimorial_succ 167, Nat.kthPrimorial_succ 166, Nat.kthPrimorial_succ 165, Nat.kthPrimorial_succ 164, Nat.kthPrimorial_succ 163, Nat.kthPrimorial_succ 162, Nat.kthPrimorial_succ 161, Nat.kthPrimorial_succ 160, Nat.kthPrimorial_succ 159, Nat.kthPrimorial_succ 158, Nat.kthPrimorial_succ 157, Nat.kthPrimorial_succ 156, Nat.kthPrimorial_succ 155, Nat.kthPrimorial_succ 154, Nat.kthPrimorial_succ 153, Nat.kthPrimorial_succ 152, Nat.kthPrimorial_succ 151, Nat.kthPrimorial_succ 150, Nat.kthPrimorial_succ 149, Nat.kthPrimorial_succ 148, Nat.kthPrimorial_succ 147, Nat.kthPrimorial_succ 146, Nat.kthPrimorial_succ 145, Nat.kthPrimorial_succ 144, Nat.kthPrimorial_succ 143, Nat.kthPrimorial_succ 142, Nat.kthPrimorial_succ 141, Nat.kthPrimorial_succ 140, Nat.kthPrimorial_succ 139, Nat.kthPrimorial_succ 138, Nat.kthPrimorial_succ 137, Nat.kthPrimorial_succ 136, Nat.kthPrimorial_succ 135, Nat.kthPrimorial_succ 134, Nat.kthPrimorial_succ 133, Nat.kthPrimorial_succ 132, Nat.kthPrimorial_succ 131, Nat.kthPrimorial_succ 130, Nat.kthPrimorial_succ 129, Nat.kthPrimorial_succ 128, Nat.kthPrimorial_succ 127, Nat.kthPrimorial_succ 126, Nat.kthPrimorial_succ 125, Nat.kthPrimorial_succ 124, Nat.kthPrimorial_succ 123, Nat.kthPrimorial_succ 122, Nat.kthPrimorial_succ 121, Nat.kthPrimorial_succ 120, Nat.kthPrimorial_succ 119, Nat.kthPrimorial_succ 118, Nat.kthPrimorial_succ 117, Nat.kthPrimorial_succ 116, Nat.kthPrimorial_succ 115, Nat.kthPrimorial_succ 114, Nat.kthPrimorial_succ 113, Nat.kthPrimorial_succ 112, Nat.kthPrimorial_succ 111, Nat.kthPrimorial_succ 110, Nat.kthPrimorial_succ 109, Nat.kthPrimorial_succ 108, Nat.kthPrimorial_succ 107, Nat.kthPrimorial_succ 106, Nat.kthPrimorial_succ 105, Nat.kthPrimorial_succ 104, Nat.kthPrimorial_succ 103, Nat.kthPrimorial_succ 102, Nat.kthPrimorial_succ 101, Nat.kthPrimorial_succ 100, Nat.kthPrimorial_succ 99, Nat.kthPrimorial_succ 98, Nat.kthPrimorial_succ 97, Nat.kthPrimorial_succ 96, Nat.kthPrimorial_succ 95, Nat.kthPrimorial_succ 94, Nat.kthPrimorial_succ 93, Nat.kthPrimorial_succ 92, Nat.kthPrimorial_succ 91, Nat.kthPrimorial_succ 90, Nat.kthPrimorial_succ 89, Nat.kthPrimorial_succ 88, Nat.kthPrimorial_succ 87, Nat.kthPrimorial_succ 86, Nat.kthPrimorial_succ 85, Nat.kthPrimorial_succ 84, Nat.kthPrimorial_succ 83, Nat.kthPrimorial_succ 82, Nat.kthPrimorial_succ 81, Nat.kthPrimorial_succ 80, Nat.kthPrimorial_succ 79, Nat.kthPrimorial_succ 78, Nat.kthPrimorial_succ 77, Nat.kthPrimorial_succ 76, Nat.kthPrimorial_succ 75, Nat.kthPrimorial_succ 74, Nat.kthPrimorial_succ 73, Nat.kthPrimorial_succ 72, Nat.kthPrimorial_succ 71, Nat.kthPrimorial_succ 70, Nat.kthPrimorial_succ 69, Nat.kthPrimorial_succ 68, Nat.kthPrimorial_succ 67, Nat.kthPrimorial_succ 66, Nat.kthPrimorial_succ 65, Nat.kthPrimorial_succ 64, Nat.kthPrimorial_succ 63, Nat.kthPrimorial_succ 62, Nat.kthPrimorial_succ 61, Nat.kthPrimorial_succ 60, Nat.kthPrimorial_succ 59, Nat.kthPrimorial_succ 58, Nat.kthPrimorial_succ 57, Nat.kthPrimorial_succ 56, Nat.kthPrimorial_succ 55, Nat.kthPrimorial_succ 54, Nat.kthPrimorial_succ 53, Nat.kthPrimorial_succ 52, Nat.kthPrimorial_succ 51, Nat.kthPrimorial_succ 50, Nat.kthPrimorial_succ 49, Nat.kthPrimorial_succ 48, Nat.kthPrimorial_succ 47, Nat.kthPrimorial_succ 46, Nat.kthPrimorial_succ 45, Nat.kthPrimorial_succ 44, Nat.kthPrimorial_succ 43, Nat.kthPrimorial_succ 42, Nat.kthPrimorial_succ 41, Nat.kthPrimorial_succ 40, Nat.kthPrimorial_succ 39, Nat.kthPrimorial_succ 38, Nat.kthPrimorial_succ 37, Nat.kthPrimorial_succ 36, Nat.kthPrimorial_succ 35, Nat.kthPrimorial_succ 34, Nat.kthPrimorial_succ 33, Nat.kthPrimorial_succ 32, Nat.kthPrimorial_succ 31, Nat.kthPrimorial_succ 30, Nat.kthPrimorial_succ 29, Nat.kthPrimorial_succ 28, Nat.kthPrimorial_succ 27, Nat.kthPrimorial_succ 26, Nat.kthPrimorial_succ 25, Nat.kthPrimorial_succ 24, Nat.kthPrimorial_succ 23, Nat.kthPrimorial_succ 22, Nat.kthPrimorial_succ 21, Nat.kthPrimorial_succ 20, Nat.kthPrimorial_succ 19, Nat.kthPrimorial_succ 18, Nat.kthPrimorial_succ 17, Nat.kthPrimorial_succ 16, Nat.kthPrimorial_succ 15, Nat.kthPrimorial_succ 14, Nat.kthPrimorial_succ 13, Nat.kthPrimorial_succ 12, Nat.kthPrimorial_succ 11, Nat.kthPrimorial_succ 10, Nat.kthPrimorial_succ 9, Nat.kthPrimorial_succ 8, Nat.kthPrimorial_succ 7, Nat.kthPrimorial_succ 6, Nat.kthPrimorial_succ 5, Nat.kthPrimorial_succ 4, Nat.kthPrimorial_succ 3, Nat.kthPrimorial_succ 2, Nat.kthPrimorial_succ 1, Nat.kthPrimorial_succ 0, Nat.kthPrimorial_zero, hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8, hn9, hn10, hn11, hn12, hn13, hn14, hn15, hn16, hn17, hn18, hn19, hn20, hn21, hn22, hn23, hn24, hn25, hn26, hn27, hn28, hn29, hn30, hn31, hn32, hn33, hn34, hn35, hn36, hn37, hn38, hn39, hn40, hn41, hn42, hn43, hn44, hn45, hn46, hn47, hn48, hn49, hn50, hn51, hn52, hn53, hn54, hn55, hn56, hn57, hn58, hn59, hn60, hn61, hn62, hn63, hn64, hn65, hn66, hn67, hn68, hn69, hn70, hn71, hn72, hn73, hn74, hn75, hn76, hn77, hn78, hn79, hn80, hn81, hn82, hn83, hn84, hn85, hn86, hn87, hn88, hn89, hn90, hn91, hn92, hn93, hn94, hn95, hn96, hn97, hn98, hn99, hn100, hn101, hn102, hn103, hn104, hn105, hn106, hn107, hn108, hn109, hn110, hn111, hn112, hn113, hn114, hn115, hn116, hn117, hn118, hn119, hn120, hn121, hn122, hn123, hn124, hn125, hn126, hn127, hn128, hn129, hn130, hn131, hn132, hn133, hn134, hn135, hn136, hn137, hn138, hn139, hn140, hn141, hn142, hn143, hn144, hn145, hn146, hn147, hn148, hn149, hn150, hn151, hn152, hn153, hn154, hn155, hn156, hn157, hn158, hn159, hn160, hn161, hn162, hn163, hn164, hn165, hn166, hn167, hn168, hn169, hn170, hn171, hn172, hn173, hn174, hn175, hn176, hn177, hn178, hn179, hn180, hn181, hn182, hn183, hn184, hn185, hn186, hn187, hn188, hn189, hn190, hn191, hn192, hn193, hn194, hn195, hn196, hn197, hn198, hn199, hn200, hn201, hn202, hn203, hn204, hn205, hn206, hn207, hn208, hn209, hn210, hn211, hn212, hn213, hn214, hn215, hn216, hn217, hn218, hn219, hn220, hn221, hn222, hn223, hn224, hn225, hn226, hn227, hn228, hn229, hn230, hn231, hn232, hn233, hn234, hn235, hn236, hn237, hn238, hn239, hn240, hn241, hn242, hn243, hn244, hn245, hn246, hn247]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem prime16_cert : Nat.Prime 1062053250251407755176413469419400772901 := by
  apply lucas_primality 1062053250251407755176413469419400772901 (2 : ZMod 1062053250251407755176413469419400772901)
  · exact modular_chain _ _ _ 1 (by decide +kernel)
  · intro q hq hd
    have hfact : 1062053250251407755176413469419400772901 - 1 = 32589158477190044730 ^ 2 := by decide +kernel
    rw [hfact] at hd
    have hdP : q ∣ 32589158477190044730 := hq.dvd_of_dvd_pow hd
    have hP : 32589158477190044730 = ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53] : List ℕ).prod := by decide +kernel
    rw [hP] at hdP
    have mem := mem_of_prime_dvd_prod hq _ (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num1) hdP
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ne_of_eq_of_ne (modular_chain _ 2 _ 1062053250251407755176413469419400772900 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 2 _ 438235460667123834876593878351242178201 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 2 _ 579614633897078214553111768337367450795 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 2 _ 184058205391137538774191081150600850931 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 2 _ 1022335278540742278942615655011399784499 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 2 _ 579709749978083613800582029592401979822 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 2 _ 809889153325770469444825714832108428052 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 2 _ 318742543468857879171881840741430555897 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 2 _ 821882894868958992401085863921647981898 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 2 _ 863984847613620935052454499724710611853 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 2 _ 806191003415254697670395720651603163032 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 2 _ 901774721963849005706914021414405791786 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 2 _ 256271229510036625531725708615914413698 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 2 _ 219212122990252161088052083474300361107 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 2 _ 522793890028684654618275371829093643632 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 2 _ 166707894311204129920185799756631353717 (by decide +kernel)) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem prime248_cert : Nat.Prime 25196579359192870740249890259148729069403736408976839393963807629933090891208802026402948356206730232463668749166514673185296352082702220121857257733934542511679822601087112839120706184249338113550362939128593190675617740673556866139996165972105571584461904158221232836649246551533575329369644192924507196735836456978034325823500350269188961421307897374108343125382055883122733474920831790681651935184759972671491616927743793820804093335228335087878697142562034663146126031159347432098659692888827479374231547738789176934492921467209659103309348879832973173939393438975524827309609707748913809108929473410099747206298934843218198539333294393915550744383444612447551570286174455281817011211785873702118578359313882048287723270239615696304080333833730476471670778894637286335366906532125507947786897095183880801259570116868348294311420581593204300353645391590264665524651014653942904220494367376883962655762705666421490051005684154562104299531957966407230164811051285961024937007352678608296393660628800108639342167402838072112962391423082903943716435063435757803308236560135443244157835574696851589694831588418623559255997596359563439041926936199440319757005154029725460676112320357176072055078864415126804733300008737324413122601103519379144498280751078341507581326270940758944674413793265937046689738918805299830535560142188901 := by
  apply lucas_primality 25196579359192870740249890259148729069403736408976839393963807629933090891208802026402948356206730232463668749166514673185296352082702220121857257733934542511679822601087112839120706184249338113550362939128593190675617740673556866139996165972105571584461904158221232836649246551533575329369644192924507196735836456978034325823500350269188961421307897374108343125382055883122733474920831790681651935184759972671491616927743793820804093335228335087878697142562034663146126031159347432098659692888827479374231547738789176934492921467209659103309348879832973173939393438975524827309609707748913809108929473410099747206298934843218198539333294393915550744383444612447551570286174455281817011211785873702118578359313882048287723270239615696304080333833730476471670778894637286335366906532125507947786897095183880801259570116868348294311420581593204300353645391590264665524651014653942904220494367376883962655762705666421490051005684154562104299531957966407230164811051285961024937007352678608296393660628800108639342167402838072112962391423082903943716435063435757803308236560135443244157835574696851589694831588418623559255997596359563439041926936199440319757005154029725460676112320357176072055078864415126804733300008737324413122601103519379144498280751078341507581326270940758944674413793265937046689738918805299830535560142188901 (14 : ZMod 25196579359192870740249890259148729069403736408976839393963807629933090891208802026402948356206730232463668749166514673185296352082702220121857257733934542511679822601087112839120706184249338113550362939128593190675617740673556866139996165972105571584461904158221232836649246551533575329369644192924507196735836456978034325823500350269188961421307897374108343125382055883122733474920831790681651935184759972671491616927743793820804093335228335087878697142562034663146126031159347432098659692888827479374231547738789176934492921467209659103309348879832973173939393438975524827309609707748913809108929473410099747206298934843218198539333294393915550744383444612447551570286174455281817011211785873702118578359313882048287723270239615696304080333833730476471670778894637286335366906532125507947786897095183880801259570116868348294311420581593204300353645391590264665524651014653942904220494367376883962655762705666421490051005684154562104299531957966407230164811051285961024937007352678608296393660628800108639342167402838072112962391423082903943716435063435757803308236560135443244157835574696851589694831588418623559255997596359563439041926936199440319757005154029725460676112320357176072055078864415126804733300008737324413122601103519379144498280751078341507581326270940758944674413793265937046689738918805299830535560142188901)
  · exact modular_chain _ _ _ 1 (by decide +kernel)
  · intro q hq hd
    have hfact : 25196579359192870740249890259148729069403736408976839393963807629933090891208802026402948356206730232463668749166514673185296352082702220121857257733934542511679822601087112839120706184249338113550362939128593190675617740673556866139996165972105571584461904158221232836649246551533575329369644192924507196735836456978034325823500350269188961421307897374108343125382055883122733474920831790681651935184759972671491616927743793820804093335228335087878697142562034663146126031159347432098659692888827479374231547738789176934492921467209659103309348879832973173939393438975524827309609707748913809108929473410099747206298934843218198539333294393915550744383444612447551570286174455281817011211785873702118578359313882048287723270239615696304080333833730476471670778894637286335366906532125507947786897095183880801259570116868348294311420581593204300353645391590264665524651014653942904220494367376883962655762705666421490051005684154562104299531957966407230164811051285961024937007352678608296393660628800108639342167402838072112962391423082903943716435063435757803308236560135443244157835574696851589694831588418623559255997596359563439041926936199440319757005154029725460676112320357176072055078864415126804733300008737324413122601103519379144498280751078341507581326270940758944674413793265937046689738918805299830535560142188901 - 1 = 5019619443662325158940461897778893131365267259684742934965875403789407863980090822077583087433384869499961778819074322240261655016692139778621579192923896761113955923773476740429273797448944941286857907496134951125290964865956683767557870495663788292416125461383315576822589485753035010738515031199284340580793471640641045411573892054848567545139702438523853414750224590382781733462954908337582991307312114161337562602112481081958194620722653180040367156065341369035954698650545035878992796726982009699473452034401774905789838592790817779297796981564307517303664063136914514237133083198385307577556743390995445148619912015701434410880977030412087831235484350911670 ^ 2 := by decide +kernel
    rw [hfact] at hd
    have hdP : q ∣ 5019619443662325158940461897778893131365267259684742934965875403789407863980090822077583087433384869499961778819074322240261655016692139778621579192923896761113955923773476740429273797448944941286857907496134951125290964865956683767557870495663788292416125461383315576822589485753035010738515031199284340580793471640641045411573892054848567545139702438523853414750224590382781733462954908337582991307312114161337562602112481081958194620722653180040367156065341369035954698650545035878992796726982009699473452034401774905789838592790817779297796981564307517303664063136914514237133083198385307577556743390995445148619912015701434410880977030412087831235484350911670 := hq.dvd_of_dvd_pow hd
    have hP : 5019619443662325158940461897778893131365267259684742934965875403789407863980090822077583087433384869499961778819074322240261655016692139778621579192923896761113955923773476740429273797448944941286857907496134951125290964865956683767557870495663788292416125461383315576822589485753035010738515031199284340580793471640641045411573892054848567545139702438523853414750224590382781733462954908337582991307312114161337562602112481081958194620722653180040367156065341369035954698650545035878992796726982009699473452034401774905789838592790817779297796981564307517303664063136914514237133083198385307577556743390995445148619912015701434410880977030412087831235484350911670 = primes248.prod := by decide +kernel
    rw [hP] at hdP
    have mem := mem_of_prime_dvd_prod hq primes248 primes248_prime hdP
    unfold primes248 at mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 25196579359192870740249890259148729069403736408976839393963807629933090891208802026402948356206730232463668749166514673185296352082702220121857257733934542511679822601087112839120706184249338113550362939128593190675617740673556866139996165972105571584461904158221232836649246551533575329369644192924507196735836456978034325823500350269188961421307897374108343125382055883122733474920831790681651935184759972671491616927743793820804093335228335087878697142562034663146126031159347432098659692888827479374231547738789176934492921467209659103309348879832973173939393438975524827309609707748913809108929473410099747206298934843218198539333294393915550744383444612447551570286174455281817011211785873702118578359313882048287723270239615696304080333833730476471670778894637286335366906532125507947786897095183880801259570116868348294311420581593204300353645391590264665524651014653942904220494367376883962655762705666421490051005684154562104299531957966407230164811051285961024937007352678608296393660628800108639342167402838072112962391423082903943716435063435757803308236560135443244157835574696851589694831588418623559255997596359563439041926936199440319757005154029725460676112320357176072055078864415126804733300008737324413122601103519379144498280751078341507581326270940758944674413793265937046689738918805299830535560142188900 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 1367761064790709533663038507352537735148608587432455360957024195207652580394885774438991572069189136606663913319165522095688366817327935809281931800236111495896294574889946636537355865056187811999848479743163200126926633033737935370164896396478595395964152176203774846898715828245028632432842585343059556342016019396814506389553222419046758578768544292277389453970961217089849590713771659304703072294042699604225459220483548700049676401758760161772142345592105658370004187121791427428496870215794217076173479120588698932895710919434654441021898404642254197423729085076341363806308862429150927781044747807689191914429170443442418729948226990586371821432049495423435665052234435221971054086394332697805283297438237572193172533614747381115763921254580927797623705340600120325043331205387012725044639983478687696281177169169771987838938931135259316497317611390241066974534070768746609466471331756594590970329273989262157599973604736600048255274694635652955701640105917101946697456571935566361852395865375547866968963705043709440209665503490192709576530834243465521991618864606410327524756832853045254347643073055123978050815318636196760281376399605007795147781690610711546516186847140944163669099544031199098727233789357259693531025187338186456549545833507907992033850534189448147583259794771056831473167364267847373181967247098269 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 18411519752909699089702448421304926243400596947402138403412607461522516791482960362095180744905035744189780043886312430772343957531049510139265712207813557331611419295703032653865750583917598060792680976784222822512226426162293009141680820087868838835397222850507582480250644160783062877956636895360154728660894247721923237459739394378230686193940495883567077675385146754368649029614868409670202241895605443690105069757349313336437149328175928407904763244580190456213851619629100776800444360612526399602146773951184150271460550929252891965399034233500673332602273338738996833308972574012371446021797706346020472284010917942683910331685196552162335377563946495110678774345646825443932171514178511148886365885649169667245031190903131228578676072938254093946165490475725851059605966007893507011632042964352110831952559989500417337206852370012568115139160705186077088922362617255905108575106387050808031353072451862370881570492996902798351974233208506244177902952499810888166128695305568560635318365135478023019153957027763173926620451118409953876550888549343597258402826109061316259701321605734659405659530427989353118892718993891000479310611372437277258682969723316777994259378144862707817874911481420035207872630440465761021085280960724620255470578512256416450382515918401863342763312830406567509221669786399021562858622497897947 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 20270972147914951097923768577782666552814161532271154440662243391143537426600636307196815270012798587042212284920327089480476736435918260850301425567331560250056686257983619606277649652128158191770606681584836918197842472747885711709796637911757150928760227922021302439737456313776524252261102240186390176833081860130702006043432950809919595775795586751100105173530503705589731555334634211932321899532387252100992453287333877290337543450289510946191258689566293404290818585896061148243159030612823782032867449982340485917057678262534286580974072978660486407788509928051187879863604596315604011002944553073663276250727977836539035679111567808910905328043760994932438493710423460691328436931017659087945420398779331334431066807159728316791797513682927431978932035448948256075776608905376702108161541503461435419643502766079046446525912936030702474023844210913159798656182047611234632391473385974447390038538832034973569438392918981689438444249017729090410822761054151588161568454429061422322376746230491507418186925131372327672081376348770046414294553125664872168218385003632237620024510074385515450374344385592731707877733575019917607750338660425644747961867790100446994684845750630184882762581457158412138031624500479262593801459704921387838698739322260851277953681518175922148913681883584071937873103380908877686492111433933262 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 11778302491953789042385746575313520027755111941152228391372028019918618581886590273079968101106731740920975105946680182160204602144905041215655971447581877788571435342941006373329491542190547148803025795212260751111186175502126391948857968290458837172827163140657911738041603196376718368185705781200125830643506336307985108262955850014868543097362907682798462682928557544803479080728069462316291836789917936337656219466456559159910499212343879152042305587031483946956511281755774324074016703271104402261158716446551532341014076003531785695521737956505141711638672323063159420851257209241592381612685587884084510797441481997375216188387189301483250425012202030709073098446885847783721974676659784497625756179099275828094361593649335095228881150835735197135025883677602517014778912136763975600660093135252461617843645070742735955542977071684181310034904857168524374946562611771792364742943615027813436613942758139010794268318104926844611710521573302178279324727996403127470993944938182458103006206298376805953044832361487873245366682781870947014358378801573265256222599318978040278072851051479163219733223760794634484977035916639991844469820680340246745266612978319691696921719831194832992157945548289451994016603292070728819886000451366551417168040011582238006256421028650848683205710727764603277075022246341582576424385214177804 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 347419396412756564990548153052912626664139898414191268643289607042450988545816914468752840115243082553012095118102352560098636121716842290480313232985461169448899440378805413795361702915816684512827095274920733457709139309825485670103049098236518071081695585679368417903692266634750184501576393180486034175702702725247599523267285467219123625769315974008291088300208383358287356496017687566050046283984288108065934868041514490673474953828166691796407106535842463411368718311565800673870388120149077363326018973288040396902222500432026220094366048388650091867089322905502750656234054331387893365795111471686755130955092448338605238402686720521925476264011978704289336612068641594206174501031980396460660998651235080141211868249589315793632341642170501066230712411601808272424937271954062353289359253918818535776633909708624734577516551542921876161305157895609955588034596214746773616197215487512304406204592196565050646435952713799661173613722404851700965166504331584164618106040754717320198647148939951495125671183058751237783719053622976639919948702846507716988399365068852988914037221413637059612322574176906559853063166718224270251227393716659214398381188302805094310890962405526825348014196976100023785427087011865907141571877073525491601103714363434467033414551822062458855076794750896061815268870018372759249081756930932 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 10584766520315760933923107787061410211401773880078354270043238155247903748998416131302850737882439068645152765163095749117781547368965156491330812266178345550224699486964751572599610089898287271909871356934516188442453137629916525101535987035416167293926032274256714962517211073524489088673094344775583955409273758164738859561118221637099593859282420608307216031833441915971213861786661994016270853153606768414561814727343609885388411760245562127939151675827395960660550839020522784045461635145876960857962932087799212615159325844451393326418844287105849818466317364787300831965575700657039971704206333658853525412696441835065529896650743291706402948606685798791564085900655310946074160760990038577974621753144483285364950438358203996175302393636240188164752379164050415266226204370919040546096341097719095172813527643038385454939900289420136368215646172359429386047904600540203840411209464246941073832988613771678393487983960622872715973961205383004695660327437838295048358029342449890232846897463397441882949002598774032729820357760478452578487463690352906357081288242879947280097527984476279295230457105774722529872155731701505328607353806084826479341232916192559361151745845057147513823870467565859590758736853230918375947369193367244645643756861057948064026485629008240301474556360609786528817914067944715588880616979391251 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 10190698775400196381414422062559499745792473672392739843762848374909206072534902792915361615925721597433943855686299399236841018510360147697472091234940815553832728483144632239789585248574638822049560645989262609598853625513107791670989232720519828419797573342414958034340313540235980531510947336052812059345628025563611282895336797321043371857055065599505242310062688600943016307644809394583214013371242609827815026749526344725557255459291706571597909502884107138654147236511495585431560991784049410374988193358996082855987118935130106634374810456463677489536777138404269776634407583225949417936448813697252836774637509985008877589944523459012749696123201932607650248651634415329234132327894354411245577045862944538785272028082425093292938929169978495967013500459958334092831766124831677255985597012897405742814676317083553409119344943840456402484453949802304485677959385387562995286859249844018000898627478225691697097427802670980766577859694447983436677537705411392041634725656183309961255758178340558600757909146814244373596421358913409245203871173693943420922847249784995312574579584566659727542169415055915518660639999615556776121658185437584224747219280852619506368633065163429742104541680251388260105491966614911522632160131853373932607736156543772650558914164194579998711941389723206690866757051389742318213488374579511 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 11218746219320515091475771465654749977350707087386645182461990195376035561150629377735549342444094667165435379183162266692998978079136045591847944421898352761766934462058861873785223177903672199832569837580530201425135812886996372704092191501293690387650399721265254199085390159701342389551348421053829731799012016181702901776370896753295093855262837473993651910287105805571639023854083456997935134905367756588136121816341664347352055642001968859619010060431425526296483572345918186571541498232922448427534260974574532242111791825817043676933613520117418639192161208681594103225696722893522177247542704138361190642014494759132039168174711421745251571163596859077227904902037546369978658891326530425568196859590920501213910856283010272596542782453914330620118542260292745493044438043993717428997143582958158906753111803664134813495016112397256177508053291908505447355061937532286650219729755040102010939715728628457415584029888599909379705569328496959891707213457338699103888811497698129124903636262768298940960254370178045013847144506728722559753909303584020335208475882151990017891081212322920853798187359455563163751890503977581731953436636967070007125136787729644568543086918016868074211409821654316871502567938620796316007063620396985171904254877171470138944418048165803812892480081370602839897556782037775995255587680456107 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 143460638592424359657648425531275813075150560959275729961382546200919484225831792162404359605789262948839066336137754073588391219576267658395989502772348973282436125931312091586373511939984469405658156762200251772198051059094834875573085471863848127215203610440680619755117065004643772125128037783227475267453554447312009541501311872806884350099718136243401892757403585723192839179640218897255112818273557026349637088437656649294442536760118709000487109642826214717707482315606551576019442149916577728709751936675133635818445186402733182235097640037713549812293175585711121387929276254975547514344493217103747043808183390933594786680672591393572762737547832481881058969225053598725969037367171437954491596760506512138060201508483504338504600914286575700729071618901822330347406411985036910383422709779009914491445226064990206680204267938427229099786167142904205560954144058806075301430529511935826795531925942466226208386382639600588009787834778162513490416183351494963112918353656227055998219974073721796432604449050310749168304566900373261211257568662976420669353034031837394036161659866239827059599455507535659820220160612036867998748371287071405163693477786280144752393525860583807314396348555890853319155303962387511809879127923368751740256696368801277152266206207178453278854342332581194228859057525094583129706535315469 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 21801609940304884381783406261539240913324098168441639860071659098050011797087548488178411333015296799740800353611293441150616812703440508503122412349632830478611287371834158144564811830400686772084339716848263831691860847280783850945182787282498661538966925914085899354040932054488459800398423274610325181806931818747381377228984153056757181414253309522559814386023520332836842322125137566944819517051448525376908837466366981987876578386292698555144761903957881543541897009982525051540704713654917553228939529088951802512936230727141184533358900828797386796912565976607688913646395537427966890093423985023715340649705349726322085151470781774997876863204889005558959383557134235141162934261017413134418195522443106978535423900461520926417380789182642222875978876095514282675721127719992963065278572304030131135877700579891826368385341523115783735727934793643789747315334207192353543127554403787896128224062295289028230104300346090545561854913798682096210464131543519886131364486917314351625285234941838769845083495507835102568470615344880472439917276609001356935345602629427474811963091474200000206715124057172326294010894701044788939987017627238262057437885389436596554310378568367951669977622363158064065958241963554506769690804995447147169199492057552647666449513692095611336676992739473614651921493294740495115920883809796495 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 11499560861769719748664512001556475070559811142337459366687248536831835910402091534680222931449926071927988667472668702005835972964704473558359060594654617214619503191378730876526678396357932307794162875569240926184077307524315382892813071742096262474517129358599695931266073899708901996164317380125043877433226804020427141066798114514907204861157407190238297825606652506605487852989311715748895386859146179764515680509052404471837739207597235673046851292726158700761095368985834149344168776469134447672154353016393630015493990718633127650331616218120770054624598141259916799210435051972347128385914301759920973617228054013503104163765191658011051526814254640695570693734030942846890611507184447238416967589649029490446371218575343764406646797340201321506307516050774530877446967887014186231087423823907329506544243018095242838433814170019415656285079241632905875607893537943605940412614995193122969092160444028109056587080759104142732338792011341209751549131274476997065107601902154441175737812498244000408227311484023323900478771120987841459346671513714048859203929604415796860586093103275291035071950676903314350791839907569340204378893479610757671037568318308085305349279673755551101279188220587459704769448569864526134359616015734854945961301912986183790783671463309340697445717208895195852637959788705719847671475944118009 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 2025118526643979241521590891415772293813379492750133523857274288850807770568404162545774517345299464529862516017921804419264979310615199180117876784362263907777176296998549135150012035072366208275511043627912382880602935076873392033969494184223086479117580568068487534317629800691376216476851097129928434931946975740711365650293891503174681131777943664920451705976233786373314565156839281515832853088035301433124123742556687139016422561077787289767977292727452099598199541667833229258611600191663321176810710399064755571941463933637730058555784468206594068858786617491746903149522901811734966462165797663994702291430163469265253533357245249226371767501273356326786548569498534110603652364232955483865278485145620657195680454583406314559569692251713986222759513744789920392246814424205483333447430179843943591204962302787918931078605742162026788889704758328786857992189716612672081251809748522477009347373260971694713188558616808398163036329753176087029661986004631410445710981939246355673574694069066947587134429515024826817244874268438661985637436268338871671098709520447256511363976656558274576585495327648601246423825464172464946101277821584506252789197386948850395315210231636204475073328403245814219601459603578971973116541910770734004709371960047136799432505006550062587945245917530772823284077487235506520264821302284655 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 15939328869170439958887926281775685603381169349999314258518337922868178099735806497693858031838049548947347476505536370165105736937902133333936618266733008456036572239472618228827898014722005981867923394987884443711732600226932414148781002093651300549209409319567730504891369676374593595283209545911274101347486871527701033549916307660486862670040448278998842429266388563060563224001626718815381733213157747002613852488531383501301461757877126388237418353201790346682130032501344956795286344314727377442635561036012417373385571455597438510457430723900428109450644657174216167593597781523074017112569001214483364496887692439840874461295735807034420936307210405702694661618225539770873923240403343625665905689853401452311214296671786295491785110869247575878946766125124333892411993190388901771455465785907551718006991238898575648525554639251269610657393313039322255327394719040461296357159096793444994793892092876058136283271285054357357497851333820021196120819667927311194834200965377513856482063298010581088231678725169395818185531085216185970105472623836911100192344802657182229074329891407022661871440013249967299179300664047561213231331503984788573847556859561185618386381149766577401671886293661448390926929084262848203752713611120709625987442295784837452380320137249764008679445491265249562645005843984395045189227113004915 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 17247655186506538705515940835182646754269720897487106298115031967898110454227469311286487451179047651005339852902449119383207708375284471490803942687290748810318877620546737267220089425160563475332108093950080715147050617759006560698560925110067878760404422261404065752931089605509550152491387048316839201072334176509389671792575839471480054737629606301553807276105414123902585433269620619451423049396616614479369031525037685428528938397641391177531218485821801361092851729766825929785588690016214560505881449220759118828309079867518234357436534138384882297861665725293667094943778032014495681800460604669438447459027568027732827801903101995900133657001032274941092948892269531440718879461975060417856948257434611691217526459543087132021082117568627917602718990183052085852916906996929044522181557831611245948317963147803875417450165175722188728558649519978776906356800920985046882010598645491741349554488187501455564955864501810148811745037492855130610849514221930913700798158974881481901806765949725812515098481883811556776567154826111205202260702965645675270949494985380391504910745159720599471646475011459444541877343274207913536532946898051293817895252727651634020364013187989940058617610870851697974986351506498329899450135045388167453475939595287028749866953343947690519218698025940598796127637296211915476844669542403732 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 24477583571285432592203231139745644500536186743186711531312560144605515121069462591037925992175992213679343294215054944480349202441225078173834653081061611343957579956939534365664313444668559037359873758610707159180530037915695972035899467806746892619941280731440695480668278094322245958216956541136095808964624867182842634614445117777112815755286000141476338041390408293763176766523977164102399269724789358051057147581137993621108361172363802066141210278911946933856514334701184991430581604095840736811025573728848298248237952054170858509303704335867661885235219212801117378292830568851216780211056302325825636591183391349763402357473949815569199158011168250096524346060865740147597315949584355528084773489595452970362800822910710831514945033552443712919154432377875926380229361520438013831883531210216814986017538354296419255387616094608088805725541368171517387878256376627355295493929904848044742385204971260177445680106826568946281210149801638912479146661035683764425330336394760147350995168366968466057070534422071608452539730857497457005822306188093201030559738208470109358969360217106923163021190214813519230271629087770694208164551221033197122845042528871150261760493774592442781832650886675895467236011599265413479279354530134809021252233108954950649134739045437715053892331183755923755361526908396863594004546897802761 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 7723908087820507028332970473127529433347957066292651828517399702192656716763934067338064359124959438635084906621812364917071795557913743035230112135841814535955570247576618023964932394481102614664104303642444313807238324368301542847281960555640994701542358551593792558915874229551532532582594263057339816810061926591604990470173911711661842555548739130800606833765793307216738559054064397874021957915922301569475700509900247366056713941406215640597656778263757125740731802605526867439502735628500305154560977434682311549814598311679012267468103582998843195457675368491261336150016074765227866978756615393586845057025837587334402926539795995928858075117289288327042312869331001477000424134995280279375235943863491396252574470658443223743263053765839779015522342087002651864032027881273335975103436317952604211280381686555345572199823118334690071872011829261239669230825398524289824728294825203324661046869646050993328236323454322521882556198906141510429199280601047256378590639890691808783999507966556597250065537135710955965951790401508106142321462428247820864708313448108064653677488575345037426786939935727737165387932642808629584717527310326740133268330504824799309915233585726243485264241174810063393348406354251336091708686615312544949623210062238299627270069538327994131964086505594967685757128889030728116554016266608946 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 16861282756410321749070711104677732376027640931346482194647981147148640808567165831795229360838497476085195106381970242373410959752422729738236405327747962334732194458222687625065678780622755477188609231711711023001754003966433413314568686657695560144883498155536004117372901969625294691616600034808148059815245760968752005413983391442740338495870542555724543331241671675214068582754549394096387001419217687559706635594834848953330381092748873656447058401224995060382018071226132876537535870407122347561839758150350340707634975342835669252970111840360167684633629642520113800727685310340676835956101142625946117380130105224150708869374777734980366049614941072776560944419368704812641227000210952925367356472723169503533653633583804730043194208816493254445032861382636285660588545070552287788023207592356518660909592897834824003614780454580193584821689419028900325292421462365939066424614461646013714515036078417686299842897981670350533741659427393702786666657231111184293841107028193031424573960246366115379324627361506982838567308745118016329186229448229060384955199510747026012771828804645590189425792791589789111035761846232354101828911791545615495078334852010256801034438610701147221643642859595558676486233873691074433279762093159372987728503333102833861510170364111748148433572095250265018739379172035597632072126610006667 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 17302742637500092309258248175345520679734556807259654959344742155311357000415345062675124553426136494728803782433436707062955256577154778906451945079533068071387798540117048432821671871609079636625711041559024079989202575613551157562918590108402349184959641562188987776935621416426429953989357231423432182009540702170092074073356907051509644540841967344527972679906129773864306258995229235794515340755499130713761979352362739661620602262625355547760335465250644563192093956508934977040777496073302838740163881298138026496308705325463895881204448936865452063463789792566229183855713260774058628144947935429859476417634800870901858844202885680595263109039634590792819724475874369500493473533858568841053171362614298207775967876145020035780329199119512337947178860124957096419400163181440789057225138607760547938940241607366638499019372729524884309023113792663504302299071270687940202242601355251414050715596232268553199455757869311740939658156412945396021324930456094395258192289771194965999981111255403534821492510206433638564461801363503416796604711776786408614345134848492090845098267994350763743731600668071377456307907939245858098355824910941959915554102122848331761407724610658435200184560986558999504062571081689970925127459194484188249910021921468521355407365667691671223450860830935833484609424043270504850009423547865352 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 19329961941274501972178162237296605890776836652654605646662509836890801381483322362371064281674123595190186371269710895888694843267355358413137058543568670688406471737111850494657304170586605837599291718324380384490868282319302602983426272388743637412458554868886294690658605210530658363913288620270070630266724765851861454525283384434207162658787810274363247140983975631954581503417766550384895575472454555335467755322670240050257887507370410636638744364282428784462238119546118350815407258721564403529173659466571413098325788274309303621623592502815098566977533120549630773626499224489497674285608428661536864578012125546253446183554440509984800530094038958078129118752460856453115658266244922820982541578920850283448232178307895164234652564455609246904163671827335258828252179335884393872377341451166130439462247327799668224603166270441023668191139128043863980375759693942595930864112212656339379373221874878397693807399435910886115791440228338502279036968114136981141100278734378918717170098335859406046373991772552287677435231976227104916293876202383434337848679938549599983618312710542648107177410217557333122668382511088805452682813532625714952967724709931313998736310843552944426187222007608364128959373482321363067779561151408993169517399104279472303971458279050215154041233604996853671256742324592799400423971262151092 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 16454806460368401468664919802535769728897546169696962702425630606998553284744708708945825888611254364133556012998599846622253404760160816496655801791755052675061258386791589668331657196007940376180121708570491315331418128016139590224115582032239356278941910614346117903196720167047450468340939453996274484697230166064504721456305899189466544696865945545730055152617997440335500456617475495920185848892477513066324821678845962424146553219959836721677595735733706964756704796734179034765351097448949209642476328569720422970460086538832526746419566471867849221794693688192369723177180796424640207527262225850775197658571350468190375386331320674712006819465752616439266239948135506097799578141299841409547446090576491853430000591662449600969695265015048690089639359542634749373685046768759401809559958972237055680914545805920987647246867641419975732483819077308921534302060611071179090338734239352702217082733597245771448874737670606061220990023845157338103491521443427737941940407455520598488779790504093232171336276473007686427698823064352032418110868558080633174769795594160862481747005767848285496751269135220125570248841195432786210543284812801115835076497271795169366963880812031198969692737816516110168059244251366686109839983299514046878930566820481151979290893592926429295140352791608290621841020171451839255868844193951864 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 20390293594734717309487671180950097107717488744139836644635655412378875584455174079264084299849412640660120612026857364446182966413443237479866508477036511781064955745796086379537552958657608281050624163598455005027602437506510943660059409012096962291063017928350663148917768455188072745183118529084154366913481395861412997435126874217055863832291379411214812094417425252040967755166979648330805547101047760068871385162035551949617693028420095021670041375558635089940890531238318661620589435057235426809556727022465737938295113727741647128856881024711083974379559870045254765403444640474405167259443583304957797611708924679457312130147804454583970731382278046839619150263701278978639031713792376302257415543715126068349687012796256743161925653946284989161419777959357783178774741497390130652347766627581895658671324181978522068613748810996455049740445823768936802431947492215364087002597167811367399488109603911363321622110834204287690985969704505825709863168621827380934246707473051348400504741000681206257906249382581757474133074130770067326590620805737210279000263571203835859446760703614098198168755607662210430425221432501879360084563275578717906550547833573192389110208933320675068715453692442563853682620365462375235886981258054344046491087939409596677603998941908736047863099201139517801584108500104804958026185708320860 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 12059027722628168224177606809223346745490892934682060310232433413634749310537011295447342607247916493006925646397710889708237177892173878268976086293884088066325574603348143442599812375763872569701302461840630826209052183101294577172805840681056322652971912373267244109223949640518687664312397511807598340254739296588361968815065824018761279945588878723756780465438640462712480840510926100731219666345492537432724132876467558961774811170069987022294267593900480660355025512620328409235840408809790404259631506069420358672535067434293160121936462090482360142132547185382551159055915453320068066346496884605981754296167436769180046266556788198194612788252774925087171201750849037377351387827802884451405405287201426744915803072929405618110131225429717730245460979906687754465223932462882613780746469261068560333830519724846894881291254368088035176459965010460518101137929254216236810012259393496349836952533034938531490481860197627922785263899769304447157231577328155063340663781859980323115518782298607861818624458960441546574729182382552504051192506468624043587071675778966215103617404898887448109363229851870299470821904088109913603970733314110134249432051977289105286821311475986475695214852687778140575561884077710063452746589942729576772944440374634141900915168614164095141931746935773257162417222312978921929003062079749923 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 245351021436049394824474653234592626438897191068872422392660405524658243460999076424479350617799513780268391996611187711541789168410737007738444817191226750636853464828612807729397774479380206287533761785602018957977018481990025975008024979168037619119136619575422400019224900145347393244377647090567454201260250824687151842311760482948749082173765324875636450123244847042863641708526086791627735449279607687135714929115105228962860155825231736881794402405245372885886740586436425759686869138434220722184372689551888174801613552350628440916555466284441504920565040714122567719238014561628918836829932520345638336818969400855272023094915588237298133701559574252682569284064652028776316207765387942000429235535375300912055561640536297112066479319705548528126735096387783738497942093473921395519677185875113836751452911253007770895379181651768056907139364896689060391661111777086477181640604708875301675368801945921411450519484947140838942342241427913710606253994348324617008243230387647458282219554047433192835715343141279281254951093971342465082694200684623605985960467826919427826917541436887289595852483045152642977417675174610418392813141552668857789219896056474736018402913616595969347025640180639138879666259769142640752576469876150326655260893588152566699119004440934332035192960170216156957837860848376730272074677758143 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 14471723450965338325318220832243773926923222831147747861471153730082152776734990987737256360912711449208600261827056676443738929680135553498080353208690223927949327313749355531408651430812020635066914041963198631308594068857589134598483382729182138934384140132273564009019239701865773027062211692850310846677721142594529803407867838764854249055302531336127768623426650670111269523226917847441186968807375956364196746517103572632447329297964885601186919089115362977182396495786404400780238034103699091665248196041846122000114211295213341225999082000684082670902567030514981128232063387048155742186505028028650835617574069156073654906225443839008863287949158703747878667134658292425902778125988681388018700672032739267286165269814816974842311043023531572738839833927446609947765645382790451528880480261725149048097898563092850805054518186852197008838748749245653931734199051605150164069050513336974427012056517561554015275976884909609555399604086543040168284448336008939413034055866463490893448788440629244715765406505464621775326912844435651109428738534698418888110597750556890078605459187394750788551136327897463472831663018086680438941259481877867827599396905479420509724835526014278096542259703091109698354814433598420216888061486610680166084789932623145317706250813630768676957047617034744521854135777406026705811921313479401 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 7126696602227673183798362457480016594613063522292680053053581095831436630578894106751944264340570799976097258542669645680480131295763323676878108431490481761989206939888398385313472380996831039292685261640461616595412825425801216542402451800229908922316580314089835849741132105494584363940317617179469617572480971873100541686572624375348498235699927828191412308609567035714835260041135152610158324728020250722694757466635463897511424464533265597173724462423260115584089958945229894788436267947375532004628165354831249202911921530478404241294761735212407602859243745543023481842879881378766247010920209365946101819830123767658111807639649856328488548492438263078699508429340241165440496266348492418579813156947845461942797448826578558758428870159908214536075622063924145624490671547174128954520556866252274853100442721297554222535014377360808797158598743138132471363386755979062576398404954000923126859355280852440276393196483894804695426708958797202238923816404905251505283055604322292445768118253203594104888757093119586870975549855695351896559738810728866504893466007153415648307984496848296914720488755992100612472922995632771163604664407726812281945224984915544628004715963661601283281910958345020600178305068732068073455442288078754606160584693760339191754383036441887567426501291515704183206386281954754284857077076513839 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 3462548841369685027645121237039937475548024525869956843784204418467970656757201984279539720217509277638461218850342671043225054010321896802305240736971058083636526138282671318365062429451187054097334351334025444657387927175619428565970337246249231105360176832354228454633435889157965002351139103586933336101573419320189841913690893766055082158060385261968430691256147186953300538463424169947870429814506055930455111364403152246875615199769723846675906380657728419672609618102664977834449162879681695026863249435765732232919014018199725659922559384517440824792963979015447860926197218107763067770528561291959325874121048356191871419421674791134527907142253665257802270907462201582098496797429789367395977882627371755498962911520707539691159864203408096484609776484975069287497809764848152074910682720179538178749201998921588594556563540175242900459101883306951204874808665269319313708335516015709744132181382902516333095268160000997225285136744981634716198618749495524453374930663106315298758956334681313053748321173814973057785077091574710512366265336160062401909780366271000089763778848570883114880366434781335354904654441642549304018454787195748047858969507115218562800283894003048129718202024731875548933088335882185555899178963679793755156029552387891291423030277450779730245984711663142738218971096076712001316568555227358 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 24424099792017891901342093515184554394465218707453563474490813243644741100695094223660189528331106759257721821265950427473738005650498573682063075984608874861588107073443931045427785166441084588780282857284433837729905544631554923107840311114361102369494946883231396701432382527326997053404690413888370745870680181413194085830097199381600635785590237959350119463418732618101671599524127681762173447032352159714089844753966540238377620476810417727222941953488069428537647531124249226187378914528640464807436953575054475906890418016453342270245613424517768819418014032816153759722918943907544601085991953354005579871337548084121515239701133344634202907603080210820914122738876942159901204602009754583542981349892656689361461413685857477839191681598375992212438838643126333712158708519362225330711590470240398448592061993623331749190214069469950166649158801257060071247380224577416517279329776380779466053666818315614913967704559392963715307718787890696490201277539452439635104721991550329815207991590750996974441183606115779529872055216703208061614703561126669458207431449386317764625580340527200399847917084291098222290520990745416516422077424649967533533156756514658852634539669368159692032417027752126511354233697860757386935977629668397365253139973060750443708770727247142774507465652538918745051964132726116269915388626495721 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 16775326924657547496363504765803076794844675202194153659131817182591718137696886215977001526044874082409448273448998834442876631288998147495215971294312342667593550663539953254161642970979703039819959147165006595749494889099562471848065698085961431915764133571808144697495152352005870892291818525115673941734614536669443208208110805110569225325873789909486999357976386718331894509749305943365756057443295731313104046832470056303593955141875995290747968850596329874740920745546576981837396215873048633444786072352920141638461807507062708469045678333824407722752520961504451663509327016825101622666045581418362055348051536256195651099673094940440543799895541834498057874536275806283289960376566683994133609519721620570291808201938574611875421711268108830198700516698803213783472614349569228639758630773146462374254899673233687668533997921881674276027062949031560720116615984270737960261569087071541882742427160923576048397402222955868561366958267208381904389048694001583278764838116883812841341114846221878758362834736605593044898907377737508914567254817558896847761589793997524043896376778366358061360682919110835409126685030298158159849851026128989371922168509800432301947346861515796586012978307276036082218430766991134629857424457521360499180294131747024869339494531462586233380762649512840953349430574613241880076733069394025 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 1096608734487298533583969755192980986381591507628173156995676540081551007570636535727840575188263200354049495373997591368856156632415639319038174934391708958455415950303346394954031856820606546359104811357253991026969047003227014419418197844172947412268610536914813063102575472478406687047088901237195424817849133407772366205916147897853249084507395769040155111664912906091294103709393841909800349480249684467971198079602198882238268154434446420353523733771729859233361606125853785950466251829421001203553507454453571911258540878892948960486292236288993809959739766384568036805334670671628868940250314902624393102807813218747008225458549226439187656906794275067467982218079606135316476613710454417965051292690173396859711106891245391731120547140906518797227758424954026797577879859095516654924973394612781991919526630125946353755995744437722580684765507594482000734916133377258395962256228367720402735239585728456954839184941287902765012892742450272609471588332454769575178395495096239737741663593669626023001650448705784766887288162246380429001808140927745160643426031548820339851361122369320764444528967766513402582948229558816402240589038299697961658380556790915740440943285477781507282998184493427646324391169442806376589659462247516296299455061804835251093075920736784741015920045491528973027982266542007630131544949081654 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 9906683752529825429154395962845935555790954623559086011577395203643138458508484772296442685436165282169565556608921404163179215168622771605267337892127856182822861204539282692344036443221101155349104775676215853809457602195773052269551788897109059633859213249692354761947405125409922367207496167247779291377005184346095760118825155881328621275491334667166480365397531180685003790607799584850653421333578209143129577011987434384277104493840130718640839008404096947052494056057606212541781055308793428322724025848885616386715082920826347111625417290879258559220965738266254501550355076632529483889908232990899222738975165132681427846160363398320603595180996411149165752919528109824547880849386380124496706184846344495818884661860242788426352961676572540993523506173343556508950226693121150107815366764013129770206685739520982752230214973213401818440556666742748954933557836539026132885271958923525695316034014902370202004200048915588524145976247647460237783336625395162675802116316574069591715854131226305036877570226677769841577238897211568120198656695368620573308103226083467661747744709624114377747410969832607629951513486784556577566460234907811608212673201507525861319719054714840916126760875803927433021454446021047918369771222415260948716855890441134422860465445082532617934457525872276880281223748292665109139907767664014 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 10220944010356194872229861804824998906862720006604872420887969888787500635055660784630904757311792679126712555637032913901164859390320495459556668735410796275993166106263514042617335638657958751221885851576826240892078417502225503294726464935321906247560580055913631274705587625470499500581473861009483001809394274073119456940910676341743049524787134778799000648566219390576887914271558179319172585187927715608457356847615997349758870932201420884391651872037788720938530723900747908435555743045013109548390103665681850778656967205296993527582885469128705438077175702486070178334889510149731524181146471813813417795120639415864925029994824053801560855733664019493479548906715326228489892270412223964471456008165387857621970035797236730176774960262961014466269015176420686260477688544497820561514392865579380483640153799730724982991206638999614232408118688355951857498066714430211531187884895257517656129901118271587655337270953672268388928577510253173148083284379062981849512517598179757316078787553781910493822924083156272394779939770426649088282188496464083051011532948931941910925169839559495748528873375530106425431834003080426031945334212666371956603682347337714402606444906870185196133672145320217902140998264602965329409009094737669379552732108334416302819699905393921775862694780566620077700452570656899987449927372799558 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 7821249801236857849781649961134272952415873591964686735459432842729906412043634098153786280584124178153908610237301349877556316342004690194226197630892423975595369289260461622740979720524986417198893765160681493681815999687510524638049432959826033400151861482616652044578629063047980605206226244728350500940932136338790367127682813730284308151158739168819716481995472792597844195324917101047885069571761888657977608841223132918471884280727601837504061008746057729712852106787769759557619522350326282710437833415713462297553777417785431414268052861786027260115631822779693850133257485864582407322123979934687251101818822163307755283655464653129669713216005843429693442082309546309709220459123295699597816071605527754116294301971898541454078548615264567949363303747493565623683728183341482463733998568965406193363989671933961419416284824505556475888060036204044409649074470326614415213910967790783778188864499286038646803559654520728275791833449904732115134469767785221435680389063413695920625773638887714775947378273865774611362795598699024682289442032710258862560764542854717313748868836579064172916398980377455202442209278170985628633996692390316736480758172269619648258882256238761325220795255230332117925758275917465132297448308198502831996374398388297554188623847646823925909667373624371640786791240332774527155850977140136 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 8643233951587230246165926210514393350469595876986128449760876702923488313964040004259863959628731504110181448445722755375621029796817777878461580308962574138632757230375256230076267229501436795434496970327985356725776421080378313541424430257818741117933366219715600991925969281234099446713476338415763315377057417636904143087503219976123154861889478566556750963364229847880204724402200878374299153141487257166582193035584062334793324397204409211192184183550467938382271114180553553399339310914015680537308822854457602113111507632323141407568108171830835781182021706935878938389799208777926708877443055737299013897897394473688023900146076472205425624651151263940933922178630494908848995096774588580842139408305097324180150732643353435471320552888075123294084374502350001629002038506207778862711352517929984259093600731871131341676099262117347417030063531501814482751637743150046189395545234956215618716504905745456573216538581403260721213341493807098987849042291917358070256679665010129675988009133640276309766379714117600181081626500325262879121189680231725619571291793616017293118407603145252169774265192623232564134892407434492010764849612707154375276475111835735245173839859287321276949381810656431152974431102983219796819814043187590431424071274051642288196010594912927495003600573215035083808041947261734409278905883235025 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 9808322006912064912192530024793921036592703052964281283529937978606651662370816209092384153614532832026044000203184770159067067402416834637841488671223148385371657257002628631765951654682449690158408556101171334322696976226329601302313463243841009810844895584745288848899650730243565555400348842155007479203247359141136146771561286149080960151421695980831023830309305661345056565972258151781873253607848426795317770680529547918145145044659955404194112788464212068092049675907626145528805924809038488315783875294124420113543317841172138566477602072096673958502316504485118678644489359891042316187760317688004065509843311739189429736010137842324364187560224467024985671941272119533805456079031174670773104879062855219425501225728275272847073563473011970508796107539535763755407680589153617624656490568558374430197095726111879919287322282303168171991383702023308654802617390090774215587878423979749733474286492043361813547111073457526141161482443669092655445220657355738196253203499282449761240172993006514866703636865322034988639682266369462666802836377194574384420943595562101640564955163618504329852521339549927896940736358974818306772657693142723092909776884803875090292822282085424446970729321714699831511355278193382647980865455295550338087680093426245409671152616018653875236664176841859383791055492106061109540895342774122 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 6150251580210129581299488264637963571799150884556877848166698672416363709622319029948986274752821789753519954199750779115528496574308573937535641067296900390115565945097309128360738224295615520475506196051237644142138098872814142480752396621487826563516285944527583969127195591695033264889850696629711931783611431201984542823554967321737896461609618471153390065520569669557899344762971819770805861336226941879067507778268560296265795207843433592505244897178850247844536904600525513715366393013960590151200798646895912435201446376136978778227600427758002409323620668709148815158797362042502922916190488625621877001043125733803500256102300006893418847255524557393184175023791208911389304947861411288005241858673068796937143045539653940839301534602552780583029272875558237470570215174444904242722876582380088608385844079718506774965014367323653169486831004157091976672423489485242701708787598778150994408742628974177665440084535252240680296963156159737508386580017078350126555293589096856110753996167072083371685340493063517786488612407568102136706259036966801470866288425316557137730689105005780518515928143188077301399991209811891065756178658644734479749107667565896695689777108560393822167055987569702920597146185497839007241725800591240208700530858009508015152595296073228147145976390272861540763433022260037993985621383698151 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 920539646358434685541491986249261283771948450971800810399058778663420317672308452834456954975829853917450375556353473086003927804621842754718337628957891696981778967314496740995564835825777382727468779447081751370552258963077324864315934640170158039869477296015001996483688722240751170934015883108715109061994160168741672876022246020303641072306473644786169864783737605229088226198215076071421789042869476877107975839326263554475498355950506650159235810841045489878885663231277186792928219437293825267151058602045552001134186293653260185506414555487204954915452701041906068161409620478963666912166633978094444153779154873376240858219012634135051156394010467228566799651108536913679504220782867075539360285107060971017909340659022409356725886093537369096435123807288467762707998300181725929110987088394808382521197777120898472620119137682810111113667094000951264388861017777787466977386433191770405240238519080753037968940040783148009122144807317867699136700385597489433881845568606755028916190476966412310894783894442595177376012927528672817175233461388745324360875298855787334668799824055614826325516299637132646841828707983346360744347309937893532054122836040733798994274592894106569685792023873341377631635960535305773184520987227011316346026814308100082971804132903537806903121038901044763441683990657033019516651802644377 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 16175317458688397534411727755360064660305128417396948347241388515647446653218984460552546140241018384377562742248241608033178238953970235891265804456558331086676393804138783561266315636317193055013621635697873087165910221665278507205192041981040994542432706034634781548417136788423175589315451657800752214565653685414652638830524960988059739973645823716901247641889254198454324011151552354807437130654095887894853221412449081724560167793434465476023688836298900857364392766388676540116351592762548080872682693947206208361354512526908962401428348222103449726178362906007442677994872358101341671524295247574646799980935005810378532443138461629956807721576790504606229640362880282467923496597147050180962644835945418982911593548085377826927275468371600382507289088457202884519909477029302983697831660418756758145840055175993091290397543826615058506539772845302758804636530137849041937064840631981079249189296839720948512435177508900555511537768060242647776073138822866819792680246920132294319502093604714743279071101485689680366128172338835259579199774491407945911879068327276433708482479010125329212064360348105565605622353241076131855721242584582762266985221338440665590217894565904643610240118025486172325289863242347086205811858067265944025740001428988272737035893432333220367493165597456449893089097736657935195336484083926772 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 24321527200919425441915502742898271618679269372779423227346626909929491611499956971305050021384848416210755912938940176652664872276312615532386662919057638860524959111780535952519902200170137432186757427481278225366824588686914208433193084559495557695972796715970485331075155087508028104148479067404316930161639270187385803856245109133478711590276511794689641832559926229036339822588263274382233267183922378260516587351202115316540312472557126972542778308038627427266156933375053984638568154023628518777467346584975067944924740221533665229733131125516190784159353696651717060542929441497526745128053411444376652987614179334856854380545079713567750876351550224490890003087531766957180981155311319999543669324953458365633560536432813359383051723470648941512537797917290526196965202380242367417247567072184608176472905252504349280173180599519995835146718099115688269347331191224392885933005493411160662284111785286496262362055654494612135102782123513248149244228163175325176019255709302704494480249618948482442820967306757335709095047362752661969766222929495668536209936783232640651498178134457165924399050881675763531900023211101952449380989444362784864304929533116222361996361124777154498334108756973122377749709750670041646444704538351460517557102335879274932387493693795269770821003656927870607851692857148902508171650605703249 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 20412987458412932476308013520678463987435518969832434921262733096847460469508636974515031675913241874272954909086895308379677917743799627555725335751458682336339487280223167899688558283357801357113761593781876736511170610894658887934371492254950189510662044442608293615958387931760306845590115622877167487269848593003731307795341515401636914822131885041071349292659724370162152521770611017770077552965338118053899636811100596354421623723538852344377621941473680302121088852779470795808969231751705991860654671196435614653947517087414666088699748452201609639041598287846259898807991128206381186234467228479953314677339840053867545192317746497849798414604847208374221975191488150493175732214280792624710823046096181622466257897285526902217165810113372514968971769071814334684946019327964918694463783561097206188520517655375404461503283524894002289060580041146219949542461189245678289332973477455620397098086935602835686147635578259480167415389508488819390581371702881528789792637664614983163560094652668835376137870896458814637687615836937575287689707271210840708407302798907615993450202057391207413503734230671463486372719771296095652322288916417038508100192229568076673878080267091014363965856105733880075469246603028801734129589656138309974786159729497935759082189473160248881513783155318350764983002041063185750709924046943365 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 22032372510823896515131984879731142002772909822618865867989625419747753624804159505384551186374456956144805847161285977054095113453705706111839278738925311283563028440162342719121291751128185427574445214854037855596350695193115675272196303111367599130739975178147095854802567215675733300030286648705271123828279489430824185360054148786935697430722258904387244825287544267335529280523306052220281457665278051647580654164352445660283133371776952012940254865328365986989525875788812412487833486209606187129162487348677609765881012034034775440535503928394840722206095855846628647335368633922071082951408321243290598774215137948419617744159302275475262551863502500908609168381879611841472829052094124426995570095689089702303415378956160858740297117270170799355985683384822543197017226805932966214966531509212010645369042912450590447570014957398578528912747999980989233385872869868389897832461298497108844537399180564395054565714199636341713323797167092204713352193326892839771260071925284507330053330755722193962407217785374769152032975055867289738469206342079340296117422684913473758348076586887173189164524145347637645754769971418134408355032935362070821156720677098428296329337501698600346205953384525280242493288966429340231530314161224423641767304190455303117891128906446792528473726676264719385908170985977385327933134973015098 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 23401958362511663523957936494112844918313250458787527928315189765446679519548620961019472834403904037929600914658266188708644123553237546088085070489546654373294316930049750032514105751337265578178223556116689422036739880370880075822359452586804800104388492488951936293746555262874692786447247262843704037005407838117108654323271516554024353595952538787418577850711918623602035589939064550221168161336613942919637536350317152683301445455847611084409126616591647154201510592736986125086125979136990611766417280265584484932438765343347796074764852763575012091992943100927764709100676755927578104741419644435194480098274026855860292611474246131493773943574404557101119204476885152183973424248767104321913995181752247094270654056133029291951299386065740740821646005241853364133237747560853056512010055082613882029925633743357193210056614898784624415925507318674974150121213386275797335331151201068567180501037530272574770336290101603427879038423783305473693128239042239767673883231947770346305573387430299000378375998824377388942611393426223195184081589392765685231617775041188790360223541308872432462852835612247693701941263592201675504452023068527866603989753952710096524818303280874109201955447971221355817550392938737721145485683316152476511298442004490134019868714907957138026206185025083225394419100893955586844323154456506083 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 1805657640523357685917091128545453530386259456706913710185550600405125249840616763925132586009928270752390813492560425959669644035729283150264291066710617965935961115020069123530468488831288139054676003228087105892471514222209535602082477622631006407305750675997354024877002914073346608391436331321758188611568217674093187053029349641179984564802391440695932010755303881111122903108266084275508956137324974540334243874092979626641282840744289831000805000148407675415740529319249079628199876999384413409634369799286826115663136785212397398844291861188911178522366919286358193495183763346240235758005764127476950256673764056706265502204313997796754259071309951366881554424556246340569039544936728693765031997350775956703258872209059330014214834880906380287478247979117644390843261337543322895740105963355649461964624185899851550984885417027099159943856348786886230708474515464307425881819664717150050340115131825296473472905917503108984950652743829123941327263073168440363317477850666076361479738491046141948621166973068256948479103455462772072087904796357303703848146269713548550114299552517743888904178999839935846658538210657238521238260968161333009887159635761582942645485200314754474227422516787607933025712164090546566267225699967398856677791536172198434307613374425770747249436710565556129084764034639012283516474087755038 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 25031017943010039381037600861117395939246351830667580499071028336434502649812376502374272261095101222721281219083456094928606394631017869728365590835191158825022588761419399687997064787759820080098225585369675505621703921177030422126027053981354609094895685432621745109764071933058140056442806875549386058710468226606211014242530509291142083995550034177966440695498985841369645072565096119922927257319598880488334416319766402961174020535787060232170582609658913500387252437589709888159272237102697240941946039079631190102552464877665398726805502650802415169269086606500657966109006418165781341121279515078150074950341136171743621013712942236722143336654089952425185706641637570832794892347263887754359594801652229921950233332837173664283576534408746063063310870647547566087878649136517368046845401747272372810587636152606225890491484352535732470749258307949507583991903477435346655393733844493639517627499253380566395011920350337727961529965394688211485970295442414160658019664602652199239794029632777909516490497804959482911094211486544386395097820538200462851490660824126355065098454012175620939472337496167125773279077204172296609865718349045449339940705437891000597456277617349344315550321263695360809700097423061260893557279375665719116080869649510642420283168615268703869791382324216112068451775765186588182438838542312777 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 25008981126012054250942120998771776946838717468336013610009865673712141830122296184826951310747874579067731285192559347096380010973428309657332974271243448385139810012661896482883163349217836627305948895384463992259546708515445123656263815075264158112664980529703891947452306070066859411952118149342106412132205616285368924414573499239533414403194389060917660491640126886945284880284183236830835011723470029481387856507600186647619969260164245223703892000407811880765750964051241861079948281345708637531086163609783065617422831376881510538756398433537088215721605941927251682673160779821566475233939844975185982397597535775943491056496222750546150461159381926287382588142707812426348294021542975255527486276007211089896051952417000801128308308345809269624389349231344136798418519234642325057152471797384674796852110414002687937794175470689447048227509281932196045001832279576208623439110117357486815247560205960872410381859631680301344944151217980445384232001546619116874036481008201846503592658097767566558676400543549488206216449215634022440467715448606885078309125896217175738773277493144115319494651338807371746646349143010376853187849311579189443771576901575784556045254405098431126270753936454413325172480232368971932124592630478458965211850346393519384238853191960997314180278982889680305768436904834680697207660953934999 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 6028429703257021356052818028074241726518625297061527134902093281065317709218088142266253617009356076944100238458526802667706018292266068029422022462464576630849290357486692802432872362331228792422101906325173610250015692535156638454531323733200575678066890850482704760181507425506911769875669800156080842642995261088443579169262828730372335797130291105397579072280300555275337770296949060834942663801042332543391094619152379757485247541921473134844567041353080503966843238210739250401114642982403791073063018456663286637237959205399291366320017580280681960680265710850360551931884502362983011121281670343320633292276166221120992046577728046117327110786106447590892579108657731267900571942367699465700533480367079897387800231690937632505311381043742999476777810033743693743701558261804348216567662257812804290518505682169352641265875211210777959433205004118489003776272605491484829538415317688380769463632448559833456246716494315233959908502838193317422950664110290574360097670821396081278130357447717280962131512635226840537710656580845259555690903731732312356913657629805316859105068199868928016555192880302181581390415483748325842242764357919927526443468249082585958891342172298980971891237165119196635105356209823475806657053283826950310905064140960880514989062304009906567543674081120163220837846779117533878528561574794156 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 21853071305761106663969102887706110828913948581083946301143338627654699914780577599850041285661470980025655576769712638037125892689281343870616922690782146659341446994063126995855071194715416998570403571058570362359723887716185186125431635910063246733491763071581246241666324967050292826006898223731608200494918615404385826979724424084162123143220730712949249934576704281935684656630748569813622833794795351168664150925883197738271133837767435305735537713962004514483425806228377419096450779817042789981800018942374633641664362310836526383420556596718450314723413840764223125128314808697198128800700776182405187231883401109950324584462160697018024444676392641387778919704591653460702550779502660233997073437137841082478449366779208405635694465850343873142357336075270047431553154272483642455361359161166967421536762262835233284796704729264094397172576389026844965851688188964902885063042092547821579002172516783497521008345010102125733523554089187150454600512146525199580363379780532504091567542552252617206282747561215301346815097242802591386497841512303968888635696666915335271688684476303478035654568535786779391908943530862918392397004862727409188773986975227574130750839959448629441074625569318524434600080755160474464578406099768235270406018675746718330738310076125237278947275016511284056959004460274975315401258950229653 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 25015705959218363126516073969724443958269852598392571802060044175015748391030745383611345023103257356470152028544063466588522927426401733000467237036076107773863982361970553182939510662770834225483531002780895388920237383001916858988259467445133957590600709181716203639003390197498783235260147515257269978234462506884834395838721058975875815447487094656942085568967138102857877226164351817567873597475646102076318863365175603800126922051595459135111708558898519538788593085900681068339643717042383743307840688304976060477663035882543984381825659092655004435421212651811272350092597062422996298325692614589886444131391472136884901921028714726686392430370361893385785108092307904761840236112076102234199641286841793437880702369773382448387938772142793991383360736725816223637813836271938569219658046255152658539389835325160462155516569706417421135000374929093194733674249557878821391924998368698177695504887504311039145469424859536543079126097510968073861121976086710644636768682202551162281100441219132082865008692801863760162665416472867946642956749109055985956550745801720937639796206365483743172793326166476646870514593594764326135792451523464372847887234691055521289682440188680961567214891881580465982885879510584446734684250549847378335366825827805883273205460213020377974639990607158765858040433978138492828690272244252923 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 21084908344959445502629535837183530179422524681000204985082007014503458751278502840381592778490275732345491502103531662423643788672228793765013901811869097415739373981535050978079785433713165474202507246538072046150384781350764967405071912993680656069898212114182586475639452174336112472721592152686544698185331812712753521466656967730696085780420084230039284495350547856872347693042823219147927452300877682664488341793800382954302039487623896783703829745425510833877870551517154082120689000778562026736623371206386153279694872647091443041753774398674236587085876151323090228736248186959192346186548725992620429635481155646261029049877969038241022447016218663257483714554655575429529310432735442442467338538008959471070097001338848919148446455368202512833218201878554604342125038250522310646411474859404021355511889212237318745731381155444655563656071815034514191421022345172167491985961596859544230059730923420914780693502416074091807005860341326138087202758073729990069261647615982395647846956746379907371279802596237629988827010046220965093748206430413533966219986523239800914887151073449333805994706169113573757927401362847500710586041101004725027140582105278196278177515302982515590842495226409678727266237358888841532942605944637199800907742263356974987358280651979806836523431963942515859667443922788727362719538999856104 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 10115379703158246735336940462190174259665441562779434196554420933960772012251127269013792195456905792839112446294386410789962961846617707242856200780927137609495880031868392396147035554721319487695565233512274277300950053657855580095992222107814209576194885897626758015301021689545714081826674191079601317825066663793017267750630114863940969083056014330979471996816708227875199734278385195916874818916802166563788840093590116596904411011670393981673882962027236313232450344526091114056850130372500695728921199170621088686375521332537108618353986174487615877847281407552443628294476204228987723512938848405875241395192791066327579710261350833367922091450461804443183547622998117016978776641876736008913740037133963601377606761590736880769653088063743918837660032959740257347348217040155643908131778532523443011505909825176336927293161020915573395588589800214240683142711155224753840206522203807369640678216879553667414712033564418457446780368494529704167552542892662815761530737207451589181533072970841496452941572605672841505230127237500345823026412237727682709195338915637936938824642721457637291051201178891943437065858088280925372500525457095178591865081804115859095530793651763266826577067743263035468136915242956247704894896637939749536734140081317362222351098491067899882683072267845113026945189645662286936197915995268592 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 9327511315306948309823015128659257718043566070009149236727081724256572256201100283154027318088400270945816508904006929398310059304828535271375379560167275125033709630939611966015685483275335189572933318980053003430086749185700917074062763515607829845832915736442584196686915755658966709447722286717833189391047653498774961593958012526008037197465362726283711345198918031364895547207132343151923032330238953057652499390924144308929866876106902368096058660511897921087142507827500820697264049677289519524428620749164560241744628739335583859310160585111369647543055095122311040241000899981020478597746689019569851502764648022876006999860196164025847025233322660548747246354807913855971047442400110663895826947474035809506821831251832855742992978602150179612897518504868375815749914265450143960344525398938495661364371746144065141909802487696376189634737286996309739648451615690177086199009949588300578042822600677514712341647397862924995942062339982502077313729217233167898099310973280377931176770063289675738467580831110689077482509311759302021824921952155475809035200522283466999587226316719082399636876182032731915584783187191725210850293389747753715015109143470201445550323706290158862487595332714848692267454084063670735545382736355806271574996566590997427240341238706524730716359367332276540643003281492131073626607937944013 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 1376895603095005257632648682515711754845460202140049626272821307029628417660883255729689447123248339444879259771580883055026034283405497670758659190780572909346575283276593108470239140929963192661232326582866178806704371269800363630958870907217320066100960792232104405741082068950244819317609960895218879945222359345095365993006346891987256054344761052123262648591168435255865358153155713885560749292238421336769713184207264490073648625060990601942073361190702191169501930498097306943026808971781611696675907406476676008842913803518596995723123463005300126033942291446162282173403057709803459595380436093087486255683278208736023128990778236087875479094277407010170314064993543337488670282457801350327559635224495681917666104405909938664463615103261497870550018597127903707083270652976098596871190131191835437592991679156928470607435839620454162702537314346822311975522916825196889892306520276180097056015014801466977289618990629996896766770493878509001676378783752815196612427755966565087640090834962148893222778622574368362733338027771639857552689235920833488759306498767027701351135407516977274420589504689880022504662316831152964217152241939620922683789395570782775047246737331217497201754837583386249344233990361586823067155127485148521482715335586237677164003561624591029441789732261102511701810929296185313148799352753445 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 7112555996331697913567742551850223725850489384432221205295693349945328143379137378369489152509724817105478524963236266276064760051557371209967299079616328328269802831980167971701783646542145713433913423631611177449023433707237935482780540058119823444664892140354758892372361213168128644398682905135291783010037400503351786121938005788124099080679803646928689200535158107745519554281663681450207551117003265102171824836453742429634084995311484928758986362324486323414600671782763883524962500767893896793095375811920159046922261696766865415116634939454647879370778097007723988187040068362171708315327932288872505362119750136434994907278330560658131429258325814263352387103247622629299872829325225500065056824720982822156910995735584367024888571130386741890997254762201703655972928169838307619865657559599714525792657831772084579872666003205656228270646954207142742115230982039615670713412590208230196873856800579533561588304242635838331751087909966409504336534074791354724083102852328080552915743215292504377404208538911600964599503901767679993821819801865983855889456535136807920301378712040968382149663846380878831194829884940872222874152900348175577149809039581765740549599484861450867310716825378034577571140102998152390489172687642363090063395133864249255830650069654676471044460435081522107589250714809823617600007877926075 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 7863108624404377612379627902172576858625291778521942167583003932417243532117623439984845241366079735017241136683388963783942260679739767843414222414830602765664513894429508794687941455409040958839930174884192698793933358739841424193622295867628678300162524187643564570278169202819877709118382304141909788227678263366839751215333144634641935341839135524686120945919242617844033375741885747952178718889748878905313594435478307088072703261431631849151458134250275933566044124504797644996947414291335244770265123218282735351690173504748489138952190520685558374697555352316408291482861832020922572111769252740758581596535609561543104007593254873300049817977471756319530709721592340538129750091795639959999127839725973874003895286119208507480948718186015465381895494478474876191742610452792148824191021707594831197153399048093719360665275786350723769661845864702500112924270764114038792268588463469529547291564892871316976881489669783859456482761033081420439582863893048345837055627248064182566457954599523391964332268196361754699371095251133428875541448289869704858905996770386243441954547744870010959936765850471877283777116054750526487547357346190542738970348506655932081131794444946941668125256715468808115016557199698730310665360458429351473473677416922916675001085067165817653315619754421557520810153404929869920993246391354804 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 11218391810158269909553662340276579037192140964589490438869627408785909292716091523395132136404362659326775186789944309779618449254372126488498893041647157120972790879236073793770906215281672174941834384955598481766504450017731463315358115361867510640440956440334011661225249930203917667851073124085983234817350066744127374885965794203864882601373315912467205429686041707570613133058010348245044723046419061173402543732611806155380838268547951584885484804650379809102184380977406851200015646579284675296224792454433828431064848061332445895496841460240245810693587367452020476445132535146234430091129236401869385426235652947292908865119085059039776609226109933166771294539557558689234749145426286364542917171114141784451987133618478587216735686229840278069928680445384403024682683535199953229769111388537279308986304402260523009376996403649838138818370439481178470505598652263595872432186625196985027320211843153686175368217323959287874654995005137005593874093981220322461854339268614007846583555419118181676834187341568280201710542178960473196274028317706584711427376352857162980492803071679638934308097495081358527352160002163419347280676218988840293417036311673467313996925846429902823133217411748409663838708508373251427482730065041587169216164913356484948416830071502680939054026668698089926923032362615763045848803191466845 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 3979026314828004888166307262934232866184798845201087905255262362006001962502596993978096763183327644040192875830321532957913091464349667847962378883275916295340472747504110359188983747523267093392064687974739835148929864642549244004571906147739676822694570684302499349476011654583239676453872299251250543220948759075726096917463404514544687307701047473899926666468148521588667982234215171347592566378790995903776178042514847827133283281624042149232388207845883101555429124230990931633410536355740999420704880899011153495304446635015329253877277930741499137784008227625980343966824233555534767188686568234401853095805263357879937322151645584011221139439747105295932132676313665640802188894477554966444879498787828243428881332807817939568549186004247476508672809617547054428848736214818116744202177443390981887805674616284177731523771140978641322963972408113942258038466600329677047273827421290739772931149725897156206563073776323047572544823800363334861112765316623829055170795989978071322678444411513415775670359364528862719465445536354941880368448342286871441477352101592753872874105616990842343247159604174725258345827136787884715303678205886042380086760560624093498825630371629410534449827500288268718830197414089980279587947452183745489951687540519706884197286693617512578768868283698582207860603512542603443306754858144952 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 17958917421802844681616903884966348068582085115420468283732683512369913408233179071662947066037979106867380180990606109597274071854790210561994057837744598681397645651616128579741651278733753319177270056539604273275993526545730389787666033821766941980756519264152795307653337259891819125874636361241181010261777764758443022776429408181279751312203383565947855839982124965192706883714552487735234555726707496968183421167647495781344190410247854875151901839671757016186376852059813120928439596442665155239324655689454257371460169584509490969073902425077046690639423478688050057170104857480205729170433224027922117652781953826710410137087465568006402973492331760532130375559642766415522477048793975617116243007324862513600815997091041944447607806485610656581466017264745132320569812256476620741926181914664055302537403379779434622310971789112347190773630691483366838517820199276030914934991162428587423170534586353474702935730360585131679578245635296394072807538598106078297972614534883906584539552587957269440869404460479374748569964868310588797958230116140419187875750981354796161297432258365239245517761664653951190103421448860589570505634595325787000586859061078140052053499703852849970326872929115899431587006964153156495517522778779275774939292549686758941648736553397188396476843181497833144629675130963015498644933153695015 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 1437828039865214354362115243261137129781967436917861981015415871461355241165930102740282259269319025907690108804764025333339353611397116563389497926529445303153306528698471247612046515693859740206462351132472864950885962075601387140419876345314402463998513007367011603586087230496599342023053204755832886356112586300487117821679871954521960896751782894269552188150738442032646761722739432297766913017204770473295743338920313287485214534847918855226033727347323046734778899746963232345753837405048726861844152694559914471756430115443424478590042755025900876058140780522244825062506467241951564757059422568958500960096597183775185245862060953687513031730568332043761530209128122096411324198931732872213005279074885755490599048839290693873197382155350091931899813562435456263018418928493467016523596473098462483311549452021465709428109022498129672636067418402946442361373401789863629964687099378209927485872725745349557568472098576474429094529483989384686391919066680790354033460169064595980029813023103064981368074857735875480368612435376049047488170266769726198676678784889232155192358334159042656105039552480438633405531382609977881898752721262068553543704829959564044141196907774103051453442638591634230523880901791314691623509431655624841006300296172853069534602627394342358094296590983977162882757839463267023093815661159797 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 21425424601378093574390038978712769805197095905789017367249238255393027321026329867766793768309784832604902770041622163202071603659249751615300469440377112700625710061508853075716213281676924588737492434515815032693851740445819109698544629896671274346978081391509260997424941597237333001580211086934972130587507983461989410600527332082458528972372728031576749111571313298403870332198103130203794580628467113519332397113121597200821925278416388998586702288212714434617902745336948503231579685800359007059068505413255179700353456734340689761330999095922532598415466898388958505037150628921993322224379363177924004935783024533047546911611470479602675595824132496202301381930549527164715647735709557376223788434734570100868764557747627807167573819829849223611260614123873414429135348663886395694568008637156632771483477582369823276428891590070989639756410756174714663028959382609287657015443981971250770815953188658231872520613635230894328858660980057204673769266372077974126634387248797405042975870658726348821976980650296501626577028732175910657320696814848164243056635704553324214118083587949313234825656926099396523808074044985614000795968842219389829116784791746186728829314319668980975532322994517996657178305541424481260151877025630724686007949150121802016525226097828087681419508874510972347103876474405713332121327712805975 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 18871109751686488183552242556188139543486110457648936921297705959492883533480445813777559607385522659315754806291963393107634885831551343194413612311644535835300192762878457361927533865823056129217307654075653730665989428456944724782888985270872288723027707337949332673578392945294724503650242363425106062505933476631842690982080698004745501550505670000833850585012059019685162342180511692545416062554866962739264615942285264673113715159901715043870206786814726195231660772165569657087624334066859595737964967660479714353022099132012097092032943735127512506588913704868055902729601624162264563085663841506495464838160329468833337961515427077014823330698170175383041790234292505310336787146346908127579308395567056454884362417089158209713521418627318670009652170744291213129419712482064620828163085273906276595253892804005945016968243865275556807578825043239616397098897672372975892687263610536185125320235907835866529314381566061556902449948853384989799750541265873112861038247687923667018815287080672965040709402756638472449811850397724823639855346588186451220282797569300773744895221116373298381335175945905001336056966292904979385896016039335584714592947536555251134235663095205752216190690465826709480309783945476936649180256446031028772737572681859275370784531484400022437995661139542717280849628927413160471736612171403630 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 24598525656980081260916687321543892444405973471657363437016872465601440302714208738848784636851676936538041402482201494932846262249613307851550685156219790619230980354079078620269855295953264103105213460763031892946570201609465701893957042238489196972562470195190025013313287838525555721416677611237691614012089399713587811499445061512620526219504335615972426181155279368306703806429113724498912258578297269965356498143756720822858966543567890914422270549543018161084753733696231275720742647567791749200477592761061761461435541053113212486468639052584788903629209781298223334220726141579647646259558315519670154421350113665676462321773305202350888487203888542875967061708833666352409608271067220906841237775675515120047367663860641181518718680582434613562590805802291229050262887615493045124207270548086186549240189333765960608721399431416528987460169640218955409337400387646201148136125725401401426232346952854923461810006310605973473709901521563685432218609280153515473394024559940779506934501708469952445953766094201236921811136875284584175438726536159266969442518600271113338671302570098195116660908206542265659718679237303820635813355643003976008714921155281778281780508269870502911159867657160158258049947046289366222285585980505676404949727860141576615239971544903963957009495467494350864556259535843683259585165431351697 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 10238311781625966996182246289171589135641022306731320080173344815507786639017816130503311038503529810280272090912349366199699397894319956738814386959087868918096597638020862069729494477939977335362821638270258084225819218299137073805028894774477599983682716914043447920340452472976143294124552732687808865945796831782203272663314118520989846687010806333127260725951980057320672132150525778489173509330991364734075421581585373256272135491181837990038237541860482112959838117997711653272671887872692362079421024222125687300372824161920173748645140728020436384093107759020611337495734593714924444135891531225065912172332584230904231352491321743960790424688044726451746676176005780841145567752390282302799975400887878075041259278741663668494497380873323264743800961756520407253642054879996055132059351092792429359682223346058285721840815499804749215882839039318368345749329571791174158574058539736957233306886626609570704766115075832605077608002888754442401483233875772539619271202733441669830669217206743495180247135137691278832414796926147473164307326334206701793166163916109932799009419375264972258721581537399521517080580209437373352103592434359274990520908816344468474482064498517996913846278282914569235296039557347265537712821218812597526169370025769493059803123913340437413888605533841885483518948075205772668372743819137486 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 23141477899912059524337744912387955617551747095813762223284996279960516068682775811876405448776884852287035838020446008010611887018456855971477925556872402139522395217594611425751699862339264425291543549287471579471506646636603190044334350671113714677042842696397982461968191720134379501600147293246383589880896689950992311028845494451492100631999492200990885385307223710463528097670412069658876254020854796949810390358244981819552620598419890466939742526304873352950953258875119817823486922920189137210454140954570154119746825907485763915890136673005139600873501377564645996481591894633759585320021481911475851690214424956497542718693239013335636395924110489267444526233198217180670023810153797266615538842937690472744596545802484352297859900412239469969248351214688439202243745550425861956902201457125980246796892904149334156975357555161679421029228589519923198170967219765205486676580136089671060347606638220221916533807244853139549814275598625381870858721758310198694342684701072816348691896595048647407214710368423748976016546199396340414245250653339509031764268738395230176364137115864896750702587717190082835820595064376482378717831747147162633720291773180819207101686443445837768147045892141805266663210841960913077418058328666065036001290595932186196961164266395236241040006391086701951543671252579094619926116989404738 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 10590629280977203841032563481456469449239068516313309690036145464359768137285345588177377537603748673572219854243789698085386594013072185523795447867024813025190334828614078274455020746515495326605577568211630500069518729371142371747542836688070699665954995236227523359966176117524595720960378928938777978108011552501460165118471928345378488666003065792893488265884766108667779746346833980393063051225360768974841075917678854697951908750375366552060536649721755639018140423204368115879584553146987724068156687887792786682009384062725099771441681287866435880301951901779719220945614384886810649524372229744132852349562189822829515216305608954276206109541661617378966374147413170689449068672602192366854916628333366268163843260776624017424047135702019165028258548044489822895403984020881677204376203415834852232401979484288018291290757729430329892500628303394288939980911035429299533135098861548695081856209403220773929779864381950546765578455157614898456353642310558017293820931791625990845350526604013515032974483428222221820891707753508814594877773052492303936524600375452567763442918163613982672106426079335928806974722723452075689585766558613982352047652046892868479302034051536684097965366518896878902940934603056982728107961019770065584856735485133590482024281244706396129517389853987885763061811071784339436347837998927377 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 13861309357847667623815785669985198079896897414885012332182555748233941006748700664211365718980234580717643948523491856856998012532780064570114494151955906861331864488717281147912560463842465909786405048552041180808484187975065039577826301552552657647102376500770080536246791527027572420139335428571907483549858917437260627799140664350551633100425239143207617183178407227580302503358068875807251784920502009005442002002124378158425898273847410292935804779570842612135439274827401686809738407664962018707002642793950242501567070948021760973926801864696424131559968904036952139498669996138080912778546951023552064853444558569689570251306605322101617535935914250918343293525816204427110408483730989933232479170958929296659958836475359687370721498919217915018258823728686476838615131433045037137551100835887244113672478402254570998315339776061353106163181023762223888370180639592463284312571200944314944142394176346144420382396023516330744285179281096414161741031784628632627440855451810327067072027446517517758099320277246612822707458798090719528549786275138497648066300797837589969703357312147031429762149972571638793146412898608678403737242643066630231518040027271277244246493196329062854433698799499970134891306265022245268392864331183109178775289744996984817862184919199984716301073785409370879756528600519754791814064625191061 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 5391204868473430864751712315767113685733187587483993743114500044462638545134704041833253873218613916191041842397910748185980059658141467216886348382900995630408818560039125618287910309111490143033234975708279879754486477721110002218353700462875870493351890282686787260958668116591552452917791197409476802178100344411189901972190756353689615847232538516967774474122185274519688973553174134360009308468363751881808412809818563301256675892596266145501659228659334108579161802643775164602009481845536827900265903072387694886380332642140855163639604941520490655322861361266894434373015743841935130896603963321532222507201003602330601448700785883333989278978993175079445064234189371108079921498245865548949419811138582273921631055955283122743706634881163339023078922889670480026917445116354506254900777717932769297584066925933293131444575406212706754741496866647902178702869343140568490642113288963607709078276380342809461772350364979237141271524499633122685438402891107396370171974076936555627940677328950680738069258188988665030181282612790451329086321572581196657676491826739807616802431049180044616844767138211795797553207536080348257831684235461445960078251509821849059096036900710927128305938706449948567534457016452343834048997992864179574398766326658513141977849655222698528686186624222948123284865204849193365327252602998124 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 17380765966575163740074621740495552501929543792036288088178181834944257732918090506238676405879496005034954858495383114870775224608586531721782024266187488603902707773149252401415535612711001241220062930623352310968244549954948705252852008731644010787543904997247060080624051516612742788768927262374839566116413736517135912017405781969122371480126490081888696944480831180451526297401456433841076394730416360416738221261483175597157502889072184464701876739360354268297275026590992969058172990071289079807364147093109499358085534267470671568968199375500769200359355071366505084885615274315090373082038686225279472051344638780017661777094218244917694165815365173516025276897459356215394301820274293391267922495833365783650706122566708612076997652665435474082106580523819022441617937940974457517847455200199685509259862937231449178657750893200829856114058707018361613199990016400128464143017577981384819153879173199957871123171400328248355607189196685436777139584224196060705895769515498362492226975734599878093268694252770861769659544318455975149870528843450926541342715447700871717992132221679150362341434705753012526273576833063977868531983144619349789138104012864102117731328708732016169374798126626611446365263025227219690803669120388327060687491363540471055418196047875293792828176601250434951599496063680839553455892672723786 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 17942324175298409923613227597701028446304738307859112294488571750646903552109397311881152538699140656968234123855982937288283813666960659133122589073418695250696709201003472785198574155084587839847213155646938070249038224606943620987596687191030279477501314394211190686297084458302850496745466102725053734093503223301006949234108138187369442926022910694498102669237862784287720057612825979742714657269957532773392439235248094507467998568926715754415704026319830822030625686589288666467893734340640206509081038906913521128373503397126473577594895211196711171407704376958489482187174121083406167972640948581272116436689011140809665843665359382879610713929859670945814627682627130288694763758612434311128204611432658225442095824272019857293444969028364511127493943196236021029959955265668118851884094968484929182587342752156191507080457349534847187770410990863940654018046872450141577608131306368607992972918610191694128138275633733930944944803172339650706595196723171826371703630607367398754274903267346349721950744367152263915691511671042118905644229366169069335204842699436545411517711206941906749053868075762610585566772147630293949045077967998801986780236427999922818156524345899134843603116637828275647388933800916090159473628362733571144934712348017677443152026957985530159016738591251350856464014415071927515293471858893212 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 16368889697570890564429131411460109933309129726775762732163225779823747496403940075436122583705753891614719039810757357609511285705624501514122554485639486004627554634721124874699107903295344339943017457733300022839235931606092620550569147795477968078631743807952816608533603793805534357503187482509778315640898095529521442840164622549698514345875361977092711650558495040149579338641006763472648959635476119374687246538363652286898867268937006252314825765188394347585431869562165673772846966527030641421256942906991882757146368486376479461052148986633348840223821558855011134543913678040115935229615438322232009428112795057525507555822783910122326580853553084135299293774365658116654340137418465615363356215414883001019358198110880297343650221076840176712072185248714259348521380857966820113518912868337154336156479844850127085680372039514340545568584200835123568872877315486257043266283882577976497000020631880151852743814142375888996552966391860541487099579388293017288022241469296404870442928451230869839650349283678868010586351326185007809164680424324438369664242050836230923412902979071772092969970832720154132845474366999262482720976529333925767766449017000805445876800644728097397467228806667746556152613035702727346087658124090392164902218244098203033092236379509119399165110177320280779690974330695629080814433740213327 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 238603520990631311701403360076410225227200634146240946881063901259287850720120782131934356378533921937994984207446924466449737305536995396367427258542642487761817810355627006795751816539054781067292739569937633290313267916641765716469188788411986480347655801199073515535677513854069873007199530831521350975307275644981417382057740554988186613707332500375603435759126727983138397376525387188019103835880219763648701781981793289570546394428071360335572483044555791886788749101653821566820356128758069834480193175963307449555662943073173236371919534007260932707132689618611284437249453678641794802167862405934204013772436584782715608192485729168030217807392151110121204313682222535557449245479772060050414007355099560456137122694525320688131097568129006889401766666298144390490830403651366978702882713259933222303637944732672849764406256051582753268179014186299409125152084751058917354766504542573206248953265426025748580754802656115481517788932756309159355887405877651472276624588646151667582552626966869180909368125948301953909233300218993998162280253466585970587394885856721831574418823298942786065672562326324514553331138984219347578238238004373207032533434959398138937982719096829669433377038102683013324623509073309873954791843386607271444801681869752695242858410843682156809677624876143033185504531953785307026539691177602 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 1765087111337059146979254094200286981841709504143714327519945630274014238720410808096051500998385424084890333986573257302938292702059230078516886748612638405067055338337250070563436836100854582882882985106250287331811787483677276576123696338423828877243866176352131593795246238023253493499987385025899153922318167895668683578694292963028464402060945648552102020557014131016593272598165075388162526526338307075573858495900301225512515963628049468396535790026049453211880155618480016070750835511308875588110263638435346442714448811480746378629785663905601107931168423584359659072930455736650970839391067708513880510401964074348685881683580901030756076336811951611291339456497712778880805637331083841303880920543948823563144256151254174129941146111994081084546033033593150744920405412684268154785237547999197427307647982045176263531610803230052317162265462787134801073728223563657713000976723284205673655947279039061536218341562432094263649509500650490706561256440313180641258337833870643614881662141175041475258084078195489241514096040942742260555578312030046128452492330883902717884136491493271671927087485477930258138230476454236016293013354485788506449771872662051955725328024205660147904658802462977105599111576308517469952905534806056347640336679151306210228684114400504336801949296818316421841577302200935636480672044534675 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 1392037896947597132514357361816729694975764644006341966521071116319078451931169830821277161063619904859567858974114555183866472628511145498713348665301758294259071049802768594624938384965701904163848645140351304220434904902592445652223602131747127277660916542652700067231619052623396083085405720228056683982361915306231212672749567223795148150446681230396789991845769368431852114572866838027159533690539676385893686587996210858790475869429607656008816149069813759168330006758706135356005765089984137469228789211856031409244948297254059669720029035700774627092805747899394217889370523303977898763525146057191271841289732810053146314425848894238612709299196370612444468915588010780997021679226717620545658072763458953689327363472375505637567710609902638150201511153792562811502427889413915249867520759959921486047713857645555475892968502757315648317892343976053067446924306842189037071466110540098103412862371321125020933515200510493512586855677451209400809202331395469751142874323810489711212377544220674346270827432544836014462562362622780302569889860867272224663855332457711116945125136365902122856122726242587866321443226140723030922605339888179122910367677611384736762389173978822651238476290783013505549094687886367848908243967644725245443633055660665273280590330497794068252509193384381027348462590967314710055007964971754 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 18268712197749648026877542780933932965220089128672354535985941979230669787122954100986676252860735253507099424625099895911098912788583024878164435085198872569929588048995081827172820151299688866561203490593541388005845799731577375231053656991190983014155304394698280340955137043352492108556175117737877738310368409906073649113019251644838691812301866027883583164873560296385984508632366426928889752455494654161076961040949637044750666778005381893928520570348084952423832119564555674751982518007886486875361984059236195194908333493024190725365274357490535359538242888973092926380484431899378902895792512933309659021470802396749409188298662555343114192451434152804710876236662583873553918350482019349659115465659770178752383099872673083657105087829856248625318740429230321168493221944363038812562991066578729744545753049504467204617065465582067898088463549742207125327604458614756025710625671023878911860624920511178420366139643978689988803055593325373903951322528464139975632708099322598372944691435141788004378382118149127961798774154746235553271770082722590765202971630243651303332863248415406791286176707788267429598562583884897069950458556492054723991749252344633321319746530508709768989973763652862559790338336088870513026692202553269221420956662269778159116135077372758933884790016871630610609793491993963969200236140245344 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 1047213954804294506003700120086749671279787989641680136310516772252591335904950782151427882111582423156260886035378292091096006179594111551788757417318794359228521622635295228128028402049715877189448871324306959681879684309766988742970460168660141259121969893114269451815921646063239625781344441758973825521143937045577344185043771187422969376983994707277764082468935595458174016115641592117102237846920601595601757270483433530882535259683595813406285019774189826938624102753074467386162325088662448902728776470017195681850127458333307872865157263535896757767723489991489640800911996546091323929142708274107797164338281621140459398536324777776493723289215442202657140568197061255854315240950369356227528731927431028634552998751904291121762356857680169928734185229144314553749065578648154329372924088496327630794573565543337466983289898845733755781466768962444252770975158601239690439081441005025314236687400028371853026763849619018633636140490397950106427478468836421929248157376315950201214373477111644354837585585182282020946712501303073573912728572844160665691026892125445539025158241320811094103339364043192001157559324032616572643708972230363143012701323479983443449402647446415801339140765395416444785244853569225613085115619811404506524664584774064396358362523548492005949204035917602488492818123550538281234895123054386 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 20692275068232643069856631702099612801301541155793543879697560564714750136217401517180496297907134591919929935229460792930705298875637924697854945560765074811178233363036604691859174531117348645446123977172657078757875848227570852877079032801439510179602299480877078671462732896559057339097878419196393113083935076616964228541127383572794275148972390822847114485157949742925173951060961149174941201918542618042196728708031501281545060613960582586349467447607792043655545882562180137005044473402138907859178337048914857848877382158538060423929240757798502264309016030221363997691543431740087128664640947617660299295671678844654526449518199298217992250935973542817666307008009808491026022831952457257226799073998764717403340573866989298868887908686619633960906699691317079813816594058989523235498243334608524464840936873512894546587831797758790181039879448114505773227046583129345470291380105178885620190801714889950967021887579347724217630909577462143443698082825291126063403281415530484178812855585364822552166999544146794418556856005219596651990562830386423202611659718601681979564862531924171208628005759666642685978589127187260166123792392808507543796084950686547658962802949340348747206043359466989285712769246933328910323282665161739574868539634198979723644850309199684881519733326100738001481673804067407535746400878224539 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 14103580590460338490028831749922418008150578204384935472480840609804580709242103691827982110095685556058491285731914385746182000869646048946216070194390646948246192809964869429961867796498874767998253272669625445816691493698277154530679414858927180399172479093743395397143093291657711044414485007048788209397428359724083464385025788092247498035140786094378517187194948886396214635489686711594820778694814708352563877131909090652316974860864295487351380260568316239158655183887990700785431395651509897392138960842793962020312222352459861309305550510785052825677988726649760284005792437558553945241765655113399295120371634300285611065257435257058372643666638675957251125631047977694831097297963922359938176789416489845154771594084866512970940830548558734691798152864178418895876643362575770857625826567899693402382762449836243043084676580737749048186189902795065301423816652869358313136543570927821371243384520186098876685158265220035354310894122568125717664952280183709515244954959186924508751587307471771516723052556429860954073031113033551495162699404117881805752990136730350685394099802170032050839394922870755905587207435364060545715317236491531048091404363918075844633505691404919851190352104055602712492229760993062629354196791076990986705480381199281132611149249106306972518986432418242168447429336745112542477146752928569 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 13092188022963784248303804936392736178525464833151796000625741825117919492152768873261710035021244764302801497555105764582553813185846932574185363080065792064025756001159497403434429425723127635737993531524857451221053708111462533370953623732789018574618886662707786965908572393889573162352759341171498629150683670420817038055119160958213310402884556712906484285991051886625201134457849767915169178066531362607235811238533547202137567325583856407126438565140942238246421784856414170636793946641316251339162969199646840881194539185362224170350976317022525878060256621045171446874958913891854982246001073470377457700745892146594420001396054840565831010333204165582185702456524492512340500117963996409593555861919083941568380022657544592736030841364510127969925619168740631842283342852942462351526672583902408985103775672238840577759125026875302048184811762767327200677613177287118043189250081333782554798166650616889433813259291883223529477019328978095330167479572366917881389102236525416143118049059331825005768422024298991765270833292232211778614583978000076140331673172273183351750740135786456999920444384125679253458901271987515281482076554097840437873831308094183448942791003058233411914122250240641463521939215475481135948709871531565407817339646737611884393506150290915381902211666636316958164413256768967963995118320181867 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 16793098069383825109016240884838592430282515289397048508891384500474264522918731688896264812750994727697547584244936100385357820104070979363006365743631854553040786651312095414048228752670835009369809588838203712632455750044591093133991287878864096893147077347274496872475912966175473108337735399250263892866517665442234301705660318659547489244696681473741510758015169209037375959721510003651872433711833261605623119753230883951736505722391575123498861260327779537333742237818200717880147720150348742943334645098344916298912791182506286614582817375744780201359797873979611100375912101483896726273771740925028676485122257471436319963604558769849809796815485740172419223429636023282159591041014424315480325871781911994498951809884190236377649714614972129915162261567504612244904883209711373969281633519846188278257425010392984186418976702922785972647310632711888282632882614211052845688021874093422501175860364783769253507777116518855800928857275920730401339698014505142596352830132591671920076514643804281057712986519046639447908420414531328409956857391969651290429599992034503640957108390873978564092944240819416579983246604958935456041588335282947010959888731728625262849073662554517233890509600435200979947190286845583871521135740110109324920705625935676312801756106106403285571211198834323938219187660208582162238746680764264 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 2218219850661750199095233133466814535055957403677498604283303596413316016334057121812326883016246462637979490936148116751959793580997572169877973468402200751018053040311368324553309127276367466641526202764769286807774680023782297469348452698212258590167800227157932251599215299286075024100850768880998805961470346456090301058808310050989131028546924343891743596830164669209223288045075660373633709695747740683835777935805313645160461831143402667588635648381509883674465509668976478962713857999583338969574200545689768895877595002274665367038781665243862607918000082790307379279569385731967593828595378191270670419900407699182171397678881158793540399927408635625554236814102532980975105951052436022163219176328245068431223983190864363648257850060359588503383912273680976546378759522246399914977645359506939452738485794851317000469502136699454429946698683701328238283044929470612352440168220359358603291934112869808104509077538851582291983949937371592079921741103914149294775621203247506610227938201136810939825797372531176239660035997865750095395569499451645471730707401446543225544515317739264631493329055141607184432757534523314808219308666166718715830231772555198974976335778242832745476013084705114126371233239237571457531458418507347680967508044202024226300002616650268242931600753065256379994465860491091001704411076255633 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 10933525454945626830057704837965132289859225777414653087230787661410255786100211033391995762937583093978524316848879737236849714156032110499778455364338842728671021473578280988357384092348162422371580805863095693666108440732638064632652800872656354836490045547328416548843275458709184331200185935571063957752809664770565288524719713332597177556594954094950110341152103408933309927762704795568218808806229953288328419978383888268794020975460938824785721249410474106533238982955503670260677228832959839510451236456921860894016889128812122835637120575723172615011952927468384113063777019361066915892508886012855214835802492956973759839069838088754970888017122165465279331524653981032916622994673077223289450799663871284691008094494169771741313608651562640928980190638104183408263561162501225257442736031053787252302262590517406391069467017710703644550001375984381947579249524863327000608982929200969014734471075381582677731961040697128481044276229824192273410061523020129931769692768030476063764480330489074956606618252531241386078804752488917322937034082736703086910523894749555535496164355391572187676004495061025984985084574018577167659442412135613654620437111813066217706734097346502268212716328405650233589706537414158117045968476843957978001661779510602998868675808763261872280843322419816327930704542974903194851800681571352 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 2890026858630087972892834761781907885211772112304155122669163444855770976630831326058341656809894983484073793063086380618338796390819266953714791694928761525313250338366269585095513302253818737615245298088372689137520410037944812161742029802766653029502223251964828077611482836922547881948442859444971271461276193371820004412033731817162501311350455283881470924770484630916795104843241120042705996763688226325194405037340620311762573983276229021915118812955172989913446071756546786774607536685306686669249746960419083230582692071511693732071700709051341785047246812526861613278891654730378033991290383872502820442304261095887571413521840033610473136460681369119036192593307462549456878177753246407839713357265496616475476048729433234651006124359888091463681488728411617843673228645562253288165426385019730150474744843451763836899955055706647505617733872732835431361265884599630474542323189660698823540359596069284532985440364607099658680431607561473867310947037438896108884569587590228514256038143292932631025401294693428033351021462050650090775841380845799644109274792993348051442541245193375956885408611675731103862263360648785976825778115459781824757675867711285961929049390036020370437287101584478464543853283858283851118441283637522620470358397246708180406859496449724649835281685459603579523238301667368752327864713766666 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 13606582570108938301113744061267747170605781130847184656345690312391543081990777989145962811843816920909426626660560894903059180999808207430611177223435272696786649956912609571186240482446373017515812380997895412793939805306712206818310353793179262679656136142774954167697085634112020738955675236754666431349764581085053023756859204500595899166172162179072779859851794448637162362986752119550709780018739399500464800449822006813462187016775277539895404518572247549022075501260613600970981206821406636752093721361836724874791657468940258718891394278869825920351098828563624718479129264891325691691957889078817902402644999260138460170716547041166706454827506970189326079258813413799539758424998506565958378229562972637122054612850622923478428542866671500117370662439546138382451589494580177810612781647540607115723971636252884426544898679596317204559256030365894411035565267074422681257873488228227752125674745359245012763483121926160819784398239229568837901631680617906293996754445206739555312656237328372878257373889824635423520003916438482903528035069546022227152129307247311042389722522531250449857623269396773929349390884696574763708229214328679526355776034242400575470195588344873808174054511179729489568098392693332610903784281621484396008719503186628262159175331533465464596144443101031910956756280671007742981243675365826 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 945123666448054818838200175807900982360702922162254208247885201282520151221186800970985147552274185678310282030148381666692509134015531294704822672095198692880568199346967119724245273743974859459053085527753121153284433242198486657582059876410724933638148483899537455602720716565503539707173416103686518726548361233644123045775327689467317008572989588484865611879340844826395199541486769490643064519096555160985371561460173954219510900502143334201822010909320435954797406381149230499459341187940671387879629715818612273030451747616319580634480200742233701776851965449846450399602926820454997896491254902033791073015731973149109226682206211134337467231400542936681780359801170209017367647135299808585357821990749363115658483380968873198768785021479619921187277511290842997314648676651204536056944117891947179087377201118399212203484430516804211404516187109940358916644226690559557677709501165435285025009931568994618058109485586316879019973997285921574282127839443795669645771829215670859764558670772570404735835122952082713567179314239886354677588588852050195748105554830315193406684893869655941252060205765884692293553092085556353642923875461992600247298380220024688230662248408810190554299270304711558966521683380879079521664938837769697315500206149799166127124220243487676807926725164736447844762496855147641387288986334683 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 23037525614467796427342174021484771883213396531683021595120951607285515354332354848820238595592465700762848509428299979888092752178793988831225242864131304261295514202692903261570386081943349808467567416544417065857854845444413373970364975916526046693345766481715172126443633353845606074729088812968581094084683201547699251196081388727502201570666558359800193911447547663135261220840336662799330100571329159024266864495059856046717196281586737627301558248450447636241830964150044707734939571203976557302240314379529942374746024290944642073415284304098638925772200409982693815115460527297220802206351441544842073455344907409225716611341191025791942533452628356211053923371416124568001356435439089596351168732269755304780716506666059150773645875016756187409620533805231121569252144977219981338809438654142856140713666795698337963446384761364684416831038161859923914173777989024205411051455138322665224222495143290700632223775056645120929133888198244653860683936984105618347045648226566221932606125347054020691978138648556969307807244778180612317739369030447058757304272500667704332396525017899927600050671990025127623585414303053578241264518607579890271661432498873735163640205818366038157685887661087343294423533770970926932474164874796363739941185045602472710562723934980362207764158516780861604168119935215070546452335064220463 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 13281822651131332945465928759138627167879192102238050184920911164613838345206958019428039946027913794069744890751027163497625358333438810469173698332568612778698381284405916361303325773046403487722600035810548582884169968543778900103735025306643585361868246364295130572608181517979265199256854005842020018699549668730971359134353524400082248394127955105123929502842394850092992925832768427329002260936843991246318568965734104800626157746722956815283500448886905502725823188429766776293306141564453693439211055126616684627101025270311249203166792841621876270425604900330341701239173274720699026024686209726167474772014452482243085187441313395529726135633426725279905998667491966030532178934545922307401544367824043187385723840800538561513173266796773499368784929913171877119049306133611884187805022966430611916408726734301041642441444293604111756758346320332637845434053239351522590236188565315791195424364791135854732454279135452993725305721926794205338521962479321554897618910639224004649384573206769421165020234456256360310634150867084740971120879911266220981233504206499179506586897516968523252333606591931554530589157745732919017774572592873219942650365171795837875683058511487438218395104089042067408945355290499250475422325621651107561672830311177889740066733923634294485143458510368723885622886219716590021577983281838663 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 23145202025925848925902751272072308026675336525625713445548666351623938458988510763407462103496698127522223188990715870651873273728422104780226293050988273505053813274959049469051603327710789323126827176469349112556737032444373085799935209106561522659526863174227073704397471711543375820829645659201418490831922820786124124597088020303793630292908582106775709673730216944358826521807442595795203614798837970533877572625163323044094263224514524804775976916457001486164641317099221671173247480302384571216170655159166724110752058199605260313613362809128097984670003499153856094130890565473803641203151567900203350574116073076813010065932935064883434731725227987790421684053258786751576472931417433567129664049302653237263485078738684099904355405321584678869703661078978500684289977197672631835042802094456150184167836477876627621003119029705196224294570757911560917555419337869199753189418216635903609292408227524788963920294885666494779052976913002660053395514016335309319192983409589584903209341299023022198138182400731009508020084730156994934841683333756556810722723291905531045962767707913217966156455081952483769421166882389260379702792967689160832849750371194278664439974625723692199965856784226908753258157508747936741638663111924521816481597797349793170052458587221638403041654461440634036297470476419995274447350470544087 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 2226020002990459801491564515675142798049625400204572952150237742052033764626457585783128233019753216954564053811537501088888931247385834705013299306037007636622365267675980502274682180717236712291639656597626848153801133686041010474533843071812212588520176271075125025634564423070422785846877110372277711565932346138187544492285033247132688779318062619463229591345526796482651758696776979281993207836103164760320411830754145364349325462803876625258796703701508195281634033288748634904587691413220263307243317249023288994926407030729621232364858268484711514521561784173216563176546482993452047756734086223887911800556135880609719109712730905074103695794379429845216655835879302139788731138456833490480034084745662754499576963910558970261358821993002596332046537730510369334823112731232311645842541929019269736397439838287565497111669423462288794756132570070073183218917047859251007930867396618908953552604148851216096377412462526917505368454436179219063900801952071211114062939293879752236931431664278739057960360284867931362299887561369827450037410272603424162065201068506706566025240611541064397542015935683870533234685251543134888087482648726753275230074958077831151485804043928950085126251391042442364809730725352798939931434010442612811091074100438046656978203258327572147817845511012432714055896559639354636897220491123614 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 11848828940710333458867838491882246293728477619994805913334270988514690995004259352556785302578107685164535347725091320420863864776691176292012404617628126924740687368013351175401486763485475832835706843923194298283923907610523871737256857694561658495199959535548488767829711548441934382985490983335561187455190571325025151888552993246379293334289746005705147505116476939919415680801698530020818483596136572934029670324586470040549362913778812151009868014355718061310163763604242536300732610604803849101346010578825352899854538897107277575757279375453879057998264248407284315407617649379507194621997578086380487817289070233185724035420689374885858187503889647767473417652996398407522771611008257328093984818952255343845842914933780670331677224365606786476397897047919090864919423942936689579443752865487254045703837731043446501894032919954346397779728275104933660356930415141666611397471589494282258534457154183420490652761112159974403726760034341370447988435182068081188197385023719602901036261942830599114188585923569135396707953217205917223201399203253066240544963076691972783323526360136669927632916729505490344399994494430006448881214958161813620323053393831594906773437944724432812445012321775174790433265275276466052379401371536167528928723165976350267880139072271923023022711650503681805916837050962210498681503421809342 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 1897916900186197963507868505879103192447806941159510143032587370551867466711356128104123865749770146816808868449975825967953399614939389244743478211015771011942249935219063840213347216461021484187979793870474754872393126595678530816409782171091532149246200910043626264558356420645391964878401145741095900073619005489827053554988627584271546228286018795044920665734836472436872254365861290891571857319624972436299256199265346270380982760123414466913097540144924786703130733973735226908097561668047348938369802887035673988299278764767187566770677563089492106901565429322613761120929522164968541807802768025157406581167887233853117350165845130461881951663666722698497120267703160601254829595690402511570480772377677969840887284945083920659376675429987705624499212656401691532904460118740020717691769415904705493868403659673617258044730469393566485307959028524701988569361552041205874540809837510245340659929975241580624950700406337151878355740950813639190315514960713952008694432196512551860809644426247725624345712885015300939862751088069789380117631008155090802091249862899512723530411147536150392576373019345559599380725508715595927625647654988277202926566264445169017592399161648024495324574969013276202696945633054810422414142540202203330012444960589240639807162822890489397563169690732655138400085418011590550773014696326233 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 11890754211580145280659088912264190639890917493403500338500180737072926047117724954141811814194751767549043532175280223379444916413654347124880216055718210018025612049310909779593590734289516561069762497903185170596634553132261779538423453509481862908878445104596992117281220467385878364473049852051794155253280694890385968410725452935400269991321219137044344489952417972777284499048962508500019504861014257926289925757491226774387045424976240742213944391102054575685446694283491265535148084666259143836984682937314581685606202406724701421854759164430969983114547984434814033756702953501654550258022234096034678129500979562923804683972441284524794397906445600376456513307162091074807302880224760557886661711466019506508028349401767873181220211384142270387572936846827927342865398240480728873869631092529752092689177284256580235689743829365552119037694620732057291169164791959142882695646421097664906187064769348968627655662219543969293789490829357991123198181169741022592488953362319865615889259719828444593582191814623220515438385331464747816790383457103342064271338177044474589928805986319085132200363776089034767989315695501115305602616343583408641936471186652715591123976079405523757229571633088883187984759924120612526875293666922974697790648232095949866361009905713205851219172222480924516509972696584694801831781063256315 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 24832808905638494893983238231175348779256106761115108684203759105194905164342305440831809868718789360676216495255016813839844016531718530299673743559647134207467397051351728732251987121862334931441643684345094599050863154198477776498351031895926137029528187889329479801232231993374865061131298791286116930822320277235355309521486799438642529786158376763551812595338749907794200041815825533156764001030125578803535331900394115321968847981098290153754698751082175176065175669547034260975855564808051571985563688408516680452952581845688587655189861479637896745953903555351329585084389556390147835648663182597799011001978998200658249486808453162866049923403787623109059259755371778219912615201712064755331819264349545194992811394265689458986245197452784095917452387295846486455836108514349445990745839606293493838764587847357255539873291891999435147431501551832267158598533917988509571450486977494069120770073843672607344769492258913713197215051920550350949846267972877321081233266012845328181912384324200148729270809577445752096687003155106428055290559462717531703080740519398964698762585401401558960204592052813022638260067823097999748979760307763942086751791769464382041977510107194601538084124084444221545985601267624099281732253204836307916619802629113600637536389455771243403142729067274152555975607141320115250257820764943039 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 23921221495650905321411845181450654910877609958013745297099429718802589776213495920424671855675400446543119310374280789502078196793620575215983584085604022309673072047396167999489427987095842597680525488871352415208828194169532005316375453147744467816256384045267004869713387199422490688031451751217528057446395121344877857792353761363079784063893426873016678933232548199418477261568188003802382759667303257653687420212104175789944225137167071266291873623087048173485304222783909666004190301593317955921455996612263365927311287905876709310853766303865963621194473200143099314512486102275650716560659131024321167345465255055471385607527211713405177900836349511444677826533005711477097723434814410534076003711305813973701985270639231764410396518296803447520608389641515038183354351362086390100879784728399984294375405375534943225403889184281408374734319706706877117326834544768726118219015508980372745737117014923322559097445423957019886295082690321723367084507791459331482552739646341082124990540116335758364869964646239207199556906683539292795658735678038483438342850933373110565490276095159183521540290608704267501227526477903728226332721564880647115073196483286625116564350975418868750483213656463259113990018924901428824543871584180432459006482376144129989856225140089592245945656851380580086346169394778742559846186230122687 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 20671677185384972534416339119787393327841184001703538196328793308838563602111251800061419183867723751346392139822965236946892184274753592311236741040408028499185413984085580478657570580032410618094596223820794597586069483641331582514830799148666245316597046485626254468450652353261923297483696352023030239287490587770657214210382170095308834147276797306120619843624457775303669872346272727010999405286492988547342055460512023124102577601183601494072386185212917424123971011609314201174707647709681642799575554794901014975257909123715471871411948802225961537752392574418795555881909866596751959307151218027984865697604373956435025524710434712022353978119206386426423099104357825253638678413926258120208377819402632816915325888817998312379001600839272937257768308687347328568738644830906021919389702123597654533762830559694437204772913996692340216583632681529914606372896316112017570657065414472027185394622493168880854583758258539977580243018101668099837183626291817117787021924157129215650419446109218893847526967960056176883834534781001515833119960233746786308954844096384502782866974029787407518891930905765913804288412136637869244955946961671426190957407529779320603938688995746616679948418930325110102622885243305398712955024937668516354838590312516320098500481589027982540738812887364958222005392516548119697131720862590132 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 19411704004395503323804241161331165862391759959869154360027877559450232898240003878017471559196526765808668125039558044537125947586269720573123593757937231093589840959874647584295612952129911571267801127645934357715280645045769720433150667773137247187411055040101533785988375988808949151040889524995003314357769584563735731027939331483033229871624855203439553491395241012688459935429194938331673269933993628560660471015693472968101714744041939242508971467928208952052253375449602546523950200486962627563098307661250011764381588394102946738474814073010709695057219212680602869026254413473404877570933383954594986921976017686896726046221446199152530920165852519285857805297810109474681184467605976740826441319901418865259748551409592490079364726512209033601279026240506179936051890586845339749030611593197505460500601358989844534792779843482605562944709041437332774455023728849687190574450889641360772767766720100622642847201012553013784493611677439848827979570862003897905328253529976098351620619453474716297330465680281840111777390966813414899411018830319574030914146245569457021238180518423471004370650595917076682683860374664995160368971655111452928079845319039613603134412923592694207958228887955071719058406345073050148262427793158887087599785340209499101920099555921969327173391197667052913575527758768859356384795843998986 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 23421756052428080387291516633129257301479383391138305568361934847409404450425462591610000806819411236491232437963857387423309580464157264719581674730801190404459560057939183753478267771255526531831585435411936676752455077240920439238852635526057268186128208772918199041664768426573938264156403726353820332318431948414119135627589331313058644159098476488855011928329232259749427152460310980099094714893946049762349367592453120375315411817955627970943727096754162363541841014235894911203662315206788828328060839216448467794229566165106344963233339402226300512860242364696920065387286780197495599711221532235628635062915906922453871778126215536256912383683769364177689098839282049402168335879761621338537634502228279256194193550384963714817973350708629871177669941169577438511673974439254663666875654469351787716205581874768111174028047511743704318898012214176310065221633162026286471714721606410438453115238707189767440590171337739386740917129112187901168542605531061888562963227111688009346025900409715025503197220964340826011011598331152849483044782232692164346503117886798646015571398871206013304677314830792724361585307016361040933460011362049408951344443249015319052524076896033196199119265063538730093680654438365016798026596708145259383373776095031557437902166390801761015867225167899616635768818330976392567740558531289672 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 3538518827688679538116062002283857896009274124980017068767644458114809413713643856907454753009061640495373590490805250270766026611988247455445405272763748873116685246229588123820416862039097635813495530684404723913859403430046101270504771074016134813463138547528028018336920542980090337676740546511518751606138646091864509228480091180194932740640247531483636988772379136615339283291430950363544803592152112725047332909983427748317015791772166319048077650282066162013086878549572783912900016383501946639412688153867108298720721604130661686580135724476146691035204598492078557136262517306389304119463611720737085784425497863460726102866366609565553255353013562970557708308019560117550580744491872318777260834397491307154576741864293183147726929986753541065381053950022283667571230164620511406767937389083981723590355657628953398391840007142452758904937304438840686485038375485872637424811417846833479811208133071665894642996325403541896178834573562259442435998831692919737099597510196298551712472630494973959681616087771023002578888405648156997969103003816334776604674107485049873500804210244413778568082162152580357737567419053906917192167856555708971080654235457048931614558138856943698685009027862901427107819352492145599519723850354094562148197607281951177482902208549806064617421610083265859800458625149530715175849369786085 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 10503998931634117194394907002084729339805788904940254350391331326492760038610552729201077113214942300013273240011263647344434418451181777584709266924351036486997005289785681890794244158669581646664884131121438422728430717465693858748650337025982364466911063083606087829106822689377452767299556951993239522283267332291197421751183256670430299615641147769820908221081501523094225631724726978801968960234437521409524516912671772323779794388242892628104236502626073461733887971055673452703022762297446228320484571077473525459570411709627713999676523550423706854865114549472386742552564037288230042857490511047892636186080640964305994767931064387001804212327534248622737339455915670174408266356655171704794212082222303302269178556739073150952612348873156868140553172261202756276531141384028891459782029100776729342966144483650208087954027702095155711866552255158388659604029424826920785627577805300688400786882868427260051469824087526039749974917097114264459080489960392871186418283402989998669916623144512028781534656347306327380674405460249984497872968785891978041536330337640802638212783031203796511977239710841187577614588791921647181915473069103621404217279873107214388560034409570846424106033773784547136859904207174316892348612901014002290479349829980331572126912729374881470679653778953166450127688708858898116999263236727494 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 4431138483898710762499069593163201258418650902845207544407340112979130601393138414522504061541982592645402789733046089663553685804213514098391499375077647855097619821822521525192797685313198579684716001716912855078040736070415213293246309251618366957111682474167328525773769916681572911635816093904731599711961217469283659767665288561906615279033883499149985804706147011430024800267204836296509369522582274195007048162238735370547564908842157360825919447116121201279415336476159156501711891765341751005610978069825516586395220967934413371557818924845599417297237223200087863960881265034209009541484539623417975091559950059522276967051059647853765175570844564436078800108855970288644516033750558014474260576732143629515078346560925018391096326159976122743328686503852696196685033833471964105593002848149639588436498559125317505540239950106543323906540625114171304252928976286124911693395742867797687399612029245598325196384707131983284080800975762709973916516946238165424778120731422586253228191814199013891218647266010065474658362336300118124103181704985602143812138915321568436444042688130337826546199443229249932484630387046314235891192418001473960811817989505584000760509394887061789764709158733547841998026828851610966058861058414198164344285681130600649816410410043448117439269919479088423904967791382582604041756201148441 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 16587007193511436335511006348873141606860953677601091994175982264917310142895410647620228418307759344526857470988813943294821152185103571806731769342576371923502546393159745482521328486859610901669663300719618246409848523922136615748568920129447236093357074478890054932568414688211583429085262068928419050693924750732871197836190993408851649770928264433339219230367029244528981650992030888095662814556174165333293072146441962263834545609345034883946212986430092399488055363241013594575415968650136347534774695253826650264025684791781293022307056890056727974577591905343742566462303968420797085921136622376399014860255472286895020798869858083782260120397270283042023576431388810591234951685555101752472616123829056178616076705803078853965216786081699713593913807426990563312391278108416821103853036534471062142017987733248186634003319167175505234444731196766933619895506844265370538877851684098327142199083587213772130421031794639069838390108831467370861390510554458205022625832700427407083757318638277811439732668148138142492502548107015677870836998289041072948354875617322199171681513345388301857337041355350791820280316527868457120333584062666241627616078254244946523717863667984267283237216847755765045533788992508943907884356543869271808005699980274993396034730846255212052279251569028217056967568985494549373590278661593348 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 21751245036123944408882822711463951260119948006379521817284944039743556729554862456187528911245861845442747184224610231750979997472937498003614329798328609906289899019345947987517497023075850841961440082274651866161041418645914469234908691761914631259531301513242979079966725656080374319570720114445801749410231717482008558334066531854610379149126437757978183979189738053652244244346984762354713821306014152554133689612220061615988354802869239177123398479840446867649482526772402601930013247632500869168140287784888869741651733891373552207717829875615966678802857197849576798757345952086310864752755170300722716371551201092391581180682448948384740469903972388980364967875069910786172693716884112878813361515851683848679622921252663911722863782539731506745828180876214144332756817782602130479697898413814984483722754870064034855905113518667213546625883064662351694002573300892853319623682578871634418963009946252951422065600999523517303527968232465020890355420218504761174006000189825177597654295052624048870918084543511537312273217111482527362099971044996197151847392581524945869167051205409553801069485910881191059945206599960281947405657216197125961824361924960113543498048554698551375453989686572680921364225048555983298310681713199690571345869667258355028363200407409568318451279570944197204548452007259164487476100644139797 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 275295561364071883428951223324972772874361046375823260767293073148650826645806366201244845807869573889265626116890411305552748848234976528079934385408181559592244914650351911909358718523610509574032778584136225495847538330756936040697834319535365586820370249409795373994445035155087901740572206487326857645504538469619944742923333838041191699292692294062259173835678490865223406822245884814162299944426696102327886354056620494181051473321735195124636829643676896622034472218399513689712307996278731761274463676125999766268379387572245746425847545921278828411340393034579199026152239318274763856432448656155936982499587431086357400893566210323069827976924860344631287363419191070734563630994247941476823502105115500446252029890821034077396971870439204256588209525893567333451029340482695862427845423631387655323850918179708825195898750032146420864782339520762754886069838466004494374782658993578551191268746146324233914076188945882581026494023499698763667741867367152996809331696209030457812438692150515372908239669116027621855452606509952112803857738462832902464147785608462868886507039181824850041140023921324682297474236080784829747316500260120856092765020317921190267012142374984948484375268306341428950352283812656876230254409491803213238550958609635399713562358431800501154334965313916351709412946327134902984154874284131 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 11977571943843090939302849916315792941256294284942332423583568299948758007809013006248327550406923168560588088701696698243665596814837617292343320642253687689318129063591121414308074600651631791249652893644144424523642066517654836415492675270019730431626901508563697145430664317683893355164836773271540960534762927068709432346201726004517435322807920332736879429399983802715611969535924908456271160371143025572131046684126146562951822796583804446621413306425815752555219993273389785862566249662624155450646354748382517332703482030569754838995840456637591236757879479402358183657055171852038245727170001585752887335641668633532916112809586664624646026847347217006027900159513363751763900638181575275383275689053457654257872035330751446989065820087668496415479676150295265990225474161953896578505892147850931320153817219055025327091783469116707224297456812804336753936074265669631866072008586886553903650451133760937094331416378310803517305548512844937213751623126648088017977463377289677686275457440706816118205910882702894604343458402272107213375643537687414158986553552901492097608846973520684739506616827851952642281508391564467554327907360511126657492325237392627546748534931551711884904927915862960444725839413133751609115207640209684617541602854202646003803591667377606854694276597240932425424336334253823445415394139897202 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 24510125098856061529619527539622164560047773077942170322820860481597335636393436199566686342976065094005339220075114113276124930520201311381050573713713298413530719785689173594432330652436895722980000535380595409279515953026846568451416416601391411426253912416176159847403168846161110427905147293008181681952064230178101749223884925548570505621123481338919891914589115218077984243983191580541362213886276780443323690307459222290548646698851071265135837274736178460373246812705991786427126417254893925319420994489957726437249089923533778895978631256344929936574644778679472482053689104280615092227745864441588839392411998547680459960443887517712202380042485982838092595951679452502224962072242011164964963957991099663464490042687922992386694382548242076363559132640809028899028161899118966705092405079997834830841750070117848542536458150525448439394244477223217131900357765944015700183291656270969700314168961550792993663732684369843566875510766214840699263385674683906503814347567332058307663503633470924663402085833583378833266022470820780349562467632508946326868289681726603265684100830497095846760408856486949555048082232908006332308556669717255683524060794830984547907011199722635188010558327969591856389390137443705945867072613503757735174540733647001547393344736096540937129774415441613359844255668771409030633831858799909 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 14705758561958660896342592001971993377808096952608298168365803382439164149575053136373691574357712989165165519595032279881527795539835483950412141357108482475497503512120042829718726036289480774417145844250134917737741345240602569216255685134839948312596533578066371243397675697164181930156980641528763180462126906504598693556536906693865745306259187845927078236052826441164907545211358880216003442293340067453487236989709309712053380677584388494051291983343379249449512752871404670905500975899288611206401287072352744829881846145955736414999588988467346477553738588953607975529556488055573524824272706097874102168606641477948187360320409929567610743420581513369368611074238764434970128773625151809313365005165085717026664498598860122557634072254941883476288266976308695892946806060400356414395505202167469961169381925346415169472358124501687184571616762818107456423612788302720132096008550598140057473368402189686431955479133017215034570318536020232333667051450249156718802322640997165056821213832801180653200587256746229263994984250951150129439603914163841503259986234191444451122604778719749934676321882086614939315945228151043180350504207187814274819939106630185711999356146793819110791920669978581729363213757930694919573195192795272461369694274203170625592150616449621040134303102598638046319994297788099232410171992979114 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 617674677723905844354409482229568349539407629361460428412630187735985530783900188998274308221388500571166287717912065596315404653997757876091443697671843821615148176069441584240986559137442682355949358774370153897589289168816183470704787647581605650511389883288800194939032146913202779472329435458688837833035325483062207920933823474559606920476255969558977554415810151795890638782420474501101537353826512292924091286403683165869583712972318670977108588885573466126311948148738021662566816687014332825583127446495402218109218339422644720969148283878818966725253825524975387441190033556111642632426144581730190742897709625329219008136060313713608367243143694143914129632637553438194998748155176273720425354842415855089708303301438623587562011746498772083163699768529142922952247137569641834303987526237892531193566810493569814741325258610160975112469287305147630062092460255104752126245257393148094351549896499898044714661531778478228862954629124882750087579164360545759507548619788429564563769277869417444894906541239901421658143322154240680759918757611260568898779938838826639179117337975914088274366173071771315370386697403029314684911964857020091857774763332850105800695225336867255825549566221777842599654311057271851282415549112421122204672902646524567443764930295572313129504813463783041416501894365056146400224256510907 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 5735660049139539685774936029988275013629323853329275645459989400775594745919098001218276072943034671114193724442807785568361340899893568522844921237671156693138213122864849620191616281835462697273881341764880667831007516730731072266249108935290530680640314960645291420103928493428847818897987542734534024555598422560258137563623802002942428127036247701053132226382563643568859131569576155450192148963683696077169013825400410286981210930452866623145874065126251007764176648769950354116618529005647268168716753357894345148208930696539731686136511823671454026965134611491680345329664186861269146951702943248907401753430316007390780024023645184798621172470161242364161302905839855677292394093041918607454992938014105206217499467033874975813384181076314530146208826644053017884278229980979662712800575130934288218798254254120070403185884216558280103072234373087369853017001045063419688085050444484410994136809410583379119296201457121029665580283702211340242988642029039783480582703852294384612516301082176366435090317385032097407475183564808526910289701326497876955787836448575775053226860660967008322692286998337024770165168561528605868973169420437610632142990604684161134007898349046927204436258449420592773457478744509817286403769432215744291729342129359726173654033647888694154648895197250462486010213931576605126115517267193692 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 1332133662806754176792598917174231711189830144848464167565874322144998803474825139086205429230170143895744501712171291867354659658182193067681796140280049978665951394546749109121517814940856549811468583204410464591529237426552451659440993861848140140457982779840231770018378162930856040916346836445910571391937656772139629058955648243062643032044239455863425782614821673246023777607741271074890410775196126083972421780514831478578214607890474366323573591818740268874291950433218304904988955134498028500524581140661130337530081307214695211937910576308106560385406993643682161899855749914081176988175967952346274761332055562571167140807846316984924594372287999424712213408905477567325634106340080968883067501051928957058128198587648316268126441270378777917958175012207732403741007576194333232602208121301388330443024068284386040941982016284891600592732312814774405267628115355677687288366208003866482525578335091430925751687020310478281499948942500212043655536887407920076475090767248748164929619562737025149764583764198251462974801234381819209441441593096784857979671245676323367949329220279308710787443756280260559846224852180040178537246144668102073149924609080860152763062878701979829679453799092798794084291147441783699946138308855236236844185804658485055798662233751319233575778242502957276742151825120835937750728464334728 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 791400819865874091355661927830217576642207037979441192170437947703162157978328501390904543595183828230856720718926666156252846229532256605596368596864072881752817323268366838759112628471734828861634361860818025327687880724763694730864983659241685706060179578963496685030837446177926649149647822786184085971814114812168780079697067250485464819188759178580131023257801341283909724799744493432274863012513221463439129034638105503594374382199336778731324025719485413424458235126695161584128595506381819542814362235631559070530296466547485707410322262706726490727293033299536611022104445043095412220912845051345981006067897141170008899195831249271378369734915193028026256121351571299877652935922654006224524389358412564536761068486558461518019419534286391346420380771154137232320778989465223430545369736278779041368442701175344874870417838811361918691082615110835404920053250989069915686625355532484242981627270011559928398982267631016751746904780507356559996709195307023256783475826529274183258042212578248542735696537684875287077213518021448374160184006319057832271288378808025406567242550007864677950605364971779459379315556288222988954944388855868838212853250536620204901961723358807331693260487571328074177941897257520284795710866831673946971150145288146466454021334291602323358088871567790648335628874225908223683683366582605 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 4667676471663860674106418462235347328818386032181597772911036602630555582209222977089622727437870731090049785928068077805172216951005211082534001599133526475687952043901049766878577604945349776120606120330951731063213488692032863006813258146379781398182961181002767324101517683923197294054513198512114654097855783126740216401256814032574323588664844205713912056822688924522258375497317115333436738005754072081165437748589505935258575326313151384923847730189473543780798553018902854703862732223628773636879580934110602493819875170174574994482943375404751177888318639667848365081624920621535153988302378852290522641715836653819520705461177723383742656764449251636157197412462317644376017100849971605637605933383809969983367266401517779833147427084759456531070749086809570694715743501130241399819497331185328635663347285043558856085160622587954008458322138640925912253675391426841535430782877542254785698807211935377549319079993836990813073649774210797649031481627983493082339634263466790667648742151043118391467404015094369525475126261781226621341886014971369216306599435718014717819395281807208789921586169656551145684626328520795588261549528002432177210039156095521342063525302919483093080895826123228771012460339918189355606474648623116679144046937115406220352696960020736671311465798752922424040997198091378475101259165799767 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 16619236971571573202022938188618475656250754741696221341885389283197315692047648681690977590075119659067038092418409727858076553736164027945796351331932821257103961667971807556953593415413818282961220487578917949055747781967515667636631730941469896782628832196613552063454070931809387865689177672767280048259380206569934257928647904379532600646672199645136523656441467733085115922709659980107391163158566210394607312447726513276381942198631695866641300869764107358241982277852619587089295400098923599509592070610118841209699454159969305201944654383995838492630165088783357951480014979186186728124033949641884133278738758402220240696068076061618553689529761726114158725415497601068525089647761089803382048247247924489345421024751142635984096826343994696281952906871437570579071028147126819047660887648544501850004412809059857750577034740487154329799194660941285453775494027947773045545581175169635714348185704329768865770461995065375462928396893475649630169060181830462930608504097757425910412348680421273683976188486727866188549044926274328247185900824899018672468455640790804621220429518818440696911800209375787968667620989012663866884359165733806540518404803305839109294081321072840282602288384333087090072200572047772404477141158010422136596970986910394092537382566469550784605330028876861865046178443547439368774863041365386 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 920966383218487788282021643910916660707760221657912632130120384690800594582139983015483036473810842076162088236184807636231706152581611239885880678598111343646159120529595492828916026922413830744770602855881418553737016904783423224830243988709151333897058794559302865929376557434034534505181276961211483199334778357199384313212718368449250145558653551029574075407788563035922291522123684773410783552536810661720324271611679358675053131745287660279877312591042913004854465498960616781217263488154124179996517825509269093693057213554892018731890915333866594613630186405777366522367561483202450027143269566302663592785156556397810796063945256053409359392011465353472150774791241434230747435118071446403163887158362381122195236376041850285292472147955795358037435618886812136773732350237967181006395609774571256512986914755334302252257346915944932276499261460190756513611081738399567686889098365861618723060640020194055454575404577003437938137651851128492765857689480004867685609243555326247571817179240833428487113567263949525903960794134572681054045958579336909038188557749981790334947731785360436080444426531379826119176904533677605993294840493076675365030499212750433529984985902798542027582571016878288053736890436646789184822687546066155269069958263349126254578458276561888265498348789508568872965960699617411717360724620201 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 25101735487113968854712959143763117665803170742133460095190979286951397094981436660641139725121153222697198183838758489633222974419244405113624042781199456024871507850964861654525974324260732879868116572854535040665101982706232977111040961955155562303014235336622222176862946678838970535988672259600136712110088856702667010436761292126189782520360779415271857580907392466273280456617771242962442544245358770382593128453929567892998296090495393968931763976214549037727334779135217285607320710219642978550667318072885517633680540888150560051861692979322450965974441291968591170792682215243609515894093516054193540094691250095037375298390844954962422156178130803621271691333621184685571073985720036206312255102154038915694914045517084995584659919183602801867490215437201052274566729740056791384498670411068183361221348432948022206149409945153246645376754502557910850001755204244714036638258665516082376595953927123839651106930502327895153932125373181770776947183852960580291963078802009727580587940143010113567569356897691523654055735595468001882312054558726201005187571684738609575769651086748824192863420586666799587171317409009737682327831074317141294749422876597284234483891021907728029092014588579090074249957288247587616557511914596412365498094126983310322804443313089388721568372176240436743925780583483440826971108239288372 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 9678173782253616075425269040612064174956151775020968110535867382801092634630336757156357932054962078943031737832317549361791884480299012027194248114347643947178456644998221320788822742997863076510230122610726081752465370431109002218518161228753292728409792092606630744924768445496995639428599321859972339849417663520676949346259766037686710647296479718408864088334189586918838580118682524663873580463379021500243276446867082832864076439692246819205783667329503965761028178160290692293905910791924723225432397411102298881583232354648810133742520446509875450892813784503668876788897208720825080996361440122315186964061184831009755778522736892760654586315281155727436329288526336865804338009745830565160025403021851875134126815994279065524133801074083630578096222110191039878532354009348092501454772605476653881749251009408123356077270756617806215633285788115339454733212592953470595176230001850509781660619914032844933247975966390267779200092725465713107442014395178504429469808842550408204156975151227516622669355731970545727054496904963455073372633355477364333973908276675936489577465327739632763390506407677938092907957294060897082852224903556782128669507083727293021668065223532273250577796637516840584838700458709702712679808418972353343295143464626866799135313532045334377001799397057798869916232161227280436717562332725078 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 20799599150438569597967522872619727037795234478137513816909315686000995197951128442952320490583146820549467504973759607642476870922885967211042948308822921398881306213648862273723666327178211083132266819733462832201942859101452497618835656031156143618936784679197754279896107203227316662865698711038936273822383065985301127847204166795377283501873409189469084912028565327908661438308794523359584036375102934880381879528565506175872249801964369252154768229668878706630515662167506765724049633292804650454508356903594739495855738398247411906930474474687950597378130641740118082238699474631048607949226563002560145367690484540935708923135904851512098119010412252082708117016955794871661383441343272427020011821214379200124012315465530323715219040235463404093001220246898867355155817543061623115841912823734674023531769651688069515944265230255250507343838049791535638861148518059856370659598674418102344318550815076366491846793779787703896154142011101637812440435620904768966828951591529563029536515039820423406282909954134764637188576283027290686203261694206470465920743743555013690961817709897317355903607887217658621431152865190875102447801944728425580307819078566265021748173230359934737533467636655555822026106111199545310392586196118615602441931921747838977723824405096283617785228006435083874024784698432955056482723427979037 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 21883852557956392138606296412797470958658481209678140743469138456016942469797733003030841246976535416740596734983970695026002019902541271921901993119030045496562380424552284381690533003941952103427467001096262629762844105272341267280621883632910324475961915703873889005845948676035705852708490473385745026793291235687970837878789776882834126980896905460447089083698999335648820859617335756423596751751823266238392188799248345835436607943190690574539006490905194300623440354512918105415543566336469617767573587947524648618740443786686136216256773283288242617055614701843290781218331893532604438833686864040492225425518085056155949522644174825507648437221489432454012010369011626972947449562602075867505957916748822197777130183142875977940230978945634750401670067646523453823187692367866515118411506266616206547957957043160946374107136589072819539531641462525991808252087617958843339387884082755422459947356626575981870926066924628374724379014552150641513554174792605271140741067126644220924012728600577954156751411192751698098373102303585256477585220401516778994679891505589360577407932153797520526959236231404416218578488364370120699440776978031864409005860285444593021293293890601447598918112453329375569501795281833827518008696260640802719750804146202119336345695376710606711338118114600914345003267640241332469540017829793853 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 11985131666278475352129509480804090468904737079408649270619443402270605255660908324020094759100447262216695860602321076917981420739028225135483687326367440344089069939758280164260850102297137262563405327390571286559232123422433212294189776656961751526137415501374986824645240376320891081437646950320729346747467829760003938271116903460342425030300312594775173274546081406723192731307228374059183914683990414868901012777669525276023089167104480225356689709334446543843559872460492881721519836677422015226336627200101017511992247075903411275381509405866819499091377368917368915562511385512797540072776823212036237343067518234050494718973244951957780175621252904947243008345753133764472394938666828040276802625626581754248397055930840223712867703492427383353897150128624738602982744400306031021161358575396513153032578245283526748897022737950864928272750977182614621295648539934983791780090288446550953702595517120899357226997282022469999245908035626069554842789212530717912206419887901290472036004501753563610811852690784947807390114736028002763045813608210350746108819500539687765447335593439062013642896244618359273963376035060760893223006266879628117654104111888116606686872110507422537179790651806482849963241846031769373809012522657887622844158025074839624122459784853218922653223838012994541022790829257843863241523883839265 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 23112499624271286671014355942437274874270290410453918630031571257358885366429124206594185747197929753839582930073092393032700574384402395227656148807001530792662682577208182862683381627829153024594425201841509369762772865277199642649288739504384876977310518464286859442700607230700948622542772127723468561376103055858616613162918022337929450232387135448654396517424152991072979021045874064105833630503466755198887602601633161034409346553741902592585470763935717045427720441833155793791960196222820818273715350229115965382192374432768445753161536416382853889538119391316899717753115611102374185274677986143282139662994867755612900513996981086569827819845597387801123298832878722239361694395813795697918544009037308834424714664888419510341348617384976743707881755914270823058626759580364775662741327304436119395748184946887027662540497450161211235293429049505676963910436279384200765244860244129290193155744739197141590094446556848060684388822974501562705394531666670095384594278863710741562192193079624336243424316734941584358391559976702344352451407462583432499218947744871194092162692390912919295609299994295903159583702241038005750907373995550160984173780702889165226053926860669290038763521695041629955988281436929975174556765944649550104773789493467054020123571306843053036585989428669216564487265062819233842515728064564979 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 5281717114151692476773185597474721547932188515541453432289927864024899244256645471510662669350312806420031680910921891573073461408456855330410851808539289369590827247595449457325852410313053392269196369864817508218120196868746104965016910769350495321841728761841168074915346339607070987930289319601438894340094313562108738126054187133488251495283777696731100310890062703700001824246170628376981328731059946826644973946918816721781795622579581612504549310548942209688921898999280333979700696721543308705968866673482492803674389905570853168026253748016221366944154926398474943131646888484203225057934388326328743020475818596066198391152188876714742380560341005828657805920256420423783661654985259397610106139070800327539100506455148140696899258680439768027656503601198877964931113115201601869166615448917301339919032103980507989754473019177106666721849598298973034578369957285214830164522189210113978037913885359437856561562849595402679646484932522773045508101614240980325249362775591441147466359809301834783260243591524621484991713245108177835243246172414167520402230064986380543394039795564649590787995205542873426877662306253673211310647390020828441654384525120418826717385853015695814574810329399230019170179116679615107599834096928121293948439977143348575323733273435842626233333928581029598488892234106511638271631583830464 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 19738493781589928976373292590816565060311915615479110168552648738376776981143601338565484085166988241003596817167424142893453288226346874837758965406322919375516339599501237997419995990370648407901324661891096949586818394426710640955398851615974980163903490718497528502919433345349663141930003095428604550130569414825806647450864696317489666589340919795021757047916334342077748187972062794732235811563250608631723064774820239311616396710590535639122982182993375134614759327457179347596818004535577793511876955759134953659814964875431120896802533416068521622618391069081562698129018053005520712069962328860340224147217961602742569263586488920075198824856019116249498894263679844393445321121541914769344116121642351756649338776708851864278387039405102184588875632543617948638025586219524011083218514851613710460348775544106861792732006724091160096245391802039608835198947356819495001878464307156507700236005361312676770252150842631277925802990426251650188301604793495798712026157355354149258205573226957667870112905966053372399836364051032136856780172449169002743641413799349000717870182610083312842782099359814946729182321275845397378737812770562847539266664959805320734372848360806243592461954289994951804174116394253026664494811242365670228045467624268546295522589457106594097578290142596361272460883731836881868391477660099209 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 22956244530693095867787613315041022392860335131694915192657638367490453148803778021644063884598852036518199989881249063973392648694636103748604802325918822938380726864490894194583797564387134260645756279023651279434819537782524584226740823082121321396818139120649550972960290074348552413325727778858216322922361435030815079840337451149901871350427441931947132156140127368000997266030364500484376886320848483085905460084213673456612257257673908950728573984618096860131461210215669296133133231884893329595825546173833186132898142266728804294113516351484159021696767109589031856380349826285423703760358011446824123985292927737433111089553388286928829194436008568413950317067313272540709909052156517460209744353054429602697320398613005414907112304373600231011812104311965119680587286870577005511345902047968886521918156202093988615247151624373419729682711922658833129687074686445137658932014942244696926225534916645349123511031858041802092991968775354028394286326306459750174746120131019862598811188515095664484010832443856578246038099515629023890982475639534084134032772481628427272327938534818464698720951726718332439207004134671959534269773938238472490180073928668920245204050427612192526188588516988957343628370672482185590963163425854809694116796622118747958339586006310913839067390944995510395618520148039095442492475415907248 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 11221839275380140916578945158864197198959006034783443035151851251249690095696074760056104002668999943528717686967210342971298583212733134320667535874570627252003186854282823906891885861803891639044808201972948407941880233282917203574784083246003362413952805567648954059048089180905708935717015652444492434121198583194476231609209912088244462596915903771421967303407366870925360668361504964261501141069059125776501449861831620640593625588468885792407167705588982583299454960598681202617492588295167883934251946061099047766586502302513049254547175508237765651718077612078268098197389762526835247241982289412450228809491977786007300161684754226837391261794418165327431330557187208449395272760063596165826309225723033177186622570659681968372015147111724126645181393943227681621996857850327895627224800414647807029159666129376916674436148766330076747006245679331487684412779620520705777692974371487549794101223745808330625392683577138358386407214315048343600424828318789260441002104237969614112339931727977998793386817744132207405525852048767617864049151327142818831245226449333689685434434804146371364420489002252434335297463150748444118156346108089559676772393675667915096417324921523935201133960251033841397445244758730169873506672668313680827894065792306177296986495095677341936458852395870896958151231923453586075686916474238568 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 8460090575853970322871994996282184454839836129397950552973868859443421331173765467479235937823706406896291569420443934101088076936946585282296493707423113003399404018603143281544947234066860933045593691119227221409072229323297151461237371477807429988912010367787625475869834684801607333817835850217252631535081388379462865948305254672123705358156537451541799966461550377193657749962893390105831256329071979708278038577129056228063234679855322606789360145912258649322410450947109226768110662945160035985036528038010389284292166965718665880955227984715857796266119355488212401892374608802245053898910379835614304016197049513386624344810307808196674493912533276075196340998796249531332636779392142139566632055282442595994852309513329218563754434691394421312435506515234627088124065559111792612579558165277879293196734983710813556980042034787523984505142222138192932887038118181984132643770815156769493253714220371692273071750401941126640446604570060910563346286789712368974328543400546505137739875318855594901881526697380834872375074515154135828257550021827115648625681266878682304347824692423101539914696880577097378490120688502270019408016551684255033661449812959304912925791956982918469246742750456225349166443989693516062282044202395125296420332739735121031654536339015270521015640863076369266383704222368636153937302585873349 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 11550939104766100338613953966030059671248663508857743584297614440680356872942787990239064989103258578546539071316882413306378274133197002397636467125716813499482257536611875514835826193055873051236493863239944845178284024228949665118404359077054127248763332708261512021973843219033450520247983508790379404290996883166825613598833919767371811130486130219631383271246759206186100608420764347303326323962264399561756421271187619238445751281622103051174771526201466557969907679644595675661066830149996359539949388165069881030740749776250760500241485689552629056680926782008394642635526266677513959466070900173847685437959975680247592812841438017760366543946216860881764364577432972801565936057975877888463280859908095844128071184920359784643058003183511183043170364213469164355625036201083471274186729293230974268866032636046556197945091154756789352967089216598520257825520882834823315032686752323514339017440425082106050873207518426887852830888294594378886904390334023849000117972482382712967282519880908452914432645092730440926786777490138608606956113501603469985668788771617754516527285251372695529019542411556209648774677049764300559228026195478752447835585001319048914853379012004508542245679578612866304958124195163782004229822401273229103710800671514860427447893248239370907841078381566782153489303036824482447485953181130152 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 18322747976045920089680081118709772476540472927381811655075920645046773643102389579801228777523689511915381779436017929543244485768401096026672911071165355533560667174160995110455402367645758288390571776569000275302389691088517380385543591997206968760428195182649246932956572367152117620006061168727796397096690650786285692851018732360989649505662687798969562503060134200374472230659979356678006186740858008136688830760812199688762056729786625771502217091677842056780273181901896093697585749612204268376032869768774296294446298055280523934165115022123160598836509237959794951211132705969491612876823310340689059476080429202469935436572266927001190998485511557814357030709473461673860717076350084961260209102840540228362878196786361065023625609061777101463398813429825835302239093185592677465727585447709957206888768816051179659491214900912190051133699097359396699276626323733781477656521458056466397082089336308411593879609227089871808497764694640094047934279461435814639224347069603039615781186428482949842639949514512568693931316885593434149671075165363379328241537200121237648120174367457436736426762707926481127911805948027405611170543766035106360887738537425107741440080605397199862259333191770057724767926476051450613950771732749082190680831860736852859449351569650898046468577199694596374939327874522466550892161825400111 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 9919100880198228531623507567726046691386434715735932602807252296541671990422362324003230233420494990512571850135257093146672094576800937203155521166956375722329922782678456378546045546189225656430191902304981611200047491936875113091697423184981706250790978414654365680503721162210840689798445381500959490840896258576888517735054807884618800762980488423526562773298695206408747592473772505780826855557452286224169009118771887264753263107855421693962592151259005864452555108963369839204182102152333538886794339668964556288164590119994666679146224737561955254198266353984391338598450229786394379801877635876806655567644425386479514330417161905804924790269693154384531388502614087358554454041063377743602923743706426291838255428470157200744804713941796546332391739124581453275644706588898419802567377844207281668706822456699173492951704746721726193581626802320854393695649734451728881722976416989113136726341141066155509630121152849082291810395448437847863027706758696884848312664421058026731591455655460275593772315865383991498816924650148274161806682956201250183811110706361556301412459041617272379744592603227428404550790010567583043434954938617778046897912292429795981509208687256782368505398453989088768732208094176695505656711359779433724111928344676540689218405219542590094206919542736384106615960704333426901831604625907964 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 18395064876481826249498011142347165380077391598698824841500960623410696410862699363127298669157220306639277464997599276325899190440851932628830744348854360174105350710986121540609339780548457819646335672641598542727575108477453796094172346988142002740623648170172850472826164678770552270043247419546275450618490267857546971820765030114276671550184369548031258945036015095522201117921448580128221355393506866618959199735820718240969947069481820100446603175383542825815266538211244096022374540192076511269235166222784517118642739603396445200423191330872690967675384356523447760178579736316001682339946209652904835031526707915745749024844046403884568499166763899660834455356784670683215701829897293475401805301156366349484601775855278309246890642703398334144258638877640164287161091188570499821277435056260467122074225107158943212137558761222127057476164960435808692948734275235171571276806786311345415316587572700160902998760586282830504546713919033384026014065727214324378758816811968104870775311951293496993507130740507657401828192840235744192005614151070784389665511680037604285089261342763221576089183410609033169480549062350903127459614456371038510476397169456014337188712506798864083344705126935992316038648129062948352166242427523716076453583584168138999904158691771271226011228981464554309396078732159454103535987303006211 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 17398707353255358027666377399785944922177079112667855277704017693767927611739030609100744999294307214193454886083851560063617208961287760354214333319638559576887005174848222620603388497323003039892402488753015108196640217756572132303207317722383468876602144500691907114983295451020494311299517629265082417371631671566669363774763096602767133188220814168527196245803298407433771946764687527701171101895263390415883131764732641138996677969694676633824930837954111339053308098447825084893508403374499494513468387243838903292392030522223525115257446072875231885908222666845263499443917503766194073499705928467632122542572783445455167853085415312258090855382684012570745991720718061060609393776732900588716323449541628458367113046086553173576869286528627321577932019663513373499816143081791174362209004865278798491856573001480732962325422465261493349689947456682922635226779330510930142814271141264095278113904139583943265281460109046141791529900441673979558977013211635456875378804392806972444956310770036763567065429453405649314828369183890332007275709440962637323155508943599121399167308503680440714320003271811638215172335089263227907287000318634446096215703092147931859696996723117877646560522254881437686956367533244819129752109325475689111236776561582390853856973897714507730453519965837017952675542591828336352528973169155387 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 3951306285974386345134618981045530084363204668865136812539089255913321154487399443714657544881945059955053732307096750178935744032899319661360227194304931884992535085969911933970953862545869227793545904078363572004092536601272847084063377727042004173319806229842992137646469942608985290191899759614855859153831210600946467501463566357865683527238545510095802335123154494146696700624621313182880372368351789607153459848769709386011188103386200842471131227846504388455467828113067184253728173201861443269904584895652948640218664692351235280085176949076477287329419193753718244594248723549341592267482283893339936849585156506642848076249026642158951099132346709708331327765726397948724081551704102249769007134668496127844536329878442993100307963265642452198549040371308435197393298072929863291256253054543509881377387792733646384619461494029253733162977666057501781555294002669397701105378478693607291965364118970347234291873453995208745180665532498308314910900549756178147853407096642394847907414300799003461880217904178643144606907324672174949550219820301415512741446848880891774815349412725543680638222688715592271186880334059435120036826920832817175214686426762300805039622377900235424428782692454216367932921197607971435016867094165077156874083391364951310110930884394670061503880638345115513079215111741024699765447091507052 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 12355461290097900527724581719898855057712811849244665856051443765860422324189742698367242045709867806421478474038861217428456838568672972514380426104562853267501774760257716931187918546357573561036175473926414486829164563617716400833497621734553152610133310682939909306183723119464031509287301871837146529596435865756745439481215578015610045048731552632421202502364168213037995922178851575279458280983386248044366675031200590885170354871180276733102110906376174847793020930995711160511879388864644282981401581384689339999790043563554585678691755136791549191522964606228973225763267397520661861869987572746901143054048904130082773149557217411283185877539977442441797732138503268146944086148006553161623307017887409831674987312403887137877530779489364104686109599603559395137954005588555059625479682644878096747502808382783895849690082551496502695298062400986153183602017734224724726975729232597574703264451805084290894439972835905994877245462690951558796164523993568923959002941531544698200676451916567417540369988330400392923478088606779358700782631938365623334004185806063097719896141942286175297800947476050970356831060935464652386478817920974839156767534516189209033332904505400918896647896629501630697404321824963022447836707837530937639532261863685259796347843446322756429447852583210571650487247650091267831789538504307490 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 15800670922830569810246801395920310569505915557397325441240544774208133637090446234307123496468905085254437185426177647682655385383706952585927915328802129665982172102680113839061201404278990319921716940896375498434142013574527535537771161242705636795868527883166414261896584860209902049440157304251385041208937638379660678079696162851040122953686270346208152889395923766658465810028066626950414755025839553377281621556071065674929673095009738640563623363619234942576253440710219129078522696385390806157567721792208490025999574557078175509818685571858183148194292620571693628952791727606967911124585508197178436389460756521392632354900788138543542731256174481466332698786301426360703974651370167665372194656660762631508538751666098546246534941871307508038618082457780570914807427179954866583545107981720306550219566208738325394866569578325757912763487191583679543350301543559649709367543956247240513277004866026350835464748125987333585468138838237439217564731837621955553816658077160567903802691722765203545044344759772799584223723288362739660488403195336223010226721555635073254765875708971636908923941804731712782884722250766763654835133507513430224063342761799398372576855339177814927112611124421956525834088591231994866912056692260763090559150561221748022501546414526587510131601215408181567009812473708608416390795559093182 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 3742406019389566287351676157949281803622605560202958345046329078433708158716570894017669418901332533824901996384726619721330314185777668326709089316589574260146232716926288283265586983946610734596036856889103550369907568480828198736193593923420882799652050840733904370316991923862005229990235957174862077149627614775268359974007717187963067358624958588668187104912748059314525229191901312473385916097899409448607261129890227116433102561679467209531628231767967373792454004248590346187206982739231449515545489844826911823161780803886281332834068032337544380504950135002824820206842290588234566890276984355600562346918490016661491679137694775085511197135080321059742447833897089356522203964363450960637415400168976442870064154568154510270899824092987506867942172536849632390621457703269780759948769499431750551724178961091285106100617613851093561104806792276835120351392503254774293079045775915917998845634540740952883158276248792037472871358541016734110533150966108495827725525369223191792864143314782994629741693548739475185947824691050555491187261821671637675810832627485356706957528812800122656628444778568933061735702376820157212286635860024361037015388899994601456556007367250156989206243665424034494298156446465664974425182645771984992383943340288088550158210546513791763890172824857243321893687488165316015011680999101476 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 10592611403958613115328610839714895708811404678850570807231942232428731625433814045294613654308683604861784502290716748388560032905318925847313783035915754270215052940481664351686357211225464751588264346167001038463900168252348296091845294325087992954397691020079578841090002413315245698480793382356303586612776267659050691491414854573689486038086144196517087447412634065102880354974074369053439507894754707136876530263284184864130576343743975446570024149432617896247684470498006051794586589652575265839979175749874621809056915764662413785534338609148432484433285916546109273407462398071782336455674906202658338386850191298728197891691782192890206366460288314612462540776052215317670106884239494319742750494385636829596727334111014756298091856150060824118389310607164253007853509015255319543969798338102358020121641390914889136696880245362484580543003177604686907255818192464641375835185444435617594858394902460122011126272036798475289842507935859136015239200601490888973847507419556495969397882275334296760581951375829645442399909810127286359455279580804758967078975805278169212755369403411990220232617579842191258971529301604696890801930428983307693569727832978733409978896421555187561604172524163109366856871698238582606352539219054956500705462817757229861305837235954471693693982274627804527671471355318524953341678107554049 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 5006487512669440660167163372512844373252411471834953655287972485473879248691953060562569706136250925164636277368466329468172541663961642941097609059604409818428038386218159563361206838904674771021581851712219693413109677836067770200539347866391095939582664433412084586950298290309884873354575130118932231853005723607413778269792415952708269336818990630324620126944226045035023665189214935249586713245129988668735382178355552167822328261886871095367059943133555469266328192229868734668292306786794397490161940243814691105025772380171275351947721702524850696306562270154834124271411174276151402427565822952342098249631181645463949613636298730956773594748319326905794149213179789572010783917591932592715848379537189731343780492695054397803374154745149278593970865315739209822498656315488894038617807359220471803466789132211621749872886933346712292673089919441060829952537064200341279589201451811958425525670364425450290926662719230640363196609001951779357318969117624132752639899393330714050349272394258660482147529107579897137793034455244256869465874173124801755835595163775596968671388872292778327492066238235887992209646807712133060125284767307896368449012513421926263378458288755077266081752556324738491989826950997194321788831372893477103811178606658702512091007311061423411988631761898324169724436799319712506259628341791454 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 7250179720404350421351279785043329481086913762218095056163937233342923537068953964026553427380944463038463952357573849686701922686109008430289578070488023640004474056753312458684045718179511750546907754236346005264353340689489002981721186780670033901340332343768335648239405053209189621302758669996968748896149311456226259577218591478554154638740887090123331259910872819399674501235016476078624518241562510473733389570841608297434667919951972808126942170987754997336599290571326449328742595407993948506949557012683883356360101924390841762396536401634999763813023546636303839904254244239634775869831605873655587242180885880366649831291594378222471888915717531634562512602348740268733839518776615081437271974654760654953563779501748100394959623586608257274728254043886217084558514233668444107051404671289302601434035255641994417408821091672290950767438185076760798245985769860632205690584641639350237507939999245778983499787552692502881244187997570376947912969088534754915766063849867609898046793869218998389668310653584412833978272765117707102580872717595392782196145090604402603136520354763278055778119155003709441670595435163021013868726662548916972237600946945019104760460709550535913785914602120741788293612149959252446899780751649391334232254695529972239007557819465747368175851496287519021756691183628447389285308102167124 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 12051376349118403296111104310783711693820598217106987838375872626098103642773102601741492565015782986860175366953236766235827670372800539852421553810704624927892936741888962682990412964878275163146003670547824443117700540964515259650869453193164909744688472401837708975574810991683711672636842183416561058251400653032758395812030418640511002237339972383256783783460183922451928838027439789870833757446198301900437325703673863754546460303707448580320250891787722626486570013338802259326638814671878853708515635407884033537282311060635581471374102938720793405539984019472650252729802650963773212465567172428947149859199574743105664144362768479077753277772863998940069763313290737219528832180944482137109712677864134753137115962229736620676229794261801648867975213951186883710149297311206657808271109291372293612994617769367693201738392754638373387356680355459718376117608610801242451780891126090954073784082631683266754294916179736043690706202709834859669379551646350045819103360730902656452814617373737739544073525260326563522017746786302795942100764243214202902838349919335418586984989461268075173358179763784584028591824351592996041162226845420615967400606697667668614305339935190794852210773048794865873209794398006558419148059128121425308273800354575676683650721697776397369630098201652705372360431070085004328262918951566499 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 10885009631369423904247203300895690182660194582438026014134362721988572835013941072190799756813074867957773696692756639938385114206670421252402007793106542962700252222903633202822900736236448828957473465295775003881460859575441532492573726091913298079679250607313159684175889713561985584569654983788434888908416123860674005236773092959883469905848659568000986521158687970828725948308398001620728955943997923654122285764433069554451060903325038434045598552661358326121786194450318031138917246934416753979433319694035742239047917356470316479665077101803881963192014335310552724785139838694310378479573575898861226102328591509466651384110930353686898174110709849175708175801217199648545682593044993661957919830962915691546907398281320600293932311668420709435258486196700553234725706239995367989056464113779858166677051645106224640430528563574127758311693499537761361765425458241338285688055242485930540101761537087472638283806232240193461334083505989414927606376561917139099397457504660604542479462649187841673204171580915892600185750982451490798097429350338804073055600769514045539939829909431415483203909597010243227328977874600334860876784039481535972247731164654766447919624274625591110663903407690439798930616773083859907824417817328800861325852603142190655308590199952646191341843216109448119849949366119074679897974794470348 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 9925605912430179032531185627681467682301938670223824468806857065864855393707391799033721566345936943054094781312519017157675998512803988572833204131536477758817941532123906592817636912720168295763588273834073587147678610899489686275561640182624520734295313498302667475161751938589692091933947425524901532806085279863182325023171619579044061015675434368542224208083209163463546391540057789881513182291001993533989793082114206804295859021063387543700867756371228335595820992569848540006297599449476059941286993553425712615399057593517732522447096246419662587301071355366933856297615493413807300002262379757515839489960033535343572018549016312531138450240292894235088378056863680338721920414420697381542049165114705203276829451326815051937631741180372860698107962470538602678348659745605138300134523376336871204879738936941851895714021982606202861454975765779107203245131834723875301391512681770882032214754217001882188446728459526027367179723467720989697859791552840062245857768597312915552104636371994054448494045436713030914174363093801213773720698062934378258359152216060339858361335034299907280445257889598550974072354224601600850496715114403384551786920517660285254195446291310158797620926453388423999197945425483513418703555489201425843857685811758602387719712282311606834008272759618415944718202295902164357740520442724120 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 13052808651077508849479898669742328696468946299619526352781014212434419376725680965915309752315166178482153164498491475171590395409059203785792022523498015085510827636437588940136151192815295920259571303579892377335226987478401263803322791793516639412110782233118057827161822687921638334454160618580724329764539329045831189347949183000935501736935310629272728233052710899129346894422353189117155948713777245078269691081564086312284446938591529715492976842646740566547915270448673733457843283490966049899385618395296490704525404990226424395394010138430620218052260864983369546791781041974959107262583702067313757611518284895271987963236271936508482662965950622646487744911020965929981817833767905699317863403640040091757855907593420404026930414321018348525379607257897884590646890567480533962317438591012106086218765851083950891175726558532043210814174153916965152016173885214238519721728326200011676050888131530318520572884000750112481322142617770332878680320551824692139157401530583848915567488466374997708956081017797068941278740226268955590552416346924684956629205508069610135626637415835334234508310637338250873482016175409981262201968915016926706217189805348934019438990547501797193581193690443406847234489917974327620121875654396108527763160433520183528705543131725939034995112566607356655169080132640535890024827756511234 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 2610894936723854457020156626050007532244853265273870822019103987104636840662357952636178195440890680432294804302819957687863844308190123914436424642239983849502773942392236763077718255497578232619833177903608027313499579935459672688870770977242892486263395163744753482100829529304905708985756973779593017642854965156614186378051593732611929690745222915932023270651590764845700074062266357758489968455179549730950815510301620536671933187501905576288156187476070827695212133787261250673746797745582277642980421049051195160526351073306324074234913646855324381031790049295065969709863552859807408775790320239348870200663096297041925574950215729673269734242576755413496810681249548722914323606571472818223339129389716902192757473408389359309812776143306824095157588008192902073605728609945506212045915194664148796774842023988654017358209299230726313852236024339872613157347977735918850152520755322868517724865717592426685999625345294588573145964234257138003751659328043731335579440681676170171989027917051409659800908752238272256431791957717496188166685695280356209723022462634983584342468453970433933938969162393688431646489076243806883254847945129337522077683210054729322740805641457339636963860539896174870110165677463044876636617769967146387500923364876039210055844549617711697682361508068939019087771812394374610873484081042441 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 7678486002255659361179642115767377211386727125855303616917682293452849447371166932097120760248723754502164097020870688544193458746856982410222433582687383843108968303301254013881629167541483397328680510160878362050264142697337087146874370189578174653200255603037721378402815460404446326027098114503970197684388967265045005582073770841637612775439738586626830795066251993991596387153786034398989958941502538291271080390508862810165082598582569434984007699427605754201088709470690727213994819139402161607393809298496176612684482983731698852308681659620361677271509659778785931230668288507520018564378881459936938254197743768854762340551967709451478444093096171310524078219362431782931527791166173783676492703890640283705283291319708059357419400273720551981147032127126071602505402495923819578333831590343850084886872991639263143791839377157460479586249015251349050313296141966341713527025610599673958671245914245354209691786919119116274550431359916289982773352881152643031629980596588726044905977172625978717004608071599447252396024931133812243454483417524471844592655324504613309266566313574299345006438410213586627999193219350819438024585379991125750926314248745213412214039405217428348755223750511802694631975345420841731536343768554560002044945382209340468844161068388486639151571332564116745014483272038030196759143774163316 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 10777200812495628566265532622278828988158307881164599665172619040811121709043748294461063869293015011682300376543898433876403250220479701766163485205449977282873262154760400704379636651877331662019706621804355237939816561674404076168451535581172101758602327315036642169183489541137260025082238027282819873177937090766223957729906475798324206639601808162371086212900792382209223842406927821875969638266402791108922689478656929878249951697565813804035015193817668909906370906779448571887054946745621347081136414635812891885634466991343346051521626178261860027591836924118474579557049214530436925158477496153932779431423990632701183154677926041124831556069880058755188376342207559209490415647196009020841218070623919581340512394292153598137810232701759656143805337214659210479103416872453215905718539815601868659460669767534977093497775301847161695624583642841609197201481428697671433527129663074526100726994903824758060563422632281064088212745405592766162758648814352192032275133265438967918095358459284802692640872461594346840234870836973085222986904450377756363364483121429021314434149119138406644915007979146370113523991482474925096743793761392246307011847387428114520952030297394377548606851090495874633730599965494105418085823061687050299154812094784313333441165780347119327040367170681176529439387847049788608148119504203566 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 24033121525452708913482333190667119475504979298020362622079701920986504337696536269542423117252893610538024974896722830437328680877414441317718030202630809199532101482026204640901926860820562681234444414018497965698444736966801098072875977544499314177191451929203886618153760790754562012754729083005212337873885135913843863897157856776827515432711919877315152526090273868425683609811207089909160306907234222642154733543353870282557716573798144974116971557318223691303046107413324594020901676637095186414153599617433974794198206274468068763135257401801947765039291312486301294970126199822012766446412365441805892128854226921211321091495987002996651478722562692170420623190693808938428802956328758436869071932640041911696343623904662027231955424135728820211580216189456013217305739963944831901249863290413502015475102738110490477079297181266881242780828722783370376936425418437027018961323451592277113594353650112819408136926996114100867254909632204503635036983869511629872277580983716735314749565321861217748428307015540315967261870255568290295072399047458503887747815766509534146979704715214909843036516708212739519465175589826947492380189110223996421646441088527648879271780734668543688431652008176194798435218181869174766844762857093390016982182205358197139540871658557442239903547091741849849474622396926869506637425339832298 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 20736085264080744257945279206680415486933728040481113354337229923324433709267826614565121968674351163836877908138406047602916817050878952575717274711201097584502332775110830731434644820498892786616231618060737924586579356263808637516032606564119923104942563207468507371868595852585340209066541102560303977962857598839575841120935345744400747322656086742412299814340359613694642846231998674821645164047624272178495052352874209826485775076260978450773089054804911134274509630162526179117969303339514088034740419189611460765153004618087974974012041682655048741756086452251181809556685567520165493485502127158646877644081930305912428804651708029942605283483546934557796619303883643309376338348288143213053619788862398837629222664328746365340196620249712247197345983370240878078489742896785473599806093454839579409037729878981188766691598911374500532838446165299149360978259550397686933989818770218415715561170505448890553940996530387912820661328092527731279205172413491370165428687391487451723918810817752965848326682091941256500915830572407838124843459330172830425474695638977914934197318623697582114791173049147901672759889783636987073609681929347408521155528615489999651346593649884759671566738671257431934335681316354067495663768228585749611015298869926133719189869592744142293732585419088453770704208515619499488710161380264 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 5021560264980853025088180231914953322029624339150619551335606197899751349001146368078674264864058880188999681279700081947178936101530681702632356052349331099380175553075129066935896436705831126650478679085208957566516718705398634885159745326054335743690652032969116366689642775527621592563567475080475225717284460896737654928110069508760810879056922350476091232952008311673218931208659978235623873627177898685231292894150742004036640280751631585171853352256668904433241672973945065347193174418148944995666998126829192607536409466980242534511098878805813042685696771936385449527979319035278164409198076700823439928473692256737425081074639009550352299380162702207723248223375489311849436387607259275326107267708277016858989404705074239812615082726402569932695128436390075500391661278642202510393456024345889862918653885016803292070058412385876579918529936229764702512165456683431885208430967428313190280716731075104758355176923367259484897357134352056498531816318101256107737640670257631076051530540503898394646297011258346385140126018061375661513287533217117090453219981974291531054822251278256592205019168580164965764420036562624928269230521507249926196619247429956285361488669748433201952488597871438241563288445513015340298885227518565183855316536730377195222743135401394246004699713649672205876187288870217838256828979690898 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 7791575296697249880952044674984871299731904834097661010360624548341374736175766007386651245626899167727870547855685911415348341210999112080893472460403382272050842770997364704695749745130529704327804957560610673317624130082961244275422541388849474586599125211046853831658373885167959141747334287684687451665191679908230792646977168502660389238810748526354631876892840314315550605400176384728614191096154744243466293167537326605709017076721483712264665533121145297650515469220412671604833985944479202029137670702110694123646518403600607469106954062971356161571350955505774132315245990093214023452370082248752014066006443548507739232191982110520361640626645761665875053682683538000033645756375924183646894464332917351831368296829820789254353565551708159985689960614609103599307239994880981021149607441905779151148695362049698760629332266460069642844861030202060826279024734142802180313963235225854536804385983062869237600247356383161480988151321923559457277983396678348954657098881668189731814072657329161056596425996610993371940171995706610018023642899734074466243518235986771633004657640786500210333576603797754076492830190779680425109159796705318028996230955707646905034116859220186189805314286948375460764428122873859289981684483948111208332830911508241455711499051286665325518472315699316766668229514104661057743600026379035 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 15850808781234099981993865876184741815969915508197572382477490576306600074396415332138200773561269061060720898284338737533784862746954316210176351905056658136830472246235427231545684782134979061987538712301629492792886968361348959558115412996379036698622163586177607836058159977301588811036344019589443130007197633858815374449778130374063174356307495367170169497158599169100072382690118806478384594375858674916365803000992997392486661911841686954254555853557300515303948242578908133191523772722361862407961076048168453580109835977973767808675041355699719045414134849164611455574160221460549949221579659546702477339483655057402979079365393795221085470002989165893211926710062965940228256091562839031189923783539032048205329522466213106797791445383566556175226145111408826779036109527475838695652009093327936672350265465058964832861950917842354900247082665423232664330252774358964610929818332483127635634213309956944190864134002135893048805595780391217137592280323012876097758113574313845856777537848732652444626091313857091859718672788786913985400837344295920188320530611486354834122110199975097212308205065429928045964769201595321220367459292269210819060952280735586615008204473143317807279259036053207702091876989132191808481135168633144753265701495533925313945682510366558446206076446515477275989957979998065869657204662420193 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 8099069530652195306184841205616991811605038513772155199447263254392502103253715643811491056528798968063615226021321995174548390878429582345827430872827077483723593906279056608653065028300480633441228227151337646485806652470710423400564497996909660283050982045390339969274998942713697007958873552524935043228080585786147029199761114528508984918102790559474488279178228977768270199003317967773429213731466102156364193313623675560903312266525830664558657866141670306500396324742033292205350480441737722042303381735593094953730269113165185110814622913789776409607468631263168190038171711933659512070686666332022897577176136757201566624382515318035580716740862803468573621186158935963428020379560526152237756223297137957555653538310668513605206918396067706326320616913576944059259952659257263569479843680790721265251880957553329297243979369041440794590658036205233850958654071782516450610073908230940025547313933029393227098528912122233189958590233607868204995847810045976037874093794491315915847386799818456565381628381167250039480277701848805930015930297516361753658183951848193120750712578974424595379530699045446615407406207307884550281135403351616060223214176466654611053171064755435502931380466167559935049993878475359108883113564881069292747618505234729661246932052401052318167255740271858272324724193713540524132594790937270 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 14744210296330232892331862052101400930946757854930874167755303612178599407634933382410209677242329584709303220074868504136991762300986142668388358593758179987401082948440674771549196865535177111327196288053584500179018309032525387755494476755467655418556220886903174885931844954555832597780383094367313053832659927818353707846791941913403407227675929191730087278454112924807173450247831084330210432655488570686129644760362312628010769153353485450295120494399732903074303283759445037791232564776408780673005758874945223213819664762424098730800458571121012311914001662649119933581497595269171628854707803117734814717067476381545432627840729935427950508650140118719593284854558697220052067117776488757867173797261793781807661293380460762202972084808820852011694689196819666394450630011380734370960223120647887134484538723652199308431878959679678499189552724079474934588646628239113714212622531173153100011558313337116771293668201225785627576991511307606981215049967629179680630602851299143450344746144445778147221337719997206804208802439196894632198787748482626656970511977176934454264458792630105990398167226906784723178206123939515765577129891259321535004179774565474648626130221460436583337985798958989786704708896004590955933883790000289527421697656038030319038579144268582202060801173481831149533877293156466312812022870174801 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 685853891457393513244913968802742237062147480728532184595942679964716344022569415459884569078829306864413373159122266108320368481997036167414120359402084871904649090027229015248327649786410399174799816667536358177345848830001955886055800445390695082350657174715445788879579075337316167169609992721183771537059986221790677284514447490417752442388478743744962823552400691150184099023901004490934766438446859005050752202306216826990463823641000491289492892100564202730226736028966764011122986347903633920303332601440405777417674228399487434897849843656049813824716466670253768997537178745254990740360062153594766547485551501342417752899316031473888316267077087253369300315158857462218138496889930881628362240704017319080623893265600651888310275010903014086851825580251322020037539149687684679819822447135702579610161184674771421884848604166284703722705392472755778871502359425850316681030750466912264427902757523684446964144354889214918747772136488669574208253253881060676369327611729580165815198197497310949024842691660641298859964832109505059511092692538401353171796739394515138939607806894652000137333028449325302872962946761572811967868688492258501613625538838729106804855146808539148898211242365555317531474028910342508459703529646532615400585706649472231190132854376677666043301746554213012197714487037086008147744105476698 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 20665707945536518537399688803737023180613403190413056535790264734984155909583447456013582914388540764361005609845651815589128832293692967987453717956005733593358170604125530910946022830892183300119772995258124278146545704400674157588656645359460634783981864844033288608661550371581900572028722416169514772602603350850012814187907852539264073912303092861070524451370821226730310493244023370495852738763069251234216467098212788549448806776319877038092942766007671056374471264079076770357605210855015312766287965903797916454608598085260912958869422538576626501306852288984842699043209105311012933139007021837316805629065564840772872497556197053302780807856881760228584828380295685593668270260056141124629813674527610472059001125430747148805152980238447751828798107265593670728257589708854668134099596316135722045052057966518738914426748492345067766016122238231456979748591992155186369226518696503251898642198459542784651790887760106397776461211732271001841773452746810273192737046294143825566277323632277057759610529638932426115711821323070992533227889221556988026829444338170282313207388098720628877140951611385199549532101496363862568307940681437420775755489221927692831939756897902708381441620189599431790226150273628161614654952893855406356284519066162795872609563024192050740134172516673950221696542443242985125056708390266695 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 10162315192351765378819018307653509730973003100877855501118273624076632052624316509907063026191606823028484279388116737257119815517298878047129589666093682852883271059662050642817194665186234460745921064888797844906207332893025794644746180660887942332334376025695643360835943056052042334979992098365094538502262614608799339236815447327391816878232535032503656035046956676161941315177527715017777421757175225934645817086736648251377796474502550674998675934088475159328091272943275149408393023138884076111833648769336332008726735578327575906230560881615348842021281889993553373696576398245825605097116999219342660586930588666457774010819823937011223224032757847402424768244221830470034922109075419264165640951331356796115468387439934732998454420554275822487120944736815731459956678818904321614666837807400529249760286179653131317078372636684045515018350048073956323822504124120941103065877376586586538757497372453342038212168554829390436723417461888247877604783812320752799758551071725515949425138891588981771392581134252080736843898156315552212735099806847979355099733575933289546385345171632654451415717717040079835070309730420712574252461760839540250867049325333911542609236270822436976077651206874330083238473487425527778277217018456581325017424053844681723041060978395889017154522450871889876153767110683136438450056510998885 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 8561630493376381755085699834716384252074675615929519839571922100714210959623029954441407808448490068945975571875313057219782693935182640077190920530407466085489338430693433805953376337604291970479687304424682771170177849701490839573229829065927477852425493904416858208015279525415136446338358452721152383809273106689906164842369646576902071866477623457880326790671496320684197253497753104727001566724520481385101732342965456674349295755577017888343839569916513675153087894523977604413112658582656731561903617471102421789425642901247212723910364943465842672442020225154033926052800814674295208262449063861444456791280587225207867607457494663765369386074122732201743133915696983796641226795070184736500000326682810213028340049655943230578779557256280619699768579680300238075597437065210853493613161096296653391371631957001369938691957338427334702049024734930798428356219882268077665947293824403564806334832632027353327207185548008974126802379368836121010687981945492557950679380780454003532880972012286971734136088240786064983116839928333244997069374173505921144986595096776430912110227237903537972403969831466405518290638747183613371160200445642478452053476636900960415200329778193058438888078483888712818158963160320121296922590162896828829824313842204833237882383884910785314877786415957003092930226871135562460256790002803835 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 14060338086595300176282844621738180165090827701523833494065455616935746607928435924409325689668135383404759353881854449638963345729879755270240610356447942421037428529905102174336277801842292051995829427885870501355063558891736377337339433129289635712897548123812209808268007749478690677323381431684410995121845867755278573516379861563034966075288837798944576384583940920769387246173538818230259051943839907139938667151647363652186713121490413480584768356451480779552147888074555082183369019075340539924240765528152400424832800207139072135147791073990499508216013796899529189617723310631211692720370211709571310390927265108621316879129112624324241227254054527013842501997876081652212613618099000819839640209581979141028856042621058467958421501084849910637811513721153961889568524479741119424489784157457239307861754412752727220579603086122348995003785310140325373347741145221075371789660665864084630778272824232863091856163069602554761651230031473700062056316188579343636249430996858848360166232999913252261799732535491585691672218360740191433839038109580003087296583468580774446781471990370491475764622002647130271109165180716822537027279314348334536827073320135746078210544626228526632305589135877316132537460851862315923425284897434509000956375893581057879746722163527983632562313054100480194921497203671081040304648496984854 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 9336421502482224682582214252641094077202114367417741630528347619229291504685366286762856151923549865535160338210876450313020114677502151956307863453983968498701379991765458015560533588899905089508427479955558198029041316690707593604711327741103723871557813431145769296521625593886318443092356685175736020158549304263654440469973285889319409377235216589269627242105942856905356489609024330985820754744541219356468161920831336351520625483015553555084948948304859528863981129587768006959572114892511981849635644418939368275122192222333330302203308666711090533969365429754916245242261175373827948772075466430681190548201582154169811796544720880006607078431812766552055013095472167030913997809285021951572004509658259653235466306389867879083031241616937083227730831408491134660275672117498057617501215990552667705590947986863567811728815485437082931915168870949800770104415973805778178802453448911681636468445664410058054755103269993364524517976305257089672333992994170220438331106038438877276817820621964054683529112139578325391137431040821802583272757258641074116038909521185372553324165182181848170632805240834516710414382446334342805357201501689420277747778427390365441403889483394804413263900489522662255390646758976273706378828561634008721999055177090927031479651101548477345743774037624047151084902507895493353760298480421818 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 19473058375939934928935195146351390900472285414241774917067454877430685617772468150647816240530034480173908676918187735069674321987354851411117799081865406199330715946494040250753543883389435683392043488092987943468075314816798667805308413109588068590027488850708453851818962218918316591967485926047272951039916243971552695370485787048923885300658372008080901063091078371639235813512275715533265459933345456199791336121251721703644961528223959370520418288552195325619916012756762440548448994104367103641174779148814791455622273724640920895216049152388215281688225700767880940036574483879180108446326961513806801810482962057023641618045843796158654372192495339094793252018038532934414048913625073756164498298576553939119244104978027119856395936845461369189748205468170198927835072051643125139358378008059004686848073255571814354861721340756923548278234754901674841497360287238357322316785025726174800778826902495717643262183953535379424619101676106606269347683817878601155289380259305846583883803266229434720294974618258583846826888182074216008897026035515722424595565855120638832358179137176553997136674916790089023407861610234688344495628657451181355457773521925025601157848688930318105949500728212747215496470933669630349749189567616318274785911523311050408687325439744275869201892019957847126304090492581947448138359007609356 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 23938428390751369184215655265881351972017154765280766305293186458554432743986510776758856924030218654600549685365128363694123477750012793476897969596626920497241208406864847866681877452529514689068474844729681478427433788062169366830242492498401283662652777188686553813008026602100165479188643750201419778124892009827795763655171046458367687564130818600084122530560950330506788112140985590490485019533990098901596638930574911091212314226573513445180815537661971808170123462035603387395361469095779692705103761134328014597897047192655380061767272315271744046813206560239492833076863835029739061872342040286226892851865907094653254584639362838821915132469886114190223720850098676890716770891259661622861182303602815975896993113401591842951828902134262744391052564148723062259991544458630533203908709320137968061474818556033529685960514492320783050279465833482968804848962265348654358387091950602505337050544852995765915440500664796687032073937050498159331588313418470063766613311670179115818516721028470975441893509908884467793532034080823176808694058998021387771253956247181869212503208204898185181314070493997019264712217458117315680718361824653865913364842530799777421103322430385421612259183416126069496947370765406160895127051452300133167957314187905008640721811968395055001503049559024224362235085292001877380127682637304444 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 19870317252167509333765545313478347738417376878374359615807946168840305143908846494842119225059441727747620890133479641356613895900173739748201338511957928689101606873090062076014626064581710615973464170314804742702759929704592893214130310812243863372700993470529031458953370470252276741995178099861059722853523041862639488519656680415903539914517207676232508418439480974099031232980236832281931982224026827753401953633414248684217358426759748563180650343502077579802228584657001214780197460073162299430720286452155351354080664499909521187243016437964129171483833952494180406451276339258452103148333965591541857166763664509487456284923256645430980865962649996844233605494248662872693102898777674325136535809542522855806482065665402225958329675392549170398845328717214190402527660254121797140961778866815717929014364550870980345616281468539312189517495123248030248773849415327970182195159866281698116910314993192118792619354398616890633441061863454325075970524238286657358652891938105224033113165347884730577888436853528565631706736627587936837363744760384525123132279591942134018941594223443049754117594320562413850047865859579632228332838828869119984844585907651499956457175466533373134599819448495613684891092963365892682580208460806331189877780448035715712994365157994848216377401640359104645732284201923381574276474931843304 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 22952667104390691862342725704781332161082859957557933651266035655397353832914837338651754264434745432670607956110975587356452532536385440795445699439962706411652182511574409026793698102820804870554082521728180391944322123054338804284110237169015571265614760991231391668168141357235746887805336871444756876960825505432776172652541524831616833754116611601183184099750265015873924170761739432298894471798597271872619130662890381392343177867372137731944842003040532760205266423587356268808265036064022891993785803851226584847462477441570166209673104151537550416437898567975129228859613513042748238925916327281380985760079737146553662000266804399200329581032923981769505779214948188054414822085717643759945547319693317824997676329350764709089210772334884304394311401087394347151596698639985549817493541604672158239432787249798905458386070297366112542286549795133724560752368866605520296302084043831082523449517782394229028758149006802530781849842124462681795203676405921943203152326059213908192230352261364919788441033998334325359999839677912881224212318414645661988015366705361398380994032981215330326247784285726088189846059668661503108295579041609705213867492680706722665421473688439011469839165545987373197273060740927602378812955359737942470787390670457353928247226499681684620080162816600966591642139583972839834112166730186062 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 7008947413723142390146865089641908017194857590017464905368515945199924305721826077336540999124057015006875352845153401980831229716752199657334426515638433095779572924696509645682584891652097531765475771137941673628584785812371184589625039593042816015064242120275752902761526480075384701649287003251068510992504474253754145931770015537691905485134366746527472454236492158098091481598804594139202456489954636420444950934107102685694851844005677799653466823981846925820049856143066681987383593310002930613435572879092748890670986322861365422147137733391701938346856762465984750211570750505954141728930638876708631233480585596492954278009316660720335856724808368769142537659836521909061018550609433629461644278786712581688282989756436473204879939861131923566351841707571063700671940516381602441836005628048322533776156802773830825570205694848163288319723966403042330895679363111916419951503285505793270505126874414727958812295880368931819355655005895846163372483395773857267429292965396505080945154192504617455014011994652587227540299799228551339056566786785117039084566245824574891997851518439430166897346376365395806807950934738549125041561157355436753903058013476865541208258718533335010762512687137447128510549898321697795026396196269626137981362368745069876606491791234092764988081100176928285477996506113685924206952827771463 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 1264725224873182639509334644992483796035214119656785789108916689763925050681667717232689077101709029785063414302027226373260340878226209888343801905504992594532161428371536323492649448957645124666902375453764171952797816612006678629635117576657441044940016298646892232783687252482421305707073819827327432307390863963110902095890257433154998418702576540888301834720089470182838410314498567859424600992967613191634495547808471844996718210816007977014769173453045666978241474624470649260395177789594193401894693090699629878060888271338239133459584731912717005856180408371682147025349316277399052942094590323150917844032051730261276943843775054256454942166392041045062717225955266751105016662968887656226899918835363100818013124314353122292725544585869465091128887056979576961207286518645759689731014380018735299377548284536882467936020490746639024879414936448027082371122122907988056362706951693567382075063127676485697913287896387054521172808118081560015251550951741397851764010515811690743188302923845745393193803781369215580846661521717043174831290031668288142787623966063047426167915506605150640646742660372466860902485093286413915407626315309581382236391901169303948931384904701143675704104333216936696855511392491792207250373083580616555065109539352126842136567300114010259033277418764455162950722829800952102149017445988091 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 2443969842407434801487671076719988876609463174991515412594754950524611491672047670494301102697707997179630818781004505595341517595711182817545703299182815795954071129424004836531575083709725483696315117293192296516689289499250192017811231706702412672569094422281891181558002249937510142568530494569006896494742291191722001436559304210926178260052376742075439657526854317986332037892352971044819435786127341625806603595412983365539397522561501786267208858298558204642151453127922135541502950268159212774501949889802624244172847895068004222672306802846565277383814140576762323277953853629627498414241015338468709532513031202053455608671354136158795967574404817860283654482733091240046816921560902880492964597323370113437534553596148015502578644100969165434681621119943434252665772457422418534643527005422914123548449375536989821158396935922648488265622236683797142977958144941662835271719392158506068699642340966201191668611147064550378926953481288108233827532889657080225742906157097523974506753314097264282221033635407606530543180019516341313492385168450880633413825176728524883523502773386156949783549393812844451236144258202321912865550427486198772887639049444997166786881296179418733413347741800395271517874653112232145405021217077777600729864907444049233621292375237549160554736180491864236180424350259678717809446119256976 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 24988699836592671522638777084067053395976567159947394930369483902323355821971930346515037994732867204751909291760251271403538415409647244610680964228718484238591508409328095614414033740275158021000796388686328698539283663216710894970503424916702089698420321338965379216776615821582560533743574641775721351572761137051697814590695586130054626082175806843852644006197434408743215145001471989479438113568421461196125763221435588763358752752833963956358275486994912220386798843509699666397928638359700458399259821482408724168725566431448873727630936275764464969312120444983274393432268470743470776419937992415226757608567618050075362150146987137073365145126541045524912671549374231121327261071000915936911363148143882425982010358324428415805582746406654003647229008506012847359544550502467635556808988828645021228079512819548294500812016102394340823158763979886967589004426337177973074592940686923515535317405203698061005343693657351008362773865754937044378403126804007856732293340027998510307325085391779651637910345306646855444089892114296630210138530314206112615627207797720902011766151632647723102118999075305469173922535116330854493236800792719236715254610414969444331283385248831083790771786016315642011807335684868565622711773750714500722243535654186366667463234919843505222569952882726366296212614279109039552928349304974896 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 6106022221450120951552826174313027045325086104904752829799852795980581382430361122165946899516918518077545113528362046312043675592730802764145272352611889486449068733446274563051968968830225839631228337211455244502964060027643617646358646787729391834230816880636004804841724420198871339044762391363439851359234560025199925677562758564028589000752622074376807770182026499123657347927642278880720580116745359464813821044540916893773140797471718708706841741755025970701301811428196325631425439806891450298780253519184879052264326630039342274616981167725888495629648909686880988436549491162450888029249182638185743311852903931463312591989354848057243597811135957324834114934138167752482692029448526104698142744754065753300802327374241383103029029531650353225622492999424424471509147956628769983588674434023974212237738108817211602966271820044638589818470870385209966411073316228345022604908913597972043487738179956510710081538262139620460656974308152668551133047221015592914590117144585276596076339376113996456410346374808401844856035993693556044468858320037247456491788293585679022388451889268554655567022779285046368771067107239152264486674820940717422508438151444719930071931554975207695560924919111677560315260707667273824953708471970986348200549955560394184036528967752173098544738068863299723013821520813386522658797191938892 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 17096192928578637381578775845866089731491898894341549303113339108592515667605528840806442499522269080292908959873245009594925593257951167336508504605655750608679469789769473914642827234282657382385749938795995840694904221226941052986768369038469710598761542045351762561371007614791432353626745913592488875566663692331153133688150850475800971344275965327834355464798886197910773370340887986973974991589106858297110340148678033713913681704215803368961355211136757731956484869498548732655628766356375823483066282370494116195791772689054029654558343635613226977762682163279541020771902104514653533314422521726295945050827936642132174252744257636876165261165040948979358865331108449941150756118496017032147623114223003283834263034952266312795232207231915418902252857380394175060399702631425861082708241293228269789271696108672078687887780135353202158829005996540601683701070549871778577693025459932575670359367253767668217856616886009415495031237897729628878358068531855491599456735889054582182150300039030722466851350020043670549247481087506259692284754608188279845271619896168213285832113323516971929716487630342079918708419113049499849686460323003087817808386330056883111765669915180027593608274513182739617480155073705449579844348029905426068207930382730536131990263343099973533763112893780485800260478390690522109201286770565081 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 6492481468310100929970520482220157122893544283563268983592499606411613151673191551657397706244364173939026550870825112009143669923900999056753649114992952360489543513177838130525202528183694358996973429622804594889842672019114678226765696817105931249277715545708882055823742144144946911234536050538557900569432416468357488188121283020630049561444728137581274388446570046075677546418691285739201017214548390312682567779719897143436235232868348937548087288130084710254761362974590728758325449580180707366167923126186515744418116518728230608141967253942512928039801937798668060176487464425232588803540216224504519421654689860566013699433754410350362177352336407726246521046160566583141540881952606917859989748943826053351528681358047078819192096470028574134460979243094863770898070819854606229389458510075313145052883872850317157885763275462535951698997527580700821764441008433453050677582890797643507020604518092562082385466269282241544002689796159571526988747764389250149063186898806439388930783743248558564013261542520794332698968211187440927419147194724672597567488779343532684669754795809754154883897448104211636011972929074516711905077741558883902274620955924767452152182639236224746379251349770052756007450968940970741197082992435885330967675437820888298651356841643494320593502981592016334292042773698927675196879919648407 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 8002079742988991200470010760062906555855073334407325367217158430792480128279830499485854437011430798369554217233498804115945496687050111339067104199115602174371473085167574144216213813989153646200281831272585850298609000726698740341155842159936689530914164924441942241699614532051776233660976636727527164638824384845962885477157615242700070733390879542761969074295895100808967894865728027685614948446410699249652533013927997472506036765423124261800178540338537374446593588245864628664025071754687981244566723670921796568370747410611888772625684439224874222357445107985257092670309819958901595525862874503102722156173727928161743350134031955037855832375573747381072421555438331521242270086138214819539999575218599252671957814007195995939029289610073754750430876446195954415075246439245858429115032746146837761399103971554864990513774732122671746795673533737804259564192250855797663635703177811580377451339354611996143209574723376652801344526383818922584857075953914555129967474269521515477143975811471720512072954226483428666990061793925901248646381347512350084378875051678873376157516362517155523006412427080796138480132852349286237046888434877340688451220273435736945591292750945244658012691282759793749546188197229851638012865423206453179366752771808942138434448298506125972624830559266292504322986786446125127101532167893799 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 23694551372910004987607726904255956413496730037834843071526031653060986438313996153292759213842874937876140232402400895551408283278204194414070458427136916182399828789774870825952386452135129680640975859365382686953846163001677318408952849668870991583502678954335225526527544961278720465109523905301447982083308019175553325946260528043939304710761690230122481150658805254896493701064142306077497684836741090128473599984099362340979562780096766826087718145622888262571822659784531832456321753727632711483242034789149529932365691420130421099812935632796262059473131938498007337884053518010894232628747473239478307736650121386221828441549220645370206408387382434859493449600094509276531824550071606271853375379909406273904235576654758583601658802215940877716555216672506791624396125014246136805107827233514838307302435741619787499153264148351733936820089200229840744688472200816658911010616576737442092734452290701729456547057757577967170368204480924371201265498103174852070564659660523816549106202745094886245064437196847030350969591295050468939851721385867137392010877595519282440939442455456606722880267690110277284636254803121420895588990178990985810998371398154795955528577040019358331432453319458014042530248580940525736801658150180988409433915033123400235061773681463085693959590956709637556891073785908826272242135396216511 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 16782441189923173926595661790511657420963010681912634922783044200651388609478780834226420113910638757024996877208918885077850460356172483611930366824318254869558720929749752255401301639862111902918082492199995985307617788640210083495827074867427152831091320074001921624620315650189086818179019210566666485888246332811080351205664791482725450004656257307452521947355802086030271050430656076928302760137341427513764395464654799798361224506184372289963973100272671376225792164072458158471288944418244836294213475052696529713019176361886133133472199994604767439180234572932783074084233911528933167638772516302205785770868954300600047024297920953911071350038534410880449271418537750020448320918133860993779467433566246137591260095583246572903315962764443840023468790937103595566654474273379864897677278996319116726782020922827715676217506550873315980387063676372634060591188704185691044849086540333820127127269863221999831674120462856426757478026143123473844457431384537563048846735822422587201064906073081401814822070623847846857154427393014733936709448741661406585293894465119020727357043695702588912504132458853259019517050309229878547939148284970119581059759872580929874827314401957711502887798510493012430507882030089280824657828972325261163815732875500329858952243187905037020743881452922202461950583430575258963251899368867860 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 11013012306104462973990762393992684671473117788186081378403289369614199368452550462468806179666901207070703377212543859522008920425071436201198983379224526376317967806144365737243841576739294543481977101095320103686381005324886706895339280483727039703381361414249158819742568212239725337962457255239256763866431993056313471157162855453813391575767580002395864213357435074756737169852572784176748001740576857804020277056012678979052007841325216600315967997552493102562075423919207501007440400511003487667534174351514548362890116038738878328023170718727527534349273885037621642107445541040667605586672135765569200929203456256340016193462034985551514179256190033585887254393096601517233106843186332528207395061325866229029857339809430148953323393010411635580787688260684377259478509629197466064817418243127922948874490323825666628010265159829342674182474376036061534124338157624259654845048421855508292037147436984346321962669881712317342105874730084948390074703686312518946083183324659312114952042623930571977560017568350876343247463163668087282277141520334907257804623218982858318411364603566353075049770054580336484276605600969709100450626812728198133159035766456905938611049277377405932923169501974789025103941912420931931202180102133746915887839397143430436616775440027306410025922053391531855181795401058544340266636963742678 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 8263207067173432029438773871487900852914090495713030916701370525940333138909334468268356626876402419767747255405816873194245631278605584661312063149825578690905942262641051263180069206213409840539320823075042963942283871575715519713557559943398397398949287467947866492917084977364312346927275129504638015429074585822208795379477263941279751998038372975444651909312081567525408156992701294478850029659618980075188782678885113962541345352784335218265498888448688377186410689102917285563087123048347730786161018980218220332147890880029331081177149272681799005049215585632978407998977606961909124948717389198846472502140401923987458815740803833227727789233626494420509958337868625982872806515818066116456242076692736605525028376455451781609454415820662799740393192465956784684975510245991723165677993527955474077281184568779505402516472173962264053747335262251518968718241359581423015624763271034736247627954172576715063661780790760331667375386948550315459347653541659580629388010856057458818721248038934053067136929602673269441899096706937953221125908994208346484734394771072231218414467235748014365544471409941789271737681307629415318584375418858791765022365056711043956576921661056433786401290215273424484826862287999269424827038964426758448087550468392419043861608620374451230159205114791108306264521706252224638408386556876791 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 2069252086050927525090685198622240821101857422130180604819496567261281510702997750808780447689119578907447827997010762764000110415906261540472584061967292306279801177580370928193404045405682604131982579009013457448458170573517537082815544658375846313047613826743879627260563286730866891589426841244507504451967812164718788453880892708592267961781604217847820255482842794152327518720050552396195063115818712338571179234107429829638844524443899287963895609385432268790158670560301680883876283995516831640430808530624872736636867628994589665885316990791079687747510316258143372203006492636687982487653164702310198248183492537048724037148305949048524045919367448776914387560486295508741735314955228397340389939757406707734492598331178504626616769231786359736724947008374866182408181586454291415536551442656633192942301480155070500392088154924088950762317023352041365328040042123649720620391327748187830940741025059216369097826390463273962227741405568207956414946666308403369609179109170253220006952523580465493520600693170443522769229329667085448736909223941066856674649242436851229021997273762946847217234932888725392298471694620702506667559758267115878195176384819907387917017110061926863870582459732246908461751037792065043717271210214750691286413036427377747214682237890734037763813093506156133219273927554930024548379273923683 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 23787196040497148531009626902322466081955993514604178558524647739578827752179550762490899314684083056109822285219388309908015132378639272623051028645154453693535574659433895394976061692899293083591657929257653259994356829250419911637426758666615080174454323916788645675983250583628718059542292055007560205172940459535602233966006682011574190397786228970997500723370967124560762778609954848817707069946043922665536986792389033566717341891652707702372091337661146348821708386362389802117939099688879323463655772548228010719225223717191630190833557298626760746068297839849040313663605815258068835824385761748251155486790470539561421198570304969396458003862975846764593533996411526198052975999833168438441493066563653500852221370035330263086873556579966553710720553686476476837215036971864458484279869236709105725156978447523773296078020979990665013433048124399220611517748717456848840781673570984831282978289162420109280669831162556874913638103975904859760486270441066382082885150654124910557779132874179210379421695837019844971567150703830056815542622527212762596791435441039172698771916601184616662266886079956809199507250254181718953047125954494670103740569886178447465861133599880046387412692206492557616940858400898419937561259184018108248974579721626816202867782079496350513424148448344936611667248127053063340390134391580711 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 1413773138251861879517891082554784481261602009665235852645892877674155270752335197358772215086235428900330487637996854812584482622379394959429990921019503436073392106108332774727299697521859380314633078464412603774690340241669658333876599449325793103366963911594804950974930400921732860639346475884642645616198203899575173255840032337943398207424365755043975443015896892076722626582947430315315513799357109466453409311288414839740306283439022591112725530900390066708605424754459457251930272557399091606608118514068565617400266318315187447209160632905274734125287237950505805674718874640557999918472522998744223794894165481056298901285525804293402656073307984095018924684678675797057392794686235578465073513217480061093446508708327291707529872424219647757200332381884130018872279516223571662692074782442719327698490405817229336796160969080914231231321925302305780381784346149072930068112755220838224251213138168051566134866383671979996995962308576304875155421395977464642852955338844517699319369572849413709914236221034982955829746693579690098303909086174202587253924640922071383094093252276433026197932625902491499479172476696229821259641129159371356613931299007969585663795951671878710202511442592816337166661325677231341634130160109263625152895904321854410468500000254530974010491162093489896259338957080295372745298152505877 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 3872797768203300592817836888772955919118126547285621683875604530712247650327581563059511216892819847660678872298298674678924157723501623527727149005541690891939728011391403610965241355850433794397572974675813610953198199031155969780704561090532662276545000686525095897582587598368343647474864295840192884997811344682699477038052190576323674892083077523685919747517937611558255612451056087475686779020113388995408931960271363816177156021331819587847688748631525470358997415372521872630407388343534712507562294131348037973338511565476650138888160644827840788646607079380655925335374885816087784351494890805256041051993656865320564630461942611838557271718642949925401007984637330276833152857423590588157052221647607149675714216605494559476025402223382315155262697101690283081847362057650258235481124005273109852785784990079980577279455712091978055023672331722288284125716758819829092848435037122357067032973343321253657667389707535526716146377915528648179447768241070670903345678276189084184817609359263568623122349650504901640106964283119250245901228451212971731233179797547096946214968204214553510253990772043281810773382943801184615790754710625961807209663296783644498476267768009890597076619110362168485220623128660379920702003092021312161866106049664055839408479083500446431060684361000155119054024771172676750294006949423979 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 18442475521696936310158899140837615303673179319136193651000028431947077853421375335999711581828168315534923174001936793602487767823833307040486032003413360805876094689705998467964128164030947363487739468307389842062738363784136959505020716833594945910934174787477097205395582584568330768875237456164670588416925439638472424206033927927248093511769867256205061004285352916656733007403709344083193117693164493528613978746142469967888977054899680387428630232105044519226380827477968639854359782553477399982643471926114709083967200904653123637664332914122622652913309032454749962690579123933453304589018740675380246019705467437246049670304531004318197120631645672127502134320869063613160877395132315880800355656573289178868842092012330785888257975942964725197819278608154109883069746867324467842375347410983062769742444021846722356228436130108384748017178223836981747810119564629627079537440169969533652137423141789924018346647661715902935985910176573319462638572229814648377066249581170182808799629593589243353370668035872974108472669605319479823385352936316822191436433650453369686809974895152045919282597107824652720691982151542134246373732200463699836016434350355397078421961838307310038184974206448162215148283806364560343143087476200835415182933541550350501704095149278075379029042077928472985830182900721111812244904340567117 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 15276709283358199824008289221299713236793054396595974727653469724105775527453939487531711677878610267686621325263197257301573170711987495151640209809639416140966805310914937310281859013058977965478618143689511224313418923478534714487981897922178596751270725357916743508655953327076770482348300208308769277409837322407899706388253712776366137396876665120771385810612508015969441044903237879633602613429223754260169740801351229046453994991217089588304922207027499547422957052433511612332993915735233380090418069978099911103902070157002567533285197441510113303802032413827132347262243889366395026002252079090441791388669368497940381698136898956765056981828508062882844040082303798051032951833366974955831152691619210834875880008206355707337594536647043480301089960883930548121860750881838091204627339084558719709100767655534467321749646339731103985369165625593053991204076930961904105024908222780976814647520524432482018447877397524603980740816763668294063638101494247376818984543276495002571501887500372520836658402434271852909984274489468260086138867175181711476154467106958310922768813545165732349873819021678656107330119049789195267747312028370864293060813540103268111144428029805875491421849938106094938631699219047778547431241019148889187437883601819062470603923686725358111156550376061013743202618924337163922795016775274909 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 8573163358555670757025684930705146520439506251790433337739844284126709066957316253533267882726420783477059106126710321360302523330679969011788965658539729204492009772761248605555447763149565603997161360731859509436453178640027641807363448883729044955851984140073215258627015110378298938629383088426862718331049701145594777253386635174693213232428975287843261246859617928180265007727319128086370138256192007616814259550295553573056352637261956252922205208334537983681654690386334911977431944440912037646377554247195671491596997973132970912191914086149910555225636412877755113933236376090723053190328646045645593256348217026072433071791137739355474950546856101743754359024226905201976370327683396386926790522310528961738834464249989168235002585324808949460509893561751458215309826774716309932477267835750017331924253252718923909786385092008555200576190105257079192427699411395000670292374224478329849420928040909280814966721543785740322354538435993168422834527406734101441850685049069959959383400108821187529265879710257941146170215111571565808795594899158740484841150956546905841816918232639484736200020347731589308066960068223910500001492021083572341375300681501421903310385885878871506360071900962861993746562380774293022365625773538715669031704982839803341783796155632743647061493197846956453328050547356506655277367067631574 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 11122052248482768276131562763529235186459525140490444097164228043638891808650670059677810595946138101062125382273034971179637331215205254156953096703536609865808430286638815376965440761643892314317688087708252289062993096510685984125532321769624638558016332345283035135631517305588979572906566649747166411037561624741208296762605400316332116452915726926871412739683172213293428968209399332293494892972107814955141177604963496082076220051213567115735126759864747772337963100520579625255786725575146644774579959929453136171743724872582922115398264156608617012496573943963206487202271853237728495683006572431583477986420332073190516935651717031588777159420190939111981699081457042775198935869174392560111286926834109776012405254114590154801768077576343798221650260751636442866969933953281944221612434347784727979993806758630483433220632907516591937381444265841381595829561682767240204490575629170198136441936644177079876151492355267687542407801790062591222894347815368448132489044939622908785581615890614436300681266166474196815098056812295677830676810979710734089003793054637020433383954906510695973998189806915792252300580576172155387777937562497997655490881403349653973972809046135257315065646944105902467664817611278381891493754868163661589817553147886169703281114333779222459812658748741461351938189555335685472162171705244302 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 8648369010332297337642903671761243616626749185572813671849480895719198124992941986487289420577927938060795533822394097773501282013428202245775036120898649605513017783060659291202416936262981290848389774068130622707679418551186597625063774264452329132682827571264694405007921604839662251424490870197643110402988764536123970616392885129817899431781605591416097942797165831955537661084125699933731887175897838031824858968652698206981321860439127289150291281317386254116340437292851986152267732145122874239966654919393016522877710885370055258714108675334785975791715443340898700066519548720806849422699615805043972876274914705126489426047103438147497736462572458902231222510982204987547704524964357038184436532246787630328204949364329073969957538414226492960040242312021394177490313179755505548765498934951622766356297510305038612903456305812409911877130974240404659689219792429065033714776002706018409389670241642078638878481983069553180938074526422321919204529352619830899945962250937332751929655393788250226404528420046285051406208415141280732661068782160634353228942111085265146309039821795359094466915365795982631833247314506392948911398238465291724225389083730574091599891688753739979233023155486272975837776308530147470520090487628715810121522382456671313945938561592436901564804688780450099417530497174977443063386189808496 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 23166769421592078063934523233949662902161470180643469669904129361653647655481206154129067028022931443349538770850156164991416267016177485279041514012634407480302877206444178560949438880668281412552620728240273852861151742572043627039482073586153714271749631365310567076699306278347415372681781656222343371632089633883407525910741158515501973228984751747628149731851469406270676453214359714216253110226004216754374263001423196675741189243752582922015015150574669785869151660692912481639260287435598781705396720450923913343450363704829737267108026160474331994533202756381697663414197145450286119434114708351068578808603351329614688210535278423792925223973137292409357377298087572243076674312208953402069398344046244425496288890191298668978477311705786887631944758247860280310464798876077960898327560606884007562065552766512494955831882562443946195282659335297271076350362891844562980123886104660983357085439711840260368577043200785535626351783172125799697665103942198936212027303139943286728386044893224477808474976752943495180867426002252549895473245331099277281153190422007771263875199814711860088228866185554276253537369413545376189300555494918936500982700471825005610783604750652743572031573599472479464031891464769115859106563805775040140172131732191823358393363906534621677763731911911898442370559701451187733038414259097280 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 2512153569050111579276955367434112858815993460725746334753785647768216629605026761223270876716310812810388534341244298021151213555635528572077665086751138596053373778518451848980259134959478002364622798404542182575355485337399281999875293480716479783242401964347138890575662835822842208090959452514339941885797930378253940561567579765524650431789168995303146237676535188441341402028409154797970761905815904967857265600233952313743926964260340226065595018216127019111327947171924214944371618290610928036840753694757475175400530423993612407455713836711073616472454318844111848325897675708081659283774789269296303554584225931181420620686107089032716455830902231784029478872676109052480983466719919904078149348553861789502797381865713404057201939954180213004143172919470358751534182738312674159150515189825901732674900172856687832406512363909139256421445979418284342979229892887121733639204098515742532806072919742251435106969678743628820211241410324616590732614179552869509872323689325545009879310049006393527099898747168185562277033939373042268229196596857851458344136924022267494547791555744945756610072940353005563168153094221167215117539905688557211433693734206621992629902340877910931138141996516747118015381440570225169929261549253691678398434841267544300683075974735394492444290885810992015815482850621279178449911063474251 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 16304489915089211475310178180680460447476005604570354462347138309936881144983093441684130594397669342374193083084219585572226914158527050483098329735473601405905730567083651265681337164212250433345921409142207972706748815153461604522749944917708299216012467084728408872690239410372638855537268877164418064456566255215372961633006889976781939947139060135088622987626713799728641563489457633784509972872435255622362326765160908692674694845721128217351441520621510300452420265116122327234146295080533442241527170352529925195015625268932013311494528094484988392893023417617773750919089998024570356188056130223989307861645105060771978624502719040161931305172924355502193837402792958847554838239809817519511140764350429609754145334282518953271593732633048573317975754118666036187801616687052280804634394263913385113232577742261635673285142630695933047833831891655207441506805554308403802882301647774194646982126636148708865299148175839884657657885799345196303426476003467952823223402069005397201990225569418506450365995064995576754243423934791171127927970184298714100687649359018768697132042130638989305639416464158238246139298329921183396186737975435336146112935122076487024611547185078428666868914260167005506009206506144683512180795562890641372359305448967670511354615637453184917050225249602112173215113356420616431771741828323552 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 551306160287984226353995538400843327821854901601647157934375709624811871332198003524583607930442475167965644096946554139601415669249188974012802701554063657215161908120694345237734093999361270390544400681247863301747914226352189613574742108448654410589875720276221495458166554356032301025802589739784722310717418053475663107761169902585101302114642871193669066402280134970210292874560899540516301039878398369931675881670323647314299231583181208455728860193401545150287834095137620539700227443570746400132314867846007546788394542468876895071545083320354979617363136986309750502841014068157917078433665767878062059382779796288200485239575217066142293986355020291285593942565189760322258075724807964372724541100223632249799047427644619482038455388107203873381395088431228454265689049631664098326876823188272788525172004883263888204941667319604812376808595769067984927900469802361824994952990553786949966660036424706459631941787208933472823648749806726505137873940678282967317787604322724007194237306455430589512727432720209109686011057139851740430750531510141270687185910962432128903306888009867596793132457936439412675242079240518120186358507094434571357502664310630014282791748032290226885426262604025194563687076656937460819903701022115976078459088305937712559924429262345318062028279416926199381337730030598440291046519783661 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 4854554775747959948599818916217100085774918073275459210014708303833826550689495159961938883681793340444372907449334683751791632392932566018547027309579308281001626654475708081449237933941769259509936087875940135065077845973060223759398892560626857118414500156835730590348621314616456531848871353807367644731795522581036231134832126008796007012199841661534080515524434355555420682527115214560246198196976698219694695560152604622423205293337739827943004083415269994378358462298679905134478993578080959891669435130821354063482353304318949429792838497708158982767760179014724656164150138950770215677812992387132999175176139609065849530681967889801102479308781404969144826979627587710249424676145525470347751682235540440087524440022415082661179771437342300766033083068270234269271852998538240645686490646823202872051659789997438168136891761351890265338417632518049008776472169132234060249409045331451671338822446724548733993053706829773444745982969068724284821618962135970854684817449456040162905023434411201180544565195809907074629832215669229997827185145871218818976801844316749350656592865180250208045864959409276119661328266288076874977583466064032650315202031850848675917256227881452891058268571230973060896666846885113768300597457726356324258748009376038451502261176641346235495591116938239810035498692665442531257607751197028 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 7963443395572143007386591269122562047184772707120979551947784457272675364559527972196708110650630089973968752123398855843157948899110157192238419693335895855263491535810725826299271637961993096658334671455147327947001636845489958069834042141627124102883747471914572418763110184842692159467655223162843022832522504469881472891058350145289950598078091304385540376882099542344418660672920300195141861955878779428996340757735255921362548741527022861284635361891592872809909340358594166541572439479550346319906974336294591102460878623670609525165643948206349495135551771857327083106911536653274029687763944827131976404370995694088261117474910177960202180185447593497626730281605195399979202414866545998737762361287992471878998038711613583244532742738292996939621080819591774811839376465292470124626722563751266152710370449054641963928327270907055047082314524014819565357607695525833053231940136949892517805086447463955405118332274793982489594871564146381764292646669566240650824283957597624928432211734669810321138249146850731126223518017515984045305008923156764567745950155164116140856020031302489577847279388602878350163960088570803723664408568761724337801211937553866737701076409529287715023218344199363652813922866131945718300784040257869833389744998570580099713243179163535194170878044153395194008219651737456587944773871747345 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 22318005436713583681430386870235016540975061624438356043489475964135448923646584610452118029242227915400784371172695667154265653515526998320726574906238685778602138729643195145690867857422136966374101657796432369354273569393374852480312786720409780690221728072266181727577845074177015737926344733017999483200493671874192587208242536783364572731362497222734748386330789841053358001596529966662098156825606237262084683252209186185597691578809873195739899339859443171568160166707094918150135929641617919317449741242483434446991404370612226888762355287723662894215388340024541049020759653240867693224059412076390573024253677985688168170302320960950189510971249088780228346940975809145279014317706097600070300961585919027445150375525874514601856543285097454050981417922219313414472458733140112727982819668488072763965311124757755036885234938050011536007876307601155634356313868970623035147265207753426550621490258220239746491147423969022427404369662616403465200635910012590489144591307591811937331100961632856019553052541439805803202272489062414301271334162002898904664924800535022838216024896405964408373787839728438066537684445811543334900153399204318664984364034758265754131286736444668651572362092473717259724939843082639665891291497770462390589687051421612693480942337888676806480799845100245258828160402297709529941036919536290 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 23127568758097621237983944629924979483772223993214455151948385912707870238134316980630361269583968368242017311294253024539075881658207228876715055231346952903765119131310206803711510840011852366057696979462670589459063709793443742410108628614876856449724096968599165167578268180130782100626118528688136117127367827608821104652988852450249520095954579660130701998837429498530419821375992372247216158344324150916748889986919706183921732856175440636539688302531962933632790199401212237895856641055085658182932664787288778798853823230219851550290596449421029463599016267539878983160850317341509155726440063238229065585037378465512694249238600883781141268811416541416344891838618949494696015492241794761819128457802954473896851424241770021297489630433273629183671445189470107323053346217123324879836872759784958868875622215837235431799020858668520037837605861409134654186645818593474847967140129014760301618070637267493150707626761199308646944832484542948704562427010529138698691038040647380387868106664697174890043272562707638849562045042347712729270360404345703931152691412169408922048041172438296819113826274090540573187647943008134675190954576594587001968882837878654817797207608591979732920779882373011398395482030939268378802376498504606440629871060322638132117884317705477146978113330870124213410530767364133810925449209841487 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 2806094376346840801279270052273321461017137156597971164204545787086446101628093895873442733050269509182080685842208308049431226591965791154262194744330977993727862717046580224283522817970605406062326633164124841470997168443851361448168470504457888363604016359057008799781882130967460910217689798235715191895528120288191397199945095738638441648545876039122637008965045944836646113101733588189689826411271460676819590802859352489129266383845748809866935791911211320098284789677772025458514371768668772653690215448602094045067435079223068967994870819856167146033614250114671271016344458078606884407241714718924650710398455449998322011321110235308788891232215936711321304880389242719356524889869594802560941045539722200380579495995518591447260496561307153108475574354588288999405956148338292066180486784667007088150264286820475138604608103859131613882557232954974963285146865976519643496277210897943589790625779002849187957640757800555802355339615125259274714642117547517305095424696088606349317351305174971780592598401476597061420932129944553203724283387862293022890885037954027367161592564839984653714260975539517569747416013530281069653419138097047416132902224573568275955207723304646316374120945292048813341263740858506209157935713579013575365093375394651953280864445387145119219975665922416982304464443460653609036910045174436 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 20067776340557425972169826578444559650837176655609023995170424821935876937972262694978061340135689706767995021700694090062529872087009949814050608216839875884474059796545623781013893236090220627449948164451697457458809507185663140994451427340850918046736611965622083850726769899532197384527994640759149058316106947755375691124754197197485392090526151963097836640834614563505008500486642873231884482168769384295621046261321620706925053553560282881928633833546117466431916234453569983461417868825165305902921533456144083177745566938738044541853251643583663618838613937973772205074908397405913259272883705499368508444735764951942537107679926567458338673122863502729835235797299942542270321538570814587948316626564418950495414736179449654457313160128526694376376995385328955500531513620164344598963105692176138625757076375024002747955876344166264351223328342750141530940317605748683523406524014178015559363281948421183026928392935391522251571378008351598879339582337900325959799852602451045179978290240388295864143173221679400160231971267001454546213961860942349479966622343503724425902095439537493996038042094342449374655476095944171039038626329005192229303072237345461482449638182263343930393128601552882728790652694314316861193663735604419489551630859119252714806421317066063981955110182427685965332344124966917105520051078259670 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 3783787454007806752168000765649879904279950423792492924340241739527703291309791340028472459944500372135605383189567747370386971706256986711595369059076998399370770438670280970470599839778196491217539062963880178019920776937118266612845445864881235764041764047456176991255655635659522974266887167491919292135864920210509886685490135062141921699966991612541492054892834309624829188374515064464897491995047821162561297095124814848207684807841524499593886477221638990189146462632597689326634277193872532008175050695756813845992586704933754261552448982682589311505569686337604025682523481112111023869524271839576821716038255804030571360840499839864905705274617262856241973240706684953905271648796698807997800795463011590416904530950512134444511267749536545053714318423529613175939282557570915459943496709931732264794394120977886701368303038119512472548523080286291536221218368379961258756417937548383393997552670566856320605758145879472353036775606199028108207238516608117035725139419200458258983602244033475240065975510558592567418129744360105498782533858393709836271156450345257618497346811917778258910091170968529883318469014524352868273715585019086592800481536049126077442601414808666353291422699784789655848529517170445078782796535646733487968435630813082876669804775371992534576536899906685699490525858863646089830107181839570 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 3126811933433088562800964945148097421324594602345900728836223402852512759980460380888915172141630535222476162503127847989893362933243823410732351735374160842578791163234462132197565613102872156927689700269348260109097469917285274586605184598015148726087946657119169605974579412958318370975479284892944368898405881723846916570407159509548287858093859657382923046714525614659219053964270382859346625930249491625505074586330408318952238458283364349534046576215097291648307005045629228250998078618704218665798749138018062673779904221848189912620862830589019322973669333951664851195243093347873076726810957367893388981329938618783388031859794519996492035124102495237826523832402675712774281398674846570012836153365430701142679695954607378445158825113821933329778941330941860222504548047228103716261942375890271875339241808519365055243148894339579731599512281941756348895695077788486010289703382943826803375911616468634168141749978130297851346921503050334168854474920052151714082618337474446201539877968654439631969346755789909308683843412760665678682361647917892801747809750622521553261857148336833622979388096622339568590496551587165167539936357583688167122351391491123979358467134523873782418173080577846987839859682067821945916102703697675514223832749196199929109222233763931003888914423859647707609039333567172265699479857038789 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 19241906314171227422418166395385970144164773850607102174977440514579468031788832878985766531046909136249141817251900237830000835207203146956007802308399102460446823157157990697799824445994066443291895961404720642208345599342343556837104325651276787344733202763091248658674983421082312527823145608925790743403561336190524188834265048447368366328796430721587951441905103685822223475441475276912935322186523807301728076404367654692462242609503038081979040612334892858976942472571777383536644582953708228769928804259677271349448851503154729530839213837978664123250004364111231587493599748226432424431497899051311310128116119679258759493355310449134600537512951237832909582219283328924080654152212825059340714069829933995387485909000723331437160120990075453326177214349441195698845060204556689044823839725360306755698545664608808804555878978103479370690467888236786576654057412682756585074769739604826988255818062138016269896572987880643384006971581379720873575660576813636533084558865064088033316972269990147321297233753738763843479229094635628874562880512527290714760050954278393072579093173537766504814115800517149746812623966804295461677767701715643042142753240013554831272705379508183116889516685983380756667912789295705153612305673669470972866004747972732747005907233984754646822108082802911077686749543250378218024427593636958 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 11786032098963660203961308396712817901858187681412579036551200709078674799311748978174305718176833886620282694715860245181286467244130069215364552308368105003794909867214084515152771785671836547822054849551706834845819996807979305571226223417289312834473046361427078561679777167095282065643170126900981251161752934215236663566626153204957808802712892917949958706931579133324301072225474325124664018517506668253766504312363335354378182343833455180200582504589890584322730442833016137772189387504535940230345179248913034096511780100956532570644056188324319514352345821146648308111331927254261116509448841494360735665006953306760513574323920148208282313066466559279476952744389224827559346973037823389221546861599766423901969395885835000596119785644843745836521438213721649042822226674708904961365749867761039407353479192104244458943725401838748505813547746791211090789522485673244064436637109880312413624742771709133446925810661708088325022171143906537827511020391758945156616048830887811101919496619954970979919460874532485093375070869438481104645357205621510464118273021609099515710242208564357476384030021411628984936989827166539709472001039178297856729060246045968912783395867692225750716725380177370003577033683170200163305984446025129392950402979045086201684260398274905849578275741050335562759481811345051625813372603492385 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 19077183038779112437102828371991963994191650902963024289510411460387450217997075836826805467787183452212960542031132605748913830713562745897928803894674415669898425159190070687743704755671616757141280032776943115118181568897828172801164216069500047839573975896501514428994738926868674906930423060340116970533979606958533496765376824714277774419334097496053646032121857492719348715026702595091496631395841981323305396770682168983577363777220068926855953053739191597427527366458627782729443584748851891127307151980851913544487437425202925413134578027025497295173932577513829493609212741481268296673718032621636608385596041466230269279442629713007444639826493250087900725386441867006105600060489928805439023767305524180567699410611781612093030439569603796113455230702152155114463066157729526144433695901030763859730021755581626572841718326837990399250894759982710145786962781729405161807763935007674071938758006941513936832484215459539884536269525253649639583740988864066773397115826868091232919233663370961896592283556837030307404612075766838282003305561905100095687983584508914828442202725254536212343450236613826777129225904069775845089568611491340208659148656628341090031627708187679276433637917120414412577902923868572478484870295859090109778929016174271168090512471247954720666812497874506306721532602395009153504094697400626 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 19538586397335019105233960898266877585504350210156610475602031125177866285255913291618561218540206989824216503661188021276613024407795320636924005399488817964524528934284426798930373826125518124379259652335081955749289740626122054746507521775795528930587709050722664435939536362748767110623572736239777684228087157683992532075209531298155854647554880533304204365444623251376726888652822675381810429852454005452589348017551750493511240023882194383862427734341916798257954116219893845004831349086441974419246838439436894420899784849359941262212231083148775392713866337654652401125815198035202123322066529146880203911781013221308484515687048194681159048851780459653776547557690170989035789557642104208673559860132404173167669475612168292084714360016978726773300580151086881152549321576459771372817389077516970428452873348848621382477286606911769580361223283695425691326511686386573344373288662607618829725246204560200786319434114451022364490314599904288358104525777079832129644330636119798138575871616158818024210267555638446186005320096589886865081337702597361564551348952534709979432061069978188813734080609204874661588596058059530389234336988747593839819402530778479516330516028286382171477852196136089650640619765361877551813989628637273626456961688118132270132894353865755304704695751571410377517340182850781224758937851213328 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 25055026064957300641846876107213512960516456821630463839342711614605424992704124235519724319554191082196494691153406217930518062526651233583634505957907794458211754569544770724595286535677618252807818903880521671010299766308570378045815885902383805999472210188679954271588027423447322196877148369229501410440793089477844884433939292682165038073591185106793690009981264394385762827117096804741299546564720852987120972795873268334331553875574856735142951666056138754578291539748554362463461647601926871250801819374699474675944697811808036546210211832042486297506094627869796432822573799554576219791249500237747245023681301220966647419287134616501433951016109933134751268620737034086088616169953516235217543518293949408041440568390524909048554448466471781598760760138926239081786867363845942478404487685685522863389789895850055946426573951632021184261651812801581565138591807383324868753414522023524453124524629172125634875820645862622877815498147483371017078107921097574805302236855313590897899213111742670946215288549660375653928726606781095822276161526951945148054300159235441797051523496954845642069767631366804309704190711012439879522929014344023227150573185904825367491101833679886264798035472113972234165034864578455139478796978816385252441690311780597497475166839335709848244240802050154027510021030364007084558482064690173 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 22506461607112473981253422783769712066434602063485387242949641976577393410911008159939097350117852107228884629793345737391577589549845493706661237630242086959454081865633846108255954751274935205844410106059984270361798208810556546902050704690549374849329327536092827362076072239910417142610844106016079181321183069247678992097059574993809684779831002727867143788109223491877753926875990161213561634408847971767752741183486571705866938513731217196371822871585765651260777435622642831571863952246888636590837588344045816635862697546980926287321859145657781839333403830051952083576135647348757271999616865672429112107291334400372543161145609136007590474419736813246096229968490278900995065589445797235460587433958018849771061228056209478467735733439448717079855379419012853165816920676653276527985930714801886118424734834004992660164162432075059372380483087730202575906170734110528626619466999469787089523240579203344784086106506205662429807550299749596512794932808092474778572425467204652849710364140510721193178474041337668165173360635580683467944741634986564034583041195761035113569042729076288283536252927483828184387347498517309552217409289594029834924958367801780463341806095591052519863526925280902935974606438577015874979259480050991668650036850344273762005306222782444066343268899580599803424721108696234755043019991608297 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 5597448737564805809727415526396985924810809954432541952013120445080623709484811890429338849296014770227954140639068318005603405177311886064451865869326432334829531870660351018791107210419090667526358554157914724935254276522394416894831214369735901419299350551138699588373103506480609942029015371595435572324719323875485952395065360861197146971993151894927109900269631623744728228250154263542024092424220037897052225278759227303763963711910008775092244220228975080925077789004342788115658312937305625253459046542540858892008466200984568069914612927525520576715451233081629878775540605115696791040948890532336590646488014989466409625841495937383220321891592062078224809536563805339510546418165912396147406184197016625314400920010094492711890428957416974599601635204661950318232707104904749007682488654384856268831249485448289805868658150185425038448856372557505775475439790986978932393936475502174664943396799626595442801046235363574285245647571403860652504726161800415935276402234907846058116969422278019750770917335654605717989694821366226906326779303668936609399354174936879425994408719893327587340335157560381411764399372663420455583961561819658215452408350207644369470064301203437391137254496027549522620682190910604870213089957406260714372407200150475021903922614589347166786737944270497770885329463272785266720952382678305 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 22183136514212141623056031330330803211512962746502016199776359167401145786799884207293219713580201649876127503523828614115136526254882426887183802883957220208249132130428343016828744851737992429724304196278033786115675939612812753658515698503272714832393577065918596984913838054564190319652028663931110312900216628584897045332710085762351299726866045245152765433364387478847578750497979927675333704600535977438882674666672734954288717873978290232637317884467245528342797031304684385546081279214114469862609500736104926787284401800131060759587360916617691315386680201414789652227069766553343743451714914233137739839118356551775035373291802058884112164836801659768095287647150470469939048669425293802298498356931863775111387366535339684904704912722382314580836998503162497220623562253838355451191478933455368930708002264667248740082981203465441832714644497097310076964041455815840597614736834248475849013593466100303311995807213124968901309525089322842006560949908849183626357492410725484749589028809224543757104006384363275814363437232433351842535968209183607596567637141378721181602654478754096406816955398921287360109161798801597954078024400428794874631396925095378695664569852002871032522183504446696935718809582154720035303968337138608263167557433919166383081108229085451466320871795004753372553821896175699496305018453172282 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 16127995753847117614072715878580687156551469388383867380339208605725574967131147431235031305877557574029523960999836659415710530651255515838240734823176243200385530841701489587106138612743816060546408826605398918591272866296547133761700493623293383531052423225970870841399614115124676963089179612210947802887666656520607039033299307286800076006421334298870901276385278338290727336011799650595325269844412218723441782544569037094130792916092894488790172160531385505853409219947716388732507699273300217204840926483996276719468636729635597418671422136430854217717604087879378598664482686100281386101893922982446399430581075683853639673479006020864648911826386218855600672957559638191567276174875576525688038020891514711237278334662189312687659649533705574075773215528086157443081872906635912682739642218772381206192068728507432671144653770593055016537912082127145234347650023645921035706115646861777299158316207720538635209883229653812473936371711713736068120694021124459603386886125742818313933559759580291334402204840960458213714933658220754906532475979431488845508957506833352608628259339591801059972794722785233905522778649577227073046013916653739639137157809667727268495941656147615973773024071976869918441035764561915052123119834430329307293921745128374058759525605383967508088199785475760387345452990004901123210322406558167 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 8541589641719834880296251866655257715336947493776369626557989086260648180582082065246697556514530605005795463369142202114875857255344646733167151322835860760037422782060589933004312480878889787651570047657161490207747029738138618882740425829336627456619289095222298322874578742974114660556550987091402013542141454893116211134149398966375399415476371599085205316566040012004189668723435939159084534260903674214471970706431141777556855090837110973733794465611733571333585200147189082863276370600431869972449858280150793524939932009332717383091634374431505780073566933590906778710092841341112802026628518479295466947167048871481628803904809377235723679615484625881579941167580403371474714518613179777036801634746746091725154004635815471963369833371827756718607368560967909909129626586499519496575426756730152517059037265874283696149714993978370215434857008741203667007706809571418850224050837478291828477372748078173521998235217300258616648987139298717067888839829413832259865702440052762698012835181895260649564000174000756713437952646098519699212166746494187965737114170617900649638381582716298512969646760321627308432074333150117826090866609160276888405945079726334826166880963673917208197305766933852431608183917846470263169252315701725265234074985993019597572601146168061510608080666213702058202822603724625847675175984160210 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 3118039379940308974300837303373404037661195873454090725223332652130689200581628843878638169866610079772812781953744860898305083888072981106331667307614698101649946716017273023346713110369067914606565578340587011887547270953158880819174084242391218089117611913054135296298752036905142228014949914119364391383732286464427902620996731060758084503873172950930038114706683837007467784052127117831516486243969430817713922349405310229317533383722355521954339307909823278155148899038817321015369726994644961439811178930586353365846185105333954660384273076646582568916384404197987116147867052688625938362132138544856679131120311983890849604574954069821987688223999767939069696252827995774668994129853681026549280440262010333556319513357437432445293155099864422129663040928122348526214931925142258914928920992476648359948889640849814050988773467208631135235443838048261200254387151464495759107378657259775908610712728455251932258283942595159176234733619382534164432711727621222507211046680924462693051428953483655508620736180730145083934020346616602698436456318434136665112373648294536953882792397389528611218953404837629394969525170854266884915153556319856154177476099248601472644201312145974680628574031533797344803616926580418866939133400279357189912335412254650508739095892604007515449167682873987020253641059805696842620886265582867 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 23457918250977041639729061216427131289257136541572039132450635755982587731269254465996643390512046880290512275407611833670096255160360211308311141286585813422774115440276823074287134427844539759085627600337784458839277652745029976857731304417478380787803976064425183136404099437282703406086355168002405196692359974477231930952299806319103516992884883723278568590181214808061218245942635453114499930379640963514391601873663148975885487637750455268401294092311188164029678997121118125728495992367132718447619562406679086546959570235606557627563216157585361118391548165793454743636105663684656597089248542280425539853072983048544987060423437585250693287110565493072374177615322402385160304646102961239236948750968366719218226393209583398463512945853903076321930939768505609606507942616258167344323687629207615443475213193889516057105506058909198805736209558384521816375634021064157862120491012465125483016711769131006347911517125424653047730776019205087140027447480508794122834296082165106558505865482681016223956717722783572747712059727334701471682438259065082572567475830341269612909730798872467600509314690848833433979174833071673629671768387774834458035119213176610158156382505085996446751112942628349041435569180419197833278043885327115116410824259960748697621036028414112089731239678119101435651466486303142164214064728578266 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 3854402022748975861743522627007705693962861092833721493328251124476077541760714940769716357159235026021819508369474478490289968058236620835277333831210028529606387066197880561137132723808671948385638869568614136754739321616713923370225137670747575336541963344951607129756958439627734206758199581107470261695268823467001783937832735689414049681481427283455393918548796406970740047582552941680009940517699012700945250834025855019358624699671815069745095079789774602021537078707839979446683484595965721892650964636186941067339810107681142043974606772447283153129433896064239250056237651956379552657805770260075766187083369176877960278891120519047688371495164575684273156978381097330196391397922697016725635538604465681418625225449441385155297634956108412797733137608312591310187543482553382612383560793339586082347542963056246976838004837897352084285720403750461509403692853239911403992726070388791198382690132360661321378640230423207780299853286299829725967831319877879522230031701406490498834237106740533788473499528070321543967921280254220427071896093565709744820046064618399123096510097669649040141722913148195922435062465131673569578373138510178518629226375609265488299138825729843117069372391824239664208862288264015951807753382072455361565223436722894004961101933959617131264163508412343528934505062380870983429928094981529 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 23640693672213867992378539302988143041398627872521476062701069834998617808345579572703075546112738999904845488979480003168982932506243052167590213684082371029247777780668001742272931277152556155619439054103505468109056196363139850992025114406723203969712781340204917561487725370983104875978899252006397104030674049210176403880328820526504796074078278760521467760120534311377659981581920966354465041969878337976475916187637964137840805429783990396826033745104550833608203497418615218749922467196398601256606722941880941455181347499880526680857380395183712654664185994279361546919133371115687296521612279294245527458692887130575113745314540648684005821846918321235271486347364533864055226416486373748329159265903417384503910090672795448669827720277154086776442758375847133420028877773015853438731003659334553156466820618844355998207125608188793992727840375966074171897378164065792326748018850390677935423884750218309170768075970826961946276734446102029337997342798356909764012509684091519542136728034186074770797237175915003630405692047606179195018787072453733488633349320074693928940057266430677057018847519897212394516756984562102852162357133640473627688551607932663027997818090211196926518632387003291206803171512480452855432782969880700201721978488826146609048296120294229596384731790723369034043921874657228358650203585565688 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 9082426767375312871963688544224083479079770198508688180282460988824364147450130532831372424043834028923573886137289522676866859083441003629439507566814372553630374939544335762504915995999547346783588049808157548261547250451163430836363537275179509570299734131743029613512269762169803801711565465346314112780948764495824526380827764966647113804187776679504791711960573176342680682972576241039629865808277987905410394211673626669302820103474207579449361733998949715938773405735585456386700525088919696422365882433784537601959425666748141357789183732891756547612178437681704422841352974884516297937765948523974190271415313259834968753554877078548706271702870336766956249501745825340547299401033417453624622066913843443795624369846772167435317499076930096699009676737512342477738273749158370026448311368188390103410340335093062885603616521862477239537121184725938612918569603147053854861862726049104844937911166202524626862696657986693528451492925454218304186270117728868851164946070753366989203473529425692486830243316925991456151688920864730471141811674056914532164751794279066484780114585588641042621712796793001474930053925811688513737570084111707689966901109831100608635290985825877512406161234148745196363646731874087597874673205084955707972409412377704893481975841866821095934892587611938915487531068549632032851834716642726 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 5263528217701375799141307818033303200132294229697663633936843590710744200942155848653397774499366663631404992144217491604025499824695797839069112377829830669058413763066309423287286257537019540329634457093993460040678350422828722349187992652782452185176417285388347144025611688069508313583350826558197011426056731875601880359601528968571259662441547020610848381592445766697309036225640129506109064434473640692177447574913868980676237355485215758587832680025455426595986786586687954905159553667231925528917901889022824772997362925092308404135972149421399665661113706395982218997283061196146532547544623948256329564132725828062510088632912383201341538073471292931104409600940415922255006758699019404413553931645079486082302096240327097135459227666317249819833022106111073035469500294337527870568218434785519665661457369708351621824495004213758895195103660135292192542654229893822278581942601945496431680143589109111999316360442356363354724480249802139423123351615521773225181531504216007980073691466095344153966539367984306394016319880180195196949103618875886589023792738003049003944877783889707889921216091438781981775382234333309901811845457766846206820043738423682121100839419067759270837121752189617392116696638630278367609219146799234062509463292278038520800943595389765786865427362607566631703131498309103099546964706339545 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 18821879779175037058520946043433337377633196780350899889559776716101059986334339188469433303902783139494549430541807899030151201122523047121512247780195340821436559974859851698143046038183469776510172309695883145234622927803516204271906034223876778107438893574855129920277307712226760534267952148229885586035462376081711407336332908312616941473751489340791809562812014685638338522679212010864043155311056799517205196304589406275445949970197921787608552316068113905319349055959641968792151706447662060198155601985875513448183148237928883318574308311547990290625059160060145649454216152774689314101364607721970622693049954778334095687705557964132118328834210281924428258712274391128416024820361521965931712729012351768203010673866577825952402358833395529712768785835066447355579315438035040708686659264693048188616028221379242761982773299386154218775725351686882572995555849644034090394675687789620808928176224541215521134365496488344480197324112299982596714479882848850332421106624255918543238905294315842279694788862730015193611615351089843330362421300346574496373144938064332384198821319373102359246021472912648228858739017794199390823291930035878011736354581348510110413527480988331693021276278819397156497472171907071080587996393591633997053220158704461895859273384555700344891618671931055189489869007360960879323797858361568 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 4120732067768582710286702822928090316651734521412677304221302751317887149910442490496475074950641729388844546739776978576373130632294341513470319737314515412597206524163546625241804920516005630921878258702983733098084583864005908351079405666877703818170698056147793430736062040195860184598463141679707646148490373207291040398930043531202992839234310587073976921410190012625889834194609134687530451201796537936163860867236746443884383018127481930215520072235299667760854452998712552143060865775919013981285454447141231279039051469841153917241809477574422240428599316820055205275728421501845111231171059496134216125194096435596611782402084443428144659229716950855463844937640939792180530760559938023278166169581840176133646780351391194465884267499564329788599800898193089875258733220985115473544774499164773341149389176079904060554541493651622278614708785684413489768067808712730631746883904126588308885838038304977831124003185619600884116194752729947910237487472054578235913768640425757599739222036271387458220646825230747377282836156425200160798798463962964550491938091159442125075757034491328870593592132579294456455467605535554921732019340745666633734224652693482683956970088318429048189374571216653234935261465426915728208621672862474550518739358342918129149175541666592884367424550933435585573836215912215652561999503383761 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 17711631390336269444129935298799900532220503506777787421612842853036120732293370842772520935542074615413359819934210523803941930382526549906129691578386431659482776824680819435019135460432265191638099969120174972874220550032979408747740257917041198792109176428071555022373441174276745292352500920165562464573770511581696751319370249186719549624905625680071243876810742015087603846342416858917860852414376716250433399019313709859986540875545163550580392597953232175006492084173595767333214255164878297604430779484424618512342490395630241640660276317529113412810933229112082952799764541604685911042554498688052430763788457833506343769558929244339920059155777478768136530726903037738339625006407329948296940262418978538555152530901086996993682420301864961760504171425477603785551802174605181517068584179233150769752415176483727711209019199336491385240707596306103425088676258395944126307220445838120997717987623438780245809761744438803793612204084445394694057127356771323320777093276904506776862066772691027599274569357036436242377025895416738502459133841651268042846242668793986481683258484629203048805996464566163180416302502728919895966271380073937459400280085115813700939989474125790855787519948185589134407106405599519845512697792198936046341366332459460138019087655618888635783380231854304140692671448853837979312195324088597 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 21867386564723974703267364643701291543160470322598225712829782953208869478489690704189328063653763553114450785408722933027511629517397214812780858983170128317965612258783777666368270992608282077270819058615717329160569954881381923225541611619703996186548633018623112070010262881210832246555157829699123161765266857845051261184113292309928368893559434475302846328739891045158681649233304861702088929008903018860899840848318803863344670001466379467646492791553977563948900222687869850634947022152644370327928278792944470427190705299624527442996226559911573930536453170487171107027661771404850768345036216662133377099104803399893339716630055260666502865187748611172972775471053566030525555620977636984263084178428546505738130277370406167581514755596585975160448986809689192023471499122182838883546404502148997864431964441919746993527833807685250748425560337743132392681369531165180795967691865372636792145240395100917609448026645522969375955715427131570419732750163473335312188658229298419302853638839713722526193767085041885840480375013468393805174706613561808785082073170722552909070153472173429146177650641293941325706444935166959463514561517802535784431926073432919682481259740135669085351200706579638257883948049905529807455799844014210835208126059011457783828596514828797399615351692824969752774554932973771548446439511061810 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 6419331048849478616744825172198596030002602778615032691536273934303865919486048176104163263595074020622437159726259380884530789208351712443163547225768303583235875376510758615667315308625014481374776609187194312219572956413995253309146137313719802407563003977454597318570876602265795836110672859097619788180404856127793526343245430073591225999825900725570425633887369014765518010813435349957382215626598072132118788918474215505460952660988003051780124068538882701604965581731028044771284372381521139314444420313195150857879831058271140339966448956391428511239358873023483629026718688862943640919278536752248368867625164057217107095873699807525650251783083648274264794027051107763730164698203377495448836917290454844205347378314090479448942984764176046141143920910752125623670343573191616669293748797053687863715954217756283123217848203127187151714319318174172797340247010640494941557303719938015181667102418880277851588909326064230080313664876771677438376210899258379484478740679633493734117665248338891237885838360647774567224106011206758575829655811479628054318671924299575367301894083169752800249227556350642778048883973947298879845500020695198835840496438192614229036051098226061045410499567806325348511568095926876481061713337754827977452399293677709190016485204821773418350682235044973722716895517880939879095299302370135 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 21258142033725478540262482670331765216470848196254868505421983343416212298869668329755191803799920288540146570248040289823761706822917143388173576403780943174895293389179957705437803871097485248910587510823635521981777145172191645215858468433432215543665258402990663222264660036818634342922318483550356687969524549714064712018930175591683493138555860118815760350348829742748353215718426643237883784583149471894102727370416482503534178326412354244017716912542004727353967480849490042732879672526558826040687447352905597738124697133142295522890815502019567774223471209303567758030741637137747210547427765555588589691421715965116186307603127720105159840689381094950683843138687756995894968555722552230675958832738291126342537594223406573613390065405976704348083815285558953080883515157689322249310814141220361402390109241604282758041401541238767597109125402654219550764657710431951807944775513867687232038550564065821887123296275885423127565347015722516346745533984836326193002876728570591177952573788740824685179924982245494254639462616750578959973397977071617169033409110914336503756701728972730057343103879764324312949212272897691550093471689126598669586377076604983292644740365494508574516574183246310615068985027779096690591806521278050667486695510581692520516566000054997516174846117610301337706988277947635614027557275357329 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 12440594548443013830174823046998223882910257644272942612716710641219062250036463215558359432057411628190277076774909899157445942890817464672898458033658802623757740952196258723011860872549949219556759857788531626614928211062614626832115227374307890870161184473948189963322054350548421058499332447174105854597655461793269685089870579821714384311530805070974776975432452884346167256579401570791092041122966043673351575210529215679194756392977929315879291395097583269249108517662499532578631352743803646872394611356687161050768707912004088448117130054100266546671956781782264934665457899985161681417305249981513625732516552693171267013486849195953669886869924467995235198386421751629729720701977521716377671695870638143767089446322943816109255478879853290292254253555376523233996498289684703946738447910593712988348892182654007096905305979221393797286437277558083574125320073963509383932597531542892053319324874668412467112262275761596050010088009755946603797321577338251852081982394105841853288956684593165423222362689609594724982155046013245567973223951370791653467321672956959852183479597984441702735935724871919666757074302223444932524216093916253505287831734252459956459157961856095451623704337125793939564154637191865839211443423332113169115096556409787698837938607138699914370075232731063267948968228963156913709873832872847 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 22090046766016603384336852228535574272180838953794634861012539887557205653427175945924940018365969480773320071651838235274326879812585582603412739197429749554302082449450039064200556288007974522654610665637021172165554304009127123950708187976295215813759559107891186852991482414941062380894634843529281209935918534640836485839372732826259095630289816308206337123499806948133094845468739207921722606782761542086129229736063784162201207691338416236441764997597388750339366933262510604026827762433361511505033384528447610687224747155189355768356881212851363171712749111641076373737958383818170305509945568977683455631046182613279414719983024210208760984587900207170642263774321989044017088888656579669110480105235811965222924161463042562794261844154166286640546920306501606707013791050715433244183347770013832228687887570280687432849504064457190021806751643751567610754189172552533674427716578975148550689024833920683094978771272993865557094378951684684080356233471763676932163875003119594155320231595094583571385785711385129334598557015273775163569112130308702996986026254864700234009598289424067136448655044289713020948082981983496736321883836788948547821918522264905381672878520070577345027424736412342685349023721333237357728366024726911941186177469488377095249093014680877431705066599216811903795510159896923496658192559478817 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 23350708109174178725415686329140010854484589723612721864671767640651303134013506020299938369257366810230102242770055002726673968249155817880086151972894473121064544112847481651540347096540814844425592574195958159114878750426742675531801276397493771600761226160485614405797517715402024896886010330616939771243588111305514091982934939559278733810275802494518917053004523389550208775092924112409887459115597973915428004865886153671324567066607622641899191621754828849219970283031474351327155847730441056420638115151652635926359199960132057686880799639465396383659559691258589128098556210102029291461924625959468897675077773615010659260832768154685019431164042185053035935024622317398317333764412671033381474092350439720952234125036471395723153660473654575428289420365487030254457390797931903901295170486641350284496288683284779350594647495832344528513037931043919628437650443024426969373683523838761122614273098194251286919267853741524480890957823598123962356961285596731033496275548410722722622051834539702846626746743030017898452781023419783499150674390220939141557781157442617418841598240119942556520509780322076381370176121410456203059365001723690148950466184959632203889509792721800092075273114278314372114236016790382554959444188221067834159415713946148427094137424675591394261651609291198812300935680906069413282234106692204 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 581835683648629011048841346226321776828859036374643378513346975888157342151531207433337508042772195724635160451237782408231450184529941351141042795884709583285060401554776502494907055733064850157273913070897490182630291803457618378645793342269328330550344583415520904310851627834576154775057489344336246623351006018427602196308564673447330157794734335551533596371364303367478184782998673994404482581023510419574228599258710554730785422700832509979432894225022241523503180468519497471667668408504680855337302465978749175572702604094718108810616258409143395918130434508750951106470089032629910322186740867311951057817078396789731241072699329829156017833960988426266833653309033624209077615375120338623659064266962389133920234036736419326358178246407778677126893863345757281511271049930982761607530820939766182120769970459197381416212374028349261459844148816544593621528029314898760047581350537690573584049149391110757138913581529043914849339463577981722381122161651200206775311655635629494647844558556376052205165270642157249761393223934049669502169342688359967284599062530301863949971098632428981756943890539624070962789708898129786442450757973859961231742507279825755783038830251571210621656656723608492260531339968778974319829168365386096742559854414309562433876239908929373660292039991195728975014036615036916885013694177237 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 7161187246656989015467198532975760708187204762221237051819283103074263277928407159394842412675767929330731479649971871367473957622140239789309154052943270451097401694575813020839682659463456906874877307138546946474193070608725543802500660629168531854733087093355715059513738161977435299140747214402570123796548793745425363612362660638157264836832385571762808660274461622131713294129974810612727739384667296534789008499941399653432793000443106409101642147132589715014585105346762351537436347964880044912640762685920892504731797555127904912784641100862299118899862366633973815437279077728229104723754152664658155190372402327784323549316407827803648586353908921187687728979418271567166075321697991340127089507900373905535303923115545858507123662094991349927685869411247491901760106801378337781321581340032978843699725155730302246816009611071065665692797895351890900956492776249835333241171817759359290906452383877956850785768144335849113979881174938928905115941241635292282025255733003956509715605301430678483830938217792806888950106647874585222458060385574830785847715913996311479073946082278951930358796568520258951476209723636120890135937610059752956865693912187463941005649205895804495104506752173297011544276955009550304626921460711814108233227076680596520738129026332619113565573124171949022198807012903073706467800080033648 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 18532853015738755406046611262002382841215522610240023360868164184102286184482146559641383515974304191847736459888893532274103928525280665246075458785828260933591361885819978284324271732362046843440552020025743203639379213668478048379675531232357928534746439341507849100279669651769816339383244667952985484074897614722316745754351813792314000878555757290299095810033096180647125633254659186205228241518327193996518068619860052295779505287103253228104243373037000665616911844134847032361050576432950844237959747633270039484825355284169598044991994160273047301044797664376752572689382535695319492122642461397921888901708181315601765849180400830134661703915390953987262231680335178222258798853860040741181216172146285592838387256653377353666047353328920354130735791144532028928908450891274015247833236211523644721322035887643153560346300383356517657703287310569352224905748774287337033183431397909140902962800406615440569461812921004646567731932354886421261395055358247263112134766376548322369652613566193722002098217136834933117815036062095832309255536870424928339272743174373845388917034434760604540846533303657116967608931123014601974613010398507262201429371997932174742487489571025019152767432903982234280563114103460539056404508403473737557303408118349442001380626784068036474750941529878334170541381665411050669239127761651128 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 9386891390792654031409270546186068544175966271060737958249639485377641468268029718417716214541619391165094797668585185484984210875685639763652548431791412281424841048689686169056577802946748542445732869596567984788300647894548784584375468586756653277318606184173236045611294433805901493918050288957313391831166789454329982962068568159239481590355089070441209366621799848982146260995818101660123911543738387950970933768364963137333689053186484983740812778125583228799640533060546544934435761542091086306901738685279994280529916531403688787460377638548449562495146292003238440348358037331048993321112903456216178520738976685827734937629152614605535170314712995244280843140466149924208248239151004683851116055458408828735064064722273049758634726092533175949766145724474932308884039310052528399369041056573834760271689402203909678296414987056422178442216915947445274271794212286341344514099072094283659627925604307967732381108225852947503651259823897863830041130646360749289273277976824606238900095168484861570755098164006582773168508959302739350891360875592724797239744194282652135484676750636840376748160494570760206298493042064769587633124281686320513154508898151748629318704290912776455979936061091055407748092237186669189470664488240673031895909179123450939905531453084180193612262893747199242277571656643552631368103268876702 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 5185329138348529735911978577306575952480928669798249968848389693317592890750641687962012623690505240205646113861319368740770150951056851255602920642697271378911153065296158591732220100873347270952955615108463722811622783200183961715291715038442634513208233005972002990285065776282642339964794020813590528192892938789362236258692943074391669286182146865703728161660272727003623939443306061450749528883968888362677562569119611719656762169375203188190341444151044008495780400686406772197259343251200059979942148636510026733799321852220313331400912971245441740629292170931234401761177224275312933233094725415989500684715289972747699247387537418189015414285945787612470041777440178756804397380345760741665302801011165677323307871269431834579873829771879327875104853240838517381065317496777070603714888319973833930103062211126963827582301118306300364524774521054186745532610159192575027186597996291026013926984716538427518655243172964012315206003096099821613830012118152988955894265795203706845746416444374775122999910002030750552204820673771937573854634415806821623973168918421403541683088672689468499450276702660585286781242993670389250586068839448745246701618706202805502458735543858435659590284677645277473670279865244278714975907225778385535372368631300072908480809269264565991660248742828306455294151880934353709174673584871466 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 6055170068920662069939937490190657168702745852461427520584647438386294567801576718487178410321092754818496784970970357354680568780393658457866462841132382546798409985836316029741660949402089526685650432644001005343281694004755946765118050947894200038408323424771446999880921031865194505926876238990471566093897326456254321821705319575394197834113654881969067735031654470922298421485196701694731782733531549890476022474088766657230510274608440067668164224239260263899192000603639651609661645783092066324940309293351858697129150391935112374558566087058780910714810556080938035396043294453414983999463894045096428413244558770600012510205670518772482619052267125960091000748528043314216268057019266663291091448723091892675757359631404145463737894057201968574966352793903301092891214725865866805989983695617839574429966588680513503006341895525062343825384345396320258572637152728096623373772828484509148989621038663108883533353876652159549501642035450550862783918112983005195552476014929236159162201717872906036679563391663167857307444265603543479766313425238656385572283339208287980826840082849524151773966908698856071123069697036787200629196067670783565489990188924200708475960444192226009177177946606909874280446030554239449770257933448677039962633128893616721366344819648936582580270451050166984746061457581504248385526900678291 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 5289030289086143910232099366599514558047676012760675395524823033307603215968002117786605524423420742752688712914170316719030024711704826353341475579404056284846709790896076920422223098430605820203603592740127903419488076424201360548950884797819296774841777361213579987527062356876414700186482682471488907918765189163508496932947592749967618885784827942009461651832454576285623196346838466147584537769223172071244557366768339756429817298451959365906874215112008095249465374230219154448487519536872925920237547674412532875493128014877467247442978918810651545505411305352094241556534786205186672420550528932350774345556588603745527784480260818894382546992064830949914059375099695136845553081314517031579692810620408632882500353565943815847904696500340186078351309027709402462586082285724015843958151629959184226531544903797369541997356357523483028441883512801276017026697215988392949747861045470611234140925022888865510572315115266561757466479872446419313453394128033484078111880362775962503979389648861266230227890827422763319426165746726993519864897770730774356791511244005415471009603555096094998597887007547141278906462118422687235400028756527893156929372363085855625955966288793459560474278585224842319126262851715186346087787040618299292108585167728406250741687864052242004230629038991679099441771978879276717269820136109143 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 5908784275979214122750846124804856365336826665668038728579459543590895398426636140799523863444998853647745130336385055536924621472906986643633511624805603288795420714671223091313075016867053884232769755379484953914264905044898134941964969474137051348730475377317536974328699199171963232325159177404754238091020268880178898120333760745799735347010324584357937725516371209871426680746580510823661618270674611938899208911289498243205472688738517734180296084893194976628360022785939582413112145640126951905475175416034364857748427019975667071817169269992712358615500748494446297794845886314382965909182068225022906641557856977563482465000921030518545089906018677216857703203147111921718511164680523160126708986010651349749873034487010582354990229854780321007173457568071091630106461083861170358528409961778023404488921383236611753291611161707472548817174888644284544865138333647469103902702247370410822920661096365037264546645624068216037121862088730307515659311599616325756551338544968633234327590261350076786250008087123204972076147496622990333452164148334266130547690191380223586595741304829705194443512253004182719961164119322610811420775821642414766028367738843115719119148815709939427403767779966796298338218351763646360226084363135131562445655141810598800330455097363155776459339514158050250630106812246508044893167205866257 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 20433458414709511624418359018088391254477006482970091855202005560038104839726769765257682735427161428483531626149367392795685843907398806358380173323002093863630929435528868435152939082722792640294398420760199994552658363487228006624435822815886376000679497548558756887362226253144518254264494849945072467545155588335940522751122525285657075132719322153050764267965004436178632595774163943235703070192797749808949915397417456234609989970212847136084795170032032433635022613915344645390184833080499614862117520968692152332607816434063665312487299859154435929102356909753149944256693735913339375117423949588554308004383930185023349478977728662757003113284354957004852378007144134423300375288628250939082080649170040852931088838035199564993918226593184516814557893492374876998783576997753128209920442695677563606011452066054269237262471163987473380893115087301189823065888690073224660770422467308750129056597764002128564705559161144561235863968334000186431322719287886545784515618119875911437069239300616178081818740846794490782169948734185185897452128984485576751825541496828728878178536389478854145000488244137561683862762872432821485056652992017219553458465811510447821239174802330138785358387025763841787482854467111714176836912924948181185831499692005578915294369843799443148507122895094867225456370880339791755416481524244545 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 5216186751601070910702791771745981462122565782369895491591951627059335970332016584791104951126371035953347342559809065062544703553111191804973684725855628690514080460160873329772126232040420141261776030936049416372025623780301298019556009416646822337344903289467946745663829309985998376734626584867218045371705299995087622439595249573810981403845898114561055534231365456379277893482775317336701341784001243446684025241995259987594735366825508790111880671891912601486072143316372718187445877556925364969439882775805497552841453695823299895212223645856977596934671806327506174933052816507875781932967089845651226622856152873678493450177204717580754219209963407981787385603240475169239563166461584618675003508422586687102125995785143505906719323908775023038799104374804717342148138394149705334821773917342448781844296243308306806226602537752326806130725796929656177337985429235753663963234854873355186998182097087377424212187270467574036363964873435987377213032910272402987298550727920534002807965277133476956881691368516613766124940677392818754625743907692956367550492597319102310940825321846687448474228638218021569959058495685166378854324644446562829998043402746946351966662143596351980269459738518038643683995736744141411990638869615679120130843635014274728214627614858847168396365679163585782975843865421954838985640624252798 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 24658929515091331240971937255718068781543544636507699833918280393413127854828454796886852720899795318456319431973682872726479761062970974746647686625698746152739736293730125353210393875311317361744213656803066276417937838881885380474394641305732787634627056811866557182459221497962091032611692754521032755395740367554014472210193037251736758584586449632259508782332863003037228294295750045114425238235127575690649399449203573356189045415054512608485103453404672030392850804317197935475973300502737959760244620262508207605313871208697969350922704756489769383420774924277143479389763379977613569187801158608514798153494025758934585244741903172165701964378817097582314350617256562765873687663186178484874066877060787420594032812610431347881684655653225752649450412049041682240510821512880641077789383547861648575089161245392321875485121252651858393337939854581956427093132921411054781420798771177346655896371752026117444183139448904410985531746625454921316750287694037879138023329075282528008061021592305187225742155429473807454943719101072988316457574784234487798621276440118928573264900463801723706949432532171197613444451214450592058963870989888988282905604745945076616318643941025711354897789064809059835514683709650132235569367267087322897026404213386935019985401603937573291004162604077781164772215449472934202037884975684880 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 8284786938710892668981839605922663865266483922673094567857713890361400512263731268498552059931354736654523160866949669306543896457671100448452556643184465359488550592399934018556179269505193541568697616921094147498665496499263135182586282521419115343405822976366801635944758224664644788698262413813990988990567672848060496609697687087186225969419619247746485866617286495561720621810425189288283431505941703026361343498920846355896911868425823718624956788179209408806844660982693718394350928190118086135774426507635846809352598469942088659286353171695639295887296502885179972038079583844085575196094869675343620983711887746515195420832481057886175090453641648660635738574169715674196724659862067168919259357546863209347343964117994882718805126901733112638937279702459101008030665349917474296922720393918251942095996926559912156631517448689725640686520539539625296242671041546833645656788892158919467359256090780380927093903470523345026261167985711097012090014017712491509931647010850014219916162027740241192503361743024340337077676302206494591314127826974573064068624292366904147058463928724784971549792503894031587879348061200020145970979814320601281221442788370766466152856987703310981369842924930806548039312784214172900991524630300256464535329838273000171301052988347329185089078619837886901676964981649447184647335513575565 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 2797316662006754014083375908667972822485143488096922820180162380118386753740563147627167429196905339068294553254617641661198669776783510923108114202774729225928883131484134738696720570086128165103801064183765241607599183222358633160167744049989562567706157329806386789975645483082962095864069727191514852862277479337970724184841344941828827023194119814271516528488908807507874670019452230726032087609621995632374707964727985931861943069950082815345611320301203472720803570257942113117494553629975877942432703327317296205959565867391307310858471898608645594701084914686920269772622745440293958617301098812978294378973692040509999031506640474030695475121310697899183315189506532232529670676691077630350766587071787465540326603675162036343045901763671597572583998332955289137007328251076145485152227103711060497382309156941269311265209170247748803285454561943110786206016922655273316753546070030388419850400321729652017935072497074598846587034824130055353486452742823290061524577881202987862900354039088957014222253849473906139375249390692853171507393508910742719099071571457979099491813828246950782567836656392483040352320626982757577716883034214314883546107661636133027515749771469808536329902074818004865040024168341494223447600796461858123626874965396516379681337005800695104913619450957744184669889866943964679794251931936939 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 15425781609345356827225301312539904856222869065095696242144527448176562676770525684061957092179045925707681392361209666951868273585181251785171011094948071345812336612718939115871165901884331122408745372548958808524114069926794918436815802230538136148197170592340330207250948640382912463281947931073530502045351878195359989371491310847545724684050412476759794342676406994760840861928682709236240753339513150779036017523148338123578163463863692559753421401638836039326453627624986296463474892773105897091229072289509002413086833550292814765228734872880104192431350125461323844719385821925227243063033961507677254955967914692577518297531657319197664783351593160565302072424201440164274688799359249435807298687282516764681162502891830750215665593476262828662493598700281749132118577507921340886304496550386802346029081561170921902981281567689935038962878553023682629263860854877047591143250939482789712354080792013521337925470829783481556919581580188393187952134697109912658374774210124774356706727111550673453390804848093444234662585865278022068444613490580745884812609448085694111521999895298116952731835398049935590141021622693391849980088605303700799799835330667542657355218937895458474415379448827696365374662251444210588230575385483347869404772133623124085273392549168499693181674297517531447818915677560760852204912362868798 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 12360710364543352662953926707632537335791817353978973148634160703619445206380301628995165540429294156709325104583419714776853016657550937121751807462106677478901879743356831724389419171287260299264716138820004602149331339976454476929869417820322181892989625756353773486574927281271528732638103873506672935671487351176270848912612625359468690370817098656187711966510520254660689938016833644420400278337529497694121513709870906313000356618157560361686638295585688510306558306176360061282721018921624639150486131619042213573941677920515033010103197899755073947305237365762647853108081632525817419496376533343912128239990546024963310071154242512011643799628501192068462422051620678076343087385552669065432791138839387728519461092900838261851823524682557922382993249508650373833202105947676279149834326284257644430671645506095690693806610546236942810228093139645674019461253311693954702505682095514724361784017533531320340974613321713511410955774484680643700151002792012916334619436279242301241496831940800487008246814082446839621252003118638762622020925814062342707750910032300348394300443464612417687055905677175310765607196730358138980532566845039333065516965113604439864304953448081183745759125411232754746701209920507091248969510784750206406711139740549969693232584362629360568963013326229962392743862425117969873487666063068978 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 17846989568374462738982610228770724036318397429216657237918091004050044562314387141305316515601079258179821311196473156696509138362515298187999709086646723233391496448542295638432394726532017637174156514683490517430179429806839410684765635327816060618745084710520043148941884600184523786090652612196548653727942859591360649383764878793374704916471213218933530856329096634040632148758994099730509635313929961190097009297178185422865962240793782082168940346485270518829044775705937070082146678301016356083971325632780270335397274053166846851731529658661193056281056422513563176713895122795215705517119289619766542941702537656828168658232809932837781618157984948792647805664308368842312157672491999435225193129953685664342433700321366368624759983586875234643181520056324571563344847526313923268445289504265811154936050854007240493290499290957008154629448869241760666826213324254979680220402747700434004981621029518907783074861756464730718525707172668315657581610277513878239844167737989916108841914099330837245000715910059019364986405524410800351679531473518513197726252238800239725554884388551049283014136416103969866416857510906834522664983373781754520946559526888835863532203910038464927951527101183770345242829918782024347699044529844088483604444127938633570808047755122304039469653489198503289396675502681067868336467577760378 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 5739619442734918421684954225293505961267793250414964209973166630243521339605589440179547866931519005254561526349766532880809857750746086131869336244368748280195506523704217901554345788205979948534326594723327227656347516724830145766498918515385593981236361095816951174598156311934429600601150160837732399509580256359603600538434071974666808997869504909840481909052518042888738380497092355042953832118837897995770781830627329234096162909042257839043661345023833043637528684253189024617549061897839764446269116222067370080088367068605338010700761659863983886183370747521323681476874498505947496371031609644386879457644666097843347294817843336949309446193747952319762014394660677345237364427180295592936968653393286807738933931404910142699171733402209788915855175583910693836926168107055858033773824939805012658400887571610093803745020193710767539770832736466916776967265093918833695632669488389805352735231514062964150877222844133737431961258270268105913397941258150305483514770854847182670178289297351093172244301760953190711142060199606347050695235748079510564433843841870710086644459880211281037522773856064211885085938893130913545119941723039663634352310943030221323762966843649122879842258838200354544091348839010435745417804501327233598740993146758065168927313790053050938712701066282859571980672302574651741946457449603704 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 7757321106734602730055290163032259057406797422744983315237681076031140505180370174715622704202568019349271716998052414310594600134193795766692580657247984732381503446666222815882934182987586812354339472088660322173310552372176340982063336207076631469601940094542344057381286015164609178109412402079246702250826982479079201813730615710997110721148084410328229109735126427783293707147648368495852089421599196965852841140478849395888466496833657586891636736135698863125436590165953855415415162982272084385886508537243979773126428027986600996572636700647295201199151497568336533711870667436996228758288363411422785875128333635336164270123444326827660445603389475087118858651130467927648376554507398134293119947982988510567473839764187181129526838878990681044462597145409300174174846405591274571337211948560527651628503610672522951441323122035996492536367702986887564154752089377932593000931376047320411720498520205112306753447987266985768578902490546299581801963857975626977623954884087969709395678419906691488052253810858567100878844013544482639328564948866171675826446887658462974940861238145182532658157543582158624702259572009259280557970026843704964461647748986269526154759658817301789184925580458099767546700324510722997103768634317876954295906517843211719800553024301496854502048775962651818491823106763384954897419225548375 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 20567278692057668151902007182892909149877589855205717902273072065760829730521624290789205191979904994088016325369977962129798596208469085520560533724443461582873699647513053641069309251359849973215606920674154912026775408667331489253347447312183960977923828170386305338437419064764048098581798135274435533262946484877699996552802535791567151263290688479591499656015981630518366193337023990143753659475995451735804152002706242720800066227449516396207189389695118114537151790204419126167073947824338354222836984910978907451589361074645489759072658302712424428371879490819705272906371357607954551302120886476985002967550923283464700670425227692377258115480308145754283077332078676042621253197975637921636473580909475065231574223431026574302136409810239783338774326200487980392219777254837473087456403964840732933934804931941501418780895327159637027699207082748756163739081212569850350883064522514074432696929881363436991116191682844183205945796541636396497338550632616113851165640441432092370214064378668300682352001503246919432684618450241050835453946604192313438388380768949532394016040899901483935558624543278266026204964168709356883576475890195325477988892358415061485695508790441200302954910222714615580050191596727500966606386769676852026050542481465132132975055946085062846839957308596823077634729307747264810471290264926954 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 7178985636033773741893621719686862576462583849815190568189614416011456436666942155588756443317591478840055465401373722111844661549911450517121756755763450387786907672707712537455130827528062877789396120478136132501679503210514816122728471553491734726797772416723004439854795166210611683949387063147120311323066661849386902743369071217716321945905884770338265244068277297203657391897360717496267112505122176663354714478414157121575615970660844727193092424902934033704201266354943903551760632025287609678950454729242809275713443092225763207295544266085187837905797453348685369827384491758150073400512753311249885393077481171001557139883675067725482011986188023803056466287068714798845534590314170812172417687073705896247454724940168125642339137776312818177765289661878394953887020277640578588235662582451096758305264914526268530065527112748971494390778387515057591089861988362919794541860311621099505714296311135196484642986582635434722586975188845899459334387928300546413483356003591585708205935166596501266646146382143923875440066907956325617524282153574716681736378396452600936693626351905816367511249834280919353953848063108270462429284235769716032700229368007738415659829194360387167476619035525456330570660263497414736206622641468875972650276338329371835277510217168782004463001434630519687694459102835906929679127735372784 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 16590481998502585518830399742896007852820637924509076739351628793781579490792756708501684099952171752352492720397567297083549657818264159704518160764780481421138184686109941379073695502751609601123396574393630539005315325314349110451347433358297268971041870619249665275062837518715417771888787980557783726343702985120230109706950198396886666323067081061041288337033129971679521452554183274973611428314904564568149941118364713005106233966975835559129762102258447998226104134474699007549356549619161719733307322349717766415084096414520491002756385206282938568376535045104057336327119740579599761023876319857718710043302162442963121941806001005759464708064256337553934328686179922726630204609696559170854723448595315373374465362487157246991048672582392440497795739109595080286708475466876426971462086773851843779694597563931574726182338927894947523714219558835921818700041736022587714599424454788729713708643249098843205740525352519454511745579385832098135723639052027741131483259668006106178572775895751877532803613252124996199704738524828325145056237639300324009805491996085048866170596118714737219451982608936908272586922754712127130601575619000094464607432016534306162403923592318635953371226833696226727398446692004991369524358406751393398014085339424311409058188362779988822597019368108329360428584075436572940374774310910066 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 236820914826998394435869317723102561742354752662561103067626103277855196495154459212386488502441603872275492869893263450486351535196002013179082412501782137707961592890648355691433902700200864045843923161719851146987607385205191892285389735100835241704803149535598837274219968652582387591687911784965278025259013183697589023560041316025460880439247819630107161892177087337567989808245332310990943074695419897386052243858617756718080775879196879753355871257657853381031395018930386773653627041228943868133698280957891780066185534786939359738172044458141515422127414127489369245877653647730470692553668915465895024205168918374965796768689887750003183385092469961389658873462747731287805311864453775975913773896853134022063380834674404428498646449841180146546459243661662108731754755506490905096344310943751165324709003057855947987717091370863985119931944304533747152317112478777937161713045050398334292220976513550535845961003379095461958291197991463549615366389157589490534812438883554800756053859447908019278147126273334105168226286451956217748964235592470739524524438883719390524148037572293756132169131021053804169599616426441323120761296078274862393455193643460602758037624234829115360301400303610447606300014893738602849668078655526317560065468771314268828416742342453522059058787285906765297521577953239948954032850567040 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 16334013951949889295282020385981633562556355769767809745893878318709477357653478338081146858840908175828787174506654602915152841438045618835218213363768506789672897865436981444456531436001086271530490140470840220868038747145842812667352754389758443379059764328948050489826483376926516260128435780659862732735814119787176357431981161762557227428389178158538749180828780510762470313210399320152726531323585442343146346912166441681193716709629463904800504561335409256566398683403641852281803977977410203520955662715899344717626009631136657823880182399666875639538094041298007922550199418541138416876649473441777383216795583303902248630459804184782344748058599543492711275213647336339206301020839828416920410457209335642961107450558976974994041447386679724396683256726117547842402460627529127870464430060430945475806733082680196555596645157258802354509715141517159565437230924181462256407862623898072154213826029551626004932398752007278801995373906831916843652148266018598149605869237034914551076096746512858007716011881879480032281658973089991858082266787504929773803580329330117071569275500362754900114776844000603108713734201662193296852178152260830305263575727649333362152302233060638866207977526204965994194414000967593659160774955250272636196222364411705981892790345125595227584706881335748095469624703656819168928475349130217 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 24952193659587611988072987272592492106114170667612402542960027795858435256573713324717652450355576651336445304682181132480937302410765445679862720485824374211348033937144702349136727415566734537812458400911144073326005967343514140002981284725458972144387005113346720323177304106218631729116097858196090353583358139269511845799456966257205065946906280410276342555239464304131472964018840552426990218203591285970928379124037911232587713027982721138815077776612954352922535910389516770400994492893249249794056272833043261200260024763981491461113836845870579202451214141969530019391135025542473060551769001564865230006915202283732873026691713258897110233081649538253359500402738280404583981781154082457211719096325359152168450802637412399038026538627428684690228525471893908065553276135918262345252070779966709163480272394331459490154849204497805005642118147978676020176626161053606263269849334486136490615974124008434261030478081632505919449237561085294399785099158734713019099308907265342874119135625622032641610030794116506602676798889541623876184363884523309523976462816608069401450154105925012814986819529411774671840450592260099337040976514648785800396998813980395332119863476664170216446428371053574764374135618735245736703431408118328481705667376221829675962633657551137284571817555422391636276018824086961213027334931781186 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 21131480838284060966192998115943431797366268808859683825642652742508973215368464134871608875300166261623354903127463741709792934149901543894417492663794353868602231817537301691712859651377383799420420489810999221808027901119992868092481720229621077069988667926960006743800978070776872471587342928009053496975981639952541763120802830983147289995925495307495228681645016760396611429319194129609355490339364151191657050609944637680502081956359891441946562302002237985323427628337840794676489038755731543565133559129770047195448759091411183055362256309092732069430514084436274932511308374758327226802947583614750220514608543275836893112165011143620089822073141902756166585064106961469981892219637381933558972386816763958686117927590910066894392639317790386015527007503534054669355554433355636281961803251600992611585398746818350792702413603383910902288822972443560030644731069017605319733418117070682382984092475376321320640905869662924686718110104945106118717750911933281418289322154856102357776544795115116492080944086635190781169592453174069471216516357218407969439650354623245892978909674532597499019884530719349491526071600482798011706302588165991464572537851215112740002991976689353019474602986630378624869453213459125314665476440540393958127649066461343381398202596024841197056292964642575981569649913373398816246402214236716 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 16350865566363252352140063194408434341109503598986215483372561949769847824013294152312052245562512898825492371244573566996790397314120717061955518683729601857705762337139547013503081781357428627058162787117068069350387259818203419471660104839801207754114349515845855922311834448028001276467814361366833284861395033526566213816069921958179340185729476976846792858159220845774081032880269266160718190399308798787700391817706508378928608870960572513931971154191319921805601324941185183240670422322847602150751550872521896671414723440002586741675968893057577575281607153888545280561301580094198559149859003277282124970284905586250221140307450780350301075671475354757838824476298720149911401552605404560058263011744138322489433239562140808048858897291559363995010123510316241440873571752639966739669970830721790575462085046635970011413410221422127526091132597973438980753807292727153061976763169238144548847931959676281246365383922287724439312287273430545138526047971016408521902785153413740614516033243837573831895686286688549881667217151138620318729044445356763170910081863075116942057570664534391753429191524098655802497733049378893133456213060684104484824386243157274493080719710202297100859827855571558328790336587361430243232791381484191250628912318511629598876225048533478206454859266181077497048617591741960300191851458490776 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 15239779629175994581846401640227443766224300136970960893425478537787093751614324232662840430170746719169456386357576195445375222393274063657660610606593869490129143029770274889197865435958939173174456174079615863011497117151842988313352726127848014890406158472650821083436174452609784798451145066480242426178750248522632051394786184842768568394528701232956175246909573954577940312640474988305048025863091678526326703778322041952849585810389533554953341169430973496887347735297299714122444874877643024673056470605065847897556220070061913042311594019982497088845395700126073880246015514907388203025702086543870481153151095235573632509998499043703003048586226185412045051470432967157330985637415501285332650088731789791980658617851222625130408861329830102632383164618297278054187179316630062025475701898172358521862159392667967991316134826856482605341481162266841624638332979916134858897614284185697681398317057360758371976503998482191286803453658186745265549104046254178979965600751007160356058598874402348181921887804999374688976852774823589303428551455094139254255246506597137093741475662649505704635233446323807812173860017925140712809772777810484028934008864161806916882215423443551646141609725224549909747021609590059161481055528376219908796445404107171061995136214138181982729842817733441790787384245125726516925718955592090 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 16750277756329639367036078368700079821431171831064730973839327905646791390678216801338218381493495441659611636677044751484267011489819373219798677028359352132238450963186496435840915190120267554467306126521112261345749690062338122259064361912396535415345350248512994874154721410389720037759116301761632308416058827281165667185220106214495868365901319396314178310169645261754318535575438241165620009300873259118740314558240400015509296680428619072141276077919438090530701278513463721458374243486963637823881817332095328201636949225227623807886770905904791040094011294588946163318865401391006262325272842035255133018160037250847594174399833642260061889045650533868274907744649474623769934225842537045343114151887039024722484294664531270727669226030643178718473960727942919398719726678191398236973840946858579142816465092903334392690455297343560674992647166779799610953569927769731778090642981553320360052581702343339046615428190905950935758253542913140431699244612116822277900931531755519081289789607344507078532290103101232313114298393512343451071694682798898641101364529177997878351408590231657703839427269620886857690341626890663235018138428162697652142693130748139408772193484051431692249995615683525573896283550878948280789241437059322451990175092751305252282384414839555612180904464439267755415240227633071181306215772890521 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 15300596850400733635745427152675891824940315122039189215079375197437534431275630092507548896227846584751455341210580924490257145786865158158069763927262785230958624433306852548225762555122687401060564867432386291234273426825194028175855408626388672994630729535194680925352416520498535042268137497296171163072880727026304784486155576761217818649741416327121125689469126579287111851827559390990694890594102997510004361352855253257999235908388652049664564826853316686642504820411767790927583648991207239583678700876951346171279427831253640534254379664335526796500538341268730382542713174166399694391182364043069951327722641709479901603345180154445962410964788647925712606992540623641246004662065790330129761723710561344815096912984922722367119123669711676678822109647432429507586950979086797813386855728285028225591738383492804814417788832945228626102049062436288241904772918235875144485467497997975398237532559103150590372587437897891965144909623756458705971940021855078382308087621865725379979177952576201298576689801426494436628434236461478046441008914753978813843692097070051467190319648473254943391618654362200783910741228531377764696514914831180875585871768063268593185271397108694038534025928884032622992659541890800099270159558599877970426527592684954164080197604705051427154763767598275855309342311580210744412346268237749 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 5818063065885198438423472334542555497694104894407623666864621804216200403614124535645898966732969556274664723876874651652660977768104040479224104042574281627527690598491558225972796906529395121856249378193776267770332666406810140587711270162205750322878751663457911668595363857126800172334908495198921664031430492573887914275965728673392678340596117119800401933744514372338010826117634392286897858567931530451978119951989896043156244308172773314416571661024707303523074641095942496323490474774367604606865289865927540905684703572210205396056736800458756475509890360237402933274048808446178123527339705111599657601281862922094306186735982896889998385082918502972726581763026936749976166918738339354586995657158140916037125230057740424482331266918151335538805127804082345013367698074481482547359070471720935857424483731412090373576331341104487220539044853956124271706426001280160056568037508924658403807333023785720557269565439450745418859015156156020393565283413694677698865183290980422174115057810303199370113085805348776421927248260923861043228353255867523388610248973937929532054437929229926693144619803771042853404813853701546576764806361597510593577934397204096068625853679520707448558298195468062877131479799299684373338708500703028350333863231854694247316575918762345415152220076723459599487124083435699298384163241620324 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 8134686432606941536733591865650827409258255786537941483776853877109630430748320923863053819848964570296132535110864346200898160820419272708866063244521559446042046203078735029773709956478743223130071430693751630160277745359987143394691803794557791658270329853807513461977596538916253025655589122891352273992401710561318480332505568097596530846198154527763099465858182493888845953098545085584039872076746577101466453351503699116666678473726868423833422231257943841363325375753346897708443538177684056785018646719823581037333104821647785210190995022270761512282660157989901393555443097414112674052687540026759558748589683917822875706919292947341990130359956394516521444986234887330096505078147121981984426637041641280103176274906071675067228706249260062260468695553695120746336230076905342242248228537998831607622772998936772698379457825737453973779054447942194382922299616188027434432838192731830483088915752102054830531729138924178189569366097864249258417041285132218279440087066235963194775099920867591428780673373588142396296404212037073441910796613830518502303634742100854698630798973727607545748083458014475028163690686285466922449906004019209558670040763683273089277325225026133658361173301783195882177331527252549600980135941906956926830415104102271129270082870321607135055955769598820463856413556487729741241855576407026 (by decide +kernel)) (by decide +kernel)
    · exact ne_of_eq_of_ne (modular_chain _ 14 _ 12720107569831908666818070297805224376170555076538752554223997352319303590519119295740613083576520061656463639658720047374642941044531091363885307658153733537518111399446758378237304889393760277291886687021147366440613195730940236447018304263348240665899814322777329377318201481468297548761358632832890329271021222621874222332574225399017396501187318903282369131127080260022493543306255228803978210060087943981803228930076284221883363339547291279926553964843073626007664654945648111326094375014873740114106657308171321156901587484489286632135801453247409885965391495785499761257104170083354113210361745455803455309076823905540954351968154928594508168734719516052042669195321553807588243328421676385417812735309475378967952607256034255552075867368845778053221539452675938517962466513073073843521483553719992196964103693928449116257915226355880103338721399593425500434604545182497767595173510931780197093912901438142082568860614796928651486510924005185913889845766249750164536627878394989283977500701892991797075049849873870888277439991496100243020719475768869833054956937439135976113658143858367731600288813649540040417560674163493669913154823145188986584672162363961511661816201541710738602668420712697842995944558884171715128863866287880650098762675912693941619737232102563478701415083057062124935114885811529112253432168861449 (by decide +kernel)) (by decide +kernel)

private theorem prime_a16 : (OeisA189409.a 16).Prime := by
  have hp : Nat.kthPrimorial 16 = 32589158477190044730 := primorial16_248.1
  have ha : OeisA189409.a 16 = 1062053250251407755176413469419400772901 := by
    rw [OeisA189409.a, hp]
    decide +kernel
  rw [ha]
  exact prime16_cert

private theorem prime_a248 : (OeisA189409.a 248).Prime := by
  have hp : Nat.kthPrimorial 248 = 5019619443662325158940461897778893131365267259684742934965875403789407863980090822077583087433384869499961778819074322240261655016692139778621579192923896761113955923773476740429273797448944941286857907496134951125290964865956683767557870495663788292416125461383315576822589485753035010738515031199284340580793471640641045411573892054848567545139702438523853414750224590382781733462954908337582991307312114161337562602112481081958194620722653180040367156065341369035954698650545035878992796726982009699473452034401774905789838592790817779297796981564307517303664063136914514237133083198385307577556743390995445148619912015701434410880977030412087831235484350911670 := primorial16_248.2
  have ha : OeisA189409.a 248 = 25196579359192870740249890259148729069403736408976839393963807629933090891208802026402948356206730232463668749166514673185296352082702220121857257733934542511679822601087112839120706184249338113550362939128593190675617740673556866139996165972105571584461904158221232836649246551533575329369644192924507196735836456978034325823500350269188961421307897374108343125382055883122733474920831790681651935184759972671491616927743793820804093335228335087878697142562034663146126031159347432098659692888827479374231547738789176934492921467209659103309348879832973173939393438975524827309609707748913809108929473410099747206298934843218198539333294393915550744383444612447551570286174455281817011211785873702118578359313882048287723270239615696304080333833730476471670778894637286335366906532125507947786897095183880801259570116868348294311420581593204300353645391590264665524651014653942904220494367376883962655762705666421490051005684154562104299531957966407230164811051285961024937007352678608296393660628800108639342167402838072112962391423082903943716435063435757803308236560135443244157835574696851589694831588418623559255997596359563439041926936199440319757005154029725460676112320357176072055078864415126804733300008737324413122601103519379144498280751078341507581326270940758944674413793265937046689738918805299830535560142188901 := by
    rw [OeisA189409.a, hp]
    decide +kernel
  rw [ha]
  exact prime248_cert

end A189409H1

theorem OMA.solution : OMA.R_OeisA189409_conjecture_2_R1.H1 := by
  intro M hM
  by_cases h : M < 16
  · exact ⟨16, h, by norm_num, A189409H1.prime_a16⟩
  · have hm : M = 16 := by omega
    subst M
    exact ⟨248, by norm_num, by norm_num, A189409H1.prime_a248⟩
