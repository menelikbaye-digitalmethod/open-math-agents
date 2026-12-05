import OMAReductions.R_oeis_a131616_R1

/-!
# Decimal digit 6 in the first billion powers of 3

The packed BCD arithmetic, soundness proof, and interval composition are taken from
@TerryFYL's digit-nine checker in upstream PR #142552 (commit
2c36011962805f5f36180daf52ca2eb88af2acac), via @woud420's digit-eight
adaptation in PR #164307. The three low bits distinguish decimal digit 6 among digits 0 through 9.
The lemma `hits_cons` proves this detector, and each certificate recomputes
the actual power residues in the kernel. Each hexadecimal digit selects a verified precision from a sixteen-entry table.
-/

namespace DecimalHigh
/-- High bit of each packed digit whose value plus the bias is seven. -/
def high (bias unit x : ℕ) : ℕ :=
  ((x + (bias + 1)*unit) ^^^ (x + bias*unit)) &&& (8*unit)

theorem high_cons (bias u A b : ℕ) (hq : bias ≤ 2) (hb : b < 10) :
    high bias (16*u+1) (16*A+b) =
      16*high bias u A + 8*(if b+bias=7 then 1 else 0) := by
  have e (k : ℕ) : 16*A+b+k*(16*u+1) = 16*(A+k*u)+(b+k) := by ring
  have eu : 8*(16*u+1)=16*(8*u)+8 := by ring
  have sh (v w : ℕ) (hw : w < 16) : (16*v+w) >>> 4 = v := by
    rw [Nat.shiftRight_eq_div_pow]; omega
  have low (v w : ℕ) (hw : w < 16) : (16*v+w)%16=w := by omega
  let val := high bias (16*u+1) (16*A+b)
  have hi : val >>> 4 = high bias u A := by
    dsimp [val,high]
    rw [e,e,eu,Nat.shiftRight_and_distrib,Nat.shiftRight_xor_distrib,
      sh _ _ (by omega),sh _ _ (by omega),sh _ _ (by decide)]
  have lo : val%16=8*(if b+bias=7 then 1 else 0) := by
    change (_ &&& _) % 2^4 = _
    rw [Nat.and_mod_two_pow,Nat.xor_mod_two_pow,e,e,eu]
    change (((16*(A+(bias+1)*u)+(b+(bias+1)))%16 ^^^
      (16*(A+bias*u)+(b+bias))%16) &&& (16*(8*u)+8)%16) = _
    rw [low _ _ (by omega),low _ _ (by omega),low _ _ (by decide)]
    interval_cases bias <;> interval_cases b <;> decide
  rw [Nat.shiftRight_eq_div_pow] at hi
  have eq := Nat.mod_add_div val 16
  change val = _
  omega

theorem mask_scaled (a b : ℕ) : (8*a) &&& (8*b) = 8*(a &&& b) := by
  have e (x : ℕ) : x <<< 3 = 8*x := by rw [Nat.shiftLeft_eq]; omega
  simpa only [e] using (Nat.shiftLeft_and_distrib (a:=a) (b:=b) (i:=3)).symm

/-- One final comparison certifies every member of a conjunction of lane masks. -/
theorem guard_all (a b g : ℕ) : (a &&& b) &&& g = g ↔
    a &&& g = g ∧ b &&& g = g := by
  constructor
  · intro h
    constructor
    · calc
        a &&& g = a &&& ((a &&& b) &&& g) := congrArg (a &&& ·) h.symm
        _ = (a &&& b) &&& g := by simp only [←Nat.and_assoc,Nat.and_self]
        _ = g := h
    · have swapped : (b &&& a) &&& g = g := by simpa only [Nat.and_comm b a] using h
      calc
        b &&& g = b &&& ((b &&& a) &&& g) := congrArg (b &&& ·) swapped.symm
        _ = (b &&& a) &&& g := by simp only [←Nat.and_assoc,Nat.and_self]
        _ = g := swapped
  · intro ⟨ha,hb⟩
    rw [Nat.and_assoc,hb,ha]

end DecimalHigh



namespace SixDigits

def flags (u h b z : ℕ) : ℕ := (((z ^^^ h ^^^ b) >>> 4) &&& u)
def raw (u a b c : ℕ) : ℕ :=
  let h := a + 6*u
  let z := h+b+c
  z-6*(u-flags u h b z)

theorem split_and (v u : ℕ) :
    v &&& (16*u+1) = 16*((v>>>4) &&& u)+v%2 := by
  let t := v &&& (16*u+1)
  have hi : t / 16 = (v>>>4) &&& u := by
    have sh : t >>> 4 = t / 16 := Nat.shiftRight_eq_div_pow t 4
    rw [←sh]
    change (v &&& (16*u+1)) >>> 4 = _
    rw [Nat.shiftRight_and_distrib,Nat.shiftRight_eq_div_pow (16*u+1)]
    congr 1
    omega
  have low : t % 16 = v%2 := by
    change (v &&& (16*u+1)) % 2^4 = _
    rw [Nat.and_mod_two_pow]
    have e : (16*u+1)%2^4=1 := by omega
    rw [e,Nat.and_one_is_mod]
    omega
  have join := Nat.mod_add_div t 16
  change t = _
  omega

private theorem xor_carry (H b c : ℕ) (hc : c ≤ 1) :
    ((H+b+c) ^^^ H ^^^ b)%2=c := by
  change ((H+b+c) ^^^ H ^^^ b)%2^1=c
  rw [Nat.xor_mod_two_pow,Nat.xor_mod_two_pow]
  norm_num
  have hH : H%2=0 ∨ H%2=1 := by omega
  have hb : b%2=0 ∨ b%2=1 := by omega
  have cz : c=0 ∨ c=1 := by omega
  have es : (H+b+c)%2=(H%2+b%2+c)%2 := by omega
  rw [es]
  rcases hH with hH|hH <;> rcases hb with hb|hb <;> rcases cz with rfl|rfl <;>
    simp [hH,hb]

/-- Peeling the low nibble recovers exactly one decimal addition and its carry. -/
theorem raw_cons (u a b x y c : ℕ) (hx : x < 10) (hy : y < 10) (hc : c ≤ 1) :
    raw (16*u+1) (16*a+x) (16*b+y) c =
      16*raw u a b ((x+y+c)/10)+(x+y+c)%10 := by
  let H := a+6*u
  let carry := (x+y+c)/10
  let Z := H+b+carry
  let low := (x+y+c+6)%16
  have cs : carry ≤ 1 := by dsimp [carry]; omega
  have eqc : (x+y+c+6)/16=carry := by dsimp [carry]; omega
  have llo : low<16 := Nat.mod_lt _ (by decide)
  have hH : 16*a+x+6*(16*u+1)=16*H+(x+6) := by dsimp [H];ring
  have hZ : 16*H+(x+6)+(16*b+y)+c=16*Z+low := by
    dsimp [Z,low]; omega
  have shi (w d : ℕ) (hd : d < 16) : (16*w+d) >>> 4=w := by
    rw [Nat.shiftRight_eq_div_pow]; omega
  have f : flags (16*u+1) (16*H+(x+6)) (16*b+y) (16*Z+low) =
      16*flags u H b Z + carry := by
    unfold flags
    rw [Nat.shiftRight_xor_distrib,Nat.shiftRight_xor_distrib,shi _ _ llo,
      shi _ _ (by omega),shi _ _ (by omega),split_and]
    rw [xor_carry H b carry cs]
  have fl : flags u H b Z ≤ u := Nat.and_le_right
  have d : (16*u+1)-(16*flags u H b Z+carry) = 16*(u-flags u H b Z)+(1-carry) := by omega
  have big : 6*(u-flags u H b Z) ≤ Z := by dsimp [Z,H]; omega
  have small : low=6*(1-carry)+(x+y+c)%10 := by dsimp [low,carry];omega
  dsimp only [raw]
  rw [hH,hZ,f,d]
  change 16*Z+low-6*(16*(u-flags u H b Z)+(1-carry)) =
    16*(Z-6*(u-flags u H b Z))+(x+y+c)%10
  omega

def ones : ℕ → ℕ
  | 0 => 0
  | d+1 => 16*ones d+1

def encode : ℕ → ℕ → ℕ
  | 0, _ => 0
  | d+1, a => 16*encode d (a/10)+a%10

theorem encode_lt (d a : ℕ) : encode d a < 16^d := by
  induction d generalizing a with
  | zero => simp [encode]
  | succ d ih =>
    have := ih (a/10)
    simp only [encode,pow_succ]
    omega

theorem ones_add (d j : ℕ) : ones (d+j) = 16^d * ones j + ones d := by
  induction d with
  | zero => simp [ones]
  | succ d ih =>
    rw [Nat.succ_add,ones,ih,ones,pow_succ]
    ring

theorem raw_chunk (d u A B a b c : ℕ) (ha : a < 10^d) (hb : b < 10^d) (hc : c ≤ 1) :
    raw (16^d*u+ones d) (16^d*A+encode d a) (16^d*B+encode d b) c =
    16^d*raw u A B ((a+b+c)/10^d)+encode d (a+b+c) := by
  induction d generalizing a b c with
  | zero =>
    have za : a=0 := by simpa using ha
    have zb : b=0 := by simpa using hb
    simp [za,zb,encode,ones]
  | succ d ih =>
    have ha' : a/10 < 10^d := (Nat.div_lt_iff_lt_mul (by decide)).2 (by simpa [pow_succ] using ha)
    have hb' : b/10 < 10^d := (Nat.div_lt_iff_lt_mul (by decide)).2 (by simpa [pow_succ] using hb)
    let k := (a%10+b%10+c)/10
    have hk : k ≤ 1 := by dsimp [k];omega
    have carry : a/10+b/10+k = (a+b+c)/10 := by dsimp [k];omega
    have unit : (a%10+b%10+c)%10 = (a+b+c)%10 := by omega
    have aux (v w z : ℕ) : 16^(d+1)*v+(16*w+z)=16*(16^d*v+w)+z := by rw [pow_succ];ring
    simp only [ones,encode]
    rw [aux,aux,aux,raw_cons _ _ _ _ _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) hc]
    change 16*raw (16^d*u+ones d) (16^d*A+encode d (a/10)) (16^d*B+encode d (b/10)) k + _ = _
    rw [ih _ _ _ ha' hb' hk,carry,unit,Nat.div_div_eq_div_mul]
    rw [show 10*10^d=10^(d+1) by ring,pow_succ (16:ℕ)]
    ring

end SixDigits

namespace SixDigits
def lane (d : ℕ) := 16^(d+1)
def keep (d : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => lane d * keep d n + (16^d-1)
def pack (d : ℕ) : List ℕ → ℕ
  | [] => 0
  | x::xs => lane d*pack d xs+encode d x
def sizeU (d n : ℕ) := ones ((d+1)*n)

private theorem shift_s (n A a : ℕ) (ha : a<2^n) : (2^n*A+a)>>>n=A := by
  rw [Nat.shiftRight_eq_div_pow, Nat.mul_add_div (by positivity : 0<2^n),
    Nat.div_eq_of_lt ha,Nat.add_zero]

theorem and_split (n A B a b : ℕ) (ha:a<2^n) (hb:b<2^n) :
    (2^n*A+a) &&& (2^n*B+b) = 2^n*(A &&& B)+(a &&& b) := by
  let t := (2^n*A+a) &&& (2^n*B+b)
  have hi : t / 2^n = A &&& B := by
    rw [←Nat.shiftRight_eq_div_pow]
    dsimp only [t]
    rw [Nat.shiftRight_and_distrib,shift_s _ _ _ ha,shift_s _ _ _ hb]
  have lo : t % 2^n = a &&& b := by
    dsimp only [t]
    rw [Nat.and_mod_two_pow]
    simp [Nat.add_mod,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb]
  have h := Nat.mod_add_div t (2^n)
  rw [hi,lo,add_comm] at h
  exact h.symm

theorem encode_mod (d a : ℕ) : encode d (a%(10^d)) = encode d a := by
  induction d generalizing a with
  | zero => rfl
  | succ d ih =>
    have h1 : (a%10^(d+1))/10 = (a/10)%(10^d) := by
      rw [pow_succ,Nat.mul_comm (10^d), Nat.mod_mul_right_div_self]
    have h2 : a%10^(d+1)%10=a%10 := Nat.mod_mod_of_dvd _ (by rw [pow_succ]; exact dvd_mul_left ..)
    simp only [encode,h1,h2,ih]

theorem encode_small (d a : ℕ) (ha : a < 10^d) : encode (d+1) a = encode d a := by
  induction d generalizing a with
  | zero =>
    have za : a=0 := by simpa using ha
    subst a
    rfl
  | succ d ih =>
    have lt : a/10<10^d := (Nat.div_lt_iff_lt_mul (by decide)).2 (by simpa [pow_succ] using ha)
    change 16*encode (d+1) (a/10) + a%10 = 16*encode d (a/10) + a%10
    rw [ih _ lt]

theorem encode_low (d a : ℕ) : encode (d+1) a % 16^d = encode d a := by
  induction d generalizing a with
  | zero => simp [encode] <;> omega
  | succ d ih =>
    change (16*encode (d+1) (a/10) + a%10) % 16^(d+1) = 16*encode d (a/10) + a%10
    have lt : a%10<16 := by omega
    have mod : (a%10)%16=a%10 := Nat.mod_eq_of_lt lt
    have div : (a%10)/16=0 := Nat.div_eq_of_lt lt
    let w := encode (d+1) (a/10)
    have lo : (16*w+a%10)%16=a%10 := by omega
    have hi : (16*w+a%10)/16=w := by omega
    rw [pow_succ,Nat.mul_comm (16^d),Nat.mod_mul,lo,hi]
    change a%10+16*(encode (d+1) (a/10)%16^d)=_
    rw [ih]
    omega

def addPack (d n a b : ℕ) : ℕ := raw (sizeU d n) a b 0 &&& keep d n

theorem add_cons (d n A B a b : ℕ) (ha : a<10^d) (hb : b<10^d) :
    addPack d (n+1) (lane d*A+encode d a) (lane d*B+encode d b) =
      lane d * addPack d n A B + encode d (a+b) := by
  have cap : 0<10^d := by positivity
  have a1 : a<10^(d+1) := by rw [pow_succ];omega
  have b1 : b<10^(d+1) := by rw [pow_succ];omega
  have small : (a+b+0)/10^(d+1)=0 := Nat.div_eq_of_lt (by rw [pow_succ];omega)
  have rep : sizeU d (n+1) = lane d*sizeU d n+ones (d+1) := by
    unfold sizeU lane; rw [Nat.mul_succ, Nat.add_comm ((d+1)*n),ones_add]
  have sh : lane d=2^(4*(d+1)) := by rw [pow_mul];rfl
  have enc := encode_lt (d+1) (a+b)
  have low : 16^d-1<lane d := by dsimp [lane];rw [pow_succ];omega
  simp only [addPack,rep,keep,lane]
  rw [←encode_small d a ha,←encode_small d b hb,
    raw_chunk (d+1) _ A B a b 0 a1 b1 (by decide),small,Nat.add_zero]
  change (lane d*raw (sizeU d n) A B 0 + encode (d+1) (a+b)) &&&
    (lane d*keep d n+(16^d-1)) = lane d*(raw (sizeU d n) A B 0 &&& keep d n) + encode d (a+b)
  rw [sh, and_split _ _ _ _ _ (by simpa only [←sh,lane] using enc) (by rwa [←sh])]
  congr 1
  have bin : 16^d=2^(4*d) := by rw [pow_mul];rfl
  rw [bin,Nat.and_two_pow_sub_one_eq_mod,←bin,encode_low]


theorem add_cons_any (d n A B a b : ℕ) :
    addPack d (n+1) (lane d*A+encode d a) (lane d*B+encode d b) =
      lane d * addPack d n A B + encode d (a+b) := by
  have pos : 0<10^d := by positivity
  have h := add_cons d n A B (a%(10^d)) (b%(10^d)) (Nat.mod_lt _ pos) (Nat.mod_lt _ pos)
  rw [encode_mod,encode_mod] at h
  rw [←encode_mod d (a%(10^d)+b%(10^d)),←Nat.add_mod,encode_mod] at h
  exact h

theorem add_rows (d : ℕ) (xs ys : List ℕ) (h : xs.length = ys.length) :
    addPack d xs.length (pack d xs) (pack d ys) = pack d (xs.zipWith (·+·) ys) := by
  induction xs generalizing ys with
  | nil =>
    cases ys <;> simp_all [pack,addPack,keep]
  | cons a xs ih =>
    cases ys with
    | nil => simp at h
    | cons b ys =>
      have hh : xs.length=ys.length := by simpa using h
      simp only [List.length_cons,pack,List.zipWith_cons_cons]
      rw [add_cons_any, ih ys hh]

theorem triple_rows (d : ℕ) (xs : List ℕ) :
    addPack d xs.length (pack d xs) (addPack d xs.length (pack d xs) (pack d xs)) =
      pack d (xs.map (3*·)) := by
  rw [add_rows d xs xs rfl,add_rows d xs _ (by simp)]
  congr 1
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.zipWith_cons_cons,List.map_cons,ih];congr 1 <;> omega
end SixDigits

namespace SixDigits

def hits (u x : ℕ) := (((x ^^^ u) &&& (x>>>1)) &&& (x>>>2)) &&& u
def marks : ℕ → ℕ → ℕ
  | 0,_ => 0
  | d+1,x => 16*marks d (x/10)+(if x%10=6 then 1 else 0)

theorem hits_cons (u A b : ℕ) (hb:b<10) :
    hits (16*u+1) (16*A+b) = 16*hits u A + if b=6 then 1 else 0 := by
  let x := 16 * A + b
  let v := 16*u + 1
  have hx : x >>> 4 = A := by rw [Nat.shiftRight_eq_div_pow]; dsimp [x]; omega
  have hv : v >>> 4 = u := by rw [Nat.shiftRight_eq_div_pow]; dsimp [v]; omega
  have mid (n : ℕ) : (x >>> n) >>> 4 = A >>> n := by
    rw [←hx, ←Nat.shiftRight_add, ←Nat.shiftRight_add, Nat.add_comm]
  have h0 : x % 2 = b % 2 := by dsimp [x]; omega
  have h1 : (x >>> 1) % 2 = b / 2 % 2 := by rw [Nat.shiftRight_eq_div_pow]; dsimp [x]; omega
  have h2 : (x >>> 2) % 2 = b / 4 % 2 := by rw [Nat.shiftRight_eq_div_pow]; dsimp [x]; omega
  have hv0 : v % 2 = 1 := by dsimp [v]; omega
  have lo : (((x ^^^ v) &&& (x>>>1)) &&& (x>>>2)) % 2 = if b = 6 then 1 else 0 := by
    change (((x ^^^ v) &&& (x>>>1)) &&& (x>>>2)) % 2^1 = _
    simp only [Nat.and_mod_two_pow, Nat.xor_mod_two_pow]
    change (((x%2 ^^^ v%2) &&& ((x>>>1)%2)) &&& ((x>>>2)%2)) = _
    rw [h0, h1, h2, hv0]
    interval_cases b <;> decide
  change (((x ^^^ v) &&& (x>>>1)) &&& (x>>>2)) &&& (16*u+1) = _
  rw [split_and, Nat.shiftRight_and_distrib, Nat.shiftRight_and_distrib, Nat.shiftRight_xor_distrib, mid, mid, hx, hv, lo]
  rfl

theorem hits_chunk (d u A a : ℕ) :
    hits (16^d*u+ones d) (16^d*A+encode d a) = 16^d*hits u A+marks d a := by
  induction d generalizing a with
  | zero => simp [ones,encode,marks]
  | succ d ih =>
    have aux (v w z : ℕ) : 16^(d+1)*v+(16*w+z)=16*(16^d*v+w)+z := by rw [pow_succ];ring
    simp only [ones,encode,marks]
    rw [aux,aux,hits_cons _ _ _ (Nat.mod_lt _ (by decide)),ih,pow_succ]
    ring

theorem mark_lt (d a : ℕ) : marks d a < 16^d := by
  induction d generalizing a with
  | zero => simp [marks]
  | succ d ih =>
    have h := ih (a/10)
    simp only [marks,pow_succ]
    split <;> omega

theorem mark_small (d a : ℕ) (ha:a<10^d) : marks (d+1) a=marks d a := by
  induction d generalizing a with
  | zero =>
    have z : a=0 := by simpa using ha
    subst a;rfl
  | succ d ih =>
    have h : a/10<10^d := (Nat.div_lt_iff_lt_mul (by decide)).2 (by simpa [pow_succ] using ha)
    change 16*marks (d+1) (a/10)+_=16*marks d (a/10)+_
    rw [ih _ h]

theorem mark_witness (d a : ℕ) (h : marks d a ≠ 0) :
    ∃ j<d, a/10^j%10=6 := by
  induction d generalizing a with
  | zero => contradiction
  | succ d ih =>
    by_cases z : a%10=6
    · exact ⟨0,by omega,by simpa using z⟩
    · have hh : marks d (a/10)≠0 := by simpa [marks,z] using h
      obtain ⟨j,hj,w⟩ := ih _ hh
      refine ⟨j+1,by omega,?_⟩
      rw [Nat.div_div_eq_div_mul] at w
      simpa [pow_succ,Nat.mul_comm] using w

def guards (d : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => lane d*guards d n+16^d
def tagged (d n x : ℕ) := (hits (sizeU d n) x + keep d n) &&& guards d n

theorem tagged_cons (d n A a : ℕ) (ha:a<10^d) :
    tagged d (n+1) (lane d*A+encode d a) =
      lane d*tagged d n A + ((marks d a+(16^d-1)) &&& 16^d) := by
  have rep : sizeU d (n+1) = 16^(d+1)*sizeU d n+ones (d+1) := by
    unfold sizeU; rw [Nat.mul_succ, Nat.add_comm ((d+1)*n),ones_add]
  have sh : lane d=2^(4*(d+1)) := by rw [pow_mul];rfl
  simp only [tagged,keep,guards,rep,lane]
  rw [←encode_small d a ha,hits_chunk,mark_small d a ha]
  have e (h m k z : ℕ) : 16^(d+1)*h+m+(16^(d+1)*k+z)=16^(d+1)*(h+k)+(m+z) := by ring
  rw [e]
  change (lane d*(_+_)+(marks d a+(16^d-1))) &&& (lane d*guards d n+16^d) = _
  rw [sh,and_split]
  · rw [←sh];rfl
  · have h := mark_lt d a
    rw [←sh,lane,pow_succ];omega
  · rw [←sh,lane,pow_succ]
    have hp : 0 < 16^d := by positivity
    omega

theorem tagged_sound (d : ℕ) (xs : List ℕ)
    (valid : tagged d xs.length (pack d xs) = guards d xs.length) :
    ∀ a ∈ xs, ∃ j<d, a/10^j%10=6 := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have h := tagged_cons d xs.length (pack d xs) (a%(10^d)) (Nat.mod_lt _ (by positivity))
    rw [encode_mod] at h
    simp only [List.length_cons,pack,h,guards] at valid
    let t := (marks d (a%10^d)+(16^d-1)) &&& 16^d
    have ht : t ≤ 16^d := Nat.and_le_right
    have linePos : 0 < lane d := by dsimp [lane];positivity
    have p : 16^d < lane d := by
      dsimp [lane];rw [pow_succ]
      have hp : 0<16^d := by positivity
      omega
    have tail : tagged d xs.length (pack d xs) = guards d xs.length := by
      have z := congrArg (fun x => x/lane d) valid
      change (lane d*_+t)/lane d=(_+_)/lane d at z
      rw [Nat.mul_add_div linePos,Nat.div_eq_of_lt (lt_of_le_of_lt ht p),
        Nat.mul_add_div linePos,Nat.div_eq_of_lt p] at z
      simpa using z
    rw [tail] at valid
    have tl : t=16^d := Nat.add_left_cancel valid
    have hn : marks d (a%10^d) ≠ 0 := by
      intro hz
      change (marks d (a%10^d)+(16^d-1)) &&& 16^d=16^d at tl
      rw [hz,zero_add,Nat.and_comm,show 16^d=2^(4*d) by rw [pow_mul];rfl,
        Nat.and_two_pow_sub_one_eq_mod,Nat.mod_self] at tl
      exact (pow_ne_zero _ (by decide : 2≠0)) tl.symm
    intro x hx
    rcases List.mem_cons.mp hx with rfl|rest
    · obtain ⟨j,hj,w⟩ := mark_witness d (x%10^d) hn
      refine ⟨j,hj,?_⟩
      have ds : 10^d=10^j*10^(d-j) := by rw [←pow_add];congr 1 <;> omega
      rw [ds,Nat.mod_mul_right_div_self] at w
      have dv : 10 ∣ 10^(d-j) := by
        exact dvd_pow_self _ (by omega)
      rwa [Nat.mod_mod_of_dvd _ dv] at w
    · exact ih tail _ rest

end SixDigits

namespace SixDigits

def forceN {α : Type} (v : ℕ) (f : ℕ → α) : α :=
  match v with | 0 => f 0 | k+1 => f (k+1)
theorem forceN_eq {α : Type} (v : ℕ) (f : ℕ → α) : forceN v f = f v := by cases v <;> rfl

def modular (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,_,_ => 1%m
  | f+1,b,e =>
    if e=0 then 1%m else
      forceN ((b*b)%m) fun t => forceN (modular m f t (e/2)) fun z =>
        if e%2=1 then (z*b)%m else z

def enc3 : ℕ → ℕ → ℕ
  | 0,_ => 0
  | k+1,r => forceN (r/1000) fun q =>
    (enc3 k q <<< 12) + (r%10 + 16*((r/10)%10)+256*((r/100)%10))

def seeds (groups width modulus jump : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, r => forceN ((r*jump)%modulus) fun q =>
    (seeds groups width modulus jump n q <<< width) + enc3 groups r

def plusFast (u mask a b : ℕ) : ℕ :=
  forceN (a+6*u) fun h =>
  forceN (h+b) fun z =>
  (z - 6*(u-(((z ^^^ h ^^^ b)>>>4) &&& u))) &&& mask

def sweep (u mask guard : ℕ) : ℕ → ℕ → Bool
  | 0,_ => true
  | t+1,x =>
    ((((((x ^^^ u) &&& (x>>>1) &&& (x>>>2)) &&& u) + mask) &&& guard) == guard) &&
      forceN (plusFast u mask x (plusFast u mask x x)) (sweep u mask guard t)

def blockTest (start widthCount stride groups : ℕ) : Bool :=
  let d := 3*groups
  let w := 4*(d+1)
  forceN (10^d) fun modulus =>
  forceN (2^w) fun b =>
  forceN (2^(w*widthCount)-1) fun hi =>
  forceN (hi/(b-1)) fun rep =>
  forceN (hi/15) fun u =>
  forceN (16^d) fun top =>
  forceN (rep*top) fun guard =>
  forceN (rep*(top-1)) fun mask =>
  forceN (modular modulus 32 3 stride) fun jump =>
  forceN (modular modulus 32 3 start) fun r =>
  forceN (seeds groups w modulus jump widthCount r) fun x =>
    sweep u mask guard stride x

end SixDigits

namespace SixDigits

theorem modular_spec (m f b e : ℕ) (h : e<2^f) : modular m f b e = b^e%m := by
  induction f generalizing b e with
  | zero =>
    have : e=0 := by simpa using h
    subst e;simp [modular]
  | succ f ih =>
    have he : e/2 < 2^f := (Nat.div_lt_iff_lt_mul (by decide)).2 (by simpa [pow_succ] using h)
    simp only [modular,forceN_eq]
    by_cases z : e=0
    · simp [z]
    rw [if_neg z,ih _ _ he]
    have lift : ((b*b)%m)^(e/2) ≡ (b*b)^(e/2) [MOD m] :=
      (Nat.mod_modEq _ _).pow _
    by_cases parity : e%2=1
    · rw [if_pos parity]
      have ev : 2*(e/2)+1=e := by omega
      have useful : ((((b*b)%m)^(e/2))%m)*b ≡ (b*b)^(e/2)*b [MOD m] :=
        ((Nat.mod_modEq _ _).trans lift).mul_right b
      rw [show (b*b)^(e/2)*b=b^e by rw [←pow_two,←pow_mul,←pow_succ,ev]] at useful
      exact useful
    · rw [if_neg parity]
      have ev : 2*(e/2)=e := by omega
      rw [←pow_two,←pow_mul,ev] at lift
      simpa only [Nat.ModEq,pow_two] using lift

theorem encode_blocks (a j d : ℕ) :
    encode (j+d) a = 16^j*encode d (a/10^j)+encode j a := by
  induction j generalizing a with
  | zero => simp [encode]
  | succ j ih =>
    rw [Nat.succ_add,encode,ih,encode,Nat.div_div_eq_div_mul]
    rw [show 10*10^j=10^(j+1) by ring,pow_succ (16:ℕ)]
    ring

theorem enc3_spec (g r : ℕ) : enc3 g r = encode (3*g) r := by
  induction g generalizing r with
  | zero => rfl
  | succ k ih =>
    simp only [enc3,forceN_eq,ih,Nat.mul_succ]
    rw [Nat.add_comm (3*k) 3,encode_blocks,Nat.shiftLeft_eq]
    simp only [encode]
    norm_num [Nat.div_div_eq_div_mul]
    ring

def geom (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => b*geom b n+1
theorem geom_id (b n : ℕ) (hb : 1 < b) : (b-1)*geom b n+1=b^n := by
  induction n with
  | zero => simp [geom]
  | succ n ih =>
    rw [geom,pow_succ,←ih]
    have h : b-1+1=b := by omega
    nlinarith
theorem geom_closed (b n : ℕ) (hb : 1 < b) : (b^n-1)/(b-1)=geom b n := by
  rw [←geom_id b n hb,Nat.add_sub_cancel]
  exact Nat.mul_div_cancel_left _ (by omega)
theorem ones_geom (t : ℕ) : ones t=geom 16 t := by induction t with
  | zero => rfl
  | succ n ih => simp [ones,geom,ih]
theorem keep_geom (d n : ℕ) : keep d n=geom (lane d) n*(16^d-1) := by
  induction n with
  | zero => simp [keep,geom]
  | succ n ih => rw [keep,geom,ih];ring
theorem guards_geom (d n : ℕ) : guards d n=geom (lane d) n*(16^d) := by
  induction n with
  | zero => simp [guards,geom]
  | succ n ih => rw [guards,geom,ih];ring

def rows (base stride n : ℕ) : List ℕ :=
  (List.range n).map (fun j => 3^(base+j*stride))

theorem rows_cons (base stride n : ℕ) :
    rows base stride (n+1) = 3^base :: rows (base+stride) stride n := by
  unfold rows
  rw [List.range_succ_eq_map,List.map_cons,List.map_map]
  simp only [zero_mul,add_zero]
  congr 1
  apply List.map_congr_left
  intro j _
  change 3^(base+(j+1)*stride)=3^(base+stride+j*stride)
  congr 1;ring

theorem seeds_spec (g base stride n : ℕ) :
    seeds g (4*(3*g+1)) (10^(3*g)) (3^stride%10^(3*g)) n (3^base%10^(3*g)) =
      pack (3*g) (rows base stride n) := by
  induction n generalizing base with
  | zero => simp [seeds,rows,pack]
  | succ n ih =>
    rw [rows_cons,pack,seeds,forceN_eq,enc3_spec,encode_mod,←Nat.mul_mod,←pow_add,ih]
    rw [Nat.shiftLeft_eq]
    have e : 2^(4*(3*g+1))=lane (3*g) := by rw [pow_mul];rfl
    rw [e,Nat.mul_comm]
end SixDigits

namespace SixDigits

theorem plusFast_eq (d n a b : ℕ) : plusFast (sizeU d n) (keep d n) a b=addPack d n a b := by
  simp only [plusFast,forceN_eq,addPack,raw,flags,Nat.add_zero]

theorem sweep_sound (d t : ℕ) (xs : List ℕ)
    (pass : sweep (sizeU d xs.length) (keep d xs.length) (guards d xs.length) t (pack d xs)=true) :
    ∀ l<t, ∀ a ∈ xs, ∃ j<d, (3^l*a)/10^j%10=6 := by
  induction t generalizing xs with
  | zero => simp
  | succ t ih =>
    simp only [sweep,forceN_eq,Bool.and_eq_true,beq_iff_eq,plusFast_eq,triple_rows] at pass
    intro l hl a ha
    cases l with
    | zero =>
      simpa using tagged_sound d xs pass.1 a ha
    | succ l =>
      let ys := xs.map (3*·)
      have hlen : ys.length=xs.length := by simp [ys]
      have go : sweep (sizeU d ys.length) (keep d ys.length) (guards d ys.length) t (pack d ys)=true := by
        rw [hlen]
        exact pass.2
      have mem : 3*a ∈ ys := List.mem_map.mpr ⟨a,ha,rfl⟩
      obtain ⟨j,hj,dig⟩ := ih ys go l (by omega) _ mem
      exact ⟨j,hj,by simpa [pow_succ,Nat.mul_assoc] using dig⟩

theorem blockTest_sound (start W T groups : ℕ) (hstart : start<2^32) (hT : T<2^32)
    (pass : blockTest start W T groups=true) {k : ℕ} (lo : start≤k) (hi : k<start+W*T) :
    ∃ j < 3*groups, (3^k)/10^j%10=6 := by
  let d := 3*groups
  let w := 4*(d+1)
  have eb : 2^w=lane d := by dsimp [w,lane];rw [pow_mul];rfl
  have el : 1<lane d := by dsimp [lane];exact Nat.one_lt_pow (by omega) (by decide)
  have ebig : 2^(w*W)=lane d^W := by rw [pow_mul,eb]
  have eU : (2^(w*W)-1)/15=sizeU d W := by
    have e : w*W=4*((d+1)*W) := by dsimp [w];ring
    rw [e,pow_mul]
    change (16^((d+1)*W)-1)/(16-1)=ones ((d+1)*W)
    rw [geom_closed _ _ (by decide),ones_geom]
  have rep : (2^(w*W)-1)/(2^w-1)=geom (lane d) W := by
    rw [ebig,eb];exact geom_closed _ _ el
  simp only [blockTest, forceN_eq] at pass
  change sweep ((2^(w*W)-1)/15)
    (((2^(w*W)-1)/(2^w-1))*(16^d-1)) (((2^(w*W)-1)/(2^w-1))*16^d)
    T (seeds groups w (10^d) (modular (10^d) 32 3 T) W (modular (10^d) 32 3 start))=true at pass
  rw [eU,rep,←keep_geom,←guards_geom,modular_spec _ _ _ _ hT,modular_spec _ _ _ _ hstart] at pass
  change sweep (sizeU (3*groups) W) (keep (3*groups) W) (guards (3*groups) W) T
    (seeds groups (4*(3*groups+1)) (10^(3*groups)) (3^T%10^(3*groups)) W (3^start%10^(3*groups)))=true at pass
  rw [seeds_spec] at pass
  have suffix : (rows start T W).length=W := by simp [rows]
  rw [← suffix] at pass
  have tpos : 0<T := by by_contra! zero; simp [Nat.eq_zero_of_le_zero zero] at hi;omega
  have upper : k-start<W*T := by omega
  have jBound : (k-start)/T<W := (Nat.div_lt_iff_lt_mul tpos).2 upper
  have rBound : (k-start)%T<T := Nat.mod_lt _ tpos
  have mem : 3^(start+(k-start)/T*T) ∈ rows start T W := by
    exact List.mem_map.mpr ⟨_,List.mem_range.mpr jBound,rfl⟩
  have ex := sweep_sound (3*groups) T (rows start T W) (by simpa [rows] using pass) _ rBound _ mem
  have e : (k-start)%T+(start+(k-start)/T*T)=k := by
    have z := Nat.mod_add_div (k-start) T
    rw [Nat.mul_comm T] at z
    omega
  simpa only [←pow_add,e] using ex

end SixDigits

namespace SixDigits

theorem low_mark_witness {d a : ℕ} (h : ((marks d (a%10^d)+(16^d-1)) &&& 16^d) ≠ 0) :
    ∃ j<d, a/10^j%10=6 := by
  have hn : marks d (a%10^d) ≠ 0 := by
    intro zero
    apply h
    rw [zero,zero_add,Nat.and_comm,show 16^d=2^(4*d) by rw [pow_mul];rfl,
      Nat.and_two_pow_sub_one_eq_mod,Nat.mod_self]
  obtain ⟨j,hj,w⟩ := mark_witness d (a%10^d) hn
  refine ⟨j,hj,?_⟩
  have ds : 10^d=10^j*10^(d-j) := by rw [←pow_add];congr 1 <;> omega
  rw [ds,Nat.mod_mul_right_div_self] at w
  rwa [Nat.mod_mod_of_dvd _ (dvd_pow_self 10 (by omega : d-j≠0))] at w

end SixDigits

namespace SixDigits

theorem add_piece (d u m A B a b : ℕ) :
   (raw (lane d*u+ones (d+1)) (lane d*A+encode d a) (lane d*B+encode d b) 0 &&&
     (lane d*m+(16^d-1))) = lane d*(raw u A B 0 &&& m)+encode d (a+b) := by
  let M := 10^d
  have mp : 0<M := by dsimp [M];positivity
  have a1 : a%M<10^d := Nat.mod_lt _ mp
  have b1 : b%M<10^d := Nat.mod_lt _ mp
  have big : 0<10^d := by positivity
  have ab0 : (a%M+b%M+0)/10^(d+1)=0 := Nat.div_eq_of_lt (by rw [pow_succ];omega)
  have ea : a%M<10^(d+1) := by rw [pow_succ];omega
  have eb : b%M<10^(d+1) := by rw [pow_succ];omega
  have sh : lane d=2^(4*(d+1)) := by dsimp [lane];rw [pow_mul];rfl
  have ha : encode d a=encode (d+1) (a%M) := by rw [encode_small _ _ a1];exact (encode_mod d a).symm
  have hb : encode d b=encode (d+1) (b%M) := by rw [encode_small _ _ b1];exact (encode_mod d b).symm
  rw [ha,hb]
  simp only [lane]
  change (raw (16^(d+1)*u+ones (d+1)) _ _ 0 &&& _) = _
  rw [raw_chunk (d+1) u A B _ _ 0 ea eb (by decide),ab0,Nat.add_zero]
  change (lane d*raw u A B 0+encode (d+1) (a%M+b%M)) &&& (lane d*m+(16^d-1)) = lane d*(raw u A B 0 &&& m)+encode d (a+b)
  rw [sh,and_split]
  · congr 1
    have h : 16^d=2^(4*d) := by rw [pow_mul];rfl
    rw [h,Nat.and_two_pow_sub_one_eq_mod,←h,encode_low,←encode_mod d (a%M+b%M)]
    change encode d ((a%10^d+b%10^d)%10^d)=_
    rw [←Nat.add_mod,encode_mod]
  · simpa only [←sh,lane] using encode_lt (d+1) (a%M+b%M)
  · calc
      16^d-1 < 16^d := Nat.sub_lt (by positivity) (by decide)
      _ ≤ 2^(4*(d+1)) := by rw [←sh,lane,pow_succ];omega

theorem tag_piece (d u m g A a : ℕ) :
  ((hits (lane d*u+ones (d+1)) (lane d*A+encode d a) + (lane d*m+(16^d-1))) &&& (lane d*g+16^d)) =
   lane d*((hits u A + m) &&& g)+ ((marks d (a%10^d)+(16^d-1)) &&& 16^d) := by
  have bound := Nat.mod_lt a (by positivity : 0<10^d)
  have ha : encode d a=encode (d+1) (a%10^d) := by rw [encode_small _ _ bound,encode_mod]
  have sh : lane d=2^(4*(d+1)) := by dsimp [lane];rw [pow_mul];rfl
  rw [ha]
  simp only [lane]
  change (hits (16^(d+1)*u+ones (d+1)) _ + _) &&& _ = _
  rw [hits_chunk,mark_small _ _ bound]
  have e (h k z t : ℕ) : 16^(d+1)*h+k+(16^(d+1)*z+t)=16^(d+1)*(h+z)+(k+t) := by ring
  change (16^(d+1)*_+_+(16^(d+1)*_+_)) &&& _=_
  rw [e]
  change (lane d*_+(marks d (a%10^d)+(16^d-1))) &&& (lane d*g+16^d)=lane d*((hits u A+m) &&& g)+((marks d (a%10^d)+(16^d-1)) &&& 16^d)
  rw [sh,and_split]
  · have h:=mark_lt d (a%10^d)
    rw [←sh,lane,pow_succ];omega
  · rw [←sh,lane,pow_succ]
    have h : 0<16^d := by positivity
    omega

abbrev Lanes := List (ℕ × ℕ)
def vunits : Lanes → ℕ
  | [] => 0
  | (d,_)::t => lane d*vunits t+ones (d+1)
def vmask : Lanes → ℕ
  | [] => 0
  | (d,_)::t => lane d*vmask t+(16^d-1)
def vguards : Lanes → ℕ
  | [] => 0
  | (d,_)::t => lane d*vguards t+16^d
def vpack : Lanes → ℕ
  | [] => 0
  | (d,a)::t => lane d*vpack t+encode d a
def vscale (k : ℕ) (t : Lanes) : Lanes := t.map (fun (d,a) => (d,k*a))

theorem vadd (t : Lanes) (j k : ℕ) :
    plusFast (vunits t) (vmask t) (vpack (vscale j t)) (vpack (vscale k t)) =
    vpack (vscale (j+k) t) := by
  simp only [plusFast,forceN_eq]
  change raw (vunits t) (vpack (vscale j t)) (vpack (vscale k t)) 0 &&& vmask t = _
  induction t with
  | nil => simp [vpack,vunits,vmask,vscale]
  | cons h t ih =>
    obtain ⟨d,a⟩:=h
    simp only [vunits,vmask,vscale,List.map_cons,vpack] at *
    rw [add_piece,ih,add_mul]

theorem vscale_one (t : Lanes) : vscale 1 t=t := by simp [vscale]

theorem vtriple (t : Lanes) :
    plusFast (vunits t) (vmask t) (vpack t) (plusFast (vunits t) (vmask t) (vpack t) (vpack t)) =
      vpack (vscale 3 t) := by
  have dbl := vadd t 1 1
  rw [vscale_one] at dbl
  rw [dbl]
  have tr := vadd t 1 2
  rw [vscale_one] at tr
  exact tr

end SixDigits

namespace SixDigits

def vg (codes : ℕ) := min 68 ((0x44322c2826242221201f1e1d1c1b1a19 >>> (8*(codes%16)))%256)
def vd (codes : ℕ) := 3*vg codes

def vword (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0,_ => 0
  | n+1,c => forceN (vd c) fun d =>
    (vword f n (c/16) <<< (4*(d+1))) + f d

def vseed (jump : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,_,_ => 0
  | n+1,c,r => forceN ((r*jump)%10^204) fun q =>
    (vseed jump n (c/16) q <<< (4*(vd c+1))) + enc3 (vg c) r

def vtest (start W T codes : ℕ) : Bool :=
  forceN (vword (fun d => (16^(d+1)-1)/15) W codes) fun u =>
  forceN (vword (fun d => 16^d-1) W codes) fun mask =>
  forceN (vword (fun d => 16^d) W codes) fun guard =>
  forceN (modular (10^204) 32 3 T) fun jump =>
  forceN (modular (10^204) 32 3 start) fun r =>
  forceN (vseed jump W codes r) fun x =>
    sweep u mask guard T x
end SixDigits

namespace SixDigits

def vtag (t : Lanes) := (hits (vunits t) (vpack t) + vmask t) &&& vguards t

theorem vtag_sound (t : Lanes) (h : vtag t = vguards t) :
    ∀ p ∈ t, ∃ j<p.1, p.2/10^j%10=6 := by
  induction t with
  | nil => simp
  | cons hd t ih =>
    obtain ⟨d,a⟩:=hd
    change ((hits (lane d*vunits t+ones (d+1)) (lane d*vpack t+encode d a) +
      (lane d*vmask t+(16^d-1))) &&& (lane d*vguards t+16^d))=lane d*vguards t+16^d at h
    rw [tag_piece] at h
    let l := (marks d (a%10^d)+(16^d-1)) &&& 16^d
    change lane d*vtag t+l=lane d*vguards t+16^d at h
    have hl : l≤16^d := Nat.and_le_right
    have hp : 0<16^d := by positivity
    have hp' : 0<lane d := by dsimp [lane];positivity
    have bound : 16^d<lane d := by rw [lane,pow_succ];omega
    have tail : vtag t=vguards t := by
      have z := congrArg (fun x => x/lane d) h
      change (lane d*_+l)/lane d=(_+_)/lane d at z
      rwa [Nat.mul_add_div hp',Nat.div_eq_of_lt (lt_of_le_of_lt hl bound),
        Nat.mul_add_div hp',Nat.div_eq_of_lt bound,Nat.add_zero,Nat.add_zero] at z
    rw [tail] at h
    have low : l=16^d := Nat.add_left_cancel h
    intro p mem
    rcases List.mem_cons.mp mem with rfl|rest
    · exact low_mark_witness (by change l≠0;omega)
    · exact ih tail p rest

theorem vshape (t : Lanes) (s : ℕ) :
    vunits (vscale s t)=vunits t ∧ vmask (vscale s t)=vmask t ∧ vguards (vscale s t)=vguards t := by
  induction t with
  | nil => simp [vscale]
  | cons hd t ih =>
    obtain ⟨d,a⟩:=hd
    simp only [vscale,List.map_cons,vunits,vmask,vguards] at *
    simp only [ih.1,ih.2.1,ih.2.2,and_self]

theorem vsweep_sound (t : ℕ) (xs : Lanes)
    (pass : sweep (vunits xs) (vmask xs) (vguards xs) t (vpack xs)=true) :
    ∀ l<t, ∀ p∈xs, ∃ j<p.1, (3^l*p.2)/10^j%10=6 := by
  induction t generalizing xs with
  | zero => simp
  | succ t ih =>
    simp only [sweep,forceN_eq,Bool.and_eq_true,beq_iff_eq,vtriple] at pass
    intro l hl p hp
    cases l with
    | zero => simpa using vtag_sound xs pass.1 p hp
    | succ l =>
      have eqs := vshape xs 3
      have go : sweep (vunits (vscale 3 xs)) (vmask (vscale 3 xs)) (vguards (vscale 3 xs)) t (vpack (vscale 3 xs))=true := by
        rw [eqs.1,eqs.2.1,eqs.2.2];exact pass.2
      have mem : (p.1,3*p.2)∈vscale 3 xs := List.mem_map.mpr ⟨p,hp,rfl⟩
      obtain ⟨j,hj,dig⟩ := ih (vscale 3 xs) go l (by omega) _ mem
      exact ⟨j,hj,by simpa [pow_succ,Nat.mul_assoc] using dig⟩

def vrows (T : ℕ) : ℕ → ℕ → ℕ → Lanes
  | 0,_,_ => []
  | n+1,c,a => (vd c,3^a)::vrows T n (c/16) (a+T)

theorem vword_spec (a T n c : ℕ) :
    vword (fun d => (16^(d+1)-1)/15) n c = vunits (vrows T n c a) ∧
    vword (fun d => 16^d-1) n c = vmask (vrows T n c a) ∧
    vword (fun d => 16^d) n c = vguards (vrows T n c a) := by
  induction n generalizing a c with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ n ih =>
    have h := ih (a+T) (c/16)
    have bits : 2^(4*(vd c+1))=lane (vd c) := by rw [pow_mul];rfl
    have e : (16^(vd c+1)-1)/15=ones (vd c+1) := by rw [ones_geom];exact geom_closed 16 _ (by decide)
    simp only [vword,forceN_eq,Nat.shiftLeft_eq,vrows,vunits,vmask,vguards,h.1,h.2.1,h.2.2,bits,e]
    simp only [Nat.mul_comm,and_self]

theorem vseed_spec (a T n c : ℕ) :
    vseed (3^T%10^204) n c (3^a%10^204) = vpack (vrows T n c a) := by
  induction n generalizing a c with
  | zero => rfl
  | succ n ih =>
    simp only [vseed,forceN_eq,←Nat.mul_mod,←pow_add,ih,vrows,vpack,enc3_spec,Nat.shiftLeft_eq]
    have bits : 2^(4*(vd c+1))=lane (vd c) := by rw [pow_mul];rfl
    have bound : vd c≤204 := by dsimp [vd,vg];omega
    have dvd : 10^vd c ∣ 10^204 := pow_dvd_pow 10 bound
    have enc : encode (vd c) (3^a%10^204)=encode (vd c) (3^a) := by
      rw [←encode_mod (vd c) (3^a%10^204),Nat.mod_mod_of_dvd _ dvd,encode_mod]
    rw [bits,Nat.mul_comm]
    exact congrArg (_+·) enc

theorem vrows_mem (a T n c i : ℕ) (h : i<n) :
    ∃ d, (d,3^(a+i*T)) ∈ vrows T n c a := by
  induction n generalizing a c i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => exact ⟨vd c,by simp [vrows]⟩
    | succ i =>
      obtain ⟨d,mem⟩:=ih (a+T) (c/16) i (by omega)
      exact ⟨d,List.mem_cons_of_mem _ (by simpa only [Nat.succ_mul,Nat.add_right_comm,Nat.add_assoc,Nat.add_comm T] using mem)⟩

theorem vtest_sound (a W T c : ℕ) (ha : a<2^32) (ht : T<2^32)
    (pass : vtest a W T c=true) {k : ℕ} (lo : a≤k) (hi : k<a+W*T) :
    ∃ j, (3^k)/10^j%10=6 := by
  simp only [vtest,forceN_eq,modular_spec _ _ _ _ ht,modular_spec _ _ _ _ ha,vseed_spec] at pass
  have sh := vword_spec a T W c
  rw [sh.1,sh.2.1,sh.2.2] at pass
  have tpos : 0<T := by by_contra! zero; simp [Nat.eq_zero_of_le_zero zero] at hi;omega
  have bound : (k-a)/T<W := (Nat.div_lt_iff_lt_mul tpos).2 (by omega)
  obtain ⟨d,mem⟩:=vrows_mem a T W c _ bound
  obtain ⟨j,_,dig⟩:=vsweep_sound T _ pass ((k-a)%T) (Nat.mod_lt _ tpos) _ mem
  have e : (k-a)%T+(a+(k-a)/T*T)=k := by
    have z:=Nat.mod_add_div (k-a) T
    rw [Nat.mul_comm T] at z
    omega
  exact ⟨j,by simpa only [←pow_add,e] using dig⟩

end SixDigits

namespace SixDigits

def f9 (u x z : ℕ) := (x ^^^ ((x ^^^ z)>>>4)) &&& u
def raw9 (u x c : ℕ) :=
  let z := 15*x+c
  z-6*f9 u x z
def sweep9 (u mask guard count : ℕ) : ℕ → Bool :=
  forceN (8*u) fun um => forceN (8*mask) fun m => forceN (8*guard) fun g =>
    forceN (2*u) fun upper => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
      (fun _ next x => ((((((x+upper) ^^^ (x+u)) &&& um)+m) &&& g) == g) &&
        (let z := 15*x; next ((z-6*f9 u x z) &&& mask))) count

theorem sweep9_succ (u mask guard t x : ℕ) :
    sweep9 u mask guard (t+1) x =
      ((((DecimalHigh.high 1 u x + 8*mask) &&& (8*guard)) == 8*guard) &&
        (let z := 15*x; sweep9 u mask guard t ((z-6*f9 u x z) &&& mask))) := by
  simp only [sweep9,forceN_eq,DecimalHigh.high,show (1:ℕ)+1=2 by decide,
    Nat.zero_mul,Nat.add_zero,Nat.one_mul] <;> rfl

def seed9 (jump : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,_,_ => 0
  | n+1,c,r => forceN ((r*jump)%10^204) fun q =>
    (seed9 jump n (c/16) q <<< (8*(vd c+1))) +
    (enc3 (vg c) ((3*r)%10^204) <<< (4*(vd c+1))) + enc3 (vg c) r

def word9 (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0,_ => 0
  | n+1,c => forceN (vd c) fun d => forceN (f d) fun v =>
    (word9 f n (c/16) <<< (8*(d+1))) + (v <<< (4*(d+1))) + v

def vtest9 (start W T codes : ℕ) : Bool :=
  forceN (word9 (fun d => (16^(d+1)-1)/15) W codes) fun u =>
  forceN (word9 (fun d => 16^d-1) W codes) fun mask =>
  forceN (word9 (fun d => 16^d) W codes) fun guard =>
  forceN (modular (10^204) 32 3 (2*T)) fun jump =>
  forceN (modular (10^204) 32 3 start) fun r =>
  forceN (seed9 jump W codes r) fun x => sweep9 u mask guard T x

def stride9 (u m x : ℕ) : ℕ :=
  let z := 15*x
  (z-6*f9 u x z) &&& m

def witnessMask (u hu hm x : ℕ) : ℕ := (((x+2*u) ^^^ (x+u)) &&& hu) + hm

theorem witnessMask_eq (u m x : ℕ) :
    witnessMask u (8*u) (8*m) x = DecimalHigh.high 1 u x + 8*m := by
  simp only [witnessMask,DecimalHigh.high,show (1:ℕ)+1=2 by decide,
    Nat.zero_mul,Nat.add_zero,Nat.one_mul] <;> rfl

def span (u m hu hm hg : ℕ) (next : ℕ → Bool) (x0 : ℕ) : Bool :=
  let x1 := stride9 u m x0
  let x2 := stride9 u m x1
  let x3 := stride9 u m x2
  let x4 := stride9 u m x3
  ((witnessMask u hu hm x0 &&& witnessMask u hu hm x1 &&& witnessMask u hu hm x2 &&& witnessMask u hu hm x3 &&& hg) == hg) && next x4

def grouped (u m g count : ℕ) : ℕ → Bool :=
  forceN (8*u) fun hu => forceN (8*m) fun hm => forceN (8*g) fun hg =>
    Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
      (fun _ next => span u m hu hm hg next) count

theorem span_sound (u m g t x : ℕ) (next : ℕ → Bool)
    (hn : ∀ y, next y = true → sweep9 u m g t y = true)
    (h : span u m (8*u) (8*m) (8*g) next x = true) :
    sweep9 u m g (t+4) x = true := by
  simp only [span,Bool.and_eq_true,beq_iff_eq,DecimalHigh.guard_all,witnessMask_eq] at h
  change sweep9 u m g (t+1+1+1+1) x = true
  simp only [sweep9_succ,Bool.and_eq_true,beq_iff_eq]
  exact ⟨h.1.1.1.1,h.1.1.1.2,h.1.1.2,h.1.2,hn _ h.2⟩

theorem grouped_sound (u m g n x : ℕ) (h : grouped u m g n x = true) :
    sweep9 u m g (4*n) x = true := by
  induction n generalizing x with
  | zero => simp only [Nat.mul_zero,sweep9,forceN_eq]; rfl
  | succ n ih =>
    have h' : span u m (8*u) (8*m) (8*g) (grouped u m g n) x = true := by
      simpa only [grouped,forceN_eq] using h
    rw [Nat.mul_succ]
    exact span_sound u m g (4*n) x _ ih h'

def vtestGroup (start W T codes : ℕ) : Bool :=
  forceN (word9 (fun d => (16^(d+1)-1)/15) W codes) fun u =>
  forceN (word9 (fun d => 16^d-1) W codes) fun mask =>
  forceN (word9 (fun d => 16^d) W codes) fun guard =>
  forceN (modular (10^204) 32 3 (2*T)) fun jump =>
  forceN (modular (10^204) 32 3 start) fun r =>
  forceN (seed9 jump W codes r) fun x => grouped u mask guard (T/4) x


theorem vtest_group_sound (a w t c : ℕ) (ht : t%4=0) (h : vtestGroup a w t c = true) :
    vtest9 a w t c = true := by
  simp only [vtestGroup,forceN_eq] at h
  simp only [vtest9,forceN_eq]
  have result := grouped_sound _ _ _ _ _ h
  simpa only [show 4*(t/4)=t by omega] using result

end SixDigits

namespace SixDigits

theorem xor_bound (a b : ℕ) : a ^^^ b ≤ a+b := by
  induction a using Nat.div2Induction generalizing b with
  | ind a ih =>
    rcases Nat.eq_zero_or_pos a with rfl|ha
    · simp
    have r := ih ha (b/2)
    have shift : (a ^^^ b)/2 = (a/2) ^^^ (b/2) := by
      change (a ^^^ b)/2^1=_
      rw [←Nat.shiftRight_eq_div_pow,Nat.shiftRight_xor_distrib]
      simp [Nat.shiftRight_eq_div_pow]
    have lo : (a ^^^ b)%2≤a%2+b%2 := by
      change (a ^^^ b)%2^1≤_
      rw [Nat.xor_mod_two_pow]
      norm_num
      rcases Nat.mod_two_eq_zero_or_one a with h|h <;>
        rcases Nat.mod_two_eq_zero_or_one b with k|k <;> simp [h,k]
    omega

theorem raw9_cons (u a d c : ℕ) (hd : d<10) (hc : c≤8) :
    raw9 (16*u+1) (16*a+d) c=16*raw9 u a ((9*d+c)/10)+(9*d+c)%10 := by
  let q := (9*d+c)/10
  let Z := 15*a+q
  let low := (15*d+c)%16
  have hq : q≤8 := by dsimp [q];omega
  have eqc : (15*d+c)/16=q := by dsimp [q];omega
  have decomp : 15*(16*a+d)+c=16*Z+low := by dsimp [Z,low];omega
  have sh (x t : ℕ) (ht:t<16) : (16*x+t)>>>4=x := by rw [Nat.shiftRight_eq_div_pow];omega
  have fs : f9 (16*u+1) (16*a+d) (16*Z+low) = 16*f9 u a Z+(d-q) := by
    have hi := sh a d (by omega)
    have zs := sh Z low (Nat.mod_lt _ (by decide))
    unfold f9
    rw [Nat.shiftRight_xor_distrib,hi,zs,split_and,Nat.shiftRight_xor_distrib,hi]
    congr 1
    change ((16*a+d) ^^^ (a ^^^ Z)) % 2^1 = _
    rw [Nat.xor_mod_two_pow,Nat.xor_mod_two_pow]
    change ((16*a+d)%2 ^^^ (a%2 ^^^ (Z%2))) = _
    rw [show (16*a+d)%2=d%2 by omega,show Z%2=(a%2+q%2)%2 by dsimp [Z];omega]
    have close : q=d ∨ q+1=d := by dsimp [q];omega
    rcases Nat.mod_two_eq_zero_or_one a with h|h <;>
      rcases Nat.mod_two_eq_zero_or_one d with k|k <;>
      rcases Nat.mod_two_eq_zero_or_one q with j|j <;>
      simp only [h,k,j] <;> norm_num <;> omega
  have lower : 6*f9 u a Z≤Z := by
    have f : f9 u a Z≤a ^^^ ((a ^^^ Z)>>>4) := Nat.and_le_left
    have h0 := xor_bound a ((a ^^^ Z)>>>4)
    have h1 := xor_bound a Z
    rw [Nat.shiftRight_eq_div_pow] at f h0
    dsimp [Z] at *
    omega
  have unit : low=6*(d-q)+(9*d+c)%10 := by dsimp [low,q];omega
  simp only [raw9,decomp,fs]
  change 16*Z+low-6*(16*f9 u a Z+(d-q))=16*(Z-6*f9 u a Z)+(9*d+c)%10
  omega

theorem raw9_chunk (d u A a c : ℕ) (ha : a<10^d) (hc : c≤8) :
    raw9 (16^d*u+ones d) (16^d*A+encode d a) c =
      16^d*raw9 u A ((9*a+c)/10^d)+encode d (9*a+c) := by
  induction d generalizing a c with
  | zero =>
    have za : a=0 := by simpa using ha
    simp [za,encode,ones]
  | succ d ih =>
    have ha' : a/10 < 10^d := (Nat.div_lt_iff_lt_mul (by decide)).2 (by simpa [pow_succ] using ha)
    let k := (9*(a%10)+c)/10
    have hk : k≤8 := by dsimp [k];omega
    have carry : 9*(a/10)+k=(9*a+c)/10 := by dsimp [k];omega
    have unit : (9*(a%10)+c)%10=(9*a+c)%10 := by omega
    have aux (v w z : ℕ) : 16^(d+1)*v+(16*w+z)=16*(16^d*v+w)+z := by rw [pow_succ];ring
    simp only [ones,encode]
    rw [aux,aux,raw9_cons _ _ _ _ (Nat.mod_lt _ (by decide)) hc]
    change 16*raw9 (16^d*u+ones d) (16^d*A+encode d (a/10)) k+_ = _
    rw [ih _ _ ha' hk,carry,unit,Nat.div_div_eq_div_mul]
    rw [show 10*10^d=10^(d+1) by ring,pow_succ (16:ℕ)]
    ring

theorem nine_piece (d u m A a : ℕ) :
  (raw9 (lane d*u+ones (d+1)) (lane d*A+encode d a) 0 &&& (lane d*m+(16^d-1))) =
    lane d*(raw9 u A 0 &&& m)+encode d (9*a) := by
  have bound := Nat.mod_lt a (by positivity : 0<10^d)
  have big : 0<10^d := by positivity
  have ha : a%10^d<10^(d+1) := by rw [pow_succ];omega
  have hsmall : (9*(a%10^d)+0)/10^(d+1)=0 := Nat.div_eq_of_lt (by rw [pow_succ];omega)
  have enc : encode d a=encode (d+1) (a%10^d) := by rw [encode_small _ _ bound,encode_mod]
  rw [enc]
  simp only [lane]
  rw [raw9_chunk _ _ _ _ _ ha (by decide),hsmall,Nat.add_zero]
  have sh : 16^(d+1)=2^(4*(d+1)) := by rw [pow_mul];rfl
  rw [sh,and_split]
  · congr 1
    have h : 16^d=2^(4*d) := by rw [pow_mul];rfl
    rw [h,Nat.and_two_pow_sub_one_eq_mod,←h,encode_low,Nat.add_zero,←encode_mod d (9*(a%10^d))]
    have lift : (9*(a%10^d))%10^d=(9*a)%10^d := ((Nat.mod_modEq _ _).mul_left 9)
    rw [lift,encode_mod]
  · rw [←sh];exact encode_lt .. 
  · have pos : 0<16^d := by positivity
    rw [←sh,pow_succ];omega

theorem vnine (t : Lanes) :
    (raw9 (vunits t) (vpack t) 0 &&& vmask t)=vpack (vscale 9 t) := by
  induction t with
  | nil => rfl
  | cons hd t ih =>
    obtain ⟨d,a⟩:=hd
    simp only [vunits,vpack,vmask,vscale,List.map_cons] at *
    rw [nine_piece,ih]

end SixDigits

namespace SixDigits


theorem high_chunk (d u A a : ℕ) :
    DecimalHigh.high 1 (16^d*u+ones d) (16^d*A+encode d a) =
      16^d*DecimalHigh.high 1 u A+8*marks d a := by
  induction d generalizing a with
  | zero => simp [ones,encode,marks]
  | succ d ih =>
    have pivot (v w z : ℕ) : 16^(d+1)*v+(16*w+z)=16*(16^d*v+w)+z := by rw [pow_succ]; ring
    have eqd (b : ℕ) : b+1=7 ↔ b=6 := by omega
    simp only [ones,encode,marks]
    rw [pivot,pivot,DecimalHigh.high_cons _ _ _ _ (by decide) (Nat.mod_lt _ (by decide)),ih,pow_succ]
    simp only [eqd]
    ring

theorem high_packed (xs : Lanes) : DecimalHigh.high 1 (vunits xs) (vpack xs) =
    8*hits (vunits xs) (vpack xs) := by
  induction xs with
  | nil => rfl
  | cons hd tail ih =>
    obtain ⟨d,a⟩ := hd
    have bound := Nat.mod_lt a (by positivity : 0<10^d)
    have ha : encode d a=encode (d+1) (a%10^d) := by rw [encode_small _ _ bound,encode_mod]
    simp only [vunits,vpack,lane]
    rw [ha,high_chunk,hits_chunk,ih]
    ring

theorem vsweep9_sound (t : ℕ) (xs : Lanes)
    (pass : sweep9 (vunits xs) (vmask xs) (vguards xs) t (vpack xs)=true) :
    ∀ l<t, ∀ p∈xs, ∃ j<p.1, (9^l*p.2)/10^j%10=6 := by
  induction t generalizing xs with
  | zero => simp
  | succ t ih =>
    simp only [sweep9_succ,Bool.and_eq_true,beq_iff_eq] at pass
    rw [high_packed,←Nat.mul_add,DecimalHigh.mask_scaled] at pass
    have tagOk := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 8) pass.1
    have step : (15*vpack xs-6*f9 (vunits xs) (vpack xs) (15*vpack xs)) &&& vmask xs = vpack (vscale 9 xs) := by
      simpa only [raw9,Nat.add_zero] using vnine xs
    rw [step] at pass
    intro l hl p hp
    cases l with
    | zero => simpa using vtag_sound xs tagOk p hp
    | succ l =>
      have eqs := vshape xs 9
      have go : sweep9 (vunits (vscale 9 xs)) (vmask (vscale 9 xs)) (vguards (vscale 9 xs)) t (vpack (vscale 9 xs))=true := by
        rw [eqs.1,eqs.2.1,eqs.2.2];exact pass.2
      have mem : (p.1,9*p.2)∈vscale 9 xs := List.mem_map.mpr ⟨p,hp,rfl⟩
      obtain ⟨j,hj,dig⟩:=ih (vscale 9 xs) go l (by omega) _ mem
      exact ⟨j,hj,by simpa [pow_succ,Nat.mul_assoc] using dig⟩

def rows9 (T : ℕ) : ℕ → ℕ → ℕ → Lanes
  | 0,_,_ => []
  | n+1,c,a => (vd c,3^a)::(vd c,3^(a+1))::rows9 T n (c/16) (a+2*T)

theorem word9_spec (a T n c : ℕ) :
    word9 (fun d => (16^(d+1)-1)/15) n c = vunits (rows9 T n c a) ∧
    word9 (fun d => 16^d-1) n c = vmask (rows9 T n c a) ∧
    word9 (fun d => 16^d) n c = vguards (rows9 T n c a) := by
  induction n generalizing a c with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ n ih =>
    have h := ih (a+2*T) (c/16)
    have bits : 2^(4*(vd c+1))=lane (vd c) := by rw [pow_mul];rfl
    have dbl : 2^(8*(vd c+1))=lane (vd c)^2 := by
      rw [←bits,←pow_mul];congr 1;ring
    have e : (16^(vd c+1)-1)/15=ones (vd c+1) := by rw [ones_geom];exact geom_closed 16 _ (by decide)
    simp only [word9,forceN_eq,Nat.shiftLeft_eq,rows9,vunits,vmask,vguards,h.1,h.2.1,h.2.2,bits,dbl,e]
    exact ⟨by ring,by ring,by ring⟩

theorem seed9_spec (a T n c : ℕ) :
    seed9 (3^(2*T)%10^204) n c (3^a%10^204)=vpack (rows9 T n c a) := by
  induction n generalizing a c with
  | zero => rfl
  | succ n ih =>
    have bits : 2^(4*(vd c+1))=lane (vd c) := by rw [pow_mul];rfl
    have dbl : 2^(8*(vd c+1))=lane (vd c)^2 := by
      rw [←bits,←pow_mul];congr 1;ring
    have bound : vd c≤204 := by dsimp [vd,vg];omega
    have dvd : 10^vd c ∣ 10^204 := pow_dvd_pow 10 bound
    have enc (e : ℕ) : enc3 (vg c) (3^e%10^204)=encode (vd c) (3^e) := by
      rw [enc3_spec];change encode (vd c) _=_
      rw [←encode_mod (vd c) (3^e%10^204),Nat.mod_mod_of_dvd _ dvd,encode_mod]
    have succ3 : (3*(3^a%10^204))%10^204=3^(a+1)%10^204 := by
      rw [Nat.mul_mod_mod,pow_succ' 3 a]
    simp only [seed9,forceN_eq,←Nat.mul_mod,←pow_add,ih,rows9,vpack,Nat.shiftLeft_eq,bits,dbl,succ3,enc]
    ring

theorem rows9_mem (a T n c i e : ℕ) (hi : i<n) (he : e<2) :
    ∃ d, (d,3^(a+i*(2*T)+e)) ∈ rows9 T n c a := by
  induction n generalizing a c i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      have z : e=0 ∨ e=1 := by omega
      rcases z with rfl|rfl <;> exact ⟨vd c,by simp [rows9]⟩
    | succ i =>
      obtain ⟨d,mem⟩:=ih (a+2*T) (c/16) i (by omega)
      have eqn : a+(i+1)*(2*T)+e=a+2*T+i*(2*T)+e := by ring
      exact ⟨d,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (by rwa [eqn]))⟩

theorem vtest9_sound (a W T c : ℕ) (ha : a<2^32) (ht : 2*T<2^32)
    (pass : vtest9 a W T c=true) {k : ℕ} (lo : a≤k) (hi : k<a+W*(2*T)) :
    ∃ j, (3^k)/10^j%10=6 := by
  simp only [vtest9,forceN_eq,modular_spec _ _ _ _ ht,modular_spec _ _ _ _ ha,seed9_spec] at pass
  have sh:=word9_spec a T W c
  rw [sh.1,sh.2.1,sh.2.2] at pass
  have tpos : 0<2*T := by
    by_contra! zero
    have z : T=0 := by omega
    simp [z] at hi
    omega
  let q := (k-a)/(2*T)
  let r := (k-a)%(2*T)
  have bound : q<W := (Nat.div_lt_iff_lt_mul tpos).2 (by omega)
  have rb : r<2*T := Nat.mod_lt _ tpos
  obtain ⟨d,mem⟩ := rows9_mem a T W c q (r%2) bound (Nat.mod_lt _ (by decide))
  obtain ⟨j,_,dig⟩ := vsweep9_sound T _ pass (r/2) (by omega) _ mem
  have eqn : 2*(r/2)+(a+q*(2*T)+r%2)=k := by
    have z:=Nat.mod_add_div (k-a) (2*T)
    rw [Nat.mul_comm (2*T)] at z
    change r+q*(2*T)=k-a at z
    omega
  change 9^(r/2)*3^(a+q*(2*T)+r%2)/10^j%10=6 at dig
  rw [show (9:ℕ)=3^2 by decide,←pow_mul,←pow_add,eqn] at dig
  exact ⟨j,dig⟩

end SixDigits

namespace SixDigits
private lemma nd (j : ℕ) : ∀ x : ℕ, 6 ∉ Nat.digits 10 x → x / 10 ^ j % 10 ≠ 6 := by
  induction j with
  | zero =>
    intro x h
    rcases Nat.eq_zero_or_pos x with rfl | hx0
    · simp
    · rw [Nat.digits_def' (by decide) hx0, List.mem_cons, not_or] at h
      rw [pow_zero, Nat.div_one]
      exact fun h2 => h.1 h2.symm
  | succ j ih =>
    intro x h
    rcases Nat.eq_zero_or_pos x with rfl | hx0
    · simp
    · rw [Nat.digits_def' (by decide) hx0, List.mem_cons, not_or] at h
      have := ih (x / 10) h.2
      rwa [Nat.div_div_eq_div_mul, ← pow_succ'] at this



def Covers (lo hi : ℕ) : Prop :=
  ∀ k : ℕ, lo ≤ k → k < hi → 6 ∈ Nat.digits 10 (3^k)

theorem covers_six (a W T c : ℕ) (ha : a<2^32) (ht : 2*T<2^32)
    (pass : vtest9 a W T c=true) : Covers a (a+W*(2*T)) := by
  intro k l h
  obtain ⟨j,v⟩ := vtest9_sound a W T c ha ht pass l h
  by_contra miss
  exact nd j _ miss v

theorem covers_join {a b c : ℕ} (left : Covers a b) (right : Covers b c) : Covers a c := by
  intro k lo hi
  by_cases h : k<b
  · exact left k lo h
  · exact right k (by omega) hi


/- Each hexadecimal digit selects a decimal precision for one lane. Every witness
is verified by checking the actual power residues at all 8,192 offsets in both parity classes. -/




def threeNibbles (x : ℕ) := x + 6*(x/10) + 96*(x/100)

theorem threeNibbles_eq (r : ℕ) :
    threeNibbles (r%1000) = r%10 + 16*((r/10)%10) + 256*((r/100)%10) := by
  simp only [threeNibbles]
  omega

theorem enc3_step (n r : ℕ) :
    enc3 (n+1) r = (enc3 n (r/1000) <<< 12) + threeNibbles (r%1000) := by
  simp only [enc3,forceN_eq,threeNibbles_eq]

def twelveNibbles (t : ℕ) :=
  threeNibbles (t%1000) + 4096*(threeNibbles ((t/1000)%1000) +
  4096*(threeNibbles ((t/1000000)%1000) + 4096*threeNibbles (t/1000000000)))

theorem enc3_four (n r : ℕ) :
    enc3 (n+4) r = (enc3 n (r/1000000000000) <<< 48) + twelveNibbles (r%1000000000000) := by
  change enc3 (n+1+1+1+1) r = _
  rw [enc3_step,enc3_step,enc3_step,enc3_step]
  simp only [Nat.div_div_eq_div_mul,Nat.shiftLeft_eq,twelveNibbles]
  norm_num1
  have e0 : (r%1000000000000)%1000 = r%1000 := by omega
  have e1 : (r%1000000000000/1000)%1000 = (r/1000)%1000 := by omega
  have e2 : (r%1000000000000/1000000)%1000 = (r/1000000)%1000 := by omega
  have e3 : r%1000000000000/1000000000 = (r/1000000000)%1000 := by omega
  rw [e0,e1,e2,e3]
  ring

def encodeGroups (tail n : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (enc3 tail)
    (fun _ next r => (next (r/1000000000000) <<< 48) + twelveNibbles (r%1000000000000)) n

theorem encodeGroups_eq (tail n r : ℕ) : encodeGroups tail n r = enc3 (tail+4*n) r := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih =>
    change (encodeGroups tail n (r/1000000000000) <<< 48)+_ = _
    rw [ih,show tail+4*(n+1)=tail+4*n+4 by omega,enc3_four]

def fastEncode (g r : ℕ) := encodeGroups (g%4) (g/4) r

theorem fastEncode_eq (g r : ℕ) : fastEncode g r = enc3 g r := by
  simp only [fastEncode,encodeGroups_eq,Nat.mod_add_div]

def seedGroups (jump n : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ _ => 0)
    (fun _ next c r => (next (c/16) ((r*jump)%10^204) <<< (8*(vd c+1))) +
      (fastEncode (vg c) ((3*r)%10^204) <<< (4*(vd c+1))) + fastEncode (vg c) r) n

theorem seedGroups_eq (jump n c r : ℕ) : seedGroups jump n c r = seed9 jump n c r := by
  induction n generalizing c r with
  | zero => rfl
  | succ n ih =>
    change (seedGroups jump n (c/16) ((r*jump)%10^204) <<< (8*(vd c+1))) +
      (fastEncode (vg c) ((3*r)%10^204) <<< (4*(vd c+1))) + fastEncode (vg c) r = _
    rw [ih]
    simp only [seed9,forceN_eq,fastEncode_eq]



def layoutNibbles : Lanes → ℕ
  | [] => 0
  | (d,_) :: xs => (d+1) + layoutNibbles xs

theorem layout_units (xs : Lanes) : vunits xs = ones (layoutNibbles xs) := by
  induction xs with
  | nil => rfl
  | cons hd xs ih =>
    obtain ⟨d,a⟩ := hd
    simp only [vunits,layoutNibbles,lane,ih,ones_add]

theorem layout_bits (xs : Lanes) : vmask xs + 15*vguards xs + 1 = 16^(layoutNibbles xs) := by
  induction xs with
  | nil => rfl
  | cons hd xs ih =>
    obtain ⟨d,a⟩ := hd
    have pos : 0 < 16^d := by positivity
    have low : 16^d-1+15*16^d+1 = lane d := by
      simp only [lane,pow_succ]
      omega
    simp only [vmask,vguards,layoutNibbles,pow_add]
    change lane d*vmask xs+(16^d-1)+15*(lane d*vguards xs+16^d)+1 = lane d * _
    calc
      _ = lane d*(vmask xs+15*vguards xs)+(16^d-1+15*16^d+1) := by ring
      _ = lane d*(vmask xs+15*vguards xs+1) := by rw [low]; ring
      _ = _ := by rw [ih]

def precisionNibbles (n : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun _ next c => 2*(vd c+1)+next (c/16)) n

theorem precisionNibbles_eq (a t n c : ℕ) :
    precisionNibbles n c = layoutNibbles (rows9 t n c a) := by
  induction n generalizing a c with
  | zero => rfl
  | succ n ih =>
    change 2*(vd c+1)+precisionNibbles n (c/16) =
      vd c+1+(vd c+1+layoutNibbles (rows9 t n (c/16) (a+2*t)))
    rw [ih (a+2*t) (c/16)]
    omega

def allBits (n c : ℕ) := (1 <<< (4*precisionNibbles n c))-1

theorem allBits_eq (a t n c : ℕ) :
    allBits n c = 16^(layoutNibbles (rows9 t n c a))-1 := by
  simp only [allBits,Nat.shiftLeft_eq,Nat.one_mul,precisionNibbles_eq a t n c]
  rw [pow_mul]; rfl

theorem packed_masks (n c : ℕ) :
    (allBits n c)/15 = word9 (fun d => (16^(d+1)-1)/15) n c ∧
    allBits n c - 15*word9 (fun d => 16^d) n c = word9 (fun d => 16^d-1) n c := by
  obtain ⟨hu,hm,hg⟩ := word9_spec 0 0 n c
  rw [hu,hm,hg,allBits_eq 0 0,layout_units,ones_geom]
  constructor
  · exact geom_closed 16 _ (by decide)
  · have h := layout_bits (rows9 0 n c 0)
    omega

def testFastLayout (start W T codes : ℕ) : Bool :=
  forceN (allBits W codes) fun bits =>
  forceN (word9 (fun d => 16^d) W codes) fun guard =>
  forceN (bits/15) fun u =>
  forceN (bits-15*guard) fun mask =>
  forceN (modular (10^204) 32 3 (2*T)) fun jump =>
  forceN (modular (10^204) 32 3 start) fun r =>
  forceN (seedGroups jump W codes r) fun x => grouped u mask guard (T/4) x

theorem testFastLayout_eq (a w t c : ℕ) : testFastLayout a w t c = vtestGroup a w t c := by
  simp only [testFastLayout,vtestGroup,forceN_eq,seedGroups_eq,(packed_masks w c).1,(packed_masks w c).2]


private theorem checkedLeaf (a w c : ℕ) (ha : a < 2^32) (pass : testFastLayout a w 4096 c = true) :
    Covers a (a+w*(2*4096)) :=
  covers_six a w 4096 c ha (by decide) (vtest_group_sound _ _ _ _ (by decide) (by simpa only [testFastLayout_eq] using pass))
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem part0 : Covers 40000 499162176 :=
  (covers_join
    (covers_join
      (covers_join
        (covers_join
          (covers_join
            (covers_join
              (covers_join
                (checkedLeaf 40000 256 0x66682430a13a7112164940267015526d44b61783887e1d24143c766843b38b1a7d27885a76147759763513467747238b2b635572590b64559433803994007602a6261341553547020a32a36c53176a814115210534816576a126b2646147a360836a5b007755c7a11204a781392b98544499b8246157280310384362b292a875 (by decide) (by decide +kernel))
                (covers_join
                  (checkedLeaf 2137152 256 0x4689451333b3674584d343060d6487c4a73c51495435c68766a4665c93d173962634c7a0623b577a1654154127835406102408641424121736c2bc7632263a302373d53a18a5204d3183263c197489246b77431c3c839416203383641b12a81c563772c87dd3969733843591228835aa67725566848186a526636a6a4738000b (by decide) (by decide +kernel))
                  (checkedLeaf 4234304 256 0x1eb261e96a7652028177db722155c545a47a2762262308832a73a3a48835a7544a42367405c3863925a3165a4cb83c32c8538433a4226363c70a6d36925420464733615d3467197b71272445437a9454a431d44ca0849a3b5d5a9452672b583258024a53a2a4402469a555927a456782351957853488980137460128e4bd6736 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 6331456 256 0x542b224593162662a43b455c786248cb3aa05054313c48a7acc74b3526d12607027143150488a41243626352062b556ab4c8105bb84596436772203a36670736376b63654b6549b24b9441227338a5635051b757300027536a64ca9659169a5345c68ba4e255d1826b6667672375657853334a54525345535b36134a6d814a55 (by decide) (by decide +kernel))
                  (checkedLeaf 8428608 256 0x276a353736853913563b6335734746b655633263a88310a5a47ba3614cb412597a27a5625b62429662531d355a7139434813119a5067736527053145799582249663bc8063376333682890727a643b37b07132542e76b47765b2193b92284ab8a32268634156649762c653400bb3a564aa1a682a457786482b40a01c54712b58 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 10525760 256 0x5133555748c8251605293437325a4252828147975437da054314966534494463364476219465b67647473a6050232679a41345355217a83861173057504c3124069201388797910d18ad56ec96814623327954563b615401c28428527d69a664a46d600dd7362364d455467888053034287a25b620b57537545572143059a86b (by decide) (by decide +kernel))
                  (checkedLeaf 12622912 256 0x430687e7482e121a576a782a42942643774543590128b777ba165334713675319443d1856797301aa36a49c521736cb7cc2100a28346ac1533ac66459c34725755a3364380b54a6431551b744a9488a33e4333199c351ba34999445a363253b95743736545a3762a2621a4625bb13a23a9468516d6754445527b4582e1084454 (by decide) (by decide +kernel)))))
            (covers_join
              (covers_join
                (checkedLeaf 14720064 256 0x946d23171969b4b33266666540bb936158582a297423110686b6923335607004857257c7565a9587843b28559d281645ac4058209624ab4972424822e9b0d627371544d322a78555c453b46532a3424d995a2ba4406a23424151c7942699932172b36164978021664617c5a54b0a886a3166d3213a4749183855076549855438 (by decide) (by decide +kernel))
                (covers_join
                  (checkedLeaf 16817216 256 0x25656447264d478bab702289a2683587895a3282566723c823264325658b96d62654626074724db626a303946d2025540a5a2bb44c0555328314783417b3c60708b73962538662299858815145ac4c36a7e43452309656d62e5233336784655b468c27620151417242540740528363c47aa192183179440334a3233687597345 (by decide) (by decide +kernel))
                  (checkedLeaf 18914368 256 0x8846a722965443b54d397042a6433a1a14025517520b4a79b34355a82150a24a441a042435a157106464253550068147c47247aa12a225455195aba8b31ab9453a4babb65c4db53806aa00a760057b01473a480317221a9288458765761071334537a89bc26a729226932428c502747686941774654a43144152b33236487623 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 21011520 256 0x60113d853564a7013119d592a750320454144610b5846568315065125366224b796058772346371d9546211579711128783026443342ac4953a036a14dab3a332103c582775ae2454b42641521429c454853041070128d63630422061425068748467435a44b4a7a46976c403d2711462363427d64c5772882a37b5248319221 (by decide) (by decide +kernel))
                  (checkedLeaf 23108672 256 0x2aa00837483762354467249a7138749843373609542660333858520b34778768368931a1754786a05272a280bd2b753b060459608798340d389a6ab854454213aa2144ab4086000c263926363a18142291547963a63436b51054e14524d066728b6bbb4569785861790b392860a341173040645bd2b2fa7937d40362a9562352 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 25205824 256 0x41686a584a2332daa25267162205463664631b299340bc6260b0a31733c524446a89746a2a53628702c03d622832013ed14830563572471117aaa9150a177100545406753847562536338123596a285b2223981244948b8624615a4a732c885864306b11562b9462589a3645b4aa714550574aa6a4296938762543ba4071a0e1 (by decide) (by decide +kernel))
                  (checkedLeaf 27302976 256 0x201654563241583370884494411a4762d3773464645a61a31224143318a8c103162bc8805ea53124452471d46654472544373c95d24b305b867036435764218547ab188a4204545c20ab1b35364222056571825945045136bba273bb636ba3a9b0623c8a337845188a046a5fa81633a4310a5465a3a0a0d372366551d0410b67 (by decide) (by decide +kernel))))))
          (covers_join
            (covers_join
              (covers_join
                (checkedLeaf 29400128 256 0x6697547327052b748c88444db785572553b21558641e10499b34764a7242778300406d733a46a0435276a308a0042355a7477774a654a54861650451534b66349a80996366306632063a09a4257447b583436b269246473335247836145c4794b049473533454ba6382355a473a35616c598027646a7126341349b5534e6ad69 (by decide) (by decide +kernel))
                (covers_join
                  (checkedLeaf 31497280 256 0x55dc2800aca12d3084a649555575586aa4a270026429121b84167711810406042201944793523d26654375373a246022a82a424433793544775923744a30aa3b28a60a2bc1c2a3649c5235b3773333a56b1a43094b583739513475543a73a237327025518b3465718a366c786942020139511111106a39967b1097437131a364 (by decide) (by decide +kernel))
                  (checkedLeaf 33594432 256 0x6655155325522415d2a774a761013756510071779641a5414c371c888a752425061376a1418b49562a5c413404357023da81b554637326a45a747449860766676889a00e3a584272618360a252e33c472733054863631078a744b4455b4177a7832828a2831a4a78754c5137d5b870463a04697526912035c834602774653939 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 35691584 256 0x6625d673c3670b32674504916762523244836372126c435899288d37a74a51081b07a5466515408052a8652a883845352614763512465989732273645b53671d2553a22432a65067b72a633a744056417885424a815a16ab1849323ba7056aa200aa4264884b393214acd323425520971a226333243249a177b2a253325aa258 (by decide) (by decide +kernel))
                  (checkedLeaf 37788736 256 0x98684a3c53b74456416b2501613254496e06184813060473ac92244785043a355a43833453694b4458b35232db3371d8933973b6222a3585415569760521a7537060859385509543a9d736638b84a9071634545273359067457123d512523075b0551247b8b4533b411661067346a38353076572873436ae4a317d37039a7364 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 39885888 256 0x0365852633b78344089a200232272a132550365975440497541c55347c5d553a1575294c255203764589993e9222d85b2390385a74b363d693461558b26a939a284bc3158790714483c40423a64868ab8d42656a5355b08588c401bba001c83649013a56857766857817588260616d8292544734c35aa30790345a2175651714 (by decide) (by decide +kernel))
                  (checkedLeaf 41983040 256 0x55812a3948492c370e499334887a487670402a722077594274b5a33c71567195556056544c83585a22c6227657358534142037b0749656b73a1373856422a757433e239bb7329031077b29b74b0ac5244592663d12a4a00c580a01b19505a4875857780731b851915c7831344321a61373d23492828175459204140613d3a5b7 (by decide) (by decide +kernel)))))
            (covers_join
              (covers_join
                (covers_join
                  (checkedLeaf 44080192 256 0x4d44164a5e63051b475042000c50464a24395aa66354a2784d4842a7d129021029508786b7013c13565445e35448bc376373244359820d80a26d8389897508a55a1225053a276618856c7461661732737b103948453d2d43143636bb01538a52324a2b224333b6932442285440da7594458686652a624458697a4a2d21697491 (by decide) (by decide +kernel))
                  (checkedLeaf 46177344 256 0x4566966485621508a7d828c078d62a089b0672487377723015841833b703ab7644106317e620062636692212050054a20255221b10b6238963262a592708323044aa08c535707875b392a32462644638443387a84818c5857143aaca469306988431b0935528672f9446641124728a73c46541baa3962a44085a0d177245a124 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 48274496 256 0x82125654565a89445729349424978880342d2176645da426897250441405076234744344279440333a1830c762244776472574b3ba77224b3733497a73d4543607073263b4649a4623ae03351a51c522861373499d28178577421ab2961ba63404712a1625580336d707683255543b535b754a55803535949466172a76716d89 (by decide) (by decide +kernel))
                  (checkedLeaf 50371648 256 0x16ac89247a43a40d58a589379811967333aa44a4263865545485b87105a725bb6614a5a560094a354228a893da34714575532a2109320826106b4513a279524752b383375a3aa813067a8008476957564432556617205c87382901549353222099692859b73b3265303c648402556533723212975731303249974d4554486172 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 52468800 256 0x65153a2326b65b9284422ab01a7c512336d58776a5173b58057722a6856135ac435a513581e50143734a139135a8681133353e8222ada55db6528c5743b7a0a2671658a2719666c878c3a3484c48693940396543417a34035434787e218478a0473333750471882b5041225069147b8b3618083634a844668d21764873aa2009 (by decide) (by decide +kernel))
                  (checkedLeaf 54565952 256 0x1a33c3358784aa52523a33582016696176a6b942454614474670b29080374c4a44761192a6ab75747758930a360d24b485044721036457854395135aa322aa7332551b4328a34705b94197a0b303185741302464701a26513693032e244997c085d130540474e2682836145b6d7203d6434a34511064a8450226a22617467302 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 56663104 256 0x17a57954256764c25834e5833823ba37707d379b4662e224a65886aa093a53265a4a39363d28a2a5832b595843a5932a341a5953dbc20c5570bd37799638963a37592e451a765421254341473861a5a45152a41d65c1412b9aba44b590d64383d349728586b6862d33330db584a672781aa848129742986bdab95573735a6280 (by decide) (by decide +kernel))
                  (checkedLeaf 58760256 256 0x91bb422c70439121a3ba48252b275855c94543144b08603ca24389b124a645459525211a3572a83d3664a520229557623a520475a7358542724354e426847a82387146564426427271857083442412ceb06914574b809ba5551676a70176983c3a794a44324c7823711863224873724332370552915622a6460a0968347c4545 (by decide) (by decide +kernel)))))))
        (covers_join
          (covers_join
            (covers_join
              (covers_join
                (checkedLeaf 60857408 256 0x0726383f120a56a583335128d9772154074aa47c5918088a644485c881ba87442a7437a6b311925074ab92441d91b2c775023a02d3613a8466655799a93462728b784b6743d78799d7618679a67a3013440a445934477a50191c368a9998a6159a57135720236316b55143688261544a4a709463b32278c4a4a3a956a8625026 (by decide) (by decide +kernel))
                (covers_join
                  (checkedLeaf 62954560 256 0x6a35657063665213037184c1511fa332c3b5bd037424623448532463811051a23184558652bb47647b453192f3626755475c8d357d025859666a7439a45c9e453864059553053a61a82315046575a84a9811440569120a439948286190c11650262323a874d7452350b22296453ba7173a555741d452433b2534742593c4415a (by decide) (by decide +kernel))
                  (checkedLeaf 65051712 256 0x3414362176362e97a9752459c73d30561944355567a24047313541747451657384291a1227071b2336073275401aa9d3339203232123562145284515b70153b157015194432b255bc6ba344545b404141ab7530a04bd444507122b44b559c4d3265a2b50226288330b538c8c6b2d641b26784299337a588aa2696376011653ab (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 67148864 256 0x4a5d6617da5947ae5233aa2526c3162784476157030044a631a17448457a203b59a9054bbac3176638a342a9b8a24835738269d73313daa31a38b741a6d1a4583153006b394305a1602a05425a832233065978452484aa21927675c623742b189650e6143639006964c38385851d7704975531235c8ae531573772312632b895 (by decide) (by decide +kernel))
                  (checkedLeaf 69246016 256 0x1b2361b95437c7b1e779487a586344195a64ca221292b5a542397a2034868213172a847466b8258bc4768576b1665499714d72d725813459a475e60e993a5a0836a6a33c870d85175b94b441aa3505a415587832d14b5a4acb37537b626246145824459671618c565ce1129518b506a502c51776672a137532ac43c1184568a3 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 71343168 256 0x641a9497428a7487a627a079925d224232442153544ad57235635b741482920187271693461e2178ca469612497e9420b38725a26b151695c45a26375a20865904b64184b306436e143a4da69623a55650228524735a98824b6c5c917b83854a04670192c79234573207446b7673532d5e7547894321464a6b23120165215469 (by decide) (by decide +kernel))
                  (checkedLeaf 73440320 256 0x4581399554572383363a55a48b57ab1c004a25438775c45539e49c8326084641966676b585d40a52412b2b13455a6bd486563c2364724cb5a4a3144bb4731043622a624534318240b556486231774916004460b071d0369d58502f5072730345a474933b289452274614376381e3334363da8a2cc614236d232477b76886a10c (by decide) (by decide +kernel)))))
            (covers_join
              (covers_join
                (covers_join
                  (checkedLeaf 75537472 256 0x621a7462528490643b8745b413e72747b996b3310a5166305caac49c664268b4721092a545a764ac36212b350e986111045365aa4673132901916335533d644a5c85154a2d822c007542274d49147050a74b51a52476242bb08263924583614864d256186567571310b2b61329a6773435885732b4a395b5c548837a28436457 (by decide) (by decide +kernel))
                  (checkedLeaf 77634624 256 0x217551832505492516214cab9514b45433774044366074154041959674a453b6654425664a46777c89947ec765561165644566b714d57366522433a41ba65a38161486b361042455b263a7677034c66d354a53225a71737463153bb349a8432441746b240384184313b40733859bc23275a2c0486aa299334a71338537390dc9 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 79731776 256 0x4178926324645548c465d451a2548446315e77aa32034a91734751654267151932924387a617441560254035568886930335125315446368242391507a660791a182664666716c88a3666462638a321968059b26758a0a467042a0353b308a631422c5b57563d139585b494972042966eb357c55654c44605654612095522534 (by decide) (by decide +kernel))
                  (checkedLeaf 81828928 256 0x2b34284d33a922553598063825a2b246941267741521342347583121068534336607b5031b71923725c8455704a4c28bd4a2129099329453275117ba77822b5553a2b113749d05b377232143108a7460a8d4a300623c9029322882e0834bb1014a87926aa2a44aa52b773b73834a51454c042261754041238765a24532b3225a (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 83926080 256 0x552b73235141b25544b1928395681e88a9a567a129a2006d96a0a40d52363616715b4329d96463343a317926583a452349170a22a6b8946772736e5414704756663572773796105805430a75845573656563b06459a37176aba328235601868796a7a35664012322ce346535b3b58b69946a332128736739a8939402a1123679 (by decide) (by decide +kernel))
                  (checkedLeaf 86023232 256 0x5612258011b2c1535500a808663786562a3d457267bb777993475b45a27624858a24ad96280890386587924772574653a23867500583445103547042653a3a74a4422b92475172a37b834261593342383b4a48173969182723d1a856687542b389a48821a18c4a2840431343b4a14a34d4a10b890c5631c231955a260245aa3a (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 88120384 256 0x117616343352a6784436644240bb95836b589526a34d2c685a7c6a56634577325ac12730650a865810398a716562da383031262217b4333350062112b57324b4a5d508441710461382b5a606a97a244305466c00a6194a982244c26353b68d461065aa62235436853638263306303340f26b460b467597994609b758b933a133 (by decide) (by decide +kernel))
                  (checkedLeaf 90217536 256 0x4221044369ac566978c00ae58a6212507409367355572705526a7919535355455a3543c79343a04003d345d79405893584243267329284402640564046568062742b8672c24163070740e5371844c15235746278b024321555822a542453051006913ba332645000d393241997593d5746099372d2aa41b04658647a42aa5301 (by decide) (by decide +kernel))))))
          (covers_join
            (covers_join
              (covers_join
                (checkedLeaf 92314688 256 0x9928579a3d135134527943944a78aaa541201450551424760336a63d61178a362b73651418636aaeb653a2735a620023a256553168a733623707b9224777562a6281394043d523d249477538322606a128c7964955280140b46227584c53a37224a8644237326c59d26621520252813bba24352a52177324198295792199625a (by decide) (by decide +kernel))
                (covers_join
                  (checkedLeaf 94411840 256 0x1328154102245622c8184ba93354c3648434b25479197a333a03a554195b326446036c24a1418a387540044aa0aa1469d755642e5bd70754a2203242ab60474907f676952a4568743465b3b797703b5e45203455a2bb1383682557c6c118a4150525687791a3490814b426632b722826541d17653b0d4a24254d69b79924fd24 (by decide) (by decide +kernel))
                  (checkedLeaf 96508992 256 0x457a3974096d23c8914733d664342d440d899364791b93a9a836203600a840c83b36553b713848a963a75588513a5033ac90a458696203d4a88647314888659226965334649a2265a28544144a45736b71e2714154c624464176b7d3531761f03870243a35434664288364a3835b864a4d5423a9424147a16c50345315343381 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 98606144 256 0x733a613e346686281764c79114470892572455a135a5855448cb12555497a54a374672b75b55a33636816b2a81b9664564214b69066aa3605b0c5734d613b5b5a8a2fa0046463833314a5a32b5ac765aaa63373566941692aa6176b466735442941c46343a36266088f64417594b40c8586a5306555638820256003845a91436 (by decide) (by decide +kernel))
                  (checkedLeaf 100703296 256 0x771947613307644a768d764b15326472064222a205172592ca4553535406446232368221b630a2125589a45626624546463551a8be4535804845688c785812287d126f4a54a342417b91a34a0332078266a2a860870533053483ab4b7045b86810433a435227236745852a87a6596269484d89144245d38728a7a1652886764a (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 102800448 256 0xbe269462a84607631065a6a091b6315359233a3a7032876727a89b0a725135692106eb5123a69531583646343549574022ab95380066675d4c10761289a22084ad4677297790a76893b5ba43ad175c779285468ab6357b5ba766b541a5a377a2922054c4b7217151910366534594011d5a5223257489841aab21857650657da8 (by decide) (by decide +kernel))
                  (checkedLeaf 104897600 256 0x39586aa261559554050d15a976452366640412849a4115230497643aaaaa54809a77644019445149ab1c9a25675d15924ac7357068b047828966a6926443b7800434a67932c32346400a5626e7a994a54a5296364703c65a3c815755733033226696142346202544a4182acd63a363b546223a2a7aa4a1256a21085a3318384d (by decide) (by decide +kernel)))))
            (covers_join
              (covers_join
                (covers_join
                  (checkedLeaf 106994752 256 0x4078665940bb624b71b2a8034363632c1520192c85944b28c44c592275245470a2a563445473364129423435b2298038b7456233344455435da521623722d69a6246658a9236628287537580c3567d9134656763462da223465837525b53b782382294228065a584ac653a5a6772c35a72134451a5572564a644786b17064433 (by decide) (by decide +kernel))
                  (checkedLeaf 109091904 256 0x863085864482074459344572350398b4930739695a245872aca65538a64574b1a78c9061c84b644837855aa44503951543764a95c542383337b5656276864a981761268611aa494758557444644ad363853989573318a9a3c7470a3a2274484601128229a567a26ca374d77453747a1356a6b774a436556322d41a4516369250 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 111189056 256 0xa36a8465894a7315b155b5ba28346647419071444260b93b73f550330218b6d21667243289837fe7823a44ba42038b5244c34748fc56265aa189d374085762664b7257a70735b465c15937f45642353644127366251271365a966a0642a552781721d5122c2617aa42a0416c7773684671a9da3b8a3737435c7a40067977400a (by decide) (by decide +kernel))
                  (checkedLeaf 113286208 256 0x4a231749067245a4a5954646521a0a7746d96365198514c5157635d2c4061b867640676940724b6937646751464034b16ca2c2754777615b6675aa43534a95243746845564c626875515407292b998b33783595a63a154127380442354316b5734949615405239402624a27c44a83b97e6b529b64815338608c61a80945c6555 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 115383360 256 0xaf445799917420acb3497e2573494d664e1562994b36316d2a41d731996b685879543735542a344eab0ba72a1b853b42724c64146a43674451078a23494bd7d28b6824683b546259987627951648a4b643847359137340638568584102635533630d84c5a539423689c86bc75547748aa32250ca844884d0112140bdd949134d (by decide) (by decide +kernel))
                  (checkedLeaf 117480512 256 0x15a391a148286180a6448366a21b242782747059438c568042242d0c8a246a50552150c612239a14b9d90215123455eb736778a8d8b7753b04253cd2025bd6a39d747639136259911287d3677621b7536d5a74a9032521131595369e761335087a766821a9896a7616589292a6351c4cc2340e027e00a3a4a4759b6753068663 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 119577664 256 0x84682553a439472d3357683752528363355a457a2356494b44c322d862b71473c4a48043566c8855406026085134346c34665a1455c648562018265b9362404c5720463504551a7b1020631798a3740c8446b341340372023160e94a144656466dd1976701a9c4a254657b4b9a9337500474523940974615472a518965037341 (by decide) (by decide +kernel))
                  (checkedLeaf 121674816 256 0x699376735ea7a97149342771985283354236aa3b6171a9573559605203345494097987673146a722244aa845260697547142a6792756e7208431a27c36351230b85192ad90153c3764a638a279864285595576abc229337882004c93514a6734a612d278144613381393286cc903a543a947b3a351d49a562155d6abc457a286 (by decide) (by decide +kernel))))))))
      (covers_join
        (covers_join
          (covers_join
            (covers_join
              (covers_join
                (checkedLeaf 123771968 256 0x8db39c127493768c30575922735374845323383c05345457948bc661c4a576933acb2945d58434bab3a3855563b1715356d2445498547537d875c0b408ab04c4103473346ad836a7341361a8342453313a6b45436732a4814a4478a551025237646740b57404631c4b794a8c56648534a425622c48a3559a568a86219b3c0366 (by decide) (by decide +kernel))
                (covers_join
                  (checkedLeaf 125869120 256 0x736ae54d58433b56b3ba5754c6b62736974b119a75812b3744398389b822a2674b6d3702247652ad17832274407850b453d421482274203042373a95328e7014637307a8323361437d495c142144183a4a0a646664541210e179aa21882344b671450331728153b2924174ab507a65a2a4237a8a82855853cc4b22850a34528b (by decide) (by decide +kernel))
                  (checkedLeaf 127966272 256 0x4119379b746d42464454665302aa5a9c4ba4273285346268348204378842873772436512883214c529748751365d28570685c7d6888276aa1557154632674b13807c4e27a242029564a25742c55247508c5c45a5ab366423c1702639234696d02c4476ab40d733812442010f353133821655385314204c55080c9ba952234149 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 130063424 256 0x29a739543794676125975255581387c97950b453632260a65658139a85553262b3b699532e19645179ab3d4945368479b25a46b3bba262a92205b434a5cc467648a68a33413666c101156aaa543b889a072473962a3481a1366923ba586bb28b34121b185362d695953c5329a185548547a356a6552852bd3615204833369369 (by decide) (by decide +kernel))
                  (checkedLeaf 132160576 256 0x625031528072c606782537b45a276a505659097861203167a440195b68290426475427067a9670be7a04274314362d02ab64179203e3a5456586737565410a5764476513555147d137d44404698784151474368422524465a428533330a91d454a43310796433473a255118264762a934382c7d93213b52ab8a5b4819203116b (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 134257728 256 0x42130568341507d56213d1cb674676a9173755343dab976625115545e4784334253321572231c34448f85442836c324a032552789221c84767757655659e628a2534cb0942750549a8c54283498885592386762268dd736a5836669976239ba7606a417678a2215226a33460835af904336a834330bb32c353c496523904b776 (by decide) (by decide +kernel))
                  (checkedLeaf 136354880 256 0x9307853b0686413466363493dd60118759444a654277473422b2882720c41688447a0b844b67438c261336b5190d264419243a6571a49b9221235352310618633bc3116a1a3387821a3535996954754b739a47144d5a704627b6560322085a96579b22ad416a34823886867017571b4c4712a326043067c772a18634306374b4 (by decide) (by decide +kernel)))))
            (covers_join
              (covers_join
                (covers_join
                  (checkedLeaf 138452032 256 0x95b1333d8036f5d1a55c35a562455600200d46106145176e413393a34590674a743545a932c95a262cab1347da996142666a8065418077714321180b61422477743a62329485606622a4c280b5768a408555252205712757435745a7b307ca1325546a7c364d4b674a33b35870c37da69470b378435bac6379658804430f931b (by decide) (by decide +kernel))
                  (checkedLeaf 140549184 256 0x81291b95574a3060332ab9e4b530035194750222c3345156353273565665265e53ca626980a54843467561a8244ac23635654325526b815715444033a5013155b34826052286354884cb55a0537656c624554a37440c6846331274286595586075391856a6221805ad423d143423323711aa009924141a7717025a2472450414 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 142646336 256 0x50eabbd566543985d0574b53470acb6226609510563357a2aa3239a55a581273336666db64565427621760b5a4936613a56194d34c5c65333085149172415f645552284755a1930665638b036533460a8a8b4602966936144764699caa023760426725a9515007396a832312d533500444633a20053579135673c21961b5a359 (by decide) (by decide +kernel))
                  (checkedLeaf 144743488 256 0x2b5d7287534c4770653794867053aa353498378342b408b6618514a7141445804248336d284b99b5d860b3b54369d6368954237ecb2128684a4256535366cd446ac718a4a636c77644730b27795a41e2597c5846093b05261d2953207303445991156a781415068a56365417aab358173655947794a2062216a941314b08875a (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 146840640 256 0x1252365767c59653886739ba411a857e26071331d05573a210a169041745705d92225405315a0b13864402175104325149bd5055416913318837a382330a778ab568177b45608a3c8552435333009971193a68508b34a4335a425a02071959688a030a7a2731495b4823541a41796892a283303d5244ba13c0adc02636512461 (by decide) (by decide +kernel))
                  (checkedLeaf 148937792 256 0x23520365c4b1422ba0603523689646404949728275dc41863018a45bbb8a44902c3b6a231181441621521596b3363775595515252926645260436a63b312963943c8961a2652536954bb8d8645a30626107b740a3a34315470779d21c342382b87311236a577b208762bc0776425605a0510c1849db34369824453461b359368 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 151034944 256 0x9233a73977e4657552c7490d362703495551354446a7a5aba32681495993a6a37665a68aba2e450c148512654b3916a773a2133c2c8263721a338953443939610c6235932b75a045651402a3770c9cbe24d09d5a07a5bb682238c5308a0323972b32604a06957238aa6534638099793454525b472a5024924359423373783747 (by decide) (by decide +kernel))
                  (checkedLeaf 153132096 256 0xca3803665a64b835d2575255262603a5717a5325748383b274bad3b532436453946176585435634a34047555426a90513aba683b0ec1d525553b255634a380526122653e3644d968a530844982313689897484642a0624a561132241545701109377744a890972783757461844593507d30a25033770ab75755832613132814c (by decide) (by decide +kernel))))))
          (covers_join
            (covers_join
              (covers_join
                (checkedLeaf 155229248 256 0xa657b446397702a8c233444e52644283525268a337a266b52855b23286856141a30023462b267522aa5444464c93536348758e38ad67911081b655a16c53253a1374907500303be5703452046386883ac371044265915207349d884367a3956864438a3855b4563812c6a70a7301a732a7050547d1885802468a42435a01438a (by decide) (by decide +kernel))
                (covers_join
                  (checkedLeaf 157326400 256 0x369aa2493a4db447a232a894323416312315c06573326057833324fb22653460361a324696524a033a27a205406a8cbc2d8233834588a303a6d738263ba7528954a85345c47d24476243795a26553753770156238012480c839684820c1a347334515665259759b68b6a3848d345102923a3531a1535a6696203774c32417557 (by decide) (by decide +kernel))
                  (checkedLeaf 159423552 256 0x8a323698b5267224214a774b700585513c884b45559b1044e79252273355263121933b87743b5695823d38474793153491572a06586116170866639158440318339341f496b59c617674c8283a44aae835cb344797a2b5a2b849a8a23a59735611489205989b051735803987525863783313a5668335622743194665160a6a32 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 161520704 256 0x9d67b7ad3a2a79a04702953439a8174c26855748a576a3a14546744776116435b21381336d4673b67e7ab15aa00b145259043a50082464232949145518a1355715737a3239a72061780d5643283a5b56ba5b74840a4342387537556aab962358c2623038552323b63b0706ae618c6b35483b829a171143343371540357344132 (by decide) (by decide +kernel))
                  (checkedLeaf 163617856 256 0x6928a768354774337ce3a53d0358768428b3363734542485a13921589b436c77513c54606528a67554a39414440a24a1b40c492325830445b0a71652d36c353077da3a714b23a96040582a4a62983a6757124dca2976c355b9457a4c3253159a2a2173436a75564b68ca144497ac775145642713641628563383524850171846 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 165715008 256 0x820033546b7376648764926b2a853d0513a8aa41c5267a14204731c943695669018b2913e682a98032672aa40850c257b35424645130184e902c1667821454163a5434a1a33556b03f8320393517e83754351a39470d65e0292762da554a25666a387203a54a8ba759014883450ba6639a52b6342aa380a59942435187b53a23 (by decide) (by decide +kernel))
                  (checkedLeaf 167812160 256 0x985a24b056c334438552527363a68830371042b5e88a425b655405a813d39154339454abb5b723665228cdb4a46a414352d3543f028341424ca9a3655418049bba63066862c2944655440674373a4690854b51316369d3e1532a39aa651a8d01c6830a88a82a871a27547c76b0c14332454136194662517356437040615b2a76 (by decide) (by decide +kernel)))))
            (covers_join
              (covers_join
                (covers_join
                  (checkedLeaf 169909312 256 0x54587173512231987a5a9087546d74a440644635a415847054b647a5420c704dba25838735520345aa3633e553457461353142a5d850894b8539aa434863c333304647906f8094a657825d364a7a95a1393b3430660b422153569b740166173a729b392511821a074378683698395070323549a161943255832b933146b45693 (by decide) (by decide +kernel))
                  (checkedLeaf 172006464 256 0x14620a41235b642262694856b7010233cd4b590763712222773e8a17a3166480b69368582a055141496a57178b84ab276c8d736085aa223a814153294a4c033b26b361583531661406433d3336675532d46679539713a13537a8434776c4ab6930b77525a1a7b52967931271b7c5555352166375028d99419a67532677721d1d (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 174103616 256 0xac44825621b01327b6c66b3a82492d2530856207a7665395165a77663ea5f55a575a522b34431435e4bcb9216a5374633895472520a25846583667973311254b4166642a4c24727125635734b5565863a3b566758989041661aba300a6822356a87d624aa71305531d637a439325514551574319355c3b501ac3f8626232a63a (by decide) (by decide +kernel))
                  (checkedLeaf 176200768 256 0x18c63955293a37c24883452559234144765b064317033383714544527664ca3cd56a4566a72674077a2638774dc067840359467947d3173280136682276514517438863075730637257c611a7649b736a74ca39dce1aa37b7240630314673d3205840d68560852566b600204aa6134ca36ba857d3247750528885755667b8496 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 178297920 256 0x3431a4312736534ca5734329972a6927d7a58462842a3587744482ab437a774438889203c33a0144837577a20162a37998a671091724432a86de66019463a0271324438743568367539397838515314c9b3e359464077a68711c52401c5141a2918354a7826605527338635239a01a459081e6634877a6855c54673755675ca7 (by decide) (by decide +kernel))
                  (checkedLeaf 180395072 256 0x255a1b23c18262265715805922526533268a81ba77565401047583510c127714267804657657b62664024721a73b5d065944a46013a040d4300b25612b403a5481130c1351a3443a2e3334722946167a642143e31a46a387a38383c30744dd838734b488432125255826656d99344bb743479407b636816495b586a388204465 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 182492224 256 0xaa3747243624390660087a3424626500146b5035442366b88603475797245527530547262569a775ca773376a5b12368341923a03442033063534925a65d544238aa0864787275037b35a2d52187360bab3655433246d546218393344665c36a6740472164837541556c44349107317a763688266237ac648aa6032a63834499 (by decide) (by decide +kernel))
                  (checkedLeaf 184589376 256 0x7177aadd832147a9917ba4124a7984547a675982305421030a6361409d66c7848212a61a13834a73185b653d285522a96637191575a482781642475b36a723750886b54025907317b6a15d39672b2075425242baa7a8471a364232334442467313138d2660303666486a98360804734cb4d3804305624357c3c56a5882335598 (by decide) (by decide +kernel)))))))
        (covers_join
          (covers_join
            (covers_join
              (covers_join
                (checkedLeaf 186686528 256 0x7d0520d54641d1909422653675647347a6554243785a11d66589c19aa0b32554a35811444464bb749012334536043136c4553683a7b61445c31601861ab83307687274511140b6e664a73d557a172278554515b1022a622867b761176838421671627e52442c812763606136d9a0a454543180331059210d813083c639737423 (by decide) (by decide +kernel))
                (covers_join
                  (checkedLeaf 188783680 256 0xa35347a286b8146710ca6146aa34222a7397300277926730687780149aa05bb39661d8b3a50174c1a4344712122bb087015152745926316226861573649985874946153413ca23153545422a1525164393483a6a40b83d43146c4232a57510351948870d704ca916c23d76c605050a4672ab0a0259346b30b32343370a646182 (by decide) (by decide +kernel))
                  (checkedLeaf 190880832 256 0x292223613bb2172944548c7237523b229692053565829a4706621a581342650c5224390658246b262b323a86a0c474361d8032620689c23957777bd25335921962835a8ace08632bad7a95412a1a3a7c58c51470c149445ca01686802176a84427b3764a7386a4e46d03523c359397ca22a370335b181563025106b439803b2a (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 192977984 256 0x132323c6177156654233667930830848997954db3433243633b1388a8061155503261a9540b822b4a0278452633122ae7136774627358b834833485c2046a7aa9672538759a7ba32a34d44307563917085dc734799511a65a85096558a4338404d10257765644632aa0d0820353550a9a3baa463954a844b0737273442815333 (by decide) (by decide +kernel))
                  (checkedLeaf 195075136 256 0x11775065d425292c53a73aa1917b5a15411651467b342455103d87283a9a40088564936897e2454a2520699b77a4362a6459726b6b766637921114e6452889456648410a7487732267a07699685515913c639180131434a238535a5c33a374c98d04926252a5806138a21507223864e187013b975d759568665a723d39191337 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 197172288 256 0x5e67256331c354655663a7263a35b0a524d8459c507011026416218955a22a393c550622769566a634b9056641492667426331434053a81494051494747a5265644594765993635334688982a59c723a2329126991e9354664553b48624645373683287a93763b42b952b28e43336b34897a69526467707aa0033a2283233674 (by decide) (by decide +kernel))
                  (checkedLeaf 199269440 256 0x3b4620384836437240400601846606a8196a44e792754a96671d421224c3206505b46368d8c165a58ab5831045c415585492c48a133354e77707101177c7a0161c505561772266449a968b81b64d77a6a119da7c9913a2075254d0681a47226755989216767827d3175d0235d437328723833260273a833a2356043afb93a683 (by decide) (by decide +kernel)))))
            (covers_join
              (covers_join
                (covers_join
                  (checkedLeaf 201366592 256 0x5b05a8532aa2502937215a67447495441b6e3652007621666687090282ac2447647574748d6266202a09b5645a35b44a5d57b00467715a42221351854cc9485392a067a5b8716526a6b2624674735b1059556563714a24010661171a9b39b728ab88775715233c7153a312366422a135316776464687345683b6999b43390133 (by decide) (by decide +kernel))
                  (checkedLeaf 203463744 256 0xaa347c7516a5151483b33254727926a4a9358814652a1769225a255443257c50205120819a5813823448c3364578414034aa303a23a24642194696343c5368d4327376107346a33323375798113ca97435d1b11356821693a9958262a4b4ab43379333839243661e675722299a341c5a667a467665e30162a5566344040a7876 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 205560896 256 0x662756a0674b4141b85b204437a7244922518b549645a799b1104a5a45903b9655630275483b479915063253a99b7b7a69b491dad3b06376617004655146d2c269496246248ab375a6b49b95163130a2f3434a0447151573a3ad5d1853136a4682270466dd056244861d1a8b527a8753332654394b66254595a3715666823f3b (by decide) (by decide +kernel))
                  (checkedLeaf 207658048 256 0x458673731a94411093b62236046452405ba04310d2675565345542a29934b4165bb604a5054125c23db0856384678748444115989a6837476c029aa600d65a2a229b13421142383b053592726a63056aa66681890849a1643681a2e22b64b764b183633c3a9379d6a264967371a501230744850444054460530863425285919a (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 209755200 256 0x6113da038b17238314b1a64712c53c450262b39946336b974593b9434281659528c3350aa12519313253245459a929328482254508551193085745665741029434667655ddb33c272977b172095b2b663226534639c4d84515645a35e2163434967cbe97d066204684216a1536bad6a9ac7e47d6a31657346ab2465291a957c8 (by decide) (by decide +kernel))
                  (checkedLeaf 211852352 256 0x4464435d3294e7a0435665239524947848aa53b3d66456b6086a104781516c3aa4d673447b380aac24168a9719a663a67939754c7384844aa9427c684571354284a854573b442471ee697c466641342418414b31002547313a64b2a84ca344a343b12341877b7a474581015870718845634263252e115722597d6c75d323b697 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 213949504 256 0x656cb163a03a26bd63b257238b2342677ba35611b4b5c530217147823b354b366716390a1b68807449297641a55c439f3335175176543b43227bb23a7b9a04a726532aa2045370a13b627535b5775a0c476b3a6db45a96896d314883d848596584250437914332fe2f351a612593da5aa942148658765b6726555bb4a5537a95 (by decide) (by decide +kernel))
                  (checkedLeaf 216046656 256 0x920806298124750a78077248156d9658635313061a9b9610547a63124ba24c1226e018333b3075b221ba229b74578b1415049396bd2789031873252a7575b1202362502b442043385377204365a15604a697520874ac7626a2b76788a59a5b6a0739925a897570619a2c431b46267246c705826639455e0b5534461022b47ad9 (by decide) (by decide +kernel))))))
          (covers_join
            (covers_join
              (covers_join
                (checkedLeaf 218143808 256 0x7a1352387b228e500617bc545a4257c917245c4aa267b6a9352659602295b9264312543b5234034b5c96ab4b216045895416275c4a85a222bb39b3243448772856c423545b4da245189955ac937ba3467766363ad6a75d7b022556b622594d58471363d972406674b2927565b89439a7d2538ad095746321b1740868cd326364 (by decide) (by decide +kernel))
                (covers_join
                  (checkedLeaf 220240960 256 0x2556898c293683563114477121c1716436555ac528490032a3a864a3b3ae5127a57448154733209620324572a8165134458056801343a228437dc5b988332636a5c63d64b07d9d107743d446968c747381622b72923d065a82084c5ab95aa1450da711711503e365896554a880576749468577243811a9684d45406ba2767111 (by decide) (by decide +kernel))
                  (checkedLeaf 222338112 256 0x72358674b68da8471672444859b41a14c6343192592a8a364257206365a282047483a54fb58e54355a742305911433a336099822581d2a00022527701495788b5b8486582c27a455a2c20aa15a55930b1b793b4a8828688a5323c817787405a6a7340256811575abb7133452624368252637262436671543064344d326973a2a (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 224435264 256 0x979b14356585959805521556545f362036463b06125058336b168a591ab3b37633745b316a3804a37b7956552576da04423a4a7026b1356a23608187662b84a3228023b92b5b4b3126958a57e345a1a156633a55a242b6843477a533830b9015a6658a3a68188637325543332941957203286a255d7145021566693537a780d3 (by decide) (by decide +kernel))
                  (checkedLeaf 226532416 256 0xaca9737144253236244a5506b27244b83e6141d423700586124253953a4679081c6b42bab73c58b442b8932462325a262360a4426898a43c9006a43655827949c7341070633bb3038b8582887639016954732864bb514740702298f51c232e386ba5232c24c85123207537c5b853ca5b25365862745aab528225a95519862478 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 228629568 256 0x6b581078247e715085ed4645313a973605225195441501328501cc5d725a526476386b5a40b4821a06213867a425862245077010a4197a6ea25546138526a218e8967143651458aa835a503430183580923473947207d4711dea6670a4186a5386318a9a6629a05261386276698dd07a862c2430796274a034351a6127758966 (by decide) (by decide +kernel))
                  (checkedLeaf 230726720 256 0x063a456582a43606332115c235b50720a989dbab345b4668841a58c1043416a544966183874102a32198326836b4654643400678ad2c85566b9a4d758194874657764a683401a44c142659033a654990ba5897502c47c36554b20a5744366a3893544501502731a46a9b2835045064480276c5a85d3123b7331db6a352751c5b (by decide) (by decide +kernel)))))
            (covers_join
              (covers_join
                (covers_join
                  (checkedLeaf 232823872 256 0x625c96760766d0024bbba9306a225440761a4385255352d05455426431752673334d76626a461b423124418351279aa65776aa124350b8a55684626542055350a63263c68363435236661163472da222d3b79b97957b04424b96a28c53036663880364405206620566a050a48a9225d59754502940a52334553644a4b0442c37 (by decide) (by decide +kernel))
                  (checkedLeaf 234921024 256 0x1b57164ab022914646433b10823648dd834b478083700750211648a640439246521544250ac25978994ba76a18d56a15b55858c25046573528394416015aa6ab486549470a27776595953755472293916765336219563a26a7635923267a4b0791555750bb4785085646a29244455880a3bc3074589844503192b22aa3145a61 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 237018176 256 0x7aaa5b5dc2a73456c38104573b63533b6c419a63552219262d13252982c14339375c1642130403645031a92933c13c5852b56842b5073a3122703614865467976349285275524a7283567ba6a129e854325564b94aa52b8b26016d014189b77b726a10350a678725b56bd7203573a21350aca534e6766259c65133537a503b9a (by decide) (by decide +kernel))
                  (checkedLeaf 239115328 256 0x2855b144c1a5365b32312b2680087a69c8479b660238143015665a529a04a17895b243d244a09480d3d4554625d66648bd237729a7b947854456f3544058984aa8ab636480398423072a2980b3c2bd35a53aaac983275354392a01293321b22630844564252a039186458414a1713812b2c55596d186b13aaa4ab4b067665563 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 241212480 256 0xaa527d7a53787ab056562427874666ad792a53705834d17684444667241a3a5a605a443aa411ab4092682169973310e3722026c1557a6b938969306204a341560b945a1924a79b484a13a44a31c791037188a074353a4d2c4b312771a23568b2546c54562720476d271223a2aaab5941162271432a6492257b41221b5a4a7340 (by decide) (by decide +kernel))
                  (checkedLeaf 243309632 256 0x34c849b389305340556e646153572487664a80169a7769586a85332349998436a25288d5292dcdc27464521a145643a347536542059065159a7256479ba7d66f2945b0140804429142853250360692473851c440535263411013ba356a811325484768520b610356022c7d82643ac83853294a73b73b9967a9973aa2768b3768 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 245406784 256 0x3727b6c444c61a1855353246d5a11064b2355c4b3b1a317b4535020aec166255b84c7740327b340311510405669405353a564b41a950133074699a7356163556194049aa497566912525114317266532428874b315964845753146ae809223b1a45e1a4357543b3a43241856363a91e74161469c2044b46b95739691512a1617 (by decide) (by decide +kernel))
                  (checkedLeaf 247503936 256 0x3250416884281264753340678690632cb35229b102676715dc995ba75165351143344663405da8a438548925685328343027933530abb3d44216591415773317a07417b35361236671113d62b912674a4316565a434545335a11b39747d1676936b7c25ca5a733361a72338a674222484254ba72758476cc5abb215526870627 (by decide) (by decide +kernel)))))))))
    (covers_join
      (covers_join
        (covers_join
          (covers_join
            (covers_join
              (covers_join
                (checkedLeaf 249601088 256 0x60882d94dd1530328853639792a45b023059ab6a3273a17862406a80451a17d5315078d73670355158a06c007d11a33a1434974616966a331389b871cd6a5564667565a619017562a5527652214254a310a4621ba5863a561029b77465a834647553253ac081a9a601d5d3924045a813055544c733794913187a598ae5015171 (by decide) (by decide +kernel))
                (covers_join
                  (checkedLeaf 251698240 256 0x9733a57b34ba469a30179a465417148a44a24e5297c43d27715072547b3617695542944663450d7768924a4005aac1b863505bebb7839b55273986130a68450527a73b58528923642495510950552160370925874255905756c47aa30001695731304369c3604581822c573332342840232991a5122610878b9a1a331b814b7a (by decide) (by decide +kernel))
                  (checkedLeaf 253795392 256 0x16638247217600d4434537642884055701382118420a52268544a9345533495865120064a850aba984a4023380a3083e26281700269a27a2295542da970171344315233dd0444b81703a83029038a6339a23b6c632412732243a12839883a4db256400624237a47754a3779901b4ca7782734d5667a285301581250953a8a361 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 255892544 256 0x3766256348a752550b10a529a30545486841946177437a48148764535774c7a30960791a4351b352579b8261547877258147a620a551549db032460951569585586b3bb1447381b824d05d826aa13e7ac565406866a2592b3392b432330b43bd85047e80aa103854565ac56586404bb8238867276598841c83a2873652231115 (by decide) (by decide +kernel))
                  (checkedLeaf 257989696 256 0x122234c173963b5552976ab2414311572573286d824c5491453a3659a281384964955340a79a54baa125145275134724d031733b8c5b444254514587345536b1865a41761127a1878943a0c7441882652156461565a081b7b14995445d73cbc33e13746956973623b4496214472bc7d334481a38745b152a2bc713664b23533a (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 260086848 256 0x425a24b71422ca61ac3bb80905537c2427323004964413556935cb3b5a33e724805916a224294181666533923030416644b094bb3220a312ba70b54a427073bd145223046323388190459070d71356761a7363697ab37ec237492156222207b245a8365271832064253a626798030a36ad565ca41a850b4847781703a4651490 (by decide) (by decide +kernel))
                  (checkedLeaf 262184000 256 0xa7b78c15405549a27544d06637a1ea61826819a43c5c8b31101569e4a93546905122a3196a05843c852786579463cb4a2c71120215466b2a33757bb585c05298d46514526a831335a3045032382bb14844355216a3443484195644c43c5853841267450a1556178550642461520170e449795635675925445569a3dc059b73a4 (by decide) (by decide +kernel)))))
            (covers_join
              (covers_join
                (checkedLeaf 264281152 256 0x467db68655570654294b852a371a91b2328457aa10067413069563831c4da4e603569853ac45d202500322c85c1956d44910239563a298175544638262a634b522766467ac06360aa84c53d5563778454a2a86886da9743b517383654347642541a147a32147b6442641c742a6666660845a1b455a25a41287467ac32b7bd82f (by decide) (by decide +kernel))
                (covers_join
                  (checkedLeaf 266378304 256 0x743a896518513574633612a3c36783d46803490a2660349573a007689a41b0c84a413a80250229541973224559470003389702763494267627607269294973645362aa696764a2a45469337b20605505524827103292433dd3175a4b0271a77a65a6780b1da05248042472147b3c654149435a4323a3726366362b1d56740844 (by decide) (by decide +kernel))
                  (checkedLeaf 268475456 256 0x4343610d4934674586a2b5b35565367258c538042c30b948123624551816ba84305790253a56622627204787802540b3630a6444a1772a273e851042818b387512ab266ad541aa73b3042f478035c611428e212482497b17d3904963bb2498556ba8cb560c33487365461a7a10449730a8964d206035a67d6354427332973a35 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 270572608 256 0x37541405b523581565b95157a4815a4648402862be6b738587624033745ac23726757c33c18c251525a46380b38223644912a234b08a2586b6ed5a65a53660305739a695175663ba5634ea317643cd5606d6143d1c42603344a5222193b3b8b795424941090207e72742ca319a226304959711514319745291bbc3c89a56360b (by decide) (by decide +kernel))
                  (checkedLeaf 272669760 256 0xca5833500333317a390839d607087569b769c5cd5b4d16103625161a162269955a2135598336421a94485030b4752132533255a67bb47534182a9078481a01b63467925a64b49043360559a5c38935a3a9165a7a1823a159a15173164143853573869664856337044101b444e2a32962703206556b56195a7a692d728a251987 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 274766912 256 0x377ac1b87245bba2306032310b288564ea7dea6502649843b44943d4634c8b03988d35803853434ac45769ba418452d54796856393563c53525378a2526b4a7624448366963035c4a572a35a5a535a8731646a1a36195d3316022b85632464436e8946523524a0176346294167666208664c4548842155b6136b1a63033aa622 (by decide) (by decide +kernel))
                  (checkedLeaf 276864064 256 0x27d75206b9a5a09ba121526510264436614069d4665061437a036b215752283256b2a192247a40b3745db2c4259b4089321140a11671916174969195368774c64075c3789d6554a070131528a48395814595a233170755601456b36db9d75b501382574d0d07d55f256c4752b5281c562b473cb4b46a24a274629662a5434316 (by decide) (by decide +kernel))))))
          (covers_join
            (covers_join
              (covers_join
                (checkedLeaf 278961216 256 0x6233083343153d2004055385b0381584413a084aca64364aa403ac57956a24d24534333c837255754378448da634585305865787674922753346177a37c3cbceb14376aa1150315525458205471abc5864644330005a1b3f384536772545a8312d05d64286644953644594970426036723458633664c54741648453000534311 (by decide) (by decide +kernel))
                (covers_join
                  (checkedLeaf 281058368 256 0x817230974659548daa63525716a5966b2364d02c5c46a9b3b458a83a9a7218335331361a1326644a421365857457711459d9949531a457a2586162521a39b549110339038b713a7047b45326955663a622700e22b8b052351665d43644b76a5b1b3371358743bc2648464982e32a054503531c6662a715148327432358457239 (by decide) (by decide +kernel))
                  (checkedLeaf 283155520 256 0x64d46472396425142946765095533b367d7567c34405b3dc1145244127b4a56c99529233517034472baa62c53c638893da635a85a2390676c658378800aa303806451234c2569bb141a26638a3677524074ad15a9062483d10254433553489753429b6824240603365b38254667847516707b355623c544506d996b21435a386 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 285252672 256 0x7a657278334b66442a2953343b42110675703a824a8d44a541482337224295d35022b18a365537263a7207a971585406506915c425973910156111681424a554349035806226905323673d50103f443811ba836426a7872659b6572a78b6d6037b4290963c354042a75207b570100247440d7277a127a258695100446623bb52 (by decide) (by decide +kernel))
                  (checkedLeaf 287349824 256 0x40716cd837792514843d45751a23a21535438a98662787bd157326449077881999874b08658630cdd8286a404451b578d33478244533084875a0343b78153b96c5db7614456317199361aa636a556864c415d4709907673110127414511732410bc25353310a64a0671197603938b62619401611aa2340765a83a76b79380b5a (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 289446976 256 0x73242679983e4c3280523a4b270a78ba189465464a3ba623a9548761858a64526673851a544360545889b0415aa52a672986110c238143221a19601090812a22783a66286825a45367794a86a844431508040034a79a06175427565a3701a72666443d41496c78689a0562445654b8185536a232229404531733428733343479 (by decide) (by decide +kernel))
                  (checkedLeaf 291544128 256 0x244b502a894753d30a30038b243a2124831663b9a77726962357a57b3656241a1024553464053434013b285d1012a010675554563664aaa4149865335c772852705a3a70a556159631767a390403b864625362570852a34328c7573ba32522b248342521a64241567a8370204355960515ad79b0558911279a5323d4aa44bea7 (by decide) (by decide +kernel)))))
            (covers_join
              (covers_join
                (covers_join
                  (checkedLeaf 293641280 256 0x1b1742b249a71569234385266408b83a13857884057625ac9a46536543822123b4656d27266d531b0c95955562622533099a53449a11793a5307492226940452254434b93a45354725881396a23333453a291286d084610a21a4639092776b3522157154109695138342ac9466d53452568744307aaa6b64a52d606399866251 (by decide) (by decide +kernel))
                  (checkedLeaf 295738432 256 0xc4365334bb4a043a4393896927331a3583265e3237b7816b874ca81457736ea246207345462b775ca32530245656664f7a132145426326584a45498225036baba6527074c2352a28236a1307956a8654694a54056337d34166275480201054124711276d861231937005869a65459391655a38b475a835344357495a47b2ac78 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 297835584 256 0xa643a7283557008454245a727464936a46a16baa0944a83579555353535975c40ca828607047a3a668c5832d58507146a90b55a432738b53657724254433594055a8581581554919c839955651207962c411623614a9341b5c92ca585494244c15428636463679750e2408565526745074797972a723bc6a6351c7533d834174 (by decide) (by decide +kernel))
                  (checkedLeaf 299932736 256 0x7307873415b0463a45a684c7084013444aa142414a35120072b43135104a269a7426c76a53b445295cc549c21745b9554a52713513675a10d267ba2436330a0b621a21426417019758521428283342779a0652d3937a5469605719337d38304aa5792112325474d7326646245045637d22434a7398663445336aaabb85620003 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 302029888 256 0x23549c7704015356642b583534d756c2524436947264462a01643753d56159532551107a5c23cc135a8281a73493751c38a42525164093915622852177d63a45490234652a9581337c73426302687084b36519c97663562164cd33743a588241262c448d397339343334a476346676d25b72327844243552836a7177bc3393a1 (by decide) (by decide +kernel))
                  (checkedLeaf 304127040 256 0x4b4590240a2165503c5443171795bacd2577012c23326a50159a896a35211d4045a27885a4053474308559701612079212162107b2685944b7a8953b14aa9636aa1910755d2a761b5992c1236950034415b5a7454391a6a51145525a54337604a3359aa23923443b62c71d6234c3a44286d596372496432412394147a55a3675 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 306224192 256 0x82519655648a7426913877a193056254322618264513536b0e8216295757720d548b87ad281683217ad0971744b8a5831a551a75c78777215765b123154219a5547351a56736546543aa455834124124360951305463e53678965a90a7b3128381119322437554db5225663b454817614133d31d7529433309aa912342a030b8 (by decide) (by decide +kernel))
                  (checkedLeaf 308321344 256 0x42a6272ba276b9703075672535da508471a76a82429c1889b764ad353504357472437355651902da92672674672c3821bb526620268526a35475a381283194566c9a47392498165b682a84a722883733309a245723a29441010b08366664452364ba304395ab17155a096b1649486062415646314035038994c795480d7061a7 (by decide) (by decide +kernel)))))))
        (covers_join
          (covers_join
            (covers_join
              (covers_join
                (checkedLeaf 310418496 256 0x73451ac03359a6002455a5567247343450aa5020633044614a6c46623157883a681a1372888a3d523a2515754927307a2c441c47457725613bb8c430745322424ca670454861656964387a4823a5166a0b4362982cb3a26443914242a8a508285ca8215497433523324a52443383024580364062a856976258436a060c076882 (by decide) (by decide +kernel))
                (covers_join
                  (checkedLeaf 312515648 256 0x532778801776da9471b376b35658461a803943d1463ab8859245834540b3273221266a557689de23454467431d4748b1a7720107325a1425a2994676943825c86571575d45a38526025c746432a192335472227b7486416646bc63935c6163529161424c7c6a57a1a23a14a0368209474883343642155c535200672534220a66 (by decide) (by decide +kernel))
                  (checkedLeaf 314612800 256 0x92914e391d3745336042225152c238655424466b754c6752592974a749430761b395ab5a57325b35a27c65a4a68238b7272389851d24154a1522b595160540386b52484d753393540558b3296a19148291b6923b8484b43a5b5b31a4494c0805e0524053373854451b1745466a3d0981c6575312b52b435423287c3703821114 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 316709952 256 0x71e9406c0a75366205b2146122a8736721635563420489616bd3544a23721c70633087b416863a58432ab1a56a1a735ac953121ba806574534170912325438515470a5031464834b42a3876474c76016a43a459b4824761ba2ab0c665154338a76a247a4648302830341245772400520a6521a5573847676b576226697619244 (by decide) (by decide +kernel))
                  (checkedLeaf 318807104 256 0xa3847474963563605b5872279b86517d184a61b3e15a97455b598a7117842a253645376551343485567475262099476573928714206a4ab75ba948015a1731794c5125353284037ba5677b43b022182a94044719097c23555856aa22478625310353363655073973e47a9045222673408abb804dd021c3a3685872714151a487 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 320904256 256 0x515a3423a3566636564138d5a7544223e834633a486632920467447238a83b582262945d43a27aab699316144854401ba2588b40229067574756b347d55482366a5065940730366910384555a1148b7200293ba856056b15028bb30442c32232434605b84575553c021797345a65232314b278a64437dc649975571564189355 (by decide) (by decide +kernel))
                  (checkedLeaf 323001408 256 0x4854301dd338a9037458048788d99b10419251b5bb3a02958a032566423533aa03aabe7515755606275885b65446ac2152179458b875246162245a553e136a9720445432dc00967344a75219426717d357666a15634d232a987244563a45a472b33200a14783858a4247c58bd235950b3a48245b5468b487071331a150424678 (by decide) (by decide +kernel)))))
            (covers_join
              (covers_join
                (covers_join
                  (checkedLeaf 325098560 256 0x8a75a696361a249598015b507aa350756e6876a3543602384e2a3d14a568563535251c60b76bc00c8654953367393665586b69a87c930b02706729234547058076a5240509223843716711933a72425550434da03c13a717a50734249510786a285a25613177d7b0345b68b5d56544b1b654353324634948141189b36631d6d5 (by decide) (by decide +kernel))
                  (checkedLeaf 327195712 256 0xa704b33543345328442784478a239913a7a06563540832a576166d6644229076972a27693c268484837636d450463782239650210556c61599334344b888287157842a0aa4a33a42258b6152677290750a54844a612471672b185b30a12b1312c146736a71cb3ac11e3976141852a2a060132230152847050b3ba237528b4a10 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 329292864 256 0x249458555390a43a48003196137002a94019944a6ac6815674228170c443677b67359573655642674ea413b75a18451746732340122051450aa5347a540070be676325438e039794324a853386d34319109c4af0448d07975c9656c5128160d56aba5569b52a666647364634a8a0557b02186c53439a4a520462051554415003 (by decide) (by decide +kernel))
                  (checkedLeaf 331390016 256 0xc5c4754e7197a5527c693486ad4585b5652263542396a2d5b82a264a36a35051793ba7132b9b4a6a4d86372479335a854b774b124d35969127c76503a626b54023739726dc802d8494b61a6aa384bc607780316ab7b4830293633a363bc5493141520895450ba5745446772b6aa833b4549d67a55753131272438794b8744455 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 333487168 256 0x77515b771272aa1cb35797434c749d457b60a217512a4b242833a7b0922872a247d443e4d6599b9518a2a5d58330783824a64493a5d5b02353766177aa4564b56a1873a1206796162455802c76933ca726621729349a1568a6b618107bba5130c646555535371632424150aa1940926a94e4da393964858525554b0459268347 (by decide) (by decide +kernel))
                  (checkedLeaf 335584320 256 0x278343386610726b9447815045b26691669839ca742069783577b68bb22326647c48944668e9565362cb3141d3862b585044417624670950270a6348611475875e4867aa506b451822a5c23382b047c081b3a505756ad3057423028b63677344b318299596244a093b1470326648364b2131936628aa46b22610707425345b2d (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 337681472 256 0xa646756c8959b694379047286552067154a64113a43b31959d626ba5648238245806b203917873344634204a80446b303c3d054617b5137a83959924664365376a9548688b6989b3055b35331b5724cbc763682d9c458641c46145b847478c37327021244360175a6563973292a1327996939873113a4718d1d7a4624ba5b244 (by decide) (by decide +kernel))
                  (checkedLeaf 339778624 256 0x7c52859464354c65ba93422999220328332177173e4a1083122058517488408933a4525252a97c5613aa26567463386c481643b6128d15886a485b48342547a2023053420344b3a41342bc26078aaa5a0a55656c52153c342aaa635362b04a8075d7a282473d23581411d76bb424c12bb305113045564124684ba7522e9688b7 (by decide) (by decide +kernel))))))
          (covers_join
            (covers_join
              (covers_join
                (checkedLeaf 341875776 256 0x59756a3604c46487379794442a5a0c4431716296a33071203305b65a146292754716b814ce4321685472a19298505f13237a46730545442751386466569d70624b07668115565145a31663a35a783616d8285735573d33c2b7d9202160b4275266455cba53542230a729780a3a6a1877222587b233a3644624968eaa4584c288 (by decide) (by decide +kernel))
                (covers_join
                  (checkedLeaf 343972928 256 0x373272555606277a4168653a332bb73c233ba82712720955373313b595430c400644940138a6e522d60681c1843794181531688467b2553787b1b9362433488253e4a62a712938723254625753b2556b4523842b539856543b5651317a5a760d911964453520667a1492157283472490b81b70a763249151296448d9346a5893 (by decide) (by decide +kernel))
                  (checkedLeaf 346070080 256 0x99a6a678a247a7a2509868687533492a4567c2067203211134b168914403623aa545646bd28a252c36951cb9a6c4381435a53a2181958192a8599772530574733544453428036a5965a24346692754743a685796a31457b9540b21c955c478137939a6546a86233855882a512a46172a8369626451a53c538086a8a6141b0673 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 348167232 256 0x345a7145d31278676c446278a1d2a773a423177626c9834c0a5762633a4a9b254a336535d53571c5225a77460a5169313664688165c543b4835bba35206551650ba6694249b8268200920a97713477921a47773a286a87544ea6431755a9c054309a8c56b5830655964b555a032a46bb87a81552d3387a7449346260a761b63b (by decide) (by decide +kernel))
                  (checkedLeaf 350264384 256 0x775575b4292a3084832b3a3280a266704a9b340076562534560143d551a5c022b2742063c55c5576450496492b24a383273498a43511a7892b2d433448e438563542338617b764148dc73254971479164340150980a7073852a6575243569332ba247339087078262704b684455b1423a672606402b444632499473054668119 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 352361536 256 0x84662556b6a46926974b2407988019024a92354168710a35549025895213746367264583b479571d46136840274296aab4333840036ba93c4a60545172a5c78b7b715aa2106b133673427754280881162b82d6a854d474753274045857aa2573a555a69c292d3858b5a68bb235a28f139a3210232a227663c43184223632820a (by decide) (by decide +kernel))
                  (checkedLeaf 354458688 256 0x564a3906548e415840a5129a31664db12396642001833a6933486670a22a34028355b38547966500354a8656a424643b3a4a270559a46a6138737733444a9b3275522627b89a813344a6d9172362646a25967978b343215736dba293156594142943c684b44ab7254773786827a37b99555d3403384975680298a51583454732 (by decide) (by decide +kernel)))))
            (covers_join
              (covers_join
                (covers_join
                  (checkedLeaf 356555840 256 0x23a059a57927079474173a1365827b973c91b7505565639a03748b6694710580a424c79b9536023693da05c35b42425343bb554123538342545844161a5835227150965864733a28364c655261a64ab254362a328574894a3a6084465326325b38561418889321198006c14993d453503241e7ab0b72320476334c01d0494744 (by decide) (by decide +kernel))
                  (checkedLeaf 358652992 256 0x56ab884749755664151d9729477656182438511235a6a4774870615881472697aa6a661216437511319347956bdbc4845545946667341bb75c44220734506b258dde1394b8b24322e5745534856988712a99c76b11ba0334542348473752774266124825624a4e37b6b721737995866a4549277362b8355a6a96244228b0b595 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 360750144 256 0x3543a4c34c11bbc647331138576791c0ad3542441266777346328c754a23e8474b44a1a7285b7242252a3744489c3835852766210352737683054a7560bb73ab4548c7154283568b0522a3c547620843b7969864114587641747740a7b72865932864517d649e434a6264abb7b631aa481249774434241726484d4d492925557 (by decide) (by decide +kernel))
                  (checkedLeaf 362847296 256 0xa63a07357210d653222676d02e6b095136532447a01223447543649546bb399796328730308032602593a73142846a26a4961444a62ab20560b66525a106904424177542158626547374b19471880484122a2ab63da625714460a32a8735b80b588454d135543b74066506b3b235018a446836164222613632496973b64ab435 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 364944448 256 0xba858478126540c3034c264255733952440a796967c022513289730148576c85738296a1126c332b132b73a2db9c381d49602c02957651487aa06b1091005ba337301a1aa45958aaa349275583a90340257516a6a62425775042834222019e3d37451529a340228685622255752606b84b5503355a1b532127d7a58368774b03 (by decide) (by decide +kernel))
                  (checkedLeaf 367041600 256 0x35616723db43345531344732334693754a790307727b61d741341b37806c39bb81a78a316118d428741ec82483464356d99a5133a772a49646a55692b375774343a7a51693336538525976c1512ab60a6304406964b6a812a5071a1b0330c4a48446453b39830511315175063023a211166944270535e4b2464744b2b84b4156 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 369138752 256 0x1980a2473340472076695a266ca8a8a4aba3558717694028b753a4033423680c66937324a8a3b60686209932083177eb4467066a6a6b3384057157b4967a1269b95767664303055a50274aa32023127149138434348476552041667786747a07252586142503836ba55954974b9b5251a510a77494d006a56767546359c4787b (by decide) (by decide +kernel))
                  (checkedLeaf 371235904 256 0x6b478dd39a93d03872177d16478e7636688863a3a5a632174a6434528c1337a6da620151502d23b2b33417a67ab63a5927854228081a23237c3d0c1906bb6575211e022423136398238147342771c83c2353745cb53325567a452765361a01a512770a7760563154a58a57114904446543a03537180714448a33cc41b765baa9 (by decide) (by decide +kernel))))))))
      (covers_join
        (covers_join
          (covers_join
            (covers_join
              (covers_join
                (checkedLeaf 373333056 256 0xaa4276844a437e674852a4330d2020a18889a0a74a57c421873422634575a882458045539365a05738368aa627a2c1a0643812173ba12ab23578263a4a566c3966448a1ab63284d7a295984a8d8ad592b358442867760423d2a3ba113566645131032028523423944a87236a7b56713255424a9a25b884352402d82352655ba5 (by decide) (by decide +kernel))
                (covers_join
                  (checkedLeaf 375430208 256 0x052c2c689b862b4894402425049c6abd638a343447313444545a255d10c431640b52773675183695b4222706572482a453aa6233b6338c860234b5329a08a3689a746395420d12a4594376c5640527538549b3720a1573566439357217552e849b6b5034236204063aae4a9913242446623793557233868a29573434364a59a9 (by decide) (by decide +kernel))
                  (checkedLeaf 377527360 256 0x7c25a1044315b336459668346069256468a240b7e27379332585065b3436432328ba494e87c5b592db2730a02b4554749494456517ab7566d56c4a114030d40345ba326132444468ba39653457cc7642c9393469534504261253b1d553052a71486a412888c3112b5952357632353642636405ca6a7668250340565377412474 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 379624512 256 0x56525a8546449225a893b0067a3a197b7c7ac8618455434434641b58a40b470d553741a3625588e3b544b86aa4762932548223d320203b135215758a83c27429b3866a7212a070f349a9809170e47a78002727572370a63a7749493a8010305782323051283805b253617a3b8630a2565521642974ca86d54a6c2d6365324322 (by decide) (by decide +kernel))
                  (checkedLeaf 381721664 256 0x147a5340846244dad286878a89298527a136a552487168932564566ca239b54d92484199822504526b0328894506424692299c938a752471a286884c139943a6762a823c23333233035a4041208285861704814d782a1853972773227a1b0a76233304412a16314523d7234330413826c75438a75225a7575751792c48a755a2 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 383818816 256 0xc2661a5aa550b474bb43c76547d9b1a4da6dd68b5a37707a65a52875c638861423929d38456648c147aa98a90395bb8540448415d9a05b37baa0323409185a830545283a16b496861a3074b4b30647289b53da56053ba8363363884b57a48724621297a4544b8793a5370437346659a545136ad45c5435433561095546d71425 (by decide) (by decide +kernel))
                  (checkedLeaf 385915968 256 0x539245628712647723493947981853735683263024903238525a50444299b52758041363b4a88942c7927460364216495b323125b5445247832545323ba67963a78637a41323648954a0668a62708450a2a264477d44a147377373a853486a8613896c16a439a8e301c0d442298926b21397b566b34355399a65162156025173 (by decide) (by decide +kernel)))))
            (covers_join
              (covers_join
                (covers_join
                  (checkedLeaf 388013120 256 0x689220260c02566a22a32629b27ab9816528a5c386372bd452b9a435924a4347078d03a57a78887980441126a866a602438647964530a0a2a923348373388545740a455b66a798146b471c26baa69326a45465462a596435366806521245d4775ad244a67da3155b5018a538216482577176d9a852066412a1467683384614a5 (by decide) (by decide +kernel))
                  (checkedLeaf 390110272 256 0xb72c7202ac7e50a789a862a3b79226459027672ba3b3b7b51b834423491798a763d5d8e223a48963a556d6542435656b23444060c4424483aba7b3ec73b771a4751a443335361a23797a392ae421a2884461098380395523d457369a52b2218402429a945208a9a561bd444422282c19b5648c39b1a398172415863474611099 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 392207424 256 0x607a2272789152c513a20505d52462457a611527b19152512773a7338654c4463121946a327a461243a8263c552649536d204898324725a5c927241ca051c263267a64224942315b76312d9a4505231743514ac258a000794da6458763584571175542944293420565435893230938e1a1d26462902845702e30162624195a2a (by decide) (by decide +kernel))
                  (checkedLeaf 394304576 256 0x49b3415527218734842204379a4237694b488525023350378523aab5857913c57bc6a5511541b62b9a62ea39044506aea6d65b763a539391a3a7068649b1267a3da526536818554d992828672a1a926a77500b47a80233bcb52aab702c68652a724475b2328552a564b26357215897548a54401a9577236368253d65114343a5 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 396401728 256 0x481324383a263a565620dc4c20d3558a13462d8b59421371cb6a66824452b6364a40721224a963452664956224273ce27637884a1bd4b6a3d1aa665562045725340a3853625a12b04305628017474a1267466b357b13f77a27865a1c9635766500b6633574c67c7dada448513374663200827daa4370e6c222441138c13c3b3b (by decide) (by decide +kernel))
                  (checkedLeaf 398498880 256 0x0433435243942a87a447442655634170702798a32265d21675b48035a04754684352436da3e3a1b5a9276683a7207385827027747537c1ab2e9565832363a3622c735744b351923a123256722b9361e2661a274aab8561b3d457864836939112a5376428053b7553543342b538b25a83035c490152a716455601107557589561 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 400596032 256 0x805568234228ab0b0412212eb90b25095a03411d8644313417393a15330454775d5429ae22039736185726b2825b83b36dc4570255b20678435a9583b422cc5a33433754393c0709606825a1795e44567538a369285a7b4898ac6641135556657dc4a02f663246354345714544464569725048514266325d422029b05323ca74 (by decide) (by decide +kernel))
                  (checkedLeaf 402693184 256 0x508a2848414026085314a47a9148958523245c9482580580674a36c3d05672369b51d261b67414645aa342559265052604ca305360463d16645225a027033062a44534a6a4423a7599354232668b6863526b854b962649474a8a95736ad6a377403502cd225ad9341832057253b76444376636b56556894b50a1314432926140 (by decide) (by decide +kernel))))))
          (covers_join
            (covers_join
              (covers_join
                (checkedLeaf 404790336 256 0x31647593661103263615326434b6474195039646a55673a4935316544634b79498616aa494a4932174178130351542013a44a5823334499abb4a364655a6064460b4695653dbb21570648417a57a5aa13111bb7a1465b6695836556143545554364213602a88991a989a873b70645950594659052418216656804427a2462495 (by decide) (by decide +kernel))
                (covers_join
                  (checkedLeaf 406887488 256 0xb8246726936296678d6608324a26c88b443814a493327235bb63941dc136a984d7a51b4621b64416b98671a47252543e9556948b19405685d456736647c145a0787755415561268ca03a374ac647c3501533670d235c4494512a890527b8225877064839014a304579524706343a25475d85707484435482564314a2555a8910 (by decide) (by decide +kernel))
                  (checkedLeaf 408984640 256 0x3246a12467303d132232833249259c068a621287464514677165565376562c1a0562430841a153725434433533135ba454c863ae7d3413b82b735499615e83b2515acaca1349e922b7412672831477c26b56aa782867381103c67181a670070501a5d675364853652e996d36c744aa118193a6c38535318b2164352495b03239 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 411081792 256 0x1b541515343355366643634431119483722b6124041baa6a562e7709a4144a6cb4c5346668523282a90b4640a29b5b49324582b8572b389d445802646046c22313240a62a05da4676b0a5542b407c0554911147b6666a3a49a15018a8ac4033229068b654427457d56a23444cbaa2a43244a5b195590410986448b2251eab161 (by decide) (by decide +kernel))
                  (checkedLeaf 413178944 256 0x53555437569c5b4973222cb6ab5936b6448b22d298484885860629c6339810592052543310887c644c556841d375315257218976a1641253329aa3285a41056557247574a33217a5546393632833844570a0a366435f6268888b70ba4926d39342475862077964445486a65a24a62618b24606a5a86150112cb29a69d4a9c810 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 415276096 256 0x514249393075b34730b3288a3114340a2c2428365716c4482b2a2152a33bb83450352821d1174347a8736021b23a52221452415672b2640a44c50d16238aa7195356978b0666a9b53064224102524a64759604246923175015b4158155857c17522c2d8a3341435a373352462b465b06512034632856334356a201bbc38876b1 (by decide) (by decide +kernel))
                  (checkedLeaf 417373248 256 0x8a554b3d126522b5140d2b787358694a188745973716543b402a81502806596a59a30363b206623533c4ca2586e833913333612c192a36a36a54440a13e19326486747620360ab012789a5735baa973a41869337bbdb534a829462012c92524a255973334a2a567546245a35510553a4283224b85744936639a2259453568d04 (by decide) (by decide +kernel)))))
            (covers_join
              (covers_join
                (covers_join
                  (checkedLeaf 419470400 256 0x7334154436333818579680313573817a74352786773154b88423699bc5bd1b5b87a315856494acda67c1297246b21335a56305011263ca5a374702233e54c04c47753ca63847365b875c84b2d19a624746158c300d2e5239cd106c0d7b27776a334c575566539ca2d804838154b5c513253d391b860114736280515455865754 (by decide) (by decide +kernel))
                  (checkedLeaf 421567552 256 0x804423647485a9a36c7bc22855657b6547cb1539658a3e1441315334438b6336c7c5c53458458925875978449327d235245b8565b9346386c94631094343762ca581863283572250338206a7977a3933669a03470324b430854435a7932aa72a880542574394420b5644736bdb115b474252986d544243a703d3181392a36485 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 423664704 256 0xaa61d640ad60b286174a024504b471177b286624b4a834526412b4559dac45abaa364049110382a64aa26f01154164872a633314153ba3478d447742a8683a34866020948b49a6c13070323393516764171464c50211674575533493178491144545c036c1cb4346c65643bb27205923b03814d3b395723314a434039bb25647 (by decide) (by decide +kernel))
                  (checkedLeaf 425761856 256 0x48545c58677260a653956492813b34a11299443723795944ba21522b5ab0491346a864711d2188045083a50800931b48317612689c583474247e40641413a32a430a3535045200bb945244583a519722178226b503818233946018634120159374a47c2332548595d22d93254310a4023a75c0d855ea87710a44553798355226 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 427859008 256 0x70c24b82775744480343482862023116043a26aa332a27625c44327b6352663d02a7a227c3ca568b23826c1e9b4645680683437a3961b792ad7d14d437879821806717052ba325587016478a9aa0414a4744a72a12506a437660347707494355579588b084788563a5103a3847b33d86b782b4915196a158852a3c340a394484 (by decide) (by decide +kernel))
                  (checkedLeaf 429956160 256 0x2446652793252a27335542646622601388895d684445763526a38318c2d29103412184514145a449a611b5402377356baaa59a678c870c408542756a544435b782d2b33122740681ba2366814266829635489715b1a25134595501a9925479c31b736b45415a3b29434215620a345a89484a45144350259882500765b87990e3 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 432053312 256 0x5b686564723d4274727b02315162231b35d943e664337736b077116a039014182da72755f5650206cc9dd304547d68a39753766ab1512397474369476464014461eb535101c37b61243040542436327361017581119ba52374b0105810509375a05522238642b52445a846017567472213049a601424d2574522b720c7453009 (by decide) (by decide +kernel))
                  (checkedLeaf 434150464 256 0x523525572933126046733eb174554373396542aac68338625663d82d4100a338a5054a2643831367963944461b443471760727630ca306334924296043036684643315925b0656b255801563a45698a3a93c594353e40d7587805ab50168782753715d4214002140249b6e199213461674737349823073b66a15a82651743a84 (by decide) (by decide +kernel)))))))
        (covers_join
          (covers_join
            (covers_join
              (covers_join
                (checkedLeaf 436247616 256 0xa912637210756797b74246567340a14a6525b75321548b503349936b738741a9501b0136c89a4a6835314b02605e1797438eb6912a17157e447315756410985a68a024126844583c3835363a6975c16b665514b497773d225b5759525786c4269b18333d4468473b127621586354540903139562d2365843a387577852251e78 (by decide) (by decide +kernel))
                (covers_join
                  (checkedLeaf 438344768 256 0x50662d731629b65453a5678c4949a638b924381173d5479747617669d84a74392de3334ab035253259511546ba58231a011552847b416c1619c87358677ab35a6589712d5a74317c350736345750375a1a2b4448a74b3733385844b165608667486520731750568784b456a3da8a856657b251245462462b41343661922bc826 (by decide) (by decide +kernel))
                  (checkedLeaf 440441920 256 0x8373086915434e6b75353775bb916c422a2570961781656b44237c0c705153580a45485a2732c95b76574992479b4745345152712ba586860625926267e75645349315802700a47c661423781841b08605405a825896864753ba71a9a257b33aa05f7189523736a6ad213b05251383726493b787b128552c4d33043424b08a59 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 442539072 256 0x9c67248a900315015a762d610254624134d937844895c92a83053047a8833e784b182443587444693177c6c2536d58262733495740074b53b676d0c96054143a7b1072b4cc826aa955353ba624209377b77aba7a392a347828c9d67323422a4a5c9344967442d481b5422286d0a54a5a590a542ab1370d7d3264a14474b77023 (by decide) (by decide +kernel))
                  (checkedLeaf 444636224 256 0x1060454326353633a76216675dd149643491104710444045c74148d834425223952ac9451a1c412539951285bab445056b594b3542404243a6259266656857dbab702512dd5055a43a32234631173573649a76319c5a1780925865dc52b39a4223713365d4185553a3749645a8a858278a836112117605166283c18438361206 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 446733376 256 0x3495ca766206694586295ed6120929a3a978965a0b7227526436574858248a09740c3a54629a53ab44c85ac50c2264a5220a687014756dc6a12694ba1720743a62ad4461ba19980aa3a4483562322a5083366a704226629458837b1347a651c47349dd933543a541205d235550754727b2347647416335856838c257a90439c0 (by decide) (by decide +kernel))
                  (checkedLeaf 448830528 256 0x03457541c3537a526119152d47a9c04c454035614001298445260a2a63403a523a414451455961b0832a375035257835913281676a1133b4473b0575266c519c035776a6820b8205942364523542554454ba3246434881a51367871457aab2406518354c24bb3373943ab53bd78611156a582d16786883725694633723588990 (by decide) (by decide +kernel)))))
            (covers_join
              (covers_join
                (covers_join
                  (checkedLeaf 450927680 256 0x4475a2768431d3556758859367c66368a56642636166214556b5478082511c34d29b215640956d944316b74866d396047a3b5c27925a5bc38577648726b34654252988854474620b75a44559363b198531a68419572546753077a731b324204a14045702377374561a76818b30861141a551474529d435b06b7a76727d766715 (by decide) (by decide +kernel))
                  (checkedLeaf 453024832 256 0x151f5110aa36323ab8a4672917b4551415b44053124a83316698577346153922299a0627a5169b33498a09702b72d60196204a193a1a5263648975685474b5454a97988e31aa22023535861b59a4963935434151365961555a2522879274281734573925134265294a5b7685672ab09880b187935834760d76585b9482aa4e42 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 455121984 256 0x345d01852305406441248c073666062985c317bab9e22c73361d80933405a41733ad35298146458b0731748447663cba3133363a7842654c0b324189aa270a9924299a3547408423453865171b71a703166b130a6cbaa4537252233d163731765574b1347e686b5947d54a22650577079bb3058244943538a69d380a2b9865bc (by decide) (by decide +kernel))
                  (checkedLeaf 457219136 256 0x5b46aa4a93761755c5041512244745749448537841875d52169623daa520b446474269051245ba558509542673ac7999408a2435891c214455244282053304028bd69a561ba728985d3876913cb38546572320b3043d3bc8483153581216a4a57a983297474ad54a6a353a473972243e0543580566895341591847423a778869 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 459316288 256 0xa85227286380b256b3a455442559a82931b646a2509567358a38b93b57c995545aa7449751c06a26439bbc1065db4652447831d521892408232312560448a94697376b52b1339a47747b746704623447386446904a2177666549409666439005628306439634728512a226371ba4217a0693a4a52355f83853c2d04498d79083 (by decide) (by decide +kernel))
                  (checkedLeaf 461413440 256 0x6734537644682b536654352c7845327562da4227a818946477594494603a2ba75b759242c0823b59902426693738233a673473a97368c1053767a0383683866a73233bb47338dc4a702845357a77610a4445438827c364a19c7815d84972a51345b05383047c7e60782656444b6742b26a0823276490c14281ba73c5a21396a6 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 463510592 256 0x153b83222674440269392444c954dd36263227743a4173c58079b441591735967a64a8b5394a663c2562ccd6609552103333d85a3a210363424b99683005ac7744aba106023933a3c6ca363a36369306ca15364ce7a3163479700054572c133023550d7e40526763a2daca23e71268419a59144bb271264c79d5307462a06534 (by decide) (by decide +kernel))
                  (checkedLeaf 465607744 256 0x966a56739284268edbd8372753724a13a56b9306041a287282763a1659163346a6506b72566a4b73da81355a4514b3643b643889347760585b02383530700652562ba675a5755d2a49043a52a3863321a3546d68c587892ad25434677683a4235558765592952c26b58205103244a578602022801041565a0a4855a539718cb5 (by decide) (by decide +kernel))))))
          (covers_join
            (covers_join
              (covers_join
                (checkedLeaf 467704896 256 0x9585224b655535503a83b1083174473839636376ab17585552da6504a58b22726238504333a616ba69709751572354642a5057530265586535021e148e71665882475b9526006254e235646139209b4404419553841a68912886ea6514334061272495524944a42250541475ab4aab53a1486908595276aaa12524355174294e (by decide) (by decide +kernel))
                (covers_join
                  (checkedLeaf 469802048 256 0xba73521b233b4244c9643902a76b4340334467c5630553580496ab72646914398154036751476075da4548ba7a0a5b7674a229412a26c4520465923244a6354375bb3d26d424a5b0a9eb970005c28b666670b544c9377076479c5a11a2d122ad55637cd9395343a4363147d7d7265b3057b603733d7339650d93415833393115 (by decide) (by decide +kernel))
                  (checkedLeaf 471899200 256 0x27a652663a51b6433349662b00755108410a646666aa2d48414260396b04820772773643a35247a64122378763290394461a87648a61cc8a2cd3735b3153829046b153589a42b25633a1040057410e5a765a424a56156710a2b4c925a3533943143305482038a42aa4c4212da1445553579c7533552d860144e51564a4025865 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 473996352 256 0x27398906866635512b42301e0a6577323a507532846449cd90d73d63171754634553534347200ab944542322491363365985412267132304b2b4384553510450b3526246e2071453818a7552536aae1a4878914b343a06589b409713d205a620130107392b40a3603a014967267555c7da684d73875d358819456531291374c7 (by decide) (by decide +kernel))
                  (checkedLeaf 476093504 256 0x7288347439452274343d9a47850346846c0a262b2a4635963640a01780404c61a2263ca5426a3638701a9645a253a93374b404c58a775323585370c2b4a4087451363a6ba88a4491c4052a0c07073654853653a0a732a065ca7651a775485c2620274226c15c32a645258108e30353051575221a232969cab492426104465713 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 478190656 256 0x729430c55d97426463640a543113667243a7574636194824469595846353b64527d74153a1522133135057531924e4404d6252485c38ca6036a04256813b55343903935453db6896285456316984a97256056b8b2a1577462c180687457834637472379304d6a93b0011066425233204835454934a53d66551705816d5663744 (by decide) (by decide +kernel))
                  (checkedLeaf 480287808 256 0x456e65845a944553ac558565e76aa11a328540665573ba527e664a90329262083653d8b5a6a1b7b3443625ba1553a26676a7b4aa765798b657b131a3a87aa79703a5a8a6623542b37062cc7179153347a8071a06529a7786794a35862235a1a4a34689465697353434cb23214b43473a065408525484435522457895947aa3c5 (by decide) (by decide +kernel)))))
            (covers_join
              (covers_join
                (covers_join
                  (checkedLeaf 482384960 256 0xb44527466a3603120137526e9556546a12464794265b20546c39917205982a339b25723b028936513c4c065d1c13a362224b4463726d76948cb0513214b404a58455a96793a8da363a303352146259c35b16a54db4055a323b8319076a661b8a268a4202730480b2118667233608268b20b1786a74391550648683c405637b23 (by decide) (by decide +kernel))
                  (checkedLeaf 484482112 256 0x2db356792504609b827abb4668133221a143edb1827d404564d2278d3164a356739296395705225d5421c577314565d0a44239523629a1687243871412586740a586366552734a3f76443978544977555a3ab662764636254d3b43e59a2aea771a290824621973a521333346ab527a5544223b582a92528709a489585b997015 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 486579264 256 0x6322453d1671524a73528643254b205145b356b4ca78971b0980668573775925a662443a8192a632a3343328c84100443083124762035441766268a2a555a6715b076624a54ac918b936476267160163261534726211432046b2837744a367341b43124940a54529846a9476ca130136c2601a31a0a941b472b9573029472332 (by decide) (by decide +kernel))
                  (checkedLeaf 488676416 256 0x34775a7b63b5933443e6326542783624004546a481375483626a777161b754347210596b9022065d625a3c347302914c5977234d7078d5a780606a322a41a3b1630469a592aa83c67233364c662804a90613373b123632a45563111c4147257769249434352105a5145834866742b23b3424b6d44334580184366832682a3475 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 490773568 256 0xd2d8c2d647501a60aaa613a74471544c344234503c975432513a456377353c4245b7b3d68791a170665255034478135238c1bc21415259860712a385942773664d444b6d1363198a830a55606178d329123556899682153926a7a9a1655258c432a840a5a478235a0ca568105777d463457645474254f7934316d453b054b681 (by decide) (by decide +kernel))
                  (checkedLeaf 492870720 256 0x494645428321b2485ab5a334a5442627607d31856728866b9475260486641534576243430309b3b285b42a383182b13626926a145935a5926554412182554562368c593288073397b7a7a7512213228031354121523725416d7ccc92cd621445469272d9e34351d61863536a14a670264303d5a346487672137162503c523223 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 494967872 256 0x51ca48746536460cb601b695b2b30a2249b1a146a376b65a6836278368a2384338736aa164d1b83311c243577b73b0488237737131820a0bc5b31115ab27884425aa3d275ac53a2864b15a9506834500d46231a67b4656e74050d38303a187b7836881201a9068ba29783244844253546148d36ec2ba66874693138621225342 (by decide) (by decide +kernel))
                  (checkedLeaf 497065024 256 0x240a54c79c50137a832a45ca24a77a4078095b51634a5976845d0481665a8843544206d215e023428a503137007544a8a88872623204e737d464c9673c2a8823a42cc1b344655a4a369490a8467342b73b862a3825b542325486c22a3764206496192147b07319386277d327143a3520b25384261a208a70587b00c586b35733 (by decide) (by decide +kernel))))))))))

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem part1 : Covers 499162176 1000119360 :=
  (covers_join
    (covers_join
      (covers_join
        (covers_join
          (covers_join
            (covers_join
              (covers_join
                (checkedLeaf 499162176 256 0x77806548362c34167028c1747049ad375a3402267d57b32a64357ac4541314306a042b7827509a5440382a6249474384639658844548566612746a97b07b2475ba4762da89529876838424bbaad518a26660523390556291ea3a735185ab961cb20aa5382c33c60155556682947244953e085570d39532109d3331c49b48cb63 (by decide) (by decide +kernel))
                (covers_join
                  (checkedLeaf 501259328 256 0x4297ab2b24d8b5323b64443577a831494b8329444b3829240463826c085045e5079642245815b3425305c52b8989b8e66375603a39656b1430588165b934a682498d9a8875554296676645385321223176762044952199732a424b33a072552a469733856057778243119635858334630437743767ab3907640201786249c318 (by decide) (by decide +kernel))
                  (checkedLeaf 503356480 256 0x320769c333a9d2221932635841152478444432464022520ab4d7037d33cb3834554223762329c6a74b6b4d55c62493846263f246d5703051004781339725b06566317202c3339a4b1b4414b6960701381643680498206c2334570223c4478a64319050045183811954162a867798651454b3513b6713b03278b2954d83457813 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 505453632 256 0x555a7aa6d3aa1d0660230224487476433949b5a1564842a80ab7749226637323559876b77b7273498a379a2b2a874992d47a9625c5a46145a38c47996b003937d54a438982981720a102a5b34620556841d82627d4222ac94864a59a8577a7472322468124294e96723a7417671760633437c06a9952b0cb223b38330a5da459 (by decide) (by decide +kernel))
                  (checkedLeaf 507550784 256 0x535a50714197d712b3a4533c83802536517558a52a14163845461424a6ab905496396993165925ad6b1c16730a39922b4576a369023291a6625d27426677a625a548a5a4a60275abb66776a04352532972374356454c5193262a8881032a733858878164259519990430296eaaa5a6a606ba6265b25463c55ba77bc6aa550978 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 509647936 256 0x8ac3594807b800574a0a8358b90752278a13a134606329a541c8503253437519674161ba5a6935744235a6531bbb48a4228236287561977931593201393095556ed048867166472125365697da35c87d8bcb0533769075783365295511496a522a02e6dd70b3573553e52319a57abc6b77d4545a5289351176652d2e674b0676 (by decide) (by decide +kernel))
                  (checkedLeaf 511745088 256 0x38a9b79482526571237630d1266b1756d855673baa4430523419524aa51b724a619627f395012676856486531c6087444b4733a726a5187411350359a6853135565917a344154c7716a987452032b16354b85a3639a1952162672580a62b2b19543016458395262116b76b44a0413673a043c519736621297b15388a442c3531 (by decide) (by decide +kernel)))))
            (covers_join
              (covers_join
                (checkedLeaf 513842240 256 0x5c79465833575b32b046929243782d3956a5248467034356533aab5520c09875ac4639220c73d3260460b63249512865d0bb2909735857d35816586647406050aa368410b68356737718a452826200364733a043d81074544752c075b096a285836a413d5164151464a766d74aa114434546624247565c742c76940538884937 (by decide) (by decide +kernel))
                (covers_join
                  (checkedLeaf 515939392 256 0x7a64103111903b4275ab5791846088021367680753224081649545a162ba1a50649a363ca2801543523d6171d56473308552237a04272553985776a2b630685784d95d5067a336ec7d3944722a7aa31b1303462a4b3266432b97a2376741b657a644a8a07d4a9138853330a34873b689b93953761a21a23438a27926a52803c6 (by decide) (by decide +kernel))
                  (checkedLeaf 518036544 256 0x0dc2b040a742a381214362a236b216bb72704b15b2b4aa8a3644643a5a221557358120038b37650132b54b4448b6388a55e6b105631b574227b644757d7a5649a54a2b01d4648172b35356513372735147a7837c7385125355547413431a85585314146b857562b97352d902d2947114903a2822a6767b38a58a130770533349 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 520133696 256 0x7929829256800683572a81a4452780547296a650b26448205ca646998a88aa536a5594347ab7453801435249a42350153520522067883a52d704550678c64848d864c8a187654581ca1263095300529b317786c5882a60a573a744a883c8d3637614514582851447236442955171b23759318c46b9288524d04e534a48746435 (by decide) (by decide +kernel))
                  (checkedLeaf 522230848 256 0x432611396250956b361d244741c2a4321771373725b18332a433742853045712233774580bd316110103a46384266cd1ba12366158413a3e3749353401638332716504951545562640636cb73341615162d474345342576a624666728636830206984889681d3184b47305895ba11825c4329b687923328bd781b34681da037d (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 524328000 256 0xb83b646ca0850225bc614269664a634b5526752630802327127139a2d4545a69c3482011b6930143a940a3b85adb11459915761ac1a3258aa1536b25660891564422998c3b25367463c56a4442525d515696749a53343d696242d0107697345466786804828d54203515d68665d6a82b18754b958468618388a5b95514a65367 (by decide) (by decide +kernel))
                  (checkedLeaf 526425152 256 0x5c9a6a526786753184d82d64b49985a738b243a6540caa342645127054a78615015467a444202620e3882a1148485272052bb34b944153380675aa698a68a2ba6d924029a2142656947350d6b851ad5a82668318625376ab7626314889a01a4b842a0524a1326449a14435555dc516ba264789221854344844a3080d51922765 (by decide) (by decide +kernel))))))
          (covers_join
            (covers_join
              (covers_join
                (checkedLeaf 528522304 256 0x14a66859a333535a26277a5a58cb3507245bb23265ba6b3636725441a15149a400821048465487656b7703b4705662c133451c47063427b45a9a81a056a0946356854926d7a318586016dc422674442e18788dc262196d761470b052a2a19484460620880557753305634aa78821224633423d455a931769c55d75058631868c (by decide) (by decide +kernel))
                (covers_join
                  (checkedLeaf 530619456 256 0xa6343856086d6020649322c8284186b2296825344b530048849d3334543803353b447522332a1459086b4207874078667034054241c52395311a66a361542133829b0ca8754e91403b924620513395a23a765451323626563615aa439746a85442295297a4b89372663b58282553b59307106913c1c2ab42213898b425285d96 (by decide) (by decide +kernel))
                  (checkedLeaf 532716608 256 0x34a83ec174b5465d546824aa4c6064609195425c2aab5d73457467a6a153317d7787711d4599616923c5aa0792640744241a8243919c5147454323268a6345651886ca5817eaa5119131202246a75377932cb7a129132b3203447376406a38376b2915512d7953b53795d34511433963d7d513355050558234698008c30c2244 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 534813760 256 0x561c66a298a5b4a6861a7a76a56bdbe425763b52120762205b27716b8716d554386c0a353e301e2583338a391c35729e331434362d438346294892164450411dc77a3a0b38363a7514b468475317686d499737226dada0167614677a148cd85395797525063242547533419696239282a263a5a48324497637a3235aa4440d3a (by decide) (by decide +kernel))
                  (checkedLeaf 536910912 256 0x5c2492b3969172781615e5486287415a4da074125167a34da28084537443573171cab7a214551206632022a93b533d30364749466947b3388074453c74748864a30384472a6c8746334377353357d2a5c446566776665804497025a375817557224655a4babd28413154349b39878446a51720a1ab474d2235bac76715698541 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 539008064 256 0x6574828271b9544b24b07547b08522782b36088365b443843521ae8435826467331a746771a8a44033b48064518493762b9ed0372055d85a509324072d97571a086481a45944340684232742472162227b96504534a4667a437376a1b4687c3a626661a408649c6a50a33b94074a57567a751c95811056a233b5a785934199d8 (by decide) (by decide +kernel))
                  (checkedLeaf 541105216 256 0x0653a7783276a41974aa54576652728033350548680965999c233438b8a436736205413029503554936971c44b22351523247678585853d05576646bb7538434b175b7ba7717aa035775335a5b0a636071070574155622d367446a70954533347143563a8375b35748242703443292503a524818424243aa4532496471cb7632 (by decide) (by decide +kernel)))))
            (covers_join
              (covers_join
                (covers_join
                  (checkedLeaf 543202368 256 0x2c91a3468a5456bbe4307215948042348467233664d2134590282d243331059976235ad57583732273b4a455b4525b4d658c1b55327a29524697363532422395a55250a534198057718baaab396a2ba532b2386455a51a04a57a26307463e04387263226386a80a7754041b227147dccd5658aaa174964b44a45537610054369 (by decide) (by decide +kernel))
                  (checkedLeaf 545299520 256 0x1164255947bc4665756579b3b84381c1213483417d35401b0332d3586434b9446962a7423d7454141135b256f465565273691244b4665926071555594aa49b66741723a6327b032254f75a55385a7938ad301825152134694387a4516c92674ad233365d4b48a0274357526992aa5753338547ad485afd4a23950530144b4caa (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 547396672 256 0x6362063c0476534ca643873422a16214327581263703bda72c67646965635586cd44a6414a138675cbc563856154cc0324245b8667a3282982aaa2a20414da1a8b7b23c54031470a843686240823ac93426215574915a244257476959254aa452856545a76731b63324b78123336a8134053a86087b2657448c49881235392a4 (by decide) (by decide +kernel))
                  (checkedLeaf 549493824 256 0x0763a81ab647db442316136271264988647672b666515772aa76444441319955a3748c055d672947787266a521a7114a4cd52d5945154647552861347326412495274333cc53c6481d813ed1332b89a446443446a646a55823636037086965373288693a036463872137860254982a03a76292422ca33034263432653935773b (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 551590976 256 0x48917b3a321155352115d431a42ab05875d505d739a252c465664bd14653091457343913b33a54028165d6c4c7435630455d5851293cc766624474b02443833845b3d14763a332755ba46624762236c5d424628a5480407487a7715116510106903b450977724e324523114a01726724a3743705137dc3639353b643997575b5 (by decide) (by decide +kernel))
                  (checkedLeaf 553688128 256 0x5427203aa156329169842547b16538052640846463635445c0554867923a638415432532654772a036592006728b5ed1162935a3145811244aa243655a05123425247a6999dab29605454c65c86f822294358aa227b7520152865324234183b738058343712837532512a5b36338315194449b53b6399c705944329c13b25432 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 555785280 256 0x5835b283055451830722284364927927480b6b8a6845d18242d7b530bd67235aa364c78737550665618576387d5897440d5205b6984674154335aa3e04c241980752656143856955a714b68664331a580447642302463e8489a4232247752f4157547a980a424a34a3b4bba623a37323401271cc405523491889a72526408796 (by decide) (by decide +kernel))
                  (checkedLeaf 557882432 256 0x75d665c3c3aa2a526c031a513346b572713543454780225aa079467a43b53a133875046a86a6c972a393a467663c7623262413784d6762645a726caa3a107a214aba1706c646430c1284723b64a503523a84c5a50771454d0a34256243925a042abb38254287c5792d092b26db461842c3042b03622b58ab89b1693916aa3a35 (by decide) (by decide +kernel)))))))
        (covers_join
          (covers_join
            (covers_join
              (covers_join
                (checkedLeaf 559979584 256 0x7e652370065349413722311621b4372c724b7432521c1633442693829458ac5864a6085a5699183a736704674c13a6a868b75664a64488b15394883273ad6d3655436133c616754a725a71a7d55d8334038a696d01189217715119c836aa3075345eb4674312379458a93233741a2170553857a565a6c4a90423bd15c2334502 (by decide) (by decide +kernel))
                (covers_join
                  (checkedLeaf 562076736 256 0x26638272431bb489442b1665a7205417531365c401551813624923096281690624429053c664657e7393033469295479034833334b5a7263522b4a64a751512788e7b75635168447a3454426b4433014a3556654379c214254810b543431648b25a408b82b42c8a26463735268488422557831a4992525d3641222783381847b (by decide) (by decide +kernel))
                  (checkedLeaf 564173888 256 0x5237226777766855629827aa52a905a5123c642d73d46a6806c05b6055e48681601635bb3674534729a0504145559b1753165697a8a0364c15033b68dd2665d230a8762d14682365044a43b61c7646b490ed14a255558853694644696123050a64228522665a38741306785e205917919a2635a45d2ba7a191552633149a57c4 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 566271040 256 0x02b9193742782346a44b47b31694430b43a37255400970700413b320381a8a33043944a199a272ab49c6b55322554372539b91514716136a72053522aa4a7452226ba785693653555c936748a44811b010541c40445583a173ba43432724226ad5a13a7552776362657273473a5142692423b7f6713354357966738366412357 (by decide) (by decide +kernel))
                  (checkedLeaf 568368192 256 0x15365328aa173136274574564416ab461d05a355234106749555151bb5bac3b2222328156a5485137759a5502a474a7740336754d4635a27a680374421069993162ba4281516b07458ade45563565121a7b66209b6437357375db13056626b45576495a26a468987446a3973c660314b10a6a486656a6154a24b3a4087871762 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 570465344 256 0x25542a34741b1369021675a5678586596648d91726e268624884765468164712694354a75ba5436717408b544a33316441356021965712aaba538e20492788665736385613232016546012459756914724324aa366a050971321216128eb1a427493394aa257333dc03486ca470a253486a5a933904bab849e63b574a5335166 (by decide) (by decide +kernel))
                  (checkedLeaf 572562496 256 0x3a5305514231845740432a92a55775571651665ab5612a8b7b7a4582334d37154401397c320a87856545443b2247710767a5664a35932162368828aa8978111226558b423a7674a4504257334532260da1421950a985c4542236720c05065b2521293119575650293740589087999518ab35a7a841646971579636349eba31a8 (by decide) (by decide +kernel)))))
            (covers_join
              (covers_join
                (covers_join
                  (checkedLeaf 574659648 256 0x32b6133b140a614d1a54a557533454574530341934b4610a958605b714814630c48426aa5769764b073156306214735264c5a5291c18323244435605a5887761a74ab616695284b313a668c8243664a48132b56449423a4492a624804c06352b8206322905212545079a784644a8543297520251811277673265a5433c26484c (by decide) (by decide +kernel))
                  (checkedLeaf 576756800 256 0x415433046434272b6575235aa5862234452233843254ea87a65147553064269a5094576946730657c49375a38c65623674222328c5a841240114460ac6434583a48a318b45c61c37322dd24255ba5553345c5232372b98a79505d3732c4488934775688a89350619a72628412dba00a278527baa1201e4a0ac3a8c9461354067 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 578853952 256 0x5a734396295697747bcbb536533676863715389a27958a5aab962a44804a5c3d0512a5624c2267366313466546502b84369bc4845ba47a37227a74a62a65236b80452a443a6835835744284410a0a44074896a55cdd683a8723a31272a532a58a425322a22172341d480160a8a724a56a2533a356a0d26554a4336a32a224101 (by decide) (by decide +kernel))
                  (checkedLeaf 580951104 256 0x764084394551313a6a87346a763349347d10885563ac04661e2a77b2646b405a2594c32924277566133335463778824a6785055c6559e235733046a8262bb87582294966c55543473aacb59444d9d89723b357728627366326a9875a0348e32a0a03a7ca4717245536057782763e245e448926a00652a744a618925750b96755 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 583048256 256 0xa5668626466831552a27ba36740845e50b4326172a837c23c271465866281d9c324e32c8ae37c5c3635843a7792203615649540324489652794bb1d43ba360320a3a2288646336b16466852346683363b037345bb851a06d40161c34249725240573782551b5208249280481678885703336650245a54b5bd336144913880463 (by decide) (by decide +kernel))
                  (checkedLeaf 585145408 256 0x3a5a731361645192a5374c32568335c3733432c5273a7898392440b53553a52335b644b131417a942817083990c477102db95aa223674432bd96a544466b48895460c4ba55b3755c4a27a4683475921661762e816a13738786282a35b5746244471262726b37234b372392931473b820c34542a8220813762783331234464388 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 587242560 256 0x643a6ab7842254a545743b9d4231833964848810e8ae412a4336494869372a382623217951c0522f02da52824019235790323a3440164a953727a540442843664a5a488b65330316c051379992e535193752d3b6d5a5a0528a53143492a576371554580ac72404a8334c7327176426662484b3d27b7706422133a27751666990 (by decide) (by decide +kernel))
                  (checkedLeaf 589339712 256 0x464087f12902652266767c794346aa40472470903282320c530533436123b33a43d453300848937092346547005419aaa740043470a27656146d7708492a516132b2744638662220ac221b72b3242d185386a4c7d1026446048653b53826878ca716a85544b358b7aa35133d034467723382b0184a12674c240110a021b3364d (by decide) (by decide +kernel))))))
          (covers_join
            (covers_join
              (covers_join
                (checkedLeaf 591436864 256 0x248551368d4140896105535353427a3df82777243a933975232085d58640a2886a8732655974b42286631518323b36cda5b7704ae44a498b159b6662b147842431d38339a5556133ea116124517594260559196626967d1538c646b85026dda6b15530773e7121a262aa38547827615594275462465476983537a23564446054 (by decide) (by decide +kernel))
                (covers_join
                  (checkedLeaf 593534016 256 0x509346953bc342c74a747a1b152462347a5444841393251844855d05ca284a9778459686ce636582a6158984c45239a3494933b64724c4752b38421473b5c4444a913223dd80656daa07bc0a5754398133245361342236264a100365d51537a554897a2a1b1258b1520467248352562a24234054a1074531dac5816335763680 (by decide) (by decide +kernel))
                  (checkedLeaf 595631168 256 0x6317d437a84208868098213c9010208397b027a265024640366c63244854547181548468434b46a50a58834297601599584d18146608d95aa7b743c78986284c2683b96743612680473a42303757a65c0551a6741a4544b68a256e68262b86a8a706a651d882956a77a985154a7aa34585649e14372355a36c73312544535964 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 597728320 256 0x54853a7463834614878213a45c45163a9a918a79365254ba896b1554f3022364a0853a627c8a5997553b6b5a29816411b3422aa125da65a30548c47850a2867152442566c5502653618876867255273267b606118a3c0ca865297927d28a511374639271b619424ab64481a62461713d55363b585444e3001a742686c3678503 (by decide) (by decide +kernel))
                  (checkedLeaf 599825472 256 0x1c838592cb6a0a62a126899786366162437467795360c87ac374077550ba4038aac55743870c430a9d68ba854c6404396685440a8639739425a645884b968776566b82531f57981c676844208aae279732993412a31252bb66b545052a81086e76341758833b1544521078c0a473242512b6210869541a774c98883553d31537 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 601922624 256 0x3ac948475b0524824a47996436594844506364a32b224644cb526583d7a33742786354b321871a6454715470db4265474302a5432b839333a3a454053694a57a92526339711c371124a2476a3754073634971364d230167050494241143c058437421030347522725a93c21337b3606311cb66a233827967923730b6a66d6260 (by decide) (by decide +kernel))
                  (checkedLeaf 604019776 256 0x46345583052476a6010e6059578347676139d2833463894738c144283906324476560271a1da32d22a2a46723200a463425365a96414430305162032214306a078395384ab4b086849c72a91dd5684778023744369319468467536441169849581a8322783498ba3a45170a2aa73723957baa49324547b46428a43c954492358 (by decide) (by decide +kernel)))))
            (covers_join
              (covers_join
                (covers_join
                  (checkedLeaf 606116928 256 0x39894c2662b5986c2329504247c2198861756242494b152c39b5727995a31561598a381276652b208094481b432a2910663433164a65a25686d283943367b98470250780d6637a72446807a51575484435c07557414364265752ac743450424a261560124b94d652821742445655403549572451b5992c9778156c88e8368333 (by decide) (by decide +kernel))
                  (checkedLeaf 608214080 256 0x36045c97b5c12410664612394b60845a43bd4830a5147072256465c24343333223a45241231a6cb501576052724652a8d6592889551857192366a772ad8547413365064c6419646264445209815259928ac6e335d25534853985902cd95656425ab8548a01db6294435612685425a785aa7029a37c92a29764351478338396b9 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 610311232 256 0x754437342a85a896a4b424445742a0b6973053b192a962287cd269183b6862178563611088d4da4623592a438c302ca55ab873a20458728929148a55757275902a445a11364b564b8426091b6820287911a4055b4a2445725d4723963336770aa311918859555a7a98688024852d4b602a1b82147450322a2d03307426cb716a (by decide) (by decide +kernel))
                  (checkedLeaf 612408384 256 0x63409aa3aa4a236254c8416223a6042569a53aa73a534560a7ac5734299e33605c92aa934a3bba2110525a3065354aa478815aad51846154ca048023d7a97568b744aaa56283561647654b20cda249815958b13b2415553524541954716a53545a43183c3a18c56b78144762a4170a28243b59b3d09a23855854376b04a22b18 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 614505536 256 0x001441732a911674302852578208a27a63572c318236a5b74555a2054361b8397385909273544b533a604434493953381151a75544445a2649133013412571a48305ab93346d544a40771247605739ab983ca34850336aa7687b6595b2420b6053651915362220835175457049c34d85d0021281b3263868478373935cc56253 (by decide) (by decide +kernel))
                  (checkedLeaf 616602688 256 0x5418556049561835750041350d3038b3753c231a2168ac438754606557b31a972416024880732153d733783205a84593450439284377852524351db83731a5339a1a73268a997b7924895a5a5a583438daa33090357694b701027536b4a944587a9bd4656407249424b229b3b3921525d5073911748251555555b7b516813537 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 618699840 256 0x4d28719b607124572710047c22a6234378206529068d6b2a6437419873e23476d8a7c4b622ccc635a65945138792c0227377465933033b6a4a3488673c4b66723a4bc5ac67727354b0b458a55c85c604c166b01559a3214244537373ce422151500856293767422141552a1549760287645433b22d6734487963490313841a83 (by decide) (by decide +kernel))
                  (checkedLeaf 620796992 256 0x4633434994b0a4483673286a5555512236481aa8670b524b52a55500ab831573c327646226167227737632104b1433447255b4847a4539415522c46540a245388bc0c27d5b0c68d72216ac7c2391bb6451159a24a46038a567450a5a11b853211809d196617312cc5a6943579a39741394396576085c60557458710552925665 (by decide) (by decide +kernel))))))))
      (covers_join
        (covers_join
          (covers_join
            (covers_join
              (covers_join
                (checkedLeaf 622894144 256 0x10362c8247835b76536adb705903361370735c4ed332707c43234be34645c18d85c6691b0747886d69c58a68b35d3625431b6700233429a83a5aa90944755143a9865a96634c683a5481c7730516316b6757c0498a0636aa5425352a2704536a3273b563c55266548a88b80723cc53247634446516465248349825b2eb6183a6 (by decide) (by decide +kernel))
                (covers_join
                  (checkedLeaf 624991296 256 0x25329351642a7243321612316a94778dc0436a722068375a56b805957034b524145111523401a2b709572453901667645622065521c326b44337315cd3664965480669724203514724892534243894040a124333a8619766055794a8139598218385138d7435924666a6a359166a47380883226255aa0242703514a4a3386ca3 (by decide) (by decide +kernel))
                  (checkedLeaf 627088448 256 0x747a21aa15a77953248235617369188925357786590873629779d86593686c5d7731a5c89c48554678b483576853241344167a6719314a357575562443437b778053095261648870a56b836061333214186537534a67c6b8012993536341c1145a60b36718389537b27566b0d9ad554540b654b75064b7954614774223875971 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 629185600 256 0x784416386a260146503481535a22095a060d1a5297136326374a486190a581164142a2364c1571547a310c3abac650795a30d7559394943a54c316462515946d382a1550215761405015225512b3a757671553b17283ab593975a4aa64736439630ac7520d67545aa836302e9645735160584a81063211227232a4715847664a (by decide) (by decide +kernel))
                  (checkedLeaf 631282752 256 0x624042a09a135a6a8a58a836761854284c2b371604a6a46559438326e3843454443533b7727a575a7a30534894753d526888856132619233785855ac5a9b739a6623a4635082ba23886a7b75519225381a2267897482612533322a242754793cab0a496691d1a43342d1a166a92b293a902524326657b365582d082bda455853 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 633379904 256 0x90a475441549045715647338ac0541755071238914845464834234255126032528d64852978a394356469342147333037509643a562daa2574b554b6d25858607224c05842101150d58262590464736187465526632c644455872164332526664a3a054a24a9ecb802481937d0080525286733b849323a8d05621d613c027a47 (by decide) (by decide +kernel))
                  (checkedLeaf 635477056 256 0xa5d66211385665a16143656627258661a430360163a4b3752193a982694351684936816529356301626366b334554839752d833a57c986232433327a356006252a77634115285b454813b473405522c6935654442a7794883132a328b3534e851556a28a84a6871524b55452696452093237151551441f4a50055791c5224587 (by decide) (by decide +kernel)))))
            (covers_join
              (covers_join
                (covers_join
                  (checkedLeaf 637574208 256 0x6cab52738874655548b41882393d9a5233479b874d9797b496c382a733aaa53666d55147d6cda2833a62a5535c10536a38074807947b6955545b6a63251ac244446161ad595b6846849c69076448119a444a632539159256667422025145581034aa476a1889752352482a102471520373133b418a264b247d53491312084434 (by decide) (by decide +kernel))
                  (checkedLeaf 639671360 256 0xcd32276b76a805257a669b23575426056656b05682a5c214531142634c24a3406ab415c9d77475408d26615363c768a584c16460ca63922a83603a8b4466533429a013620a525a377b52216842978987694202aac53423862b64a733d463841251593413784601275c091666c7656569721ae650870b042b9b82362a23342952 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 641768512 256 0x678a1423612742266723a226532471752707b49442390316a53365332ab893362457371605b3445632b92356a0875ab5581c968346382a4339497655434913854529a0562657648440a4129306976187894428a6a86495b2795613a068335147e376a7329e83914707885676885a65caa6362cb1433282a455163a468660569c (by decide) (by decide +kernel))
                  (checkedLeaf 643865664 256 0x353723a5570486427b02da53e6c05c6a9636a7a8d888184959a485a44b43434931c141655700510065617451564628f444a2b497b5aa42663223b0037552492a133285223149632826c54bc31576336526045d96254b1364937174a9220559218c78274a486c683c8960262741620563638042b720145a848773762573038156 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 645962816 256 0xb2656ab467b5c8341a657d9342091634c007aa38894b5547574aa476c4537444512664742965508764312c4621374127ac632562b56864b526452c84479354204c371253336c6bc32538335b5925046263a526826e3a65661fac551a55848a50a2b761777d575ae063083542aa264a6430a43777795259a485376201a606a526 (by decide) (by decide +kernel))
                  (checkedLeaf 648059968 256 0x3815255365a24944d3253881254773b52a3331539593b61096c567b532da972024495647a95a29a48d3038aba622a88238b747d7434624529c63a48bc3533409952346833976095277cd914392a45028422ba6a593c8eb2a46506458c3552942323682ab667182351261333628423330848435740b45a0254612441b1b144b63 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 650157120 256 0x3252735e131a66397357877d55c030ae36a1783944a6247540244a0a536453305a1446360242493aa573b95940737049166719142a1357b16105a5751027429232640057a08a4a7aa48314269367b7a62a03615a04e046713866177333d7072858d8051ca998d926740969499a87566d23a65843643225c1ca3a54077848701a (by decide) (by decide +kernel))
                  (checkedLeaf 652254272 256 0x504f38b1395234a530c39355c5b47305674866a424a4712a1431661563533836b71353735b25656777a2a090235453343563278dbd2a5a095b7c1b40871351b2490448a38233594269b4455424d23a24715b321428e1c67364a481a44a4a349379d6462174447757d44b914307763814f32a2a3326a66446332139222157b454 (by decide) (by decide +kernel))))))
          (covers_join
            (covers_join
              (covers_join
                (checkedLeaf 654351424 256 0x3a28a555641318423709a69a1613045637454c434816632329320bb694517a66c075033344f43016437695c2d5755b71d154b22a53b986495a1411c8595329556208a429b13614a5c2b0867a53143b52933161931247561355936c651476ba6134b7d28b152759765323703299285525a3633c6129c465b56036a4523ac39453 (by decide) (by decide +kernel))
                (covers_join
                  (checkedLeaf 656448576 256 0x3a28014510d6524465ab0a57f1483193325810a76a2603a430a9d653726690539a590d40403b8064664567d274524699a2525d915170b5ad677553784471305625324c23c580c4b88b3670674a066a1583016771bc66745430a40a15083a2445504c32341a3528a3a61a96810a1578b409c32076049248827304bb5071a45429 (by decide) (by decide +kernel))
                  (checkedLeaf 658545728 256 0x633a638d444b0465097b766815437695b3169c49e37a3950dac33712380446792376b93479265336615474353074d417549484e65305794cb1a602e36b2e6c456a3864a121661da475a7a37a903222132d623440294262c76744671c42443976350c97833245a363d4d47a04203748337985c96ac6a56a073c671818784e8d29 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 660642880 256 0x6544810a0548151535982504725134a5a5234a9a98662274de1b5135d7836346553ba254632084414ca33091b0461bdc4836c64ab652312739d157421b15c2585449775421a371473623d3173ae06464729648545a4002d14969853aa47523911395395402da542a0168908676ba35633567014124a349548428398335ae1524 (by decide) (by decide +kernel))
                  (checkedLeaf 662740032 256 0x64535c420cb605a426861656742689413416a76050a13a702660a96234d248a6320426286141bb44577b764c48b7116166a1575407a65830242b847567d2772a50533754a0c84125455b8492555150586139c936805660569d869a7372274928a136a4a1528b8374a316114975671280641c365328635376088474e6130573b6 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 664837184 256 0x676543e5a35861845a15a53380105546655b125c9447373209da68258524ca834688894491a62972a279b330641538264b0176044104387646934118258284a42c376720b73133666bcb2980b6ce420151342758145765238364d839184783d32527443266863661085239401d743763179663b6322061941a281b583b7623a4 (by decide) (by decide +kernel))
                  (checkedLeaf 666934336 256 0xb86039415564324805b5274b720634c083454121642477536b2e1a767554785c0517308152948250472279475aa7431489222aa76951334446226393a236746a0aa897a5046d71067345a4333d99304b3a42472b5640472504553357a449a37a327a86b4288e29e455aa374027548009449762837a243248121b542374530a24 (by decide) (by decide +kernel)))))
            (covers_join
              (covers_join
                (covers_join
                  (checkedLeaf 669031488 256 0xab663001aaa223255a81ab99475b6d63a44373aa19a2a8555414555663a821010579c3348a61603022721b6525582454a4643ac64c2553747772cd9308d8200824a40222b421104676445d6818e25508143686a433d644a456c79068769764b7280503985421969a036a318a23451147154193a848067323308841ca74175752 (by decide) (by decide +kernel))
                  (checkedLeaf 671128640 256 0x32460660667e9680975346014447e42697cb8154b44439604366b22611354559376525ca7335498d777556d24258590135a2435469772c64975288142a67b824225200c14519d7837b3598e817a4b7435723c0438d53833286352b804a4244a7444358c77545533132984506639924a714725a56348602186a705a393b747b65 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 673225792 256 0x7bb214173833a8744322d4c3d311124c24c0559b6a5428d651b133810877572c43155384662b335b434676a745d3374321533714a065c6d43664aa662237a32259c5ba1b463c14b51d9029b377935114a36a363553223858a541764ac658793274333057449662980791c22a3263b532283e09054aa54b8782a534548575800c (by decide) (by decide +kernel))
                  (checkedLeaf 675322944 256 0x224d1487596a425c716355dd37b305272a4276c27614c7aa01103371143abb45c5517904abe3a44c853b21346e48da133c6025baa7b166594b39c6a52222c8974b75265192164bb82287a3a8b9a937f080779077e597342107384764502631c46a4a4be445764745338a13818c0a6b231779985676b66832255c918276056a04 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 677420096 256 0x267431a63995287423542327a267684438087030524923174c6852773243c4754641326406736476d4834265568052582a45132426a758297431653472bb1132652a68108a16b2261469a726c5426433615545413023003a90d4860997462c5ad7459322a443556d6374271486d99545b534b558555483553144785938945bab (by decide) (by decide +kernel))
                  (checkedLeaf 679517248 256 0x28a455474a85b343443b595b8343243853d7206a4b10aa4278a3412525a253900925234b304555403529334b623575442756c44987584d9529a496534113755c66280223763c32518a5640484a55345d9a796243d6357c25452680838528771888896520a34754164886b355233263aa444d7643356633b4334529281759818d (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 681614400 256 0x477a3198830345803345762a572b5621184a256146b596c340648053c777033a4b226661314504f531d1262401704157a1c4177355a27550b1934a738b3523433756508684316aa6ca779533803546768d74da2475606829047436421467f3521ba8647624646350b6a12a451417453ca424815214234380a332767465317551 (by decide) (by decide +kernel))
                  (checkedLeaf 683711552 256 0x5357ab881537614423d56766a4344265a43577c66212365294846d91b43120987a2d2316276054a4032162227620271b4b742b85c369723a6235545a51b36c15b4509525c576b854952a4cd383765a9a5b7c15693425a038a448a300b323561978198731332820b04ca04139276271224232343596940766a561814343803420 (by decide) (by decide +kernel)))))))
        (covers_join
          (covers_join
            (covers_join
              (covers_join
                (checkedLeaf 685808704 256 0xa950524b45335074873473953405a78046543be506a9a335647671760857639ac8664190842a16357264499396457182401a87a619353461244d6364d233c5625823a7a5d83aacdb583756b3ac5222d5b74c4b6a4211745745496565458b4048ad466b3a98a6b6d7463127520a0d4569902a57625a692ae262b52b8634396764 (by decide) (by decide +kernel))
                (covers_join
                  (checkedLeaf 687905856 256 0x606b164c172324a1557037422267b9a813a2980556133770a6788662ae3537335a8a665d31872328365853162c1c3477036a6335856e4661a53c569183867444043b46451066145a0182b6366436d0735d543347456b944767a4569825f33ac65033624a26258422ab64197ac5157a61448a21a0b4a2938b5865c83118364582 (by decide) (by decide +kernel))
                  (checkedLeaf 690003008 256 0x473526233257b762524462385423636133834a4a3b4064684441643e31b45b7360106ca442a34a3c6740604c23e9a73135e195371369264287a565070502a1135674455a65b9a8446aa486c046662a79592a0934705934441a59d5ab565a53d75a628f456a3246854a952462ac7ba69887ec3e47765a275269326d7ba543c268 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 692100160 256 0x4a3084210c395658757c412653152755c2433e53823a47a366b64329024d5635328a36a8114a2668d58629863858118533763a146623a505824a4645a148572732371504039582450778bac6243386a00c3378720344988d714612b12c223777a4d685358b036575ca75757486443a827a845222440982a1b50a26566077938b (by decide) (by decide +kernel))
                  (checkedLeaf 694197312 256 0x523538d333b57484240061603a5846a03b5549a6517a24382a31463358a53b9145377244da76332aa9b2965872847524a4341299818563b74a96a39e1245549493b2680174676a5bf636694b924ad45bb5419789a2556254d4bab74c3212343f3483a53577c4987201331516252062457a4534498a4a3969121b63027653a7b5 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 696294464 256 0x438b2652710bb32a544042633a318c2b4516181499fb8a544260a34b127694b9337ac3b6b3b4773aa24b2417da7715604396a4621c9caa45537314973c15855426466c366742044b0220446e11a947e2101956245454232913b12632c8b743882702339873d4524a4721a8c395da477c5831603a3a24918a908dd54a14724b67 (by decide) (by decide +kernel))
                  (checkedLeaf 698391616 256 0x19903092d354004ba3cb07535743615356a283e24a86a96595962b0ca4318313726893a1a233a225db50a85b038243b64d14633443916cba208258023b78512206a606643437054768429323672877173687b7348242785a81353a63d35874a62639487655b05346c529262844545643126657086a6961b515b8216b63343515 (by decide) (by decide +kernel)))))
            (covers_join
              (covers_join
                (covers_join
                  (checkedLeaf 700488768 256 0x344814d52496d2a2a597624095277c346863aa38228b379629a3043747563431371237222a0114a3a43d35596235532a33413703a62723d136436b6572558a7554d249a8ad40577636562baaa514c03a1b353162304d697a759473b791082b5609469281802128609d3b5214575995420300726827a73a774656764b2472c115 (by decide) (by decide +kernel))
                  (checkedLeaf 702585920 256 0xa26100549303535652765202370651ba625859495332302c456a128642a50732262460c672553127172455546a6b248057914731716e947973514061527a35a78659554050cea73841a7a912a7172133116316122956c64c3a471d3827a275348e446a42da5637a037d50956446554422d2c55620a663939515193a54a4a9773 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 704683072 256 0x835724d3544269137a37333a8a34e784834642444c1b4a39755a22334744b5560a9610938a1bd8337985740355749a7026764496d45737b6454d22656283070116b798e8056554382335a245aaa847706141b1633465a1b294bb54498c7631644365a202c5073d16b524a87a8353c54a278e60673464b880530547a526429634 (by decide) (by decide +kernel))
                  (checkedLeaf 706780224 256 0xb5264b798233185413764868221381a9a2515407263677a02528a3d07307304db1c55a0326d68234425545421526551112058705b65a5817a67a583a3c48c616354864a0055b6254472a6ab5a6804588ebc2973034202623b74d3347322aea3b7670394323473c7383356a57634225735343b36322125147da87745657481161 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 708877376 256 0xa553936734a10c93a12c4826230904135469e4d053603868485455761a37b1131417c09275d53503d9439264332c2a66b1462316841917b33aa054343359155c886762b5106096a51b8076cb78b475144144646361420a706375868698ac319c94642472262b26a6665a2a2315798374a44643999432c8bb6952531473815644 (by decide) (by decide +kernel))
                  (checkedLeaf 710974528 256 0x7725334627535a4d9929716a35503a15165846442a2568a172329008880602c1608a41343d43a12684a24a36a4470c5297442aa4544510424057037b45540441d243d2aa7352d3c052bda8b4826205b8b533237b1a81344aa54553cb53359119514692762631a2064a31b359b5312a37629e834b48ac20a44a3626c2664195a4 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 713071680 256 0x8263b037a179a50bd565c007533348b8a8722f72ab366a67323881706b06b742a4746074300542624583446405d844c8c3575656654a3bd3a4967b20cc2141c2556064bb27a6633a1063e797875a1a66537c729d8b447332c5e5fcb92ba26669a1b5401b773946921845b3b44844755533666d542973612514850a6225621581 (by decide) (by decide +kernel))
                  (checkedLeaf 715168832 256 0x345b317ac7a71386510a7384d853287157251695885475161413ba1541794ab68b04ac83927925794332641478a5530a374c3b980a163a02974329a88ac0633363364452704551427736094b1a767519c524c3553959c3751438442795c96253a0e38554775a37d51504d578d648223134462a40e07560a62a896a9a40d17a94 (by decide) (by decide +kernel))))))
          (covers_join
            (covers_join
              (covers_join
                (checkedLeaf 717265984 256 0xa1338942752bb54771334250858abd9174627493101d0a490165733632564190165139333b7143d5324881733491644569183631160226a023b7412b5841645283b5a43b486745d43303309255046c35a6634063482b8444d654535d6a3444685c45761868123298a51a035524a0b79757549a7b4139606943165548a3d05253 (by decide) (by decide +kernel))
                (covers_join
                  (checkedLeaf 719363136 256 0x424184554b8b1a3374a343316133775672ca6cb9635745b45aa65a458533934394244176ab5144a6363c6652aa6b1834bae6a5a0252366739321d2a15a03543cdb61782c8654315b884897681a181179b2260a4cb367674425103357887d724ab24494235185a253b8238440259424793a28c534740c8163b936104064b7b1f5 (by decide) (by decide +kernel))
                  (checkedLeaf 721460288 256 0x23658a244655339c9a334112a3fa3a0cab34463638113443919138221737168aaa8421a8906972562792603a6d79476323115976b9464c78351005343253371378396a4c717637497033b1a57c83798d3133126542275a734696804763a710703bd1a478a84c27430033b6c2a2237357620b65b16397139719b5639525754074 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 723557440 256 0x619a5279674ca132b612143a99c7a3b843611643aa23b10567562433a935037b0d411335355995631b36116632d2a5a5114b12a950393421020274415215476a646780263013627988a894a40364466254c42a77213a5343245542353488726415347474a62d58559b44483702c7606bb4842463364c53689a18524230012705 (by decide) (by decide +kernel))
                  (checkedLeaf 725654592 256 0x230035d76da548b85548a3b0793499aa466735b53418535100632b38669ab168812c6b6514b807b7128864784a34c45565409569291c95c033528b83253287715d61905354942bab34f43481a572796524543927b2a77778a641908db2bab147360883632274758144b45d183409a233527a14245c234463622853329229303d (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 727751744 256 0x236c825552549b76347ac6b6057ab51aa3655295736771748581414554471473002860ca044644b4265580420787a5a287635336395d278b524b66255531452353a1a541b602482d8897554484a843584595342272409481b544040a124b7623683a2542a0263727c7b8665ce403a9720473333522630ba23976a52547526c41 (by decide) (by decide +kernel))
                  (checkedLeaf 729848896 256 0x15232ba657c418654158073a122797e42443169c08464454462b844ba7e547142354234d5287695241758141592794b1783a074a652264884138955a4a7624316aaa6852842aa477123621c93d572325ba3052543622564b6ca2163c5b16572b266732485022146e34574385845a33a17239d5d35f140b49d6641615566500a1 (by decide) (by decide +kernel)))))
            (covers_join
              (covers_join
                (covers_join
                  (checkedLeaf 731946048 256 0x915681a27962a7aaa12437693623a3214490316138826b528195469311442931a991420a4311664f560415ba84724d4e363e432193556164328a7a13057a0126443782442563525045b6b81a586800ef955a329733141392660a059665448b715353308a6b7530c84472715368256a44c4482a23556592a13236a47753b76335 (by decide) (by decide +kernel))
                  (checkedLeaf 734043200 256 0x0a33e5a136a7ba639b15755361267125551a2357426122379c735254829263a7226578b765599272539392a87b47946b58a57778e2a8369566169293af24b2674256ab68998293656938a694576324340241904988351066391b5544650a4307763c066236635620d627a2655e015c160aa135a6c87853c757b05527c1656291 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 736140352 256 0x672523534654a34452a428484d79448a04324943432b612b6964519013420167869534171256406d9ba55b151a43ad76aaa525baa8175a38a452ba322046a03d536b3adbb643333505d95588463486588a26b130a6239a4c9a31a2248812d23013479175340a696616443554722a55543a328c8351156400665476862b43073a (by decide) (by decide +kernel))
                  (checkedLeaf 738237504 256 0x7a76c77633b188047cb26423309b715a45bc776515954785364681229366754499a6714d931443a6b554179c456b8529604ab7a808991a3824a2625a47375d76a8a447014074297213622ba1b7c4c358a27553268622458390531a076317bc06cf2692087b30521648872145329232437798426513a2337a76144c343875937a (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 740334656 256 0x224b565b548bd55622a0c6ab16a9770438b02d705a17842624525a21523b355476620619624106405f6931c877281707b113a4b1c2c368744506a2642c8a01573427227482656a323139365a3530a9909750656b5a252836a7a21d22604d426a304894bd663a3b083955408504136954b1566526433d6a4d7755340a6672c7b0 (by decide) (by decide +kernel))
                  (checkedLeaf 742431808 256 0x72733056294d281622962202d70526323398174b464428b8258334522d976988b601ab9478604d0949aa7c5bad4a5a7b218c358788195a897b53357d944711573a3470252454a3249178250791b215387323c683a3d7aa324876a28c7b05061aa4da385f255244a4b43683a69943759b6a495177374a3905b42b6133765b3230 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 744528960 256 0x4c724359a73b2321774a892695ac713517875331a815a3503b22456c77200082374151633a563289460341b61363c66327a9502d4a724332186b49d65d1792ba5467955341884200aa9787344474412da476227a5f31009b83b154474041249922328ab7135648560443883069c3673051663a0a758325948024230d79303622 (by decide) (by decide +kernel))
                  (checkedLeaf 746626112 256 0x50051e1bb848236a724434a5814153674842a3222055269a1658441bd53964a683304355106b6916064ab366035363243732099872343a77074076c305a307671aa3aaa940420996297265263b5a5a5679897a28461dd69a7da4d0496743566958272b037bc4438764531374c991c47356168b07b5cb846a9577332723a71312 (by decide) (by decide +kernel)))))))))
    (covers_join
      (covers_join
        (covers_join
          (covers_join
            (covers_join
              (covers_join
                (checkedLeaf 748723264 256 0x5a0aa522462a382a18aa7665883857a6a3535a804a4403477844302c2832d4976206c7205758b05856c50454409241b73157519952076296308922c3652ba4548047655a5438209e491202a4a92a038046963b57a695627200442a72a42554de090613ad8784943367568a6547d43b59462326603eba40a767ba163ab9163315 (by decide) (by decide +kernel))
                (covers_join
                  (checkedLeaf 750820416 256 0x44b5a36350731a7844b6601235365908927a5763671ab3a950207d3330c2266150273852b771407655b53476675a548725543b8aad62194c7353634509936646891653773a2a271655555373767421ba32505a2208b362420b6b9937543283465696350c133603345196d73d140113156423601da6034524b55842331202114b (by decide) (by decide +kernel))
                  (checkedLeaf 752917568 256 0x7362c35474a633225bb5533e42282a999572567da4a2b66662ca63494649a76a7576811367343b71341293404929404165a26943893d9393a372323ba742452a0a8c331172c44569b71a72c74463bdac72ab30115772dc0917d57c4b6638372a541304464325890a644254b57333b3775286844a34373a40e4235a35516334b4 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 755014720 256 0x57834939227786440306156842e356341434c713070428a43089136c83a51bb56a35236ba35b6574b61a1070c1252b75221aa4a82538770a223386822902883389647636381011b52a11081a23aa65421c275b88034b853a692a618d428135647815a6369b6044496694626b6b4486258a8476866b26942914946c1535749379 (by decide) (by decide +kernel))
                  (checkedLeaf 757111872 256 0x38c825850642d346c8c637b373435b68521391130a6a05622ca8743705338548154a37b681392a56237743827a534347986744038a7177c9a4394865769ba50747455a6264a42b2107634404682a1044b1724b5c7b6c484884b5441432131a6668a148a4ac16636556b9a4a4266598095493c5152831a3146a9a821313c24281 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 759209024 256 0x54601c7cb643505648531cb790207621a680a2842a223176c644699361614214c739a88484945556466282681b23224618725876b0656ca3658536845134f1857326762213a3824076293915a28b8a849110004442215225833373702376491154941b7880d381746937a64ab372ab6a8634c05c84728334432a30c3576b0223 (by decide) (by decide +kernel))
                  (checkedLeaf 761306176 256 0x815a052435747a94a500c2642da454244472203944a2c8365b83ea96015ad346a013ad823467a11394535444b06739a58512d5a19773a587458654a70ed19556ba33784879521293d55b033448395b9b041b7165220558b131a64d01401a54143092d5395659b7aa9a14555d6216747536545a2a721835293b9a463aa9c87399 (by decide) (by decide +kernel)))))
            (covers_join
              (covers_join
                (covers_join
                  (checkedLeaf 763403328 256 0xa237e446484b368474b4261a569357498e190670233477292a503b65a45462ba82354bb523374ac36a46756a810200531d33578c28877a3454d5573694541546a68b54c4ca261788155c56630096444465c32137743135535299aab404d29593715335369994a0428722570892724a380a6dd093251a4a43514a5058a166605b (by decide) (by decide +kernel))
                  (checkedLeaf 765500480 256 0xb352344503aa53132310b2765702a78a3053ba97a4a45645831631292a45c414975368d976aa405638345a6532795742214573351546103234264660a938ba847394318233159b449b5366921204326163a44b9553739c482b47ba0e57a0659661368cc566567baae114350a32b0142812c16b611a156186127a0446342b52b0 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 767597632 256 0x24a3697372371364c0a2c354ca3367bb84aa66353ad7a1c43735602c49665ae42c59d4484ac834a02a463b5515122493746204345798223b4a72c1ab703d83780520491775d4404862773861808343543528b8045b1438c107a164468b3484815582cb40276015220668d367455a4125164388496a375aa277545201232544c8 (by decide) (by decide +kernel))
                  (checkedLeaf 769694784 256 0x35a2a5827b685375e5c6125d13564873a1425833a5203527023a174600680a41b2b4d67a64b475132073358446bb3a76a15535973905d7343a3a46c1495817c841434232302512369a3602572628227411b266c507623359157b834723229a4977c419779342a40b95c712979447766153601c863538a037226489e8c0586945 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 771791936 256 0x53850392596214445113a923665037d2b040816133a0c50c975701676a242aa5845a31223d9342cd616352c48572055172978d9378a5c74677922554144a92856389822761d78250946622432c9832821a33589ba3c19934ad644835972464177a074932944a12d5424503668316471bc2459b8258e623542819835894454235 (by decide) (by decide +kernel))
                  (checkedLeaf 773889088 256 0x402a59533281747486b766a23aa9ba7743ba96b0072119139c8d423540521a022a53470459a669333b352825a193bb445543a19db311463330b292913252692184a1327635564417110464932315413354133648464150d3231c9c3d248b9a0d2726b784080968782466626725302577dc0594a82357e0772ba42845c72a448b (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 775986240 256 0x33b568484b1b01c73073213c54937236484c6d78746b9214726a1a4934b587384aa58a3557a9605164498782a884a53653839945bd448d5554807563a0431a6265a5a07a653846db54d428622284b4c8c33074312ad8a80413665c23a57aa6ccb63481621220500e6a554a537043636cc42801219999a26adc7345363307940b (by decide) (by decide +kernel))
                  (checkedLeaf 778083392 256 0x5066a7943aa243a9581365a92d18765474470ac422357232849266d743164056b9858b462768582477965b3479b188d633433862a456aa3578442a0500321bd5853534780289162955b72b9482b2333a2ba903655962b9534857413510556162495a9916130b69268a506663661273142a23007b20c01433741647c676551554 (by decide) (by decide +kernel))))))
          (covers_join
            (covers_join
              (covers_join
                (checkedLeaf 780180544 256 0x74347794a64d2a8d34075b834549273609c3932837d008a71ab684dd4610574b735962a34a318393b90144983d6934757c18c4b3690a563761a32580345427a3242bb287330a72081031346434376bb2c4421326413a8714262973438697938e46a60d6141a05886a128a1357a66a9696188521584a70076b288476913935320 (by decide) (by decide +kernel))
                (covers_join
                  (checkedLeaf 782277696 256 0x69225752321498128115a776344035a722841b4470b2d618a7a121467837943d64474211186167383a374552d540a61512a257410543eacab3461164954a7905b66937a4100234d455ba44b307842959b81276368257bb969336642a26a147b134384613e7a57c66a603558114588429428666536ca353904285535093023455 (by decide) (by decide +kernel))
                  (checkedLeaf 784374848 256 0x6d9986181681194d19432569ab0396276c35a2b48359580be1576412d9516a7559247499668275a159c3ca326257424357852c86a1494d67958249379875a6684c96537c46c8452511172a343a5821384c1d144a62bb53442455bc63120242265c7c002aa687a5376110247c87475c17502499a74aa0932601a6345a8481b214 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 786472000 256 0x42651c143566d6a171129353885d22256d8519436c034145534615335547734214a57377338132246267c19506964687c471024532567dc94755570a7e037b7090679a4ba470402b32b146400165c56b1897168c66342c6d34281040039376257a10bdb30100596592775435b24647900a8e545551a516a5f34335ac80e7861b (by decide) (by decide +kernel))
                  (checkedLeaf 788569152 256 0x3033125433b73619633736705a14149b249c83311a0634639244710b8074943a504905861602a2967044d63748ad373cb1972397110042244877b435a3336364095b53883d3b9413533a538338076a0873558353a6467b3464626b2b5741565437742445924918d1a652427418a638b39352aa1522079a1700a421a9433a4061 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 790666304 256 0x902823817581762a764364957019c4389365947b14a671768b60174545d239257a838a2a25a97561837c3c1427a0732a5324161258367a0155a51396a51254842b69234a27355704595a53ce324214857635589a344427c21365a2649b2302a24733b7963adb374565972558154cb06595224464e65375474c8877a25a292311 (by decide) (by decide +kernel))
                  (checkedLeaf 792763456 256 0x1625a77a758b822b5c24ac6b2aa7646133657b158664746a53a30c481b685504347499975c5a235545958154744586a33a528b55428aa214a904414a65a1111c6c57155a675637332a506636a43a32285a36a35d4058405759632e34ae4695aa033c2cc1351a5458394348292931938272660623d2456147a5208b363b7138a0 (by decide) (by decide +kernel)))))
            (covers_join
              (covers_join
                (covers_join
                  (checkedLeaf 794860608 256 0x37728a59543651236a63705259667055055c53857622836a16a41d69980326371b487313a929c7326667742067276445830457309b13a64430bd1a8421694653013323568a1302258a9533172117344a24243b51025a628662ab47065231be5c4962419a6845834867254582545838722445642054439a4334ac453a20253065 (by decide) (by decide +kernel))
                  (checkedLeaf 796957760 256 0xa31a6a65645933367853d45479b475668547332640cad3343052563b05315a3568573485a9531662836507538a447b2696b93608a6b0a71196c6377e365171c2c082b3434c4823599554b8216591879212835331a9312a0236a26c8a85265186253a393855a8140563b6a1477567a657b30b392877512454b353e6146ba36544 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 799054912 256 0x036671d22623343834044014250551228c294836916b66431a3543545a8a5bb214174965a1d52674126847a4732347956194a111567356b6a72b38449a2069253a9858a14995784576444413a16380676a226963032402a48303270dd734625731c46b1a251333c2bc789b4112a029147b342149bd707516342b82d456d8b489 (by decide) (by decide +kernel))
                  (checkedLeaf 801152064 256 0x8b526c05236727613989284535613472342a333131a94071e135c24326221687b36575284b14533b1897d481204a624a56293698e62c6623654b584244ca2d1882593a6c2ed238251384737647d4141a33334dc39a5c7468aa452842541a91a535613043805425723b2874c551b265b21ba8a016345755a7ca141ebd7437625b (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 803249216 256 0x96378716462a42277514947739086b38da246567552a6262a9118241760212636b695a066795c3717a5e09226a6539412714642a689707d3920834435312668a2253ca714667325a7c32543ab5335d53a2c4c20459905c4a706d35a612955ad07762b481455d6326c203145ba2951b31b1188a1661509425d73b216634985361 (by decide) (by decide +kernel))
                  (checkedLeaf 805346368 256 0x669b165a5656ab580c438287538d54038275037a89835113a3b024183652b30752d8233a017c92a5741b91554a23aa626d83a88d66425879244a7634e21a35854a16a73964a3835c42697544404117cd38318ba336d32329028732279852a5650c3165a334a87188240ba2694733ac1557591622344375738b440853756a9837 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 807443520 256 0x63a22680005866d875b1494a726128555a1a679548d10ab8a70747375b27554c83b330243937893244641c647a053a8a422651c9644a5836a53774a372585a8633a4d6563a3883b5824846023877922a6c8190128814aa2784b7a298b6352969a6472382759c875242b29574765544807896307a96060605aaa2243552884b51 (by decide) (by decide +kernel))
                  (checkedLeaf 809540672 256 0x20857193956455327a444715058738cb1465c454686d55012265028bd684433873341290dbb5c87520517d3a628a97157a3695a66350091911c64b2a545642a36405d4363ea9a3b27176a570791684639261d299564b062a44488613576b221442582110524433081ae3609869574449b444aaa828c64967d3902c9678078748 (by decide) (by decide +kernel)))))))
        (covers_join
          (covers_join
            (covers_join
              (covers_join
                (checkedLeaf 811637824 256 0x455b78861b6b863562927262553a9463971931ba99a2b65858ea2e516d97b6bb26b87372b7b65746444374c336994b3877274750755a25144b544b245b47a46026550232a254572296e4347c4348a4334845c25703185b56dcca8a350545311723a6e67074593a440539199a7410a4745442357328b4b43473b62d65445b9515 (by decide) (by decide +kernel))
                (covers_join
                  (checkedLeaf 813734976 256 0x2447244325407b5b3934c05468b45a082686a5bc6a9276c03445819615658268743ab5493008581b18024623b59c979052593923472622876d862426526491293c93523311243a708a3487523b345445b3361a4b286573805d631604634036284960542b316c52064169a6a79896657bc5352cd535b510377a43439836c10241 (by decide) (by decide +kernel))
                  (checkedLeaf 815832128 256 0xc35b43464a6635496a66415a21c97473964355208a23264256637316130a07a44b530884173612a348dc466394a3e315637554117421324a32784108d051a8378037472f570559122b4c766462bd6179d5336a765465515204c75c5c1223764ac6096b32624139d1329474960c31564a8593ea54561224459424346332395111 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 817929280 256 0x582515242b98824462a42912536286493418013515829623256ba3b65a49dc412e93121bb6052d3247869aa307a12268955b4b14925b631730b2a944137495d76a855c6302913012513723cd4275663497e53612a37d3062772632ad5672db6883a63337a92560e581732d254ca3785431a667404955649c52112424ba933676 (by decide) (by decide +kernel))
                  (checkedLeaf 820026432 256 0x123069a16a200644608a75516403196681a2b3440666365620314594a543a8972614837354585547724462437352358551a73720474b504351b27a53174702a386334362396260705554b370962b0b6c78634a7335b36ec1d218ac0418434683d8023b6d03434e2eba309347a86a29a85394283b45279564765a68249852eb42 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 822123584 256 0x357520849743aa6c8a454b5395a3464d53446825d645550450353302493a0c4c443b343377773a7451b15336da6780873a4bd114258060a96a3179504365221d0776213a43027172a7331a8135855767146209ba27a4a44a2888565955c0526544656496609b6a1a19885015796236717393d33c35c5940e87cb63133928996a (by decide) (by decide +kernel))
                  (checkedLeaf 824220736 256 0xd87ca466ab3b677a256479311166395a4710b44747cb752442b97a613959c32515d4b64027347112a9641c4545564310a5423b7700115653235a89a246eb632527131715273a9265655893906503a367673b173a757948b05324621356c3564c8042231156054a366747964564b9986727944338eb3722561054695734b20442 (by decide) (by decide +kernel)))))
            (covers_join
              (covers_join
                (covers_join
                  (checkedLeaf 826317888 256 0xcb1d5567221184566212292949243844458224352f12955b787a43161a524475dc8b619a31a772b753c4d5315b0427543d9452738a7493baba7150a465cd455131414b0c55d363666d1b320a5266a696b68535647711323aa6585544ab92a73a442375863756922585d62440109a3aa53c47028ca5646823d7a3748083d8b0e8 (by decide) (by decide +kernel))
                  (checkedLeaf 828415040 256 0x918053d55b94542090442335434623763b8538e6146329a5a0a8564be824042dc34c6333b5445b5104174a232a14a1056b5a5a5512a54532536350155628a835851131832cb623163710354a1a9186050b63a59243306492182a64786125e875816d941a404507838891266a8932821893a087504353964b90446099028374a4 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 830512192 256 0xd475d1181723668041a291d32b43572455397416162d321d1467372878ba336218783875b453742943d745cb453820dd66b724187470232863929116a974c3b57a17822a40577520551615378452aa45b40857604432570685081c2c77315aa6085666569279c3cb23833c8a335b56144330846115a24eb55242557031966603 (by decide) (by decide +kernel))
                  (checkedLeaf 832609344 256 0x81500a87b2178387760857a6ca0816038b773443a2315638586939953762666c766510338a543335755734329b67610485d186d0436a78a77475303b23abc757bb87434a7864d2137632a422c14658421636653025a2d57193a8735996e377c15a2225291a6624295aacdd744986a4b4099ba6d05677a3897440753418243565 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 834706496 256 0x21621275452b9a493145425973513c7835c312545592952b86a43748d8857229a2563335032c2624646587222b1a2114a72384c431139443206d5353576364855794762b75725a2651246531b0258666aad3337b3443a02323103364081297b52994931535752519456ab95b165a034b4c82a586b767a9465156045aa62c7086 (by decide) (by decide +kernel))
                  (checkedLeaf 836803648 256 0x38966155c37246a6621472963a224351ba0878bb2620664a3a71533805447a4683a3c1c588a4475b569845246303a773202a4a275d2a44a34a2543097a6041a4523bd7b2a335b554ad118251734234d954217500329065c2a058a04b5758d61245135514952241137921aa6916a6c231420d9483267615732396995084552a64 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 838900800 256 0x261b4da1411649c73055a93b8aa5b440a79185335d97333279b47606162b2639286c746a461272c525342948135245a345714a192368b73188872563372633c486243a25b329421a80723166a65464ce2b0144133476535672cc31ad8d29a8504a697781d99a47448c234a03846a37d5725737619241540284b58b465823b570 (by decide) (by decide +kernel))
                  (checkedLeaf 840997952 256 0x550286896443854a53256315487e35a53265434833362683b8635a34443290b688731755a6412a279d035037234248523659b3969000428165a3123264435c7454584a21536167432726044aa455a5c7048144d024f3673532b9a3a24537d5db95b254393243aa54a9625a7106250475633233470124356934bc8726277420c4 (by decide) (by decide +kernel))))))
          (covers_join
            (covers_join
              (covers_join
                (checkedLeaf 843095104 256 0x83544326798a576963136a4b563cb3a825234741625647276864cc24869c409bd504a92776415a1363c55551aa187b566024234154a12202543a44446451a6894356768536323a6687a5505052445704401b38b124d117c84498d4a642824504c534a4618221b35638566288a4ad96294780a5b321250a2802c4377558184dc5 (by decide) (by decide +kernel))
                (covers_join
                  (checkedLeaf 845192256 256 0x635a59aa4c69694a6303a73d71039431c6b3a051386685928a8a77496b729655446805022403364637561a6abc731345a47da750b344ad4c017b9547a0a2a90b3a5956236534265aa13c8362a3867a1c19092425c0055a9c9a47a14347a91861364b58d30a5134a6425396c15651636e684a5654367411096e0807543265a11a (by decide) (by decide +kernel))
                  (checkedLeaf 847289408 256 0x481b5038370544019ba5811163a895ab32175b24071c88104a631a3244137628b51371059636376a607563412ab4805963aa2686075763754b82381063a55a675ed9d52b32704330324062642b06176ab3753225364983b63bd19a799a1774594a41a4439215553a638b4461295a535a15124033211da447944473a598477441 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 849386560 256 0x063aa22604487524515453663d3400121358651718c39b3533822158483679673b46099526364d7584462d5658a376818157253467a9a2637332480296308882b4d563529866a874428204c40472a031896537c92932551a4a4924c35407a027764d1a299b0a61aa5806a6fc15a4087778243513817332b4784a814370426094 (by decide) (by decide +kernel))
                  (checkedLeaf 851483712 256 0x33746667284b5b1455a52952198155873549a1ab5565880eab118b681a185569081332a297440930b84a5b41c0495755a7236673c24213400a7570b548577db93424434a4a75951a1a60449443483299a6c553576905ca28754654a001532072c1383ba965353344243776d24e89381637514b936a2173a28453847663173b79 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 853580864 256 0x5638636456ba8565c7a524b32436434aaa4d5403578431594c3248776767c86a76120a3e4bb5034821870d750a70a45810667824201a512483159337ab239161262c62aa084542758164326a3837325093643b895882779113a62a2c56a246372465558392936574d7a875463a54264b79464163660b3823a313b51792aa3625 (by decide) (by decide +kernel))
                  (checkedLeaf 855678016 256 0x425770247646d81735457810154498853503055445185615a9519371323673686b759543465127274a5a314333d22756952374719b6884663556707b26022388332a3412d4048a7b825b6014526563027812b633861db653211b65358478c523a207315144266028389281a85b8985069a54618c6074ab2a3780465c36c7d822 (by decide) (by decide +kernel)))))
            (covers_join
              (covers_join
                (covers_join
                  (checkedLeaf 857775168 256 0xa200a77a586648455917317181331c5894449a3b32b6672990975a54a521433347590933709b98cc37725acaa08445649c902a80a9027553a5463823276298543a9371855815333345a1912c198844c9ab97ce44115b2074010722530484a33354896724a88456035664631225363651368b9979545744135138a5273651e525 (by decide) (by decide +kernel))
                  (checkedLeaf 859872320 256 0x11b357d28072871224a14328067825093096a6582518445ab3c135e3229aa2051468866396754254b06323a5673a36857537189bb79b564592635a268a3920ad472b73550042526b41a4d212000c9313369bcd140524922647a52c3831154722342ec718754384a3434453217403445785d56a50597a5d6612536860a5234550 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 861969472 256 0x520a305d6a6463755137098894642d76a574342b2459637b9d21455953428b564b78783b48545b09002407643a43a99334b316747522680352382064aa17035982c9454672536a7393336c54379c29459c459064655346b76f83134151a62557440805bb77865962332505194402660a21670a4425680a3820517226207728b7 (by decide) (by decide +kernel))
                  (checkedLeaf 864066624 256 0x3207ab214674b295ba31bc5364037923a1c3b68263573854c8d36223a6079262847655b16d44a83527a6e5c14363525049879c64250a2578bc723972a8332320a32645858b6533474e48b084749ba8590b2342b520a107eb3c61c50172106c40c02a142aa6467ac80031824b174002161439424101126223884442232ba63776 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 866163776 256 0x44ca11631a65352812243d625963979092312804919630ba576e439a42a6421a456850267a516450ab46666264a3343e23410348663b5183a13b57765d476d5864542b153a482752b72763664992697cd76627306d2648932152d77734d66c5b3049704d7462b9462134416ab69322167693521475b54535aac3a6c534104548 (by decide) (by decide +kernel))
                  (checkedLeaf 868260928 256 0x59a210145d507395745415381b52265c1995447a47450c76671416a3265073a3853a3db725961265864505a53490355d23636455545a3263b437941a256c899b7164952252da207964190c4b28157114048561425452215353919c43752547542a009627476825495b8235cb14642696790450536397209650b23851ca5d03c3 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 870358080 256 0xa22503d58263487727b232a2246899834d14447251d25417a7348a317544a03a740bc446396bb9101821262a453302536547298d42a7625a4526150756363352b172683a4642e6734a440a886b3247804445a505234b745894d2486569848b343244ad6095245b15a267b86804354f0934445b96383343a94766379325414a38 (by decide) (by decide +kernel))
                  (checkedLeaf 872455232 256 0x90640c5729805677453a84c24b513623457901830d365b4a70664d463441861585330a3535a9a070b5da43579948644073532144068410a31235a453660883b17934d2c4418a0228315577a756657a1a27587c049e13a3244505a146c21845a3b43191ca14b77277a53a47853993e5a07b4638445499ac590d88a863a6545434 (by decide) (by decide +kernel))))))))
      (covers_join
        (covers_join
          (covers_join
            (covers_join
              (covers_join
                (checkedLeaf 874552384 256 0x95b489088a28002566d52c3b8258523755131c17b1b562538403143312308403231877a42d5c6603136746539d554656a845cd1833bc77c9d497436732506224321a874a53c9126a6535831390c3872537a49629347c2d14269b30253164b348e5186452336274712886b6a3660c05487392084937a651761714365696841358 (by decide) (by decide +kernel))
                (covers_join
                  (checkedLeaf 876649536 256 0x3b35a121853a2a5932b17422cc7323886943205543233a053323c3523523643752546a6a9047d26135749a11935832638a64535342438634d1d4281574b30145269187a859278a8656414a47840a443116310e4725559634a21e444b41a2b593300031239290241a334a85574379aab47115465a485874a5a7880a064a53b4a7 (by decide) (by decide +kernel))
                  (checkedLeaf 878746688 256 0x515857b4816268920117a874c4a2369f446853a150b273a45b5b8b71b37f3d48543225932926a953488a43b142b763402153aa5544b42551a146bb74495665105964553812278358c7a346a7584249300733744b6347430263332c4d24463793a1c33a7a911116907bd58596dd39742420abc740599a4483926683253b223357 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 880843840 256 0x192023b95619032206311bb4557795543da55622a433b974047022820696454b55234266357423248565a6a0678a5a8397531e574551321a677a037444437a35a68a084226b55494668195542217176718022a73b0f31645abd12725a492638ba532d03158799913b4125b2470524411142435645557632a30364d513426b241 (by decide) (by decide +kernel))
                  (checkedLeaf 882940992 256 0x432ca2b53173989354a6002718363805712441a679527d2233763595aa2a4747691816b8b634b45147338835a7a5bc4b98685a1693d320366263867a71554c6679738b293316c4338a4799a425a31a0250b260105b4752056558649b6cd8c5766a56139484781416b2674b8b231506a7525c3823145405b4607339645017684b (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 885038144 256 0x24536e687972153380b4523338455d5654435304556b352b952d01372557374757a867630a42593bac9464509aa7b1355a2b4466d544731767b56d3207c1244307834b72a24d96a2277966ba50c301335285334b421426470a0435442c73753416b642165430402455257396b30a15a4332bd675147a693a2437a75454323a23 (by decide) (by decide +kernel))
                  (checkedLeaf 887135296 256 0xbd181700937751312b61680036a8715d4a170377519596785912c67422d739b2233b49846a92524630a54615540260a593901646b7667237337672d69940340981411133986580a8a446da59672a0a635337647742c55458083745807877844d728037567973803a10868b3a8070b6828605ba27652648857258438943495d34 (by decide) (by decide +kernel)))))
            (covers_join
              (covers_join
                (covers_join
                  (checkedLeaf 889232448 256 0xa28375514383792ad003873674b6d348556215a2a2ab412089955a392a037a345692415b364534423647a06293254455046a26a3a316dd3b63743a44002a041a25a56577345c316572651406be651c3248b069269d1631a864646165491641359d338a35a41233368a54d84423a259ab2549a4169b31679cdb8e7be494838457 (by decide) (by decide +kernel))
                  (checkedLeaf 891329600 256 0x73d8205655934a791b1054546b97754d16045b569a185765547b207c0056a248370086153d503d446a5538c32333454a031963225e982c5432d8231145981633a5476e5936b736147b1614846a30374387233204337447da40336609a4835353548526ac44277a624b634612a45b359d46a4c343aa85c600283527486a587993 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 893426752 256 0x34304839c7562498a1c1e134438205747ac03195788d2d2052c1918427245806615293854298965b55b463051a650446a034421387346533583615344743166824344795b8984a666220c6802c35256532d5c16436554062619a8b44e7633a05c542496146333754574c768b457c2974072b5304342b7b5246926353aa341769 (by decide) (by decide +kernel))
                  (checkedLeaf 895523904 256 0x94328384555c620344c5366745432a42a53aa0a583a4917157c408803847c7ac54a63a230a264b5d9ca9aa3b544a428023066a231651a974370a471653e26dea4143364822b47a824aa364353275b3566a21387128152d1565b4567739b65721c600948a4d63146424765758a65264654748549002994c44249513d532538568 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 897621056 256 0x2b6a635047832a54c14b785774324635368891b63637444373421a681a842878060a766060062737351b4537541273b4373280354c42a3324640455749320b0264556925c33674188d83465a1456c5567343a6012869527c686006c2092178978a596a76b0d2254b442307aa59a4542ac614b659a618953672a2343917474b15 (by decide) (by decide +kernel))
                  (checkedLeaf 899718208 256 0x2942934aa6253026931c32aa218943351ca68b8365336b893463581a1808696a39276037649a06b72647647d74736862b9a63332078a44428582d246150047a31127a6968579a575004d24254623524403ca563647a44b743432715863479a6254a996d96288253a4a3032668340347a425536c762960d23754450a2b22a0434 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 901815360 256 0xa83d246445683b645aa6b67573d57449207281d66b0763a291b0645d4a707a333b45a393562b320806316833855047066a2743698258626666a2636560b38a0d762138a43219589766a864490852425543346952a46874681110b46360882b553b422431ac31645592978d4b157a4d23275a0025c3ad2a134b4236430286657a (by decide) (by decide +kernel))
                  (checkedLeaf 903912512 256 0xd6654632236473a09732a978451a14524279efa53a8315081a110a148195b0523707370330315069653315475479242320a35a598d42b457a0256231068b92780552654308547877761b532535663451a662c15645356b5bb445375242a56318d33353632a34a856701673a70964a740a4ab41ba524aa5802153008584176ea5 (by decide) (by decide +kernel))))))
          (covers_join
            (covers_join
              (covers_join
                (checkedLeaf 906009664 256 0x11419aca508337b2123b56737238203296ba67a4ec7034a21a8a54936a396640256d51bb618a23538041a4ba510234c7a1849272083233a4553a50498a864b9214785846517684a2077a0466db923678724684b1bb8ba924652367b40150983143b650555611b21871929916a13973087271a25a568174785412561830350522 (by decide) (by decide +kernel))
                (covers_join
                  (checkedLeaf 908106816 256 0x81a7598632911980236c5d6285077204b611328a963311aab3275459982ca6627c8a33a345870a44054a3776ca244843a33db54839613112725e1139781343d44a0529a1957a5a99642a3d23631bc25a3887a333c4308a5e3084355a81b29c971564e47433651825624627346343e834331446b3a15c61826c3464ba3d837366 (by decide) (by decide +kernel))
                  (checkedLeaf 910203968 256 0x782c0533857610027443922594133a620a4a787c35daa713737553542d354222923760e04497b5a670761e18856956e86898c5d743a6648a84045450696377a5a259436540a6a33741330461c66a5447e75a2b443235289488206a14ab95526333862604a51b5555665766344111a1516382693b507a5a4c2684342181b16435 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 912301120 256 0x085304a29163233aa7569334693833134350895066601780977c7a74573359c4a3aa233899207e2311334bc3022043b27402431764e1a6872872831903513630555b3223a3d5231a09b32048297a025860965007e156a73860614278152b288640321051a45224cf065bc830279661c2306229651b9798213434b4d58335c650 (by decide) (by decide +kernel))
                  (checkedLeaf 914398272 256 0x4168603c64ba213839353a80b191eaa2536648a537637532544a5a2d428936aa58cb050611aa53a16473632363e545232ba8291817ba27861206b81e7326019c262aa0937a0763486d667879438b65b336483750b24a6386342b942740386475044e56a053633447a6ba671a18382a478ba476724776263158a433125366a14f (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 916495424 256 0x840c5587743ba0aac6c636857a2a333154b38a4336854b15557463d829a23909828739d347427361c242a3475648488c5460093a2834a0a84759a5158c56960e409664392253343346472616b689142280884a14b88a62463587a503a369159602a443b911252433b734414358539e23a43373335427602c364628451142646b (by decide) (by decide +kernel))
                  (checkedLeaf 918592576 256 0x931b3ea444443443b0dc9a7b5605044605a513033142b4321231468125a6332257c3b87644a43372724542213424246320a125650173a215364aa5a46a3a35337b78064684635298da689a3081a82445301272c6385b65075373549025d852352a702c5561a8124561a0b562364933a5926861a12a3245eaa5470016167375ab (by decide) (by decide +kernel)))))
            (covers_join
              (covers_join
                (covers_join
                  (checkedLeaf 920689728 256 0x4ba4499636a386c63979be25328766bc85867176c6474d42813137822502525bb4b10446862534150246938384b267352b6b708babaa47182a53a953928921281d6456b49a646485419371031268c1b29cca361ba4429c62426bb47048b8b2343530b5551e4a45543a36621667523040d51150146e5546015ba4d52323356026 (by decide) (by decide +kernel))
                  (checkedLeaf 922786880 256 0x4786b628196aa565b64576252260499d5a67bbb49135701754714dba9d07330d39321854617c94d904ba9428a5255052a618a9505623652da852a844238087a52976414cb713a4731064056b6a336d6469084030356267339054432b48797944914479170437218b4b1e26b492322a1437145945739466a25602a648fc6c5243 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 924884032 256 0x34a3a6510824355522366020d03847a68c24766106ada52d46671746124a0b273567206b43aa2a49643a5517018bab4611734941641a603b8231cb346560274b888656c634483ba577145566d4235150284642c7a3a06a95a4892bad012345b7a5862c85ea893527934248d764a8a2365370703e238d5252369508a51a363645 (by decide) (by decide +kernel))
                  (checkedLeaf 926981184 256 0xa617438b7247214a307b424c4137a0249418288b3874d567500a2555973671213643a453534634a5662566611a24aa676444763355296b57766d18720453565734593155249b57b2433238b947ae42d85765d4093862159284b71e940a336b84a7d703723823494b430703653a9a582794766359b503704a348547873b6a163a (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 929078336 256 0x65034934620341c5386546446514037d9756143520253482a335157ada6b1b191714a862a45274949a3baab36b514424803343624b4272664a4867605c549771864731733726725635750b43b7130158aa5815651149a534733621853655c6076165325a522a5c1523a624373c56a5643043470572418157285443524348b891 (by decide) (by decide +kernel))
                  (checkedLeaf 931175488 256 0xe5844522033318000c6a51462a29b66981a8333c0a5776916507567f05226482653953a2b5353812724c98918325492ca1db7402975061da7476848359025498a911368a9469a35755213551aa338354173346345a2359418a603468346067da0e2670607246b13608b8483a442929270a3837d9a87216579510334a11216884 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 933272640 256 0x547c05a0d62203673335baa489761c466265193836dc0c8427426426b643845672434a13c32056721a5493033bd49264353db5365b2375133619252524e51b3641924554897a082c27595822a4411b7558ab277750492ce4a250753513552ba37bb1535895607a7333737a8b5619a569c452835c6251745964c63b4662901ba3 (by decide) (by decide +kernel))
                  (checkedLeaf 935369792 256 0x576156d975b6a1cbd416bbbc650536983b3a4b56a1a91b05516b8185665562b278043226895b685655235332544678807a565665913164072664537e11974898bcb914117434c018025019454a25d1a3005a81456158397439383864ade3245425677b6924375b56663474a53b76700662a6516a04693329485cb74617521873 (by decide) (by decide +kernel)))))))
        (covers_join
          (covers_join
            (covers_join
              (covers_join
                (checkedLeaf 937466944 256 0xa346a4279a65a53d28b72259ba051c254465535aa7db021352783b24a5c1015858aac844bc670924168b98746a4d8072a22739260052545324a227aa2968793e45456a490a680091a5602417343302076106045d0ac9a5445b63614b54388642b5e5aa4226308146237246bb3272a134b03513140633436332b7b2263b2c4251 (by decide) (by decide +kernel))
                (covers_join
                  (checkedLeaf 939564096 256 0x323a508a16a19a610423277721a97688038167574a433b3731b5424885754818ca81545085da3833071265b66645725cb5554842b9744791275996a7532ea8e396739092496752464576976274144364447064565515916765462a439472a037b0a30174a5020508908541405241051693761608a7275130076ab414a43d69b2 (by decide) (by decide +kernel))
                  (checkedLeaf 941661248 256 0x4b583390a42b05d248528a95661723bc0510325725ab464354c7d7272568510112429a1e767b31563a5bb6824344044494634325b3524722bd3428387742387378e3b51c646a35ad335c03894a5531673235b22601847656a23968644238921483293065ea13a70b4b366d6c62761a53a866a86144ae630a33257735ed6384d2 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 943758400 256 0x356a9876515d6c900904739673b57570ee7aa71a5154a2846847744abdb93530774a32443634732d1499c4a7528107e43377032674451129a0355651d53442a943c6a83a23863b5ab27643aba44ca6174b538486227bdd2d1b1913913b86a1264473617645161a261455a48dc756521ad3558e651575364031d1a5455ab51361 (by decide) (by decide +kernel))
                  (checkedLeaf 945855552 256 0x178554260719dc84839336394644c336445961546731952687570a510327961234d372ac4467338d51057241b795d80546e67085352a82166682954a3210b6a05549338736a48a066437db81a7339224774846335568246831373633b52270672037869733b93b8ba930567d473b8b24116644496bb615465360638854233622 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 947952704 256 0x22478577395433d54115a8d716131562812622ab08ba4161919dcc145547a5a6974244122331d05ab541069143478672556a7619d4b9a33468b54123354b39695850c0a59d816310ab180723849246422521124c36d537a42405465873c5b4202b36551225251c4c139245b671eec6c8a3613c9d1a147b55295896a79a409260 (by decide) (by decide +kernel))
                  (checkedLeaf 950049856 256 0x26741333473777e4110927202733273234832b5e72546c4a515a430453442536bb335239364343677242123a4486d46412386c032e7674952a98a0241011a5422176a36237b634308a0128b563b34018560430c97a3362a40ba988344a32339246608562395110a46a9443e4325854a7597a7517810841945a84309044ae1a24 (by decide) (by decide +kernel)))))
            (covers_join
              (covers_join
                (covers_join
                  (checkedLeaf 952147008 256 0x9079b544724804213372215457b995990da15a318949574751425264432aa30a41a6c4425468103ac2271a35bb58060159794a2246b7a4036c457a4597455413886c244a383053aa53644883156a5500793659844c09509a070413439a569338640764b278231383382a103a3a567774214e7908a0a55a628ac872866422888d (by decide) (by decide +kernel))
                  (checkedLeaf 954244160 256 0x3ab3a3aa5a244b65267272e60a3e3078526da46750445665b54b9d387c11786195870c23695402686457295326b5ab538037b198582a693aba0789b856ab308a465167a413a4233aa493839325548d56932529b27142d6155a660b66528a7c0347c334b6a26992061a52a8874936926376a40604634848724c30570063413232 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 956341312 256 0x5e99c6b11239624286571235a640a6371076356742f70a40524a8617421a18457376224663a8485583361063d9b8655133ca53a9d03964a603987140251286a73323d414433398267883448b25375286692367a3b9e68719658765c4ab14754898581775c65653b17b51b6730903c54a9a23d5223742b134442a2d842b149234 (by decide) (by decide +kernel))
                  (checkedLeaf 958438464 256 0x6a27432438115352331556b37d3584768b005d183a78064263457823166d7252672293033105906725272d084bac7491c010101a275cd2359312343279a5843a89291c09456345bb3456c81ad254595220612704a38ad2173451e54674144074669464689a3104556a926e8a8a1bc82937ca3409556026633314456a38230145 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 960535616 256 0xa6450236832b46775686193261456b930b5d9d457404546a765543364736ca5228a6582277aa236221936544782353826aaba22955c81933731aa472371574b357b664507443a610573a3840878776326245b55a08547ea21da455523372286036429a491b1558582153a2144a584a36617959317d5529262a8648326068b983 (by decide) (by decide +kernel))
                  (checkedLeaf 962632768 256 0x687c43625851a6909615a66823c4c4a2324715232175a654c582377076837ad53841418048186a3a3681c63a53c57043c62a23069052d15b1475430592658056c5746413586ac597acb2b0a2666622ab0724b36935a47b6a394a004a63c19213559da5329869450200a6718460662ba19e065743ab26a3b17358056704356534 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 964729920 256 0x4b813282240354407ca1605a18ae73a3763c097980377672a2d91563b6b244a562d962451a35855a3678661e51941a86a11a351aba6335774924a5430e23614329071540428014656596123316e228248967ac8a54c56ab66559077a96840579a315517584b522a822777264837825437bad253bab228a98905433644b256369 (by decide) (by decide +kernel))
                  (checkedLeaf 966827072 256 0x3573b3b73466c65aa3320b820e2aa165303666753da44c9925e6326562414960c1245b604b5265269c47129514925334723aa226643189b753233594744b34d918938341753234b42996288c30065460165963500c5024a67c54432b29d45841886066b667a3635a333b94373655094308538353552193d159b45217dbba6324 (by decide) (by decide +kernel))))))
          (covers_join
            (covers_join
              (covers_join
                (checkedLeaf 968924224 256 0x287a653555629492456693747a514a37a41764216336955753434695b8123d44758597298169a432922a44420031a437261c626485390446145378075450753d263415bad22755710384b748151b20332259a904357601901a56520744043347834a6538b45a471728b28691433d29470a85588ac232a3308792531781693450 (by decide) (by decide +kernel))
                (covers_join
                  (checkedLeaf 971021376 256 0x363635891784a4323034a2510b402323654a3ab908135882ba785a2275669b49024179933a04937528303ab5b52335b5bb96b65888b5a887294a8e6c03a485a3b2a935c80482644a17013d5650365c31a0156227553655856a6745276592735402cb1a954252389a7715e545564746341bc304523536a45438b1344655040242 (by decide) (by decide +kernel))
                  (checkedLeaf 973118528 256 0x920406542c6a83c8011592608642214a3152614b40a4337453215563a7522b22b31398bc70683b53052562a03376104359e7155cb48e676945007a29947048bc5a423492770273a7417622411149573701584762a34dae5646382b2227054167174b4a2adc09b597384a50b6ba41a5a5a445431346c65448223396d487692580 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 975215680 256 0x5143a10552a5451406769628381c14319994a8418383a982d7d99649488686d820d7564467346a33571813a622969732b22c45122738096776542328728a75965063622d80849d266203b7dd46a4586295d222608579a2a0551386899ad44161443541345d3523ab2313885257277845d4656c95221336837753a7b3351423a3 (by decide) (by decide +kernel))
                  (checkedLeaf 977312832 256 0x435a46a37b4613239335665b17c0386634686a7418c15386c9740333618790b5944a15421727a436989a1754d14157ce4a8014095b4754c46538d4d623b56ba555339521b782442818637d50445564561745b6a6a30b621905a4420274b97a63a8f6327253a6826528d967244614aa4e557829417a6934593853904823410a16 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 979409984 256 0xd38c972342755049730108235a4007373440aa6638386a594867383d5730603844335229d6350728555b2a4378a11a749ca22a49b788537862059b871121855a75a164b14a0428274a3563338a7651428222e2b263223730840557561395e048587478a9109194a6a528464482066534786482039a55bb3c3536115c7bdb493a (by decide) (by decide +kernel))
                  (checkedLeaf 981507136 256 0x56184146b758232185674813026278a4265184a77674a528734d6832456b6003825021322e7333b6849477372724862603a505686724466687a5b8b3932a30640432c133075a4625368544393259482a3444694991892160623904a4846472874d3355587ac43005189045a33544612a4519a61bb796d893430466255a2126b3 (by decide) (by decide +kernel)))))
            (covers_join
              (covers_join
                (covers_join
                  (checkedLeaf 983604288 256 0x43780679b3c63943244420633c74ba111642036744a938a03c77772916726313b67556805269383654ab67661a045454ca704291973486994a32509a851b6a745643b4a38f7e28a57c41812925b53124589531a15365b492326c0536606840a453622847a08473278497674eb2455135ba743067a3e16ec55a479438c264721d (by decide) (by decide +kernel))
                  (checkedLeaf 985701440 256 0x81563461982701432659819858348661327da73a67233423076793b4424549957a661207355773880154588532646314135039303a64a4622486b471d6631830ad045676b64732b42703164a979671395235722525a952950a2aa348866647d53b6b43182425636062547294388355845064333b894a01a13228613216454c46 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 987798592 256 0x2a4436a556a2194e55a074943813878a1a280724557552a8a0b035473802b976521317a2524a0652565987c62171b53638596c02784405240464464b112670b5334a208545458144521a0843527137636945134aa3422294442081b4606b06783b591c770d7053c441685136562b46683720632a5d68c93337883bb334534635 (by decide) (by decide +kernel))
                  (checkedLeaf 989895744 256 0xc2405ab4235488cc61384224862448342c1a66135429059c45463234566492c576101b343220833c447c132b56188a9b7773a145223527451dd9a4a6479a0b88c71076859d48076158d4b543b033394302a53a704501b423662b23766a452287543352617bd705881a425336a6b43467e164ab1864876e7d880326aaba10343b (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 991992896 256 0x72532566b4aa6e2362d53448439c0e6331947605b49442047388c355a27659c5250141a34744406840533b67326a24a4619625b62597545238e7220122503514c393c0523431065b6425d4601208345570227a1d72a4a43621c25aa85430762b3248506553aa6a1a197218d75885a8ba596c0234643514332453441419468522 (by decide) (by decide +kernel))
                  (checkedLeaf 994090048 256 0xa304b58241a06504295865970ba85c546972778e397a6145d66876d28423b653c3c403a265c4364805553126246a55b55e75b576495a55206c273315663657357652538a7126a3634a1135524826ab254645561639598654753259355563682a74347c5cc827156319078566a1b465637675a34591a8d72a6491381534353262 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 996187200 256 0x539282664617549a48da745da650934b72745729533652865952a8a456b23847e283216593420143013002518beabd6035753392a4333438a3012668a733e6bd057c768a7a544b960315556a76645b2197656244b3aa3031de546b65422915d5a446340661b3a8b44263443212444577467577758a6130b5020578854958a764 (by decide) (by decide +kernel))
                  (checkedLeaf 998284352 224 0x84444444404b78245557d42e472a712282425432557b4140101180d1225a7051c9b5725c2d18128752b535626a93827bb6b8a534116156984137765c425d035931739c4604a1b0b323427712a91a3763134256786b25b64126c9c27375251306e48e4b6b848359787521361a5a524744 (by decide) (by decide +kernel))))))))))

theorem treeRegion : Covers 40000 1000119360 := (covers_join
    part0
    part1)
end SixDigits

theorem OMA.solution : OMA.R_oeis_a131616_R1.H1 := by
  intro k lo hi
  exact SixDigits.treeRegion k lo (by omega)
