import OMAStatements.S_oeis_a083143

-- Credit: @Aryan-Poonacha
-- Shifted digit windows and the Cauchy–Davenport theorem.

namespace PalBlocks
open scoped Pointwise
open Finset

private def val (d : List ℕ) := Nat.ofDigits 10 d

private def eval {p : ℕ} (u v : ZMod p) (d : List ℕ) : ZMod p :=
  u * (val d : ℕ) + v * (val d.reverse : ℕ)

private noncomputable def block (p len : ℕ) (u v : ZMod p) : Finset (ZMod p) :=
  (List.fixedLengthDigits (by decide : 1 < 10) len).image (eval u v)

private lemma block_mem {p len : ℕ} (u v : ZMod p) {d : List ℕ}
    (hl : d.length = len) (hd : ∀ i ∈ d, i < 10) : eval u v d ∈ block p len u v :=
  Finset.mem_image.mpr ⟨d, (List.mem_fixedLengthDigits_iff (by decide : 1 < 10)).mpr ⟨hl,hd⟩, rfl⟩

/-- A complete mirrored decimal word of length len+1 has at least √p
attainable residues for arbitrary reverse coefficient. -/
theorem card_block (p len : ℕ) [Fact p.Prime] (hllen : p ≤ 10^len)
    (u v : ZMod p) (hu : (99 : ZMod p)*u ≠ 0) :
    p ≤ (block p (len+1) u v).card ^ 2 := by
  classical
  let B := block p (len+1) u v
  let w (x : ZMod p) := Nat.digitsAppend 10 len x.val
  have hw (x : ZMod p) := (Nat.bijOn_digitsAppend' (by decide : 1 < 10) len).mapsTo
    (show x.val ∈ ((Finset.range (10 ^ len) : Finset ℕ) : Set ℕ) by
      simpa using x.val_lt.trans_le hllen)
  have wprop (x : ZMod p) := (List.mem_fixedLengthDigits_iff (by decide : 1 < 10)).mp (hw x)
  let F (x : ZMod p) := (eval u v (w x ++ [0]), eval u v (0 :: w x))
  have hf (x : ZMod p) : F x ∈ B ×ˢ B := by
    obtain ⟨hl,hd⟩ := wprop x
    change (w x).length = len at hl
    change ∀ i ∈ w x, i < 10 at hd
    apply mem_product.mpr
    constructor
    · apply block_mem _ _ (by simp [hl]); intro i hi; simp at hi; rcases hi with hi | rfl; exact hd _ hi; decide
    · apply block_mem _ _ (by simp [hl]);simpa using hd
  have recover (x : ZMod p) : 10*(F x).2 - (F x).1 = (99:ZMod p)*u*x := by
    have hx : (val (w x) : ℕ) = x.val := by
      simp [val,w,Nat.digitsAppend,Nat.ofDigits_append_replicate_zero,Nat.ofDigits_digits]
    simp only [F,eval,List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append,
      val,Nat.ofDigits_append_zero,Nat.ofDigits_cons,Nat.cast_mul,
      Nat.cast_ofNat, zero_add]
    change 10 * (u*(10 * (val (w x):ℕ)) + v*(val (w x).reverse:ℕ)) -
      (u*(val (w x):ℕ)+v*(10*(val (w x).reverse:ℕ))) = _
    rw [hx,ZMod.natCast_zmod_val]
    ring
  have hi : Function.Injective F := by
    intro x y h
    apply mul_left_cancel₀ hu
    rw [←recover,←recover,h]
  have H := Finset.card_le_card_of_injOn F (s:=Finset.univ) (t:=B ×ˢ B)
    (fun x _ => hf x) hi.injOn
  simpa [B,pow_two] using H


private theorem card_many (p len q k : ℕ) [Fact p.Prime] (hllen : p≤10^len)
    (hq : q^2<p) (h10 : (10:ZMod p)≠0) :
    ∀ (n : ℕ) (u v : ZMod p), k*(len+1) ≤ n → (99:ZMod p)*u≠0 →
       min p (1+k*q) ≤ (block p n u v).card := by
  induction k with
  | zero =>
    intro n u v _ _
    have hne : (block p n u v).Nonempty :=
      ⟨_,block_mem _ _ (d:=List.replicate n 0) (by simp) (by simp)⟩
    exact (min_le_right ..).trans (by simpa using hne.card_pos)
  | succ k ih =>
    intro n u v hn hu
    let s := len+1
    let j := n-s
    have he : j+s=n := Nat.sub_add_cancel (by dsimp [s];nlinarith)
    let X := block p j u (v*10^s)
    let Y := block p s (u*10^j) v
    have HX : min p (1+k*q) ≤ X.card := ih _ _ _ (by dsimp [j,s];rw [Nat.succ_mul] at hn;omega) hu
    have YY := card_block p len hllen (u*10^j) v (by rw [←mul_assoc]; exact mul_ne_zero hu (pow_ne_zero _ h10))
    have HY : q+1 ≤ Y.card := by
      change p ≤ Y.card^2 at YY
      by_contra! h
      have H := Nat.pow_le_pow_left (show Y.card≤q by omega) 2
      omega
    have HXne : X.Nonempty := by
      apply Finset.card_pos.mp
      have hp := (Fact.out (p:=p.Prime)).pos
      omega
    have HYne : Y.Nonempty := Finset.card_pos.mp (by omega)
    have sub : X+Y ⊆ block p n u v := by
      intro x hx
      obtain ⟨x,hx1,y,hy,rfl⟩ := Finset.mem_add.mp hx
      obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hx1
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨hl,hd⟩ := (List.mem_fixedLengthDigits_iff (by decide : 1<10)).mp hl
      obtain ⟨hb,hd'⟩ := (List.mem_fixedLengthDigits_iff (by decide : 1<10)).mp hb
      refine Finset.mem_image.mpr ⟨l++b,(List.mem_fixedLengthDigits_iff (by decide : 1<10)).mpr ⟨by simp_all,?_⟩,?_⟩
      · intro i hi;rcases List.mem_append.mp hi with hi | hi
        exact hd _ hi
        exact hd' _ hi
      · simp [eval,val,Nat.ofDigits_append,hl,hb]
        ring
    have CD := (ZMod.cauchy_davenport (Fact.out (p:=p.Prime)) HXne HYne).trans (Finset.card_le_card sub)
    rw [Nat.succ_mul]
    omega


theorem palindrome_of_blocks (n p len q k : ℕ) [Fact p.Prime] (hn : 2 ≤ n)
    (hllen : p≤10^len) (hq : q^2<p) (h10 : (10:ZMod p)≠0)
    (hu : (99:ZMod p)*10≠0) (hblocks : k*(len+1)≤n/2-1) (hcover : p≤1+k*q) :
    ∃ m : ℕ, 0 < m ∧ (Nat.digits 10 m).length = n ∧ (Nat.digits 10 m).Palindrome ∧ p ∣ m := by
  classical
  let h := n/2-1
  let r := n%2
  let v : ZMod p := 10^(1+h+r)
  let X := block p h 10 v
  have CX := card_many p len q k hllen hq h10 h 10 v hblocks hu
  rw [min_eq_left hcover] at CX
  have HX : X=Finset.univ := X.eq_univ_of_card (by
    rw [ZMod.card];exact le_antisymm (by simpa [X] using X.card_le_univ) CX)
  have xmem : -(1+10^(n-1) : ZMod p) ∈ X := by rw [HX];simp
  obtain ⟨l,hl,he⟩ := Finset.mem_image.mp xmem
  obtain ⟨hl,hd⟩ := (List.mem_fixedLengthDigits_iff (by decide : 1<10)).mp hl
  let parts := l ++ List.replicate r 0 ++ l.reverse
  let word := 1 :: (parts ++ [1])
  have lenh : 2*h+r+2=n := by dsimp [h,r];omega
  have plen : parts.length=2*h+r := by simp [parts,hl];omega
  have dig : Nat.digits 10 (val word)=word := by
    apply Nat.digits_ofDigits 10 (by decide)
    · intro a ha
      simp [word,parts] at ha
      grind
    · intro ha
      simp [word]
  refine ⟨val word,?_,?_,?_,?_⟩
  · by_contra! hz
    have : val word=0 := by omega
    simp [this,word] at dig
  · rw [dig];simp [word,plen];omega
  · rw [dig];apply List.Palindrome.of_reverse_eq
    simp [word,parts,List.append_assoc]
  · apply (ZMod.natCast_eq_zero_iff _ _).mp
    have wh : val word = 1 + 10*val l + 10^(1+h+r)*val l.reverse + 10^(n-1) := by
      have hn' : n-1=(2*h+r)+1 := by omega
      simp [word,val,Nat.ofDigits_cons,Nat.ofDigits_append,Nat.ofDigits_replicate_zero,
        parts,hl,hn',pow_add,pow_succ]
      ring
    rw [wh]
    push_cast
    change 10*(val l:ℕ)+(10:ZMod p)^(1+h+r)*(val l.reverse:ℕ)=_ at he
    linear_combination he


private theorem primeSizeTwo (p len : ℕ) (hp : 2 ≤ p) (hl : p < 2^len) :
    p ≤ len*(p.primeCounting+1) := by
  have hp' : (1:ℝ)<p := by exact_mod_cast (show 1<p by omega)
  have h2 := Real.log_pos (show (1:ℝ)<2 by norm_num)
  have hp10 : (p:ℝ)+1≤(2:ℝ)^len := by exact_mod_cast hl
  have hb := Real.log_le_log (show (0:ℝ)<p+1 by positivity) hp10
  rw [Real.log_pow] at hb
  have hb' := (Real.log_le_log (by positivity : (0:ℝ)<p) (show (p:ℝ)≤p+1 by linarith)).trans hb
  have H := (div_le_iff₀ (Real.log_pos hp')).mp (Chebyshev.pi_ge p)
  have H' : (p:ℝ)*Real.log 2 ≤ (p.primeCounting+1:ℝ)*(len*Real.log 2) := by
    nlinarith only [H,hb,mul_le_mul_of_nonneg_left hb' (Nat.cast_nonneg p.primeCounting)]
  have hfinal' : (p:ℝ)*Real.log 2 ≤ (len*(p.primeCounting+1):ℝ)*Real.log 2 := by
    nlinarith only [H']
  exact_mod_cast (le_of_mul_le_mul_right hfinal' h2)

private theorem primeSize (p len : ℕ) (hp : 2≤p) (hl : p < 10^len) :
    p ≤ 4*len*(p.primeCounting+1) := by
  apply primeSizeTwo _ _ hp
  exact hl.trans_le (by rw [pow_mul];exact Nat.pow_le_pow_left (by decide) _)

private theorem square_ge (L : ℕ) (hL : 6≤L) :
    (16*(L+1)*(L+2))^2 < 10^L := by
  induction L,hL using Nat.le_induction with
  | base => decide
  | succ L hL ih =>
    rw [show 10^(L+1)=10^L*10 by ring]
    have h1 : 16*(L+2)*(L+3) ≤ 2*(16*(L+1)*(L+2)) := by nlinarith
    have H := Nat.pow_le_pow_left h1 2
    nlinarith

private theorem enough (n p len : ℕ) (hL : 1 ≤ len)
    (hs : p ≤ 4*len*(n+1)) (hp : (16*len*(len+1))^2<p) :
    let k := (n/2-1)/(len+1)
    p ≤ 1+k*(16*len*(len+1)) := by
  let k := (n/2-1)/(len+1)
  change p ≤ 1+k*(16*len*(len+1))
  have hr : n/2-1 < (k+1)*(len+1) := by simpa [k,Nat.mul_comm] using Nat.lt_mul_div_succ (n/2-1) (Nat.zero_lt_succ len)
  have hlower : 4*(len+1)+4 ≤ n := by
    by_contra! H
    have U := Nat.mul_le_mul_left (4*len) (show n+1 ≤ 4*(len+1)+4 by omega)
    nlinarith [Nat.zero_le (len^2),Nat.zero_le (len^3),Nat.zero_le (len^4)]
  have H : n+1 ≤ 4*(k*(len+1)) := by
    rw [Nat.add_mul] at hr
    omega
  have U := Nat.mul_le_mul_left (4*len) H
  nlinarith only [hs,U]

theorem large (p : ℕ) [Fact p.Prime] (hp : 1000000 ≤ p) :
    ∃ m : ℕ, 0 < m ∧ (Nat.digits 10 m).length = p.primeCounting ∧ (Nat.digits 10 m).Palindrome ∧ p ∣ m := by
  let L := Nat.log 10 p
  have H : 6 ≤ L := (Nat.le_log_iff_pow_le (by decide : 1<10) (by omega)).mpr (by simpa using hp)
  have hp' : p < 10^(L+1) := Nat.lt_pow_succ_log_self (by decide : 1<10) _
  have hsq := (square_ge L H).trans_le (Nat.pow_log_le_self 10 (by omega : p≠0))
  have hs := primeSize p (L+1) (by omega) hp'
  have isprime := Fact.out (p:=p.Prime)
  have hne (a : ℕ) (ha : 0<a) (hab : a<p) : (a:ZMod p) ≠ 0 :=
    fun hz => (Nat.le_of_dvd ha ((ZMod.natCast_eq_zero_iff _ _).mp hz)).not_gt hab
  apply palindrome_of_blocks (p:=p) (len:=L+1) (q:=16*(L+1)*(L+2))
    (k:=(p.primeCounting/2-1)/(L+2))
  · by_contra! H'
    have U := Nat.mul_le_mul_left (4*(L+1)) (show p.primeCounting+1 ≤ 2 by omega)
    nlinarith [Nat.zero_le (L^2),Nat.zero_le (L^3),Nat.zero_le (L^4)]
  · exact hp'.le
  · exact hsq
  · exact_mod_cast hne 10 (by decide) (by omega)
  · exact mul_ne_zero (by exact_mod_cast hne 99 (by decide) (by omega)) (by exact_mod_cast hne 10 (by decide) (by omega))
  · exact Nat.div_mul_le_self _ _
  · exact enough p.primeCounting p (L+1) (by omega) hs hsq


private abbrev HasPal (n p : ℕ) :=
  ∃ m : ℕ, 0 < m ∧ (Nat.digits 10 m).length = n ∧ (Nat.digits 10 m).Palindrome ∧ p ∣ m

-- The short certificate is a nonzero outer decimal word, padded by zeros centrally.
def tested (p n x : ℕ) : Bool :=
  let d := Nat.digits 10 x
  decide (0 < x ∧ 2*d.length ≤ n ∧
    (x*10^(n-d.length)+Nat.ofDigits 10 d.reverse)%p=0)

private theorem tested_sound {p n x : ℕ} (ok : tested p n x) : HasPal n p := by
  let d := Nat.digits 10 x
  let blanks := n-2*d.length
  let word := (d.reverse ++ List.replicate blanks 0) ++ d
  have hh : 0<x ∧ 2*d.length ≤ n ∧ (x*10^(n-d.length)+Nat.ofDigits 10 d.reverse)%p=0 :=
    of_decide_eq_true ok
  obtain ⟨hx,hn,hp⟩ := hh
  have hd : d≠[] := Nat.digits_ne_nil_iff_ne_zero.mpr hx.ne'
  have hdigit : Nat.digits 10 (Nat.ofDigits 10 word)=word := by
    apply Nat.digits_ofDigits 10 (by decide)
    · intro a ha
      simp [word] at ha
      have H : ∀ i ∈ d, i<10 := fun i hi => Nat.digits_lt_base (by decide : 1 < 10) hi
      grind
    · intro h
      exact (List.getLast_append_of_ne_nil _ hd).trans_ne (Nat.getLast_digit_ne_zero 10 hx.ne')
  refine ⟨Nat.ofDigits 10 word,?_,?_,?_,?_⟩
  · show 0 < Nat.ofDigits 10 word
    by_contra! h0
    have hz : Nat.ofDigits 10 word=0 := by omega
    rw [hz,Nat.digits_zero] at hdigit
    have := List.length_eq_zero_iff.mpr hdigit.symm
    simp [word] at this
    grind
  · rw [hdigit];simp [word,blanks];omega
  · rw [hdigit];apply List.Palindrome.of_reverse_eq
    simp [word,List.append_assoc]
  · have he : Nat.ofDigits 10 word = x*10^(n-d.length)+Nat.ofDigits 10 d.reverse := by
      have H : d.length+blanks = n-d.length := by dsimp [blanks];omega
      rw [←H]
      simp [word,Nat.ofDigits_append,Nat.ofDigits_replicate_zero,d,Nat.ofDigits_digits,pow_add]
      ring
    rw [he];exact Nat.dvd_of_mod_eq_zero hp

def fastPrime (p : ℕ) : Bool :=
  if 317 < p ∧ p ≤ 100000 then decide (p.Coprime (Nat.factorial 317)) else decide p.Prime

private theorem fastPrime_iff (p : ℕ) : fastPrime p = true ↔ p.Prime := by
  unfold fastPrime
  split_ifs with h
  · simp only [decide_eq_true_eq]
    refine ⟨fun hc => Nat.prime_def_le_sqrt.mpr ⟨by omega,?_⟩, fun hp => hp.coprime_factorial_of_lt h.1⟩
    intro t ht hu hd
    have ht' : t ≤ 317 := by
      have sq : p.sqrt < 318 := Nat.sqrt_lt.mpr (by omega)
      omega
    have bad := Nat.dvd_gcd hd (Nat.dvd_factorial (by omega : 0<t) ht')
    rw [hc.gcd_eq_one] at bad
    have := Nat.le_of_dvd (by decide : 0<1) bad
    omega
  · simp

-- Rank denotes the number of primes strictly below the current candidate.
def scan (p rank : ℕ) : List ℕ → Bool
  | [] => true
  | x :: xs => if fastPrime p then tested p (rank+1) x && scan (p+1) (rank+1) xs
               else scan (p+1) rank xs

private theorem scan_sound (xs : List ℕ) (p : ℕ) (ok : scan p p.primeCounting' xs) :
    ∀ y, p ≤ y → y < p+xs.length → y.Prime → HasPal y.primeCounting y := by
  induction xs generalizing p with
  | nil => simp;omega
  | cons x xs ih =>
    intro y h₁ h₂ hy
    simp only [List.length_cons] at h₂
    have hr : (p+1).primeCounting' = p.primeCounting' + if p.Prime then 1 else 0 := Nat.count_succ _ _
    by_cases hp : p.Prime
    · simp [scan,fastPrime_iff,hp] at ok
      simp [hp] at hr
      by_cases he : y=p
      · subst y
        change HasPal (p+1).primeCounting' p
        rw [hr]
        exact tested_sound ok.1
      · apply ih (p+1) _ y (by omega) (by omega) hy
        rw [hr]; exact ok.2
    · simp [scan,fastPrime_iff,hp] at ok
      simp [hp] at hr
      apply ih (p+1) _ y (by grind) (by omega) hy
      rwa [hr]

def countFrom (start : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => countFrom start k + (fastPrime (start+k)).toNat

private theorem count_step (start k : ℕ) :
    (start+k).primeCounting' = start.primeCounting' + countFrom start k := by
  induction k with
  | zero => simp [countFrom]
  | succ k ih =>
    rw [Nat.add_succ,show (start+k+1).primeCounting' =
      (start+k).primeCounting' + (if (start+k).Prime then 1 else 0) by apply Nat.count_succ, ih]
    by_cases h : (start+k).Prime
    · have H := (fastPrime_iff _).mpr h
      simp [countFrom,H,h,Nat.add_assoc]
    · have H : fastPrime (start+k)=false := by cases hh : fastPrime (start+k) <;> simp_all [fastPrime_iff]
      simp [countFrom,H,h,Nat.add_assoc]

/-- One counting block: `π' b` from `π' a` and a kernel count of the primes in `[a, b)`. -/
private theorem rk {a v : ℕ} (b w : ℕ) (h : a.primeCounting' = v) (hab : a ≤ b := by norm_num)
    (hc : countFrom a (b - a) = w - v := by decide +kernel) (hw : v ≤ w := by norm_num) :
    b.primeCounting' = w := by
  have := count_step a (b - a)
  rw [Nat.add_sub_cancel' hab, h, hc] at this
  omega

set_option maxRecDepth 8000 in
private theorem rank19 : Nat.primeCounting' 19 = 7 := rk (a := 0) (v := 0) _ _ rfl
set_option maxRecDepth 8000 in
private theorem rank147 : Nat.primeCounting' 147 = 34 := rk _ _ rank19
set_option maxRecDepth 8000 in
private theorem rank275 : Nat.primeCounting' 275 = 58 := rk _ _ rank147
set_option maxRecDepth 8000 in
private theorem rank403 : Nat.primeCounting' 403 = 79 := rk _ _ rank275
set_option maxRecDepth 8000 in
private theorem rank531 : Nat.primeCounting' 531 = 99 := rk _ _ rank403
set_option maxRecDepth 8000 in
private theorem rank659 : Nat.primeCounting' 659 = 119 := rk _ _ rank531
set_option maxRecDepth 8000 in
private theorem rank787 : Nat.primeCounting' 787 = 137 := rk _ _ rank659
set_option maxRecDepth 8000 in
private theorem rank915 : Nat.primeCounting' 915 = 156 := rk _ _ rank787
set_option maxRecDepth 8000 in
private theorem rank1043 : Nat.primeCounting' 1043 = 175 := rk _ _ rank915
set_option maxRecDepth 8000 in
private theorem rank1171 : Nat.primeCounting' 1171 = 192 := rk _ _ rank1043
set_option maxRecDepth 8000 in
private theorem rank1299 : Nat.primeCounting' 1299 = 211 := rk _ _ rank1171
set_option maxRecDepth 8000 in
private theorem rank1427 : Nat.primeCounting' 1427 = 224 := rk _ _ rank1299
set_option maxRecDepth 8000 in
private theorem rank1555 : Nat.primeCounting' 1555 = 245 := rk _ _ rank1427
set_option maxRecDepth 8000 in
private theorem rank1683 : Nat.primeCounting' 1683 = 263 := rk _ _ rank1555
set_option maxRecDepth 8000 in
private theorem rank1811 : Nat.primeCounting' 1811 = 279 := rk _ _ rank1683
set_option maxRecDepth 8000 in
private theorem rank1939 : Nat.primeCounting' 1939 = 295 := rk _ _ rank1811
set_option maxRecDepth 8000 in
private theorem rank2067 : Nat.primeCounting' 2067 = 311 := rk _ _ rank1939
set_option maxRecDepth 8000 in
private theorem rank2195 : Nat.primeCounting' 2195 = 327 := rk _ _ rank2067
set_option maxRecDepth 8000 in
private theorem rank2323 : Nat.primeCounting' 2323 = 344 := rk _ _ rank2195
set_option maxRecDepth 8000 in
private theorem rank2451 : Nat.primeCounting' 2451 = 363 := rk _ _ rank2323
set_option maxRecDepth 8000 in
private theorem rank2579 : Nat.primeCounting' 2579 = 375 := rk _ _ rank2451
set_option maxRecDepth 8000 in
private theorem rank2707 : Nat.primeCounting' 2707 = 393 := rk _ _ rank2579
set_option maxRecDepth 8000 in
private theorem rank2835 : Nat.primeCounting' 2835 = 411 := rk _ _ rank2707
set_option maxRecDepth 8000 in
private theorem rank2963 : Nat.primeCounting' 2963 = 426 := rk _ _ rank2835
set_option maxRecDepth 8000 in
private theorem rank3091 : Nat.primeCounting' 3091 = 442 := rk _ _ rank2963
set_option maxRecDepth 8000 in
private theorem rank3219 : Nat.primeCounting' 3219 = 455 := rk _ _ rank3091
set_option maxRecDepth 8000 in
private theorem rank3347 : Nat.primeCounting' 3347 = 471 := rk _ _ rank3219
set_option maxRecDepth 8000 in
private theorem rank3475 : Nat.primeCounting' 3475 = 487 := rk _ _ rank3347
set_option maxRecDepth 8000 in
private theorem rank3603 : Nat.primeCounting' 3603 = 503 := rk _ _ rank3475
set_option maxRecDepth 8000 in
private theorem rank3731 : Nat.primeCounting' 3731 = 520 := rk _ _ rank3603
set_option maxRecDepth 8000 in
private theorem rank3859 : Nat.primeCounting' 3859 = 535 := rk _ _ rank3731
set_option maxRecDepth 8000 in
private theorem rank3987 : Nat.primeCounting' 3987 = 549 := rk _ _ rank3859
set_option maxRecDepth 8000 in
private theorem rank4115 : Nat.primeCounting' 4115 = 566 := rk _ _ rank3987
set_option maxRecDepth 8000 in
private theorem rank4243 : Nat.primeCounting' 4243 = 581 := rk _ _ rank4115
set_option maxRecDepth 8000 in
private theorem rank4371 : Nat.primeCounting' 4371 = 596 := rk _ _ rank4243
set_option maxRecDepth 8000 in
private theorem rank4499 : Nat.primeCounting' 4499 = 610 := rk _ _ rank4371
set_option maxRecDepth 8000 in
private theorem rank4627 : Nat.primeCounting' 4627 = 624 := rk _ _ rank4499
set_option maxRecDepth 8000 in
private theorem rank4755 : Nat.primeCounting' 4755 = 640 := rk _ _ rank4627
set_option maxRecDepth 8000 in
private theorem rank4883 : Nat.primeCounting' 4883 = 653 := rk _ _ rank4755
set_option maxRecDepth 8000 in
private theorem rank5011 : Nat.primeCounting' 5011 = 671 := rk _ _ rank4883
set_option maxRecDepth 8000 in
private theorem rank5139 : Nat.primeCounting' 5139 = 685 := rk _ _ rank5011
set_option maxRecDepth 8000 in
private theorem rank5267 : Nat.primeCounting' 5267 = 698 := rk _ _ rank5139
set_option maxRecDepth 8000 in
private theorem rank5395 : Nat.primeCounting' 5395 = 711 := rk _ _ rank5267
set_option maxRecDepth 8000 in
private theorem rank5523 : Nat.primeCounting' 5523 = 730 := rk _ _ rank5395
set_option maxRecDepth 8000 in
private theorem rank5651 : Nat.primeCounting' 5651 = 742 := rk _ _ rank5523
set_option maxRecDepth 8000 in
private theorem rank5779 : Nat.primeCounting' 5779 = 757 := rk _ _ rank5651
set_option maxRecDepth 8000 in
private theorem rank5907 : Nat.primeCounting' 5907 = 777 := rk _ _ rank5779
set_option maxRecDepth 8000 in
private theorem rank6035 : Nat.primeCounting' 6035 = 786 := rk _ _ rank5907
set_option maxRecDepth 8000 in
private theorem rank6163 : Nat.primeCounting' 6163 = 802 := rk _ _ rank6035
set_option maxRecDepth 8000 in
private theorem rank6291 : Nat.primeCounting' 6291 = 818 := rk _ _ rank6163
set_option maxRecDepth 8000 in
private theorem rank6419 : Nat.primeCounting' 6419 = 834 := rk _ _ rank6291
set_option maxRecDepth 8000 in
private theorem rank6547 : Nat.primeCounting' 6547 = 844 := rk _ _ rank6419
set_option maxRecDepth 8000 in
private theorem rank6675 : Nat.primeCounting' 6675 = 860 := rk _ _ rank6547
set_option maxRecDepth 8000 in
private theorem rank6803 : Nat.primeCounting' 6803 = 875 := rk _ _ rank6675
set_option maxRecDepth 8000 in
private theorem rank6931 : Nat.primeCounting' 6931 = 890 := rk _ _ rank6803
set_option maxRecDepth 8000 in
private theorem rank7000 : Nat.primeCounting' 7000 = 900 := rk _ _ rank6931
set_option maxRecDepth 8000 in
private theorem rank7256 : Nat.primeCounting' 7256 = 928 := rk _ _ rank7000
set_option maxRecDepth 8000 in
private theorem rank7389 : Nat.primeCounting' 7389 = 938 := rk _ _ rank7256
set_option maxRecDepth 8000 in
private theorem rank7645 : Nat.primeCounting' 7645 = 970 := rk _ _ rank7389
set_option maxRecDepth 8000 in
private theorem rank7901 : Nat.primeCounting' 7901 = 997 := rk _ _ rank7645
set_option maxRecDepth 8000 in
private theorem rank7908 : Nat.primeCounting' 7908 = 999 := rk _ _ rank7901
set_option maxRecDepth 8000 in
private theorem rank8164 : Nat.primeCounting' 8164 = 1024 := rk _ _ rank7908
set_option maxRecDepth 8000 in
private theorem rank8420 : Nat.primeCounting' 8420 = 1052 := rk _ _ rank8164
set_option maxRecDepth 8000 in
private theorem rank8676 : Nat.primeCounting' 8676 = 1079 := rk _ _ rank8420
set_option maxRecDepth 8000 in
private theorem rank8932 : Nat.primeCounting' 8932 = 1110 := rk _ _ rank8676
set_option maxRecDepth 8000 in
private theorem rank9188 : Nat.primeCounting' 9188 = 1139 := rk _ _ rank8932
set_option maxRecDepth 8000 in
private theorem rank9210 : Nat.primeCounting' 9210 = 1142 := rk _ _ rank9188
set_option maxRecDepth 8000 in
private theorem rank9466 : Nat.primeCounting' 9466 = 1172 := rk _ _ rank9210
set_option maxRecDepth 8000 in
private theorem rank9722 : Nat.primeCounting' 9722 = 1199 := rk _ _ rank9466
set_option maxRecDepth 8000 in
private theorem rank9978 : Nat.primeCounting' 9978 = 1229 := rk _ _ rank9722
set_option maxRecDepth 8000 in
private theorem rank10000 : Nat.primeCounting' 10000 = 1229 := rk _ _ rank9978
set_option maxRecDepth 8000 in
private theorem rank10100 : Nat.primeCounting' 10100 = 1240 := rk _ _ rank10000
set_option maxRecDepth 8000 in
private theorem rank10302 : Nat.primeCounting' 10302 = 1263 := rk _ _ rank10100
set_option maxRecDepth 8000 in
private theorem rank10558 : Nat.primeCounting' 10558 = 1288 := rk _ _ rank10302
set_option maxRecDepth 8000 in
private theorem rank10608 : Nat.primeCounting' 10608 = 1294 := rk _ _ rank10558
set_option maxRecDepth 8000 in
private theorem rank10864 : Nat.primeCounting' 10864 = 1321 := rk _ _ rank10608
set_option maxRecDepth 8000 in
private theorem rank10916 : Nat.primeCounting' 10916 = 1327 := rk _ _ rank10864
set_option maxRecDepth 8000 in
private theorem rank11172 : Nat.primeCounting' 11172 = 1353 := rk _ _ rank10916
set_option maxRecDepth 8000 in
private theorem rank11428 : Nat.primeCounting' 11428 = 1378 := rk _ _ rank11172
set_option maxRecDepth 8000 in
private theorem rank11442 : Nat.primeCounting' 11442 = 1379 := rk _ _ rank11428
set_option maxRecDepth 8000 in
private theorem rank11698 : Nat.primeCounting' 11698 = 1403 := rk _ _ rank11442
set_option maxRecDepth 8000 in
private theorem rank11954 : Nat.primeCounting' 11954 = 1433 := rk _ _ rank11698
set_option maxRecDepth 8000 in
private theorem rank12086 : Nat.primeCounting' 12086 = 1446 := rk _ _ rank11954
set_option maxRecDepth 8000 in
private theorem rank12342 : Nat.primeCounting' 12342 = 1473 := rk _ _ rank12086
set_option maxRecDepth 8000 in
private theorem rank12598 : Nat.primeCounting' 12598 = 1504 := rk _ _ rank12342
set_option maxRecDepth 8000 in
private theorem rank12854 : Nat.primeCounting' 12854 = 1532 := rk _ _ rank12598
set_option maxRecDepth 8000 in
private theorem rank13110 : Nat.primeCounting' 13110 = 1560 := rk _ _ rank12854
set_option maxRecDepth 8000 in
private theorem rank13366 : Nat.primeCounting' 13366 = 1585 := rk _ _ rank13110
set_option maxRecDepth 8000 in
private theorem rank13622 : Nat.primeCounting' 13622 = 1610 := rk _ _ rank13366
set_option maxRecDepth 8000 in
private theorem rank13682 : Nat.primeCounting' 13682 = 1616 := rk _ _ rank13622
set_option maxRecDepth 8000 in
private theorem rank13938 : Nat.primeCounting' 13938 = 1648 := rk _ _ rank13682
set_option maxRecDepth 8000 in
private theorem rank14194 : Nat.primeCounting' 14194 = 1669 := rk _ _ rank13938
set_option maxRecDepth 8000 in
private theorem rank14450 : Nat.primeCounting' 14450 = 1695 := rk _ _ rank14194
set_option maxRecDepth 8000 in
private theorem rank14706 : Nat.primeCounting' 14706 = 1720 := rk _ _ rank14450
set_option maxRecDepth 8000 in
private theorem rank14962 : Nat.primeCounting' 14962 = 1752 := rk _ _ rank14706
set_option maxRecDepth 8000 in
private theorem rank15218 : Nat.primeCounting' 15218 = 1776 := rk _ _ rank14962
set_option maxRecDepth 8000 in
private theorem rank15474 : Nat.primeCounting' 15474 = 1808 := rk _ _ rank15218
set_option maxRecDepth 8000 in
private theorem rank15730 : Nat.primeCounting' 15730 = 1832 := rk _ _ rank15474
set_option maxRecDepth 8000 in
private theorem rank15986 : Nat.primeCounting' 15986 = 1861 := rk _ _ rank15730
set_option maxRecDepth 8000 in
private theorem rank16242 : Nat.primeCounting' 16242 = 1887 := rk _ _ rank15986
set_option maxRecDepth 8000 in
private theorem rank16498 : Nat.primeCounting' 16498 = 1912 := rk _ _ rank16242
set_option maxRecDepth 8000 in
private theorem rank16618 : Nat.primeCounting' 16618 = 1921 := rk _ _ rank16498
set_option maxRecDepth 8000 in
private theorem rank16874 : Nat.primeCounting' 16874 = 1945 := rk _ _ rank16618
set_option maxRecDepth 8000 in
private theorem rank17130 : Nat.primeCounting' 17130 = 1974 := rk _ _ rank16874
set_option maxRecDepth 8000 in
private theorem rank17386 : Nat.primeCounting' 17386 = 1998 := rk _ _ rank17130
set_option maxRecDepth 8000 in
private theorem rank17642 : Nat.primeCounting' 17642 = 2027 := rk _ _ rank17386
set_option maxRecDepth 8000 in
private theorem rank17898 : Nat.primeCounting' 17898 = 2050 := rk _ _ rank17642
set_option maxRecDepth 8000 in
private theorem rank18154 : Nat.primeCounting' 18154 = 2081 := rk _ _ rank17898
set_option maxRecDepth 8000 in
private theorem rank18410 : Nat.primeCounting' 18410 = 2108 := rk _ _ rank18154
set_option maxRecDepth 8000 in
private theorem rank18666 : Nat.primeCounting' 18666 = 2131 := rk _ _ rank18410
set_option maxRecDepth 8000 in
private theorem rank18922 : Nat.primeCounting' 18922 = 2154 := rk _ _ rank18666
set_option maxRecDepth 8000 in
private theorem rank19178 : Nat.primeCounting' 19178 = 2174 := rk _ _ rank18922
set_option maxRecDepth 8000 in
private theorem rank19434 : Nat.primeCounting' 19434 = 2203 := rk _ _ rank19178
set_option maxRecDepth 8000 in
private theorem rank19690 : Nat.primeCounting' 19690 = 2228 := rk _ _ rank19434
set_option maxRecDepth 8000 in
private theorem rank19946 : Nat.primeCounting' 19946 = 2254 := rk _ _ rank19690
set_option maxRecDepth 8000 in
private theorem rank20202 : Nat.primeCounting' 20202 = 2285 := rk _ _ rank19946
set_option maxRecDepth 8000 in
private theorem rank20458 : Nat.primeCounting' 20458 = 2310 := rk _ _ rank20202
set_option maxRecDepth 8000 in
private theorem rank20714 : Nat.primeCounting' 20714 = 2331 := rk _ _ rank20458
set_option maxRecDepth 8000 in
private theorem rank20970 : Nat.primeCounting' 20970 = 2358 := rk _ _ rank20714
set_option maxRecDepth 8000 in
private theorem rank21226 : Nat.primeCounting' 21226 = 2386 := rk _ _ rank20970
set_option maxRecDepth 8000 in
private theorem rank21482 : Nat.primeCounting' 21482 = 2408 := rk _ _ rank21226
set_option maxRecDepth 8000 in
private theorem rank21738 : Nat.primeCounting' 21738 = 2438 := rk _ _ rank21482
set_option maxRecDepth 8000 in
private theorem rank21994 : Nat.primeCounting' 21994 = 2463 := rk _ _ rank21738
set_option maxRecDepth 8000 in
private theorem rank22250 : Nat.primeCounting' 22250 = 2491 := rk _ _ rank21994
set_option maxRecDepth 8000 in
private theorem rank22506 : Nat.primeCounting' 22506 = 2516 := rk _ _ rank22250
set_option maxRecDepth 8000 in
private theorem rank22762 : Nat.primeCounting' 22762 = 2543 := rk _ _ rank22506
set_option maxRecDepth 8000 in
private theorem rank23018 : Nat.primeCounting' 23018 = 2567 := rk _ _ rank22762
set_option maxRecDepth 8000 in
private theorem rank23274 : Nat.primeCounting' 23274 = 2594 := rk _ _ rank23018
set_option maxRecDepth 8000 in
private theorem rank23530 : Nat.primeCounting' 23530 = 2614 := rk _ _ rank23274
set_option maxRecDepth 8000 in
private theorem rank23786 : Nat.primeCounting' 23786 = 2645 := rk _ _ rank23530
set_option maxRecDepth 8000 in
private theorem rank23852 : Nat.primeCounting' 23852 = 2652 := rk _ _ rank23786
private def sparse (n : ℕ) (l : List (ℕ × ℕ)) : List ℕ :=
  l.foldl (fun a p => a.set p.1 p.2) (List.replicate n 0)

private theorem smallAux (lo k hi : ℕ) (xs : List ℕ) (hr : lo.primeCounting' = k)
    (p : ℕ) (hp : p.Prime) (hl : lo ≤ p) (hu : p < hi)
    (ok : scan lo k xs := by decide +kernel)
    (hlen : hi ≤ lo + xs.length := by decide +kernel) :
    HasPal p.primeCounting p := by
  apply scan_sound xs lo _ p hl _ hp
  · rwa [hr]
  · exact lt_of_lt_of_le hu hlen

set_option maxRecDepth 8000 in
private theorem small19 (p : ℕ) (hp : p.Prime) (hl : 19 ≤ p) (hu : p < 147) : HasPal p.primeCounting p := by
  let xs : List ℕ := sparse 128 [(0,23),(4,58),(10,35),(12,56),(18,21),(22,289),(24,115),(28,87),(34,41),(40,87),(42,53),(48,54),(52,47),(54,1),(60,21),(64,32),(70,11),(78,56),(82,101),(84,184),(88,34),(90,154),(94,13),(108,589),(112,126),(118,95),(120,104)]
  exact smallAux 19 7 147 xs rank19 p hp hl hu
set_option maxRecDepth 8000 in
private theorem small147 (p : ℕ) (hp : p.Prime) (hl : 147 ≤ p) (hu : p < 275) : HasPal p.primeCounting p := by
  let xs : List ℕ := sparse 128 [(2,108),(4,38),(10,586),(16,319),(20,352),(26,71),(32,118),(34,126),(44,122),(46,15),(50,126),(52,559),(64,11),(76,299),(80,225),(82,98),(86,107),(92,519),(94,397),(104,179),(110,166),(116,172),(122,349),(124,899)]
  exact smallAux 147 34 275 xs rank147 p hp hl hu
set_option maxRecDepth 8000 in
private theorem small275 (p : ℕ) (hp : p.Prime) (hl : 275 ≤ p) (hu : p < 403) : HasPal p.primeCounting p := by
  let xs : List ℕ := sparse 128 [(2,112),(6,6049),(8,793),(18,354),(32,184),(36,38),(38,313),(42,95),(56,322),(62,405),(72,725),(74,198),(78,129),(84,351),(92,51),(98,95),(104,156),(108,106),(114,433),(122,175),(126,478)]
  exact smallAux 275 58 403 xs rank275 p hp hl hu
set_option maxRecDepth 8000 in
private theorem small403 (p : ℕ) (hp : p.Prime) (hl : 403 ≤ p) (hu : p < 531) : HasPal p.primeCounting p := by
  let xs : List ℕ := sparse 128 [(6,397),(16,276),(18,305),(28,859),(30,427),(36,878),(40,302),(46,129),(54,165),(58,1238),(60,337),(64,15),(76,1184),(84,127),(88,102),(96,155),(100,192),(106,583),(118,1895),(120,542)]
  exact smallAux 403 79 531 xs rank403 p hp hl hu
set_option maxRecDepth 8000 in
private theorem small531 (p : ℕ) (hp : p.Prime) (hl : 531 ≤ p) (hu : p < 659) : HasPal p.primeCounting p := by
  let xs : List ℕ := sparse 128 [(10,901),(16,809),(26,124),(32,601),(38,275),(40,744),(46,1614),(56,2509),(62,753),(68,3677),(70,559),(76,234),(82,148),(86,706),(88,495),(100,1106),(110,1001),(112,869),(116,275),(122,225)]
  exact smallAux 531 99 659 xs rank531 p hp hl hu
set_option maxRecDepth 8000 in
private theorem small659 (p : ℕ) (hp : p.Prime) (hl : 659 ≤ p) (hu : p < 787) : HasPal p.primeCounting p := by
  let xs : List ℕ := sparse 128 [(0,331),(2,931),(14,388),(18,87),(24,1946),(32,531),(42,374),(50,132),(60,1269),(68,357),(74,728),(80,795),(84,13),(92,2859),(98,757),(102,477),(110,893),(114,857)]
  exact smallAux 659 119 787 xs rank659 p hp hl hu
set_option maxRecDepth 8000 in
private theorem small787 (p : ℕ) (hp : p.Prime) (hl : 787 ≤ p) (hu : p < 915) : HasPal p.primeCounting p := by
  let xs : List ℕ := sparse 128 [(0,702),(10,797),(22,384),(24,612),(34,586),(36,1588),(40,1435),(42,156),(52,3357),(66,1745),(70,47),(72,9405),(76,467),(90,758),(94,897),(96,127),(100,956),(120,10759),(124,67)]
  exact smallAux 787 137 915 xs rank787 p hp hl hu
set_option maxRecDepth 8000 in
private theorem small915 (p : ℕ) (hp : p.Prime) (hl : 915 ≤ p) (hu : p < 1043) : HasPal p.primeCounting p := by
  let xs : List ℕ := sparse 128 [(4,919),(14,929),(22,128),(26,814),(32,611),(38,219),(52,11),(56,673),(62,1285),(68,441),(76,419),(82,11145),(94,1299),(98,473),(104,1156),(106,331),(116,129),(118,617),(124,1779)]
  exact smallAux 915 156 1043 xs rank915 p hp hl hu
set_option maxRecDepth 8000 in
private theorem small1043 (p : ℕ) (hp : p.Prime) (hl : 1043 ≤ p) (hu : p < 1171) : HasPal p.primeCounting p := by
  let xs : List ℕ := sparse 128 [(6,1395),(8,3948),(18,2443),(20,2494),(26,1341),(44,421),(48,1338),(50,1062),(54,1226),(60,2792),(66,1158),(74,1618),(80,15),(86,1024),(108,1195),(110,708),(120,872)]
  exact smallAux 1043 175 1171 xs rank1043 p hp hl hu
set_option maxRecDepth 8000 in
private theorem small1171 (p : ℕ) (hp : p.Prime) (hl : 1171 ≤ p) (hu : p < 1299) : HasPal p.primeCounting p := by
  let xs : List ℕ := sparse 128 [(0,1066),(10,45),(16,27),(22,2564),(30,528),(42,956),(46,1953),(52,1191),(58,839),(60,1253),(66,1167),(78,41),(88,489),(106,413),(108,364),(112,1406),(118,578),(120,1939),(126,541)]
  exact smallAux 1171 192 1299 xs rank1171 p hp hl hu
set_option maxRecDepth 8000 in
private theorem small1299 (p : ℕ) (hp : p.Prime) (hl : 1299 ≤ p) (hu : p < 1427) : HasPal p.primeCounting p := by
  let xs : List ℕ := sparse 128 [(2,1639),(4,2911),(8,2891),(20,2454),(22,437),(28,1222),(62,8502),(68,105),(74,8115),(82,1434),(100,1033),(110,1803),(124,1744)]
  exact smallAux 1299 211 1427 xs rank1299 p hp hl hu
set_option maxRecDepth 8000 in
private theorem small1427 (p : ℕ) (hp : p.Prime) (hl : 1427 ≤ p) (hu : p < 1555) : HasPal p.primeCounting p := by
  let xs : List ℕ := sparse 128 [(0,1296),(2,1778),(6,4313),(12,931),(20,509),(24,1783),(26,499),(32,722),(44,1928),(54,531),(56,1269),(60,2887),(62,2333),(66,118),(72,156),(84,76),(96,1246),(104,1172),(116,1063),(122,5886),(126,3562)]
  exact smallAux 1427 224 1555 xs rank1427 p hp hl hu
set_option maxRecDepth 8000 in
private theorem small1555 (p : ℕ) (hp : p.Prime) (hl : 1555 ≤ p) (hu : p < 1683) : HasPal p.primeCounting p := by
  let xs : List ℕ := sparse 128 [(4,1047),(12,2551),(16,726),(24,3842),(28,2096),(42,391),(46,1451),(52,23),(54,1327),(58,194),(64,841),(66,2991),(72,3273),(82,1987),(102,2702),(108,6053),(112,944),(114,2643)]
  exact smallAux 1555 245 1683 xs rank1555 p hp hl hu
set_option maxRecDepth 8000 in
private theorem small1683 (p : ℕ) (hp : p.Prime) (hl : 1683 ≤ p) (hu : p < 1811) : HasPal p.primeCounting p := by
  let xs : List ℕ := sparse 128 [(10,493),(14,2259),(16,561),(26,1613),(38,3991),(40,4392),(50,3017),(58,1292),(64,2561),(70,1317),(76,2012),(94,1248),(100,472),(104,2277),(106,558),(118,907)]
  exact smallAux 1683 263 1811 xs rank1683 p hp hl hu
set_option maxRecDepth 8000 in
private theorem small1811 (p : ℕ) (hp : p.Prime) (hl : 1811 ≤ p) (hu : p < 1939) : HasPal p.primeCounting p := by
  let xs : List ℕ := sparse 128 [(0,765),(12,2571),(20,229),(36,2325),(50,5026),(56,6594),(60,1123),(62,6299),(66,5685),(68,3127),(78,427),(90,51),(96,1982),(102,114),(120,1235),(122,562)]
  exact smallAux 1811 279 1939 xs rank1811 p hp hl hu
set_option maxRecDepth 8000 in
private theorem small1939 (p : ℕ) (hp : p.Prime) (hl : 1939 ≤ p) (hu : p < 2067) : HasPal p.primeCounting p := by
  let xs : List ℕ := sparse 128 [(10,965),(12,645),(34,1596),(40,796),(48,5519),(54,3242),(58,1248),(60,56),(64,2892),(72,12894),(78,695),(88,1072),(90,1096),(100,3718),(114,2579),(124,4705)]
  exact smallAux 1939 295 2067 xs rank1939 p hp hl hu
set_option maxRecDepth 8000 in
private theorem small2067 (p : ℕ) (hp : p.Prime) (hl : 2067 ≤ p) (hu : p < 2195) : HasPal p.primeCounting p := by
  let xs : List ℕ := sparse 128 [(2,4125),(14,2117),(16,927),(20,3739),(22,912),(32,738),(44,258),(46,7016),(62,1376),(64,1517),(70,614),(74,1857),(76,3662),(86,5201),(94,1909),(112,49)]
  exact smallAux 2067 311 2195 xs rank2067 p hp hl hu
set_option maxRecDepth 8000 in
private theorem small2195 (p : ℕ) (hp : p.Prime) (hl : 2195 ≤ p) (hu : p < 2323) : HasPal p.primeCounting p := by
  let xs : List ℕ := sparse 128 [(8,1593),(12,1732),(18,184),(26,2005),(42,1363),(44,1641),(48,56),(56,157),(72,15045),(74,6769),(78,12417),(86,1969),(92,12169),(98,2689),(102,8953),(114,1171),(116,3364)]
  exact smallAux 2195 327 2323 xs rank2195 p hp hl hu
set_option maxRecDepth 8000 in
private theorem small2323 (p : ℕ) (hp : p.Prime) (hl : 2323 ≤ p) (hu : p < 2451) : HasPal p.primeCounting p := by
  let xs : List ℕ := sparse 128 [(10,11538),(16,1411),(18,1593),(24,775),(28,572),(34,35),(48,7588),(54,1515),(58,2016),(60,2032),(66,438),(70,2308),(76,4795),(88,4009),(94,2891),(100,5998),(114,765),(118,1146),(124,188)]
  exact smallAux 2323 344 2451 xs rank2323 p hp hl hu
set_option maxRecDepth 8000 in
private theorem small2451 (p : ℕ) (hp : p.Prime) (hl : 2451 ≤ p) (hu : p < 2579) : HasPal p.primeCounting p := by
  let xs : List ℕ := sparse 128 [(8,2415),(16,3472),(22,7779),(26,827),(52,3329),(70,10789),(80,11936),(88,7937),(92,2319),(98,89),(100,7477),(106,1376)]
  exact smallAux 2451 363 2579 xs rank2451 p hp hl hu
set_option maxRecDepth 8000 in
private theorem small2579 (p : ℕ) (hp : p.Prime) (hl : 2579 ≤ p) (hu : p < 2707) : HasPal p.primeCounting p := by
  let xs : List ℕ := sparse 128 [(0,445),(12,1067),(14,1717),(30,385),(38,1283),(42,892),(54,894),(68,1316),(78,6498),(80,1083),(84,3233),(92,167),(98,5942),(104,2989),(108,9813),(110,1031),(114,13453),(120,5211)]
  exact smallAux 2579 375 2707 xs rank2579 p hp hl hu
set_option maxRecDepth 8000 in
private theorem small2707 (p : ℕ) (hp : p.Prime) (hl : 2707 ≤ p) (hu : p < 2835) : HasPal p.primeCounting p := by
  let xs : List ℕ := sparse 128 [(0,1266),(4,823),(6,1444),(12,1511),(22,2914),(24,4019),(34,3676),(42,4661),(46,1153),(60,2736),(70,6781),(82,1474),(84,10753),(90,934),(94,2753),(96,3283),(112,7828),(126,965)]
  exact smallAux 2707 393 2835 xs rank2707 p hp hl hu
set_option maxRecDepth 8000 in
private theorem small2835 (p : ℕ) (hp : p.Prime) (hl : 2835 ≤ p) (hu : p < 2963) : HasPal p.primeCounting p := by
  let xs : List ℕ := sparse 128 [(2,1368),(8,1905),(16,1317),(22,3076),(26,5071),(44,1524),(52,356),(62,85),(68,5988),(74,1295),(82,4327),(92,896),(104,134),(118,2492),(122,4395)]
  exact smallAux 2835 411 2963 xs rank2835 p hp hl hu
set_option maxRecDepth 8000 in
private theorem small2963 (p : ℕ) (hp : p.Prime) (hl : 2963 ≤ p) (hu : p < 3091) : HasPal p.primeCounting p := by
  let xs : List ℕ := sparse 128 [(0,6978),(6,2845),(8,4354),(36,2858),(38,273),(48,10544),(56,2322),(60,6192),(74,2253),(78,1127),(86,7695),(98,1757),(104,2083),(116,742),(120,4729),(126,9983)]
  exact smallAux 2963 426 3091 xs rank2963 p hp hl hu
set_option maxRecDepth 8000 in
private theorem small3091 (p : ℕ) (hp : p.Prime) (hl : 3091 ≤ p) (hu : p < 3219) : HasPal p.primeCounting p := by
  let xs : List ℕ := sparse 128 [(18,4669),(28,16),(30,6985),(46,100632),(72,153),(76,2201),(78,15098),(90,1157),(96,258),(100,5932),(112,2069),(118,3905),(126,2705)]
  exact smallAux 3091 442 3219 xs rank3091 p hp hl hu
set_option maxRecDepth 8000 in
private theorem small3219 (p : ℕ) (hp : p.Prime) (hl : 3219 ≤ p) (hu : p < 3347) : HasPal p.primeCounting p := by
  let xs : List ℕ := sparse 128 [(2,6378),(10,771),(32,118),(34,2303),(38,4058),(40,1208),(52,4951),(80,1327),(82,263),(88,807),(94,2455),(100,4766),(104,4038),(110,1732),(112,4343),(124,492)]
  exact smallAux 3219 455 3347 xs rank3219 p hp hl hu
set_option maxRecDepth 8000 in
private theorem small3347 (p : ℕ) (hp : p.Prime) (hl : 3347 ≤ p) (hu : p < 3475) : HasPal p.primeCounting p := by
  let xs : List ℕ := sparse 128 [(0,7578),(12,1217),(14,905),(24,20582),(26,10118),(42,11861),(44,4663),(60,1069),(66,122),(86,3283),(102,16495),(110,2152),(114,11806),(116,124),(120,5434),(122,2076)]
  exact smallAux 3347 471 3475 xs rank3347 p hp hl hu
set_option maxRecDepth 8000 in
private theorem small3475 (p : ℕ) (hp : p.Prime) (hl : 3475 ≤ p) (hu : p < 3603) : HasPal p.primeCounting p := by
  let xs : List ℕ := sparse 128 [(16,18),(24,1595),(36,9734),(42,3038),(52,4597),(54,4173),(58,2966),(64,6251),(66,10207),(72,2113),(82,5059),(84,415),(96,1396),(106,4313),(108,4233),(118,3978)]
  exact smallAux 3475 487 3603 xs rank3475 p hp hl hu
set_option maxRecDepth 8000 in
private theorem small3603 (p : ℕ) (hp : p.Prime) (hl : 3603 ≤ p) (hu : p < 3731) : HasPal p.primeCounting p := by
  let xs : List ℕ := sparse 128 [(4,1024),(10,1398),(14,2675),(20,27),(28,14675),(34,4953),(40,3667),(56,3747),(68,112),(70,1057),(74,138),(88,3403),(94,2915),(98,41),(106,6078),(116,12009),(124,4061)]
  exact smallAux 3603 503 3731 xs rank3603 p hp hl hu
set_option maxRecDepth 8000 in
private theorem small3731 (p : ℕ) (hp : p.Prime) (hl : 3731 ≤ p) (hu : p < 3859) : HasPal p.primeCounting p := by
  let xs : List ℕ := sparse 128 [(2,1514),(8,1698),(30,531),(36,1094),(38,5579),(48,997),(62,783),(66,4557),(72,275),(90,2207),(92,6321),(102,665),(116,4661),(120,1698),(122,3964)]
  exact smallAux 3731 520 3859 xs rank3731 p hp hl hu
set_option maxRecDepth 8000 in
private theorem small3859 (p : ℕ) (hp : p.Prime) (hl : 3859 ≤ p) (hu : p < 3987) : HasPal p.primeCounting p := by
  let xs : List ℕ := sparse 128 [(4,2904),(18,5386),(22,582),(30,3377),(48,2788),(52,4159),(58,4045),(60,362),(64,4394),(70,5953),(72,3991),(84,1852),(88,10635),(108,2568)]
  exact smallAux 3859 535 3987 xs rank3859 p hp hl hu
set_option maxRecDepth 8000 in
private theorem small3987 (p : ℕ) (hp : p.Prime) (hl : 3987 ≤ p) (hu : p < 4115) : HasPal p.primeCounting p := by
  let xs : List ℕ := sparse 128 [(2,1158),(14,2515),(16,4572),(20,277),(26,1412),(32,1544),(34,6215),(40,1977),(62,19086),(64,7163),(70,2014),(86,732),(92,1712),(104,4946),(106,101),(112,7412),(124,6562)]
  exact smallAux 3987 549 4115 xs rank3987 p hp hl hu
set_option maxRecDepth 8000 in
private theorem small4115 (p : ℕ) (hp : p.Prime) (hl : 4115 ≤ p) (hu : p < 4243) : HasPal p.primeCounting p := by
  let xs : List ℕ := sparse 128 [(12,155),(14,1862),(18,5042),(24,2594),(38,7544),(42,2815),(44,5991),(62,5746),(86,3655),(96,581),(102,5527),(104,251),(114,765),(116,2272),(126,3891)]
  exact smallAux 4115 566 4243 xs rank4115 p hp hl hu
set_option maxRecDepth 8000 in
private theorem small4243 (p : ℕ) (hp : p.Prime) (hl : 4243 ≤ p) (hu : p < 4371) : HasPal p.primeCounting p := by
  let xs : List ℕ := sparse 128 [(0,9588),(10,694),(16,1623),(18,3237),(28,6951),(30,5386),(40,5336),(46,5347),(54,6494),(84,1206),(94,9237),(96,3122),(106,50079),(114,1457),(120,1319)]
  exact smallAux 4243 581 4371 xs rank4243 p hp hl hu
set_option maxRecDepth 8000 in
private theorem small4371 (p : ℕ) (hp : p.Prime) (hl : 4371 ≤ p) (hu : p < 4499) : HasPal p.primeCounting p := by
  let xs : List ℕ := sparse 128 [(2,1048),(20,1306),(26,5218),(38,1004),(50,3611),(52,6329),(70,6978),(76,2906),(80,7594),(86,1736),(92,8409),(110,14926),(112,7416),(122,2299)]
  exact smallAux 4371 596 4499 xs rank4371 p hp hl hu
set_option maxRecDepth 8000 in
private theorem small4499 (p : ℕ) (hp : p.Prime) (hl : 4499 ≤ p) (hu : p < 4627) : HasPal p.primeCounting p := by
  let xs : List ℕ := sparse 128 [(8,7368),(14,2481),(18,22762),(20,10276),(24,5548),(48,9477),(50,578),(62,1493),(68,5146),(84,3413),(92,857),(98,3512),(104,3853),(122,2071)]
  exact smallAux 4499 610 4627 xs rank4499 p hp hl hu
set_option maxRecDepth 8000 in
private theorem small4627 (p : ℕ) (hp : p.Prime) (hl : 4627 ≤ p) (hu : p < 4755) : HasPal p.primeCounting p := by
  let xs : List ℕ := sparse 128 [(10,4519),(12,614),(16,3343),(22,101212),(24,4491),(30,4417),(36,2368),(46,10177),(52,7392),(64,125),(76,11047),(94,9512),(96,3354),(102,4153),(106,362),(124,4731)]
  exact smallAux 4627 624 4755 xs rank4627 p hp hl hu
set_option maxRecDepth 8000 in
private theorem small4755 (p : ℕ) (hp : p.Prime) (hl : 4755 ≤ p) (hu : p < 4883) : HasPal p.primeCounting p := by
  let xs : List ℕ := sparse 128 [(4,3822),(28,4592),(32,643),(34,2477),(38,2384),(44,3985),(46,375),(58,728),(62,4343),(76,2528),(106,2459),(116,1994),(122,10642)]
  exact smallAux 4755 640 4883 xs rank4755 p hp hl hu
set_option maxRecDepth 8000 in
private theorem small4883 (p : ℕ) (hp : p.Prime) (hl : 4883 ≤ p) (hu : p < 5011) : HasPal p.primeCounting p := by
  let xs : List ℕ := sparse 128 [(6,9095),(20,3083),(26,3679),(36,5511),(48,1264),(50,2575),(54,1616),(60,14622),(68,9307),(74,8037),(84,714),(86,3998),(90,5388),(104,7792),(110,16),(116,8816),(120,3119),(126,5924)]
  exact smallAux 4883 653 5011 xs rank4883 p hp hl hu
set_option maxRecDepth 8000 in
private theorem small5011 (p : ℕ) (hp : p.Prime) (hl : 5011 ≤ p) (hu : p < 5139) : HasPal p.primeCounting p := by
  let xs : List ℕ := sparse 128 [(0,5045),(10,2696),(12,6905),(28,1228),(40,1),(48,1236),(66,2196),(70,5815),(76,3317),(88,2036),(90,2581),(96,6328),(102,11474),(108,1512)]
  exact smallAux 5011 671 5139 xs rank5011 p hp hl hu
set_option maxRecDepth 8000 in
private theorem small5139 (p : ℕ) (hp : p.Prime) (hl : 5139 ≤ p) (hu : p < 5267) : HasPal p.primeCounting p := by
  let xs : List ℕ := sparse 128 [(8,175),(14,4861),(28,8959),(32,14901),(40,9875),(50,10605),(58,5586),(70,2312),(88,2398),(92,8369),(94,1174),(98,50592),(122,6074)]
  exact smallAux 5139 685 5267 xs rank5139 p hp hl hu
set_option maxRecDepth 8000 in
private theorem small5267 (p : ℕ) (hp : p.Prime) (hl : 5267 ≤ p) (hu : p < 5395) : HasPal p.primeCounting p := by
  let xs : List ℕ := sparse 128 [(6,1418),(12,4572),(14,8629),(30,304),(36,11596),(42,4553),(56,20023),(66,4371),(80,10837),(84,1981),(114,8227),(120,5497),(126,6582)]
  exact smallAux 5267 698 5395 xs rank5267 p hp hl hu
set_option maxRecDepth 8000 in
private theorem small5395 (p : ℕ) (hp : p.Prime) (hl : 5395 ≤ p) (hu : p < 5523) : HasPal p.primeCounting p := by
  let xs : List ℕ := sparse 128 [(4,5692),(12,8102),(18,19073),(22,28995),(24,102),(36,1742),(42,13119),(46,3662),(48,3779),(54,5643),(76,7697),(82,5061),(84,45539),(88,16332),(106,5431),(108,75),(112,6536),(124,3085),(126,781)]
  exact smallAux 5395 711 5523 xs rank5395 p hp hl hu
set_option maxRecDepth 8000 in
private theorem small5523 (p : ℕ) (hp : p.Prime) (hl : 5523 ≤ p) (hu : p < 5651) : HasPal p.primeCounting p := by
  let xs : List ℕ := sparse 128 [(4,704),(8,8507),(34,9861),(40,2785),(46,4203),(50,1246),(58,672),(68,394),(100,6567),(116,11312),(118,11832),(124,14788)]
  exact smallAux 5523 730 5651 xs rank5523 p hp hl hu
set_option maxRecDepth 8000 in
private theorem small5651 (p : ℕ) (hp : p.Prime) (hl : 5651 ≤ p) (hu : p < 5779) : HasPal p.primeCounting p := by
  let xs : List ℕ := sparse 128 [(0,1081),(2,8195),(6,2063),(8,10539),(18,9518),(32,24998),(38,4109),(42,15243),(50,7022),(60,568),(66,9825),(86,1359),(90,5452),(92,1492),(98,9322)]
  exact smallAux 5651 742 5779 xs rank5651 p hp hl hu
set_option maxRecDepth 8000 in
private theorem small5779 (p : ℕ) (hp : p.Prime) (hl : 5779 ≤ p) (hu : p < 5907) : HasPal p.primeCounting p := by
  let xs : List ℕ := sparse 128 [(0,20197),(4,12469),(12,3661),(22,15403),(28,619),(34,9568),(42,18785),(48,4719),(60,7365),(64,12496),(70,301),(72,12048),(78,12669),(82,2328),(88,3921),(90,344),(100,1504),(102,7586),(118,2671),(124,13882)]
  exact smallAux 5779 757 5907 xs rank5779 p hp hl hu
set_option maxRecDepth 8000 in
private theorem small5907 (p : ℕ) (hp : p.Prime) (hl : 5907 ≤ p) (hu : p < 6035) : HasPal p.primeCounting p := by
  let xs : List ℕ := sparse 128 [(16,1684),(20,7134),(32,32681),(46,13275),(74,342),(80,5875),(100,10958),(104,1112),(122,1385)]
  exact smallAux 5907 777 6035 xs rank5907 p hp hl hu
set_option maxRecDepth 8000 in
private theorem small6035 (p : ℕ) (hp : p.Prime) (hl : 6035 ≤ p) (hu : p < 6163) : HasPal p.primeCounting p := by
  let xs : List ℕ := sparse 128 [(2,7264),(8,1534),(12,30486),(18,8307),(32,4306),(38,1043),(44,7526),(54,716),(56,11819),(66,10205),(78,1021),(86,15456),(96,4187),(98,13535),(108,20674),(116,15249)]
  exact smallAux 6035 786 6163 xs rank6035 p hp hl hu
set_option maxRecDepth 8000 in
private theorem small6163 (p : ℕ) (hp : p.Prime) (hl : 6163 ≤ p) (hu : p < 6291) : HasPal p.primeCounting p := by
  let xs : List ℕ := sparse 128 [(0,17627),(10,4703),(34,1389),(36,1078),(40,9563),(48,18294),(54,2711),(58,5719),(66,56),(84,2238),(94,10799),(100,7088),(106,7028),(108,469),(114,12272),(124,3149)]
  exact smallAux 6163 802 6291 xs rank6163 p hp hl hu
set_option maxRecDepth 8000 in
private theorem small6291 (p : ℕ) (hp : p.Prime) (hl : 6291 ≤ p) (hu : p < 6419) : HasPal p.primeCounting p := by
  let xs : List ℕ := sparse 128 [(8,23795),(10,3291),(20,1199),(26,3899),(32,11806),(38,943),(46,17925),(52,1264),(62,20792),(68,4343),(70,10602),(76,746),(82,22609),(88,157),(98,2212),(106,17017)]
  exact smallAux 6291 818 6419 xs rank6291 p hp hl hu
set_option maxRecDepth 8000 in
private theorem small6419 (p : ℕ) (hp : p.Prime) (hl : 6419 ≤ p) (hu : p < 6547) : HasPal p.primeCounting p := by
  let xs : List ℕ := sparse 128 [(2,10202),(8,1236),(30,807),(32,2231),(50,3924),(54,5998),(62,7793),(72,1169),(102,3098),(110,8312)]
  exact smallAux 6419 834 6547 xs rank6419 p hp hl hu
set_option maxRecDepth 8000 in
private theorem small6547 (p : ℕ) (hp : p.Prime) (hl : 6547 ≤ p) (hu : p < 6675) : HasPal p.primeCounting p := by
  let xs : List ℕ := sparse 128 [(0,955),(4,1453),(6,11357),(16,30177),(22,6749),(24,1528),(30,6489),(34,5563),(52,21543),(60,843),(72,14123),(90,1077),(106,6059),(112,6821),(114,3015),(126,2142)]
  exact smallAux 6547 844 6675 xs rank6547 p hp hl hu
set_option maxRecDepth 8000 in
private theorem small6675 (p : ℕ) (hp : p.Prime) (hl : 6675 ≤ p) (hu : p < 6803) : HasPal p.primeCounting p := by
  let xs : List ℕ := sparse 128 [(4,12226),(14,263),(16,2178),(26,14563),(28,1355),(34,5697),(44,3945),(58,16014),(62,7586),(86,2216),(88,6454),(104,2079),(106,18747),(116,5281),(118,6865)]
  exact smallAux 6675 860 6803 xs rank6675 p hp hl hu
set_option maxRecDepth 8000 in
private theorem small6803 (p : ℕ) (hp : p.Prime) (hl : 6803 ≤ p) (hu : p < 6931) : HasPal p.primeCounting p := by
  let xs : List ℕ := sparse 128 [(0,18086),(20,3276),(24,17248),(26,13544),(30,23312),(38,14365),(54,5162),(60,1898),(66,18824),(68,4029),(80,7418),(96,1609),(104,8867),(108,12735),(114,4349)]
  exact smallAux 6803 875 6931 xs rank6803 p hp hl hu
set_option maxRecDepth 8000 in
private theorem small6931 (p : ℕ) (hp : p.Prime) (hl : 6931 ≤ p) (hu : p < 7000) : HasPal p.primeCounting p := by
  let xs : List ℕ := sparse 69 [(16,24302),(18,1745),(28,16746),(30,24937),(36,23597),(40,3802),(46,8225),(52,15821),(60,1267),(66,15029)]
  exact smallAux 6931 890 7000 xs rank6931 p hp hl hu
private theorem small_all (p : ℕ) (hp : p.Prime) (hu : p < 7000) : HasPal p.primeCounting p := by
  by_cases h : p<19
  · have hcases : p=2 ∨ p=3 ∨ p=5 ∨ p=7 ∨ p=11 ∨ p=13 ∨ p=17 := by interval_cases p <;> first | omega | norm_num at hp
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨2,by decide,?_,List.Palindrome.of_reverse_eq ?_,?_⟩ <;> decide +kernel
    · refine ⟨33,by decide,?_,List.Palindrome.of_reverse_eq ?_,?_⟩ <;> decide +kernel
    · refine ⟨505,by decide,?_,List.Palindrome.of_reverse_eq ?_,?_⟩ <;> decide +kernel
    · refine ⟨1001,by decide,?_,List.Palindrome.of_reverse_eq ?_,?_⟩ <;> decide +kernel
    · refine ⟨10901,by decide,?_,List.Palindrome.of_reverse_eq ?_,?_⟩ <;> decide +kernel
    · refine ⟨101101,by decide,?_,List.Palindrome.of_reverse_eq ?_,?_⟩ <;> decide +kernel
    · refine ⟨1009001,by decide,?_,List.Palindrome.of_reverse_eq ?_,?_⟩ <;> decide +kernel
  have lo : 19≤p := by omega
  by_cases h147 : p<147; exact small19 p hp (by omega) h147
  by_cases h275 : p<275; exact small147 p hp (by omega) h275
  by_cases h403 : p<403; exact small275 p hp (by omega) h403
  by_cases h531 : p<531; exact small403 p hp (by omega) h531
  by_cases h659 : p<659; exact small531 p hp (by omega) h659
  by_cases h787 : p<787; exact small659 p hp (by omega) h787
  by_cases h915 : p<915; exact small787 p hp (by omega) h915
  by_cases h1043 : p<1043; exact small915 p hp (by omega) h1043
  by_cases h1171 : p<1171; exact small1043 p hp (by omega) h1171
  by_cases h1299 : p<1299; exact small1171 p hp (by omega) h1299
  by_cases h1427 : p<1427; exact small1299 p hp (by omega) h1427
  by_cases h1555 : p<1555; exact small1427 p hp (by omega) h1555
  by_cases h1683 : p<1683; exact small1555 p hp (by omega) h1683
  by_cases h1811 : p<1811; exact small1683 p hp (by omega) h1811
  by_cases h1939 : p<1939; exact small1811 p hp (by omega) h1939
  by_cases h2067 : p<2067; exact small1939 p hp (by omega) h2067
  by_cases h2195 : p<2195; exact small2067 p hp (by omega) h2195
  by_cases h2323 : p<2323; exact small2195 p hp (by omega) h2323
  by_cases h2451 : p<2451; exact small2323 p hp (by omega) h2451
  by_cases h2579 : p<2579; exact small2451 p hp (by omega) h2579
  by_cases h2707 : p<2707; exact small2579 p hp (by omega) h2707
  by_cases h2835 : p<2835; exact small2707 p hp (by omega) h2835
  by_cases h2963 : p<2963; exact small2835 p hp (by omega) h2963
  by_cases h3091 : p<3091; exact small2963 p hp (by omega) h3091
  by_cases h3219 : p<3219; exact small3091 p hp (by omega) h3219
  by_cases h3347 : p<3347; exact small3219 p hp (by omega) h3347
  by_cases h3475 : p<3475; exact small3347 p hp (by omega) h3475
  by_cases h3603 : p<3603; exact small3475 p hp (by omega) h3603
  by_cases h3731 : p<3731; exact small3603 p hp (by omega) h3731
  by_cases h3859 : p<3859; exact small3731 p hp (by omega) h3859
  by_cases h3987 : p<3987; exact small3859 p hp (by omega) h3987
  by_cases h4115 : p<4115; exact small3987 p hp (by omega) h4115
  by_cases h4243 : p<4243; exact small4115 p hp (by omega) h4243
  by_cases h4371 : p<4371; exact small4243 p hp (by omega) h4371
  by_cases h4499 : p<4499; exact small4371 p hp (by omega) h4499
  by_cases h4627 : p<4627; exact small4499 p hp (by omega) h4627
  by_cases h4755 : p<4755; exact small4627 p hp (by omega) h4755
  by_cases h4883 : p<4883; exact small4755 p hp (by omega) h4883
  by_cases h5011 : p<5011; exact small4883 p hp (by omega) h5011
  by_cases h5139 : p<5139; exact small5011 p hp (by omega) h5139
  by_cases h5267 : p<5267; exact small5139 p hp (by omega) h5267
  by_cases h5395 : p<5395; exact small5267 p hp (by omega) h5395
  by_cases h5523 : p<5523; exact small5395 p hp (by omega) h5523
  by_cases h5651 : p<5651; exact small5523 p hp (by omega) h5651
  by_cases h5779 : p<5779; exact small5651 p hp (by omega) h5779
  by_cases h5907 : p<5907; exact small5779 p hp (by omega) h5907
  by_cases h6035 : p<6035; exact small5907 p hp (by omega) h6035
  by_cases h6163 : p<6163; exact small6035 p hp (by omega) h6163
  by_cases h6291 : p<6291; exact small6163 p hp (by omega) h6291
  by_cases h6419 : p<6419; exact small6291 p hp (by omega) h6419
  by_cases h6547 : p<6547; exact small6419 p hp (by omega) h6547
  by_cases h6675 : p<6675; exact small6547 p hp (by omega) h6675
  by_cases h6803 : p<6803; exact small6675 p hp (by omega) h6803
  by_cases h6931 : p<6931; exact small6803 p hp (by omega) h6931
  by_cases h7000 : p<7000; exact small6931 p hp (by omega) h7000
  omega
private theorem medium (p : ℕ) [Fact p.Prime] (lo : 7000 ≤ p) (hi : p < 1000000) : HasPal p.primeCounting p := by
  have smallConst (a : ℕ) (ha : 0<a) (hab : a<p) : (a:ZMod p) ≠ 0 := fun hz => (Nat.le_of_dvd ha ((ZMod.natCast_eq_zero_iff _ _).mp hz)).not_gt hab
  have h10 : (10:ZMod p) ≠ 0 := by exact_mod_cast smallConst 10 (by decide) (by omega)
  have hu : (99:ZMod p)*10≠0 := mul_ne_zero (by exact_mod_cast smallConst 99 (by decide) (by omega)) h10
  by_cases hi7388 : p≤7388
  · have hr := Nat.monotone_primeCounting' (show 7000≤p+1 by omega)
    rw [rank7000] at hr
    change 900 ≤ p.primeCounting at hr
    exact palindrome_of_blocks _ _ 4 83 89 (by omega) (by norm_num;omega) (by norm_num;omega) h10 hu (by omega) (by omega)
  by_cases hi7906 : p≤7906
  · have hr := Nat.monotone_primeCounting' (show 7389≤p+1 by omega)
    rw [rank7389] at hr
    change 938 ≤ p.primeCounting at hr
    exact palindrome_of_blocks _ _ 4 85 93 (by omega) (by norm_num;omega) (by norm_num;omega) h10 hu (by omega) (by omega)
  by_cases hi8713 : p≤8713
  · have hr := Nat.monotone_primeCounting' (show 7908≤p+1 by omega)
    rw [rank7908] at hr
    change 999 ≤ p.primeCounting at hr
    exact palindrome_of_blocks _ _ 4 88 99 (by omega) (by norm_num;omega) (by norm_num;omega) h10 hu (by omega) (by omega)
  by_cases hi9208 : p≤9208
  · have hr := Nat.monotone_primeCounting' (show 7908≤p+1 by omega)
    rw [rank7908] at hr
    change 999 ≤ p.primeCounting at hr
    exact palindrome_of_blocks _ _ 4 93 99 (by omega) (by norm_num;omega) (by norm_num;omega) h10 hu (by omega) (by omega)
  by_cases hi9999 : p≤9999
  · have hr := Nat.monotone_primeCounting' (show 9210≤p+1 by omega)
    rw [rank9210] at hr
    change 1142 ≤ p.primeCounting at hr
    exact palindrome_of_blocks _ _ 4 95 114 (by omega) (by norm_num;omega) (by norm_num;omega) h10 hu (by omega) (by omega)
  by_cases hi10099 : p≤10099
  · have hr := Nat.monotone_primeCounting' (show 10000≤p+1 by omega)
    rw [rank10000] at hr
    change 1229 ≤ p.primeCounting at hr
    exact palindrome_of_blocks _ _ 5 99 102 (by omega) (by norm_num;omega) (by norm_num;omega) h10 hu (by omega) (by omega)
  by_cases hi10301 : p≤10301
  · have hr := Nat.monotone_primeCounting' (show 10100≤p+1 by omega)
    rw [rank10100] at hr
    change 1240 ≤ p.primeCounting at hr
    exact palindrome_of_blocks _ _ 5 100 103 (by omega) (by norm_num;omega) (by norm_num;omega) h10 hu (by omega) (by omega)
  by_cases hi10606 : p≤10606
  · have hr := Nat.monotone_primeCounting' (show 10302≤p+1 by omega)
    rw [rank10302] at hr
    change 1263 ≤ p.primeCounting at hr
    exact palindrome_of_blocks _ _ 5 101 105 (by omega) (by norm_num;omega) (by norm_num;omega) h10 hu (by omega) (by omega)
  by_cases hi10915 : p≤10915
  · have hr := Nat.monotone_primeCounting' (show 10608≤p+1 by omega)
    rw [rank10608] at hr
    change 1294 ≤ p.primeCounting at hr
    exact palindrome_of_blocks _ _ 5 102 107 (by omega) (by norm_num;omega) (by norm_num;omega) h10 hu (by omega) (by omega)
  by_cases hi11441 : p≤11441
  · have hr := Nat.monotone_primeCounting' (show 10916≤p+1 by omega)
    rw [rank10916] at hr
    change 1327 ≤ p.primeCounting at hr
    exact palindrome_of_blocks _ _ 5 104 110 (by omega) (by norm_num;omega) (by norm_num;omega) h10 hu (by omega) (by omega)
  by_cases hi12085 : p≤12085
  · have hr := Nat.monotone_primeCounting' (show 11442≤p+1 by omega)
    rw [rank11442] at hr
    change 1379 ≤ p.primeCounting at hr
    exact palindrome_of_blocks _ _ 5 106 114 (by omega) (by norm_num;omega) (by norm_num;omega) h10 hu (by omega) (by omega)
  by_cases hi13081 : p≤13081
  · have hr := Nat.monotone_primeCounting' (show 12086≤p+1 by omega)
    rw [rank12086] at hr
    change 1446 ≤ p.primeCounting at hr
    exact palindrome_of_blocks _ _ 5 109 120 (by omega) (by norm_num;omega) (by norm_num;omega) h10 hu (by omega) (by omega)
  by_cases hi13681 : p≤13681
  · have hr := Nat.monotone_primeCounting' (show 12086≤p+1 by omega)
    rw [rank12086] at hr
    change 1446 ≤ p.primeCounting at hr
    exact palindrome_of_blocks _ _ 5 114 120 (by omega) (by norm_num;omega) (by norm_num;omega) h10 hu (by omega) (by omega)
  by_cases hi15545 : p≤15545
  · have hr := Nat.monotone_primeCounting' (show 13682≤p+1 by omega)
    rw [rank13682] at hr
    change 1616 ≤ p.primeCounting at hr
    exact palindrome_of_blocks _ _ 5 116 134 (by omega) (by norm_num;omega) (by norm_num;omega) h10 hu (by omega) (by omega)
  by_cases hi16617 : p≤16617
  · have hr := Nat.monotone_primeCounting' (show 13682≤p+1 by omega)
    rw [rank13682] at hr
    change 1616 ≤ p.primeCounting at hr
    exact palindrome_of_blocks _ _ 5 124 134 (by omega) (by norm_num;omega) (by norm_num;omega) h10 hu (by omega) (by omega)
  by_cases hi20353 : p≤20353
  · have hr := Nat.monotone_primeCounting' (show 16618≤p+1 by omega)
    rw [rank16618] at hr
    change 1921 ≤ p.primeCounting at hr
    exact palindrome_of_blocks _ _ 5 128 159 (by omega) (by norm_num;omega) (by norm_num;omega) h10 hu (by omega) (by omega)
  by_cases hi22579 : p≤22579
  · have hr := Nat.monotone_primeCounting' (show 16618≤p+1 by omega)
    rw [rank16618] at hr
    change 1921 ≤ p.primeCounting at hr
    exact palindrome_of_blocks _ _ 5 142 159 (by omega) (by norm_num;omega) (by norm_num;omega) h10 hu (by omega) (by omega)
  by_cases hi23851 : p≤23851
  · have hr := Nat.monotone_primeCounting' (show 16618≤p+1 by omega)
    rw [rank16618] at hr
    change 1921 ≤ p.primeCounting at hr
    exact palindrome_of_blocks _ _ 5 150 159 (by omega) (by norm_num;omega) (by norm_num;omega) h10 hu (by omega) (by omega)
  by_cases hi33881 : p≤33881
  · have hr := Nat.monotone_primeCounting' (show 23852≤p+1 by omega)
    rw [rank23852] at hr
    change 2652 ≤ p.primeCounting at hr
    exact palindrome_of_blocks _ _ 5 154 220 (by omega) (by norm_num;omega) (by norm_num;omega) h10 hu (by omega) (by omega)
  by_cases hi40481 : p≤40481
  · have hr := Nat.monotone_primeCounting' (show 23852≤p+1 by omega)
    rw [rank23852] at hr
    change 2652 ≤ p.primeCounting at hr
    exact palindrome_of_blocks _ _ 5 184 220 (by omega) (by norm_num;omega) (by norm_num;omega) h10 hu (by omega) (by omega)
  by_cases hi44221 : p≤44221
  · have hr := Nat.monotone_primeCounting' (show 23852≤p+1 by omega)
    rw [rank23852] at hr
    change 2652 ≤ p.primeCounting at hr
    exact palindrome_of_blocks _ _ 5 201 220 (by omega) (by norm_num;omega) (by norm_num;omega) h10 hu (by omega) (by omega)
  by_cases hi46201 : p≤46201
  · have hr := Nat.monotone_primeCounting' (show 23852≤p+1 by omega)
    rw [rank23852] at hr
    change 2652 ≤ p.primeCounting at hr
    exact palindrome_of_blocks _ _ 5 210 220 (by omega) (by norm_num;omega) (by norm_num;omega) h10 hu (by omega) (by omega)
  by_cases hi48365 : p≤48365
  · have hr := primeSizeTwo p 17 (by omega) (by norm_num;omega)
    exact palindrome_of_blocks _ _ 5 214 226 (by omega) (by norm_num;omega) (by norm_num;omega) h10 hu (by omega) (by omega)
  by_cases hi51685 : p≤51685
  · have hr := primeSizeTwo p 17 (by omega) (by norm_num;omega)
    exact palindrome_of_blocks _ _ 5 219 236 (by omega) (by norm_num;omega) (by norm_num;omega) h10 hu (by omega) (by omega)
  by_cases hi57432 : p≤57432
  · have hr := primeSizeTwo p 17 (by omega) (by norm_num;omega)
    exact palindrome_of_blocks _ _ 5 227 253 (by omega) (by norm_num;omega) (by norm_num;omega) h10 hu (by omega) (by omega)
  by_cases hi67160 : p≤67160
  · have hr := primeSizeTwo p 17 (by omega) (by norm_num;omega)
    exact palindrome_of_blocks _ _ 5 239 281 (by omega) (by norm_num;omega) (by norm_num;omega) h10 hu (by omega) (by omega)
  by_cases hi80291 : p≤80291
  · have hr := primeSizeTwo p 18 (by omega) (by norm_num;omega)
    exact palindrome_of_blocks _ _ 5 259 310 (by omega) (by norm_num;omega) (by norm_num;omega) h10 hu (by omega) (by omega)
  by_cases hi99999 : p≤99999
  · have hr := primeSizeTwo p 18 (by omega) (by norm_num;omega)
    exact palindrome_of_blocks _ _ 5 283 371 (by omega) (by norm_num;omega) (by norm_num;omega) h10 hu (by omega) (by omega)
  by_cases hi125137 : p≤125137
  · have hr := primeSizeTwo p 18 (by omega) (by norm_num;omega)
    exact palindrome_of_blocks _ _ 6 316 396 (by omega) (by norm_num;omega) (by norm_num;omega) h10 hu (by omega) (by omega)
  by_cases hi175089 : p≤175089
  · have hr := primeSizeTwo p 18 (by omega) (by norm_num;omega)
    exact palindrome_of_blocks _ _ 6 353 496 (by omega) (by norm_num;omega) (by norm_num;omega) h10 hu (by omega) (by omega)
  by_cases hi275045 : p≤275045
  · have hr := primeSizeTwo p 19 (by omega) (by norm_num;omega)
    exact palindrome_of_blocks _ _ 6 418 658 (by omega) (by norm_num;omega) (by norm_num;omega) h10 hu (by omega) (by omega)
  by_cases hi514569 : p≤514569
  · have hr := primeSizeTwo p 20 (by omega) (by norm_num;omega)
    exact palindrome_of_blocks _ _ 6 524 982 (by omega) (by norm_num;omega) (by norm_num;omega) h10 hu (by omega) (by omega)
  by_cases hi999999 : p≤999999
  · have hr := primeSizeTwo p 20 (by omega) (by norm_num;omega)
    exact palindrome_of_blocks _ _ 6 717 1837 (by omega) (by norm_num;omega) (by norm_num;omega) h10 hu (by omega) (by omega)
  omega

theorem allPrimes (p : ℕ) (hp : p.Prime) : HasPal p.primeCounting p := by
  let : Fact p.Prime := ⟨hp⟩
  by_cases h₁ : p < 7000
  · exact small_all p hp h₁
  by_cases h₂ : p < 1000000
  · exact medium p (by omega) h₂
  exact large p (by omega)

end PalBlocks

open OMA.S_oeis_a083143 in
theorem OMA.solution : type_of% @OMA.S_oeis_a083143.main := by
  intro n hn
  let p := nthPrime n
  have hp : p.Prime := Nat.prime_nth_prime _
  have hπ : p.primeCounting=n := by
    have H : p.primeCounting'=n-1 := Nat.primeCounting'_nth_eq _
    change Nat.count Nat.Prime (p+1)=n
    rw [Nat.count_succ,if_pos hp]
    change p.primeCounting'+1=n
    omega
  have H := PalBlocks.allPrimes p hp
  rw [hπ] at H
  let S := {m : ℕ | 0 < m ∧ (Nat.digits 10 m).length = n ∧ (Nat.digits 10 m).Palindrome ∧ p ∣ m}
  have HS : S.Nonempty := H
  exact (show sInf S ∈ S from Nat.sInf_mem HS).1

