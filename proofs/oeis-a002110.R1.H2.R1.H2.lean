import OMAReductions.R_oeis_a002110_R1_H2_R1
import Mathlib
/-!
# Prime gaps through the four-factor bound in A002110

Credit: @csjune

We sieve the progression 6j+1 in segments and compute the extra witnesses from uncovered slots. Every block of 54 consecutive slots
contains a prime, counting the supplemental witnesses 6j+5. Two such consecutive occupied slots are at most 324 integers apart,
with at most four further integers from changing the residue class.

A bit set by a sieve leaf marks a multiple of that leaf's prime. The kernel
checks the sieve's divisors, the coprimality of the supplemental witnesses,
and the coverage of every slot in every segment.
-/


namespace FinitePrimeCover

/-- A batch of candidate primes can be verified by checking the product
is coprime to a single common multiple of all possible small divisors. -/
theorem prime_of_small_coprime {m cap x : ℕ}
    (covers : ∀ d, 2 ≤ d → d ≤ cap → d ∣ m)
    (small : x.sqrt ≤ cap) (lower : 2 ≤ x) (unit : x.Coprime m) : x.Prime := by
  apply Nat.prime_def_le_sqrt.mpr
  refine ⟨lower, fun d hd hs div => ?_⟩
  have both := Nat.dvd_gcd div (covers d hd (hs.trans small))
  rw [unit.gcd_eq_one] at both
  have one := Nat.eq_one_of_dvd_one both
  omega

/-- A supplied modular inverse verifies a product using multiplication and
remainder, including when the product is very large. -/
theorem coprime_of_inverse {x inv m : ℕ} (h : (x*inv)%m = 1) : x.Coprime m := by
  have total : (x*inv).Coprime m := by
    change (x*inv).gcd m = 1
    rw [Nat.gcd_comm, Nat.gcd_rec, h, Nat.gcd_one_left]
  exact (Nat.coprime_mul_iff_left.mp total).1

/-- A list of successive, possibly nonconsecutive, prime candidates. -/
def jumps (cap width finish a : ℕ) : List ℕ → Bool
  | [] => decide (finish ≤ a)
  | b :: rest => decide (2 ≤ b ∧ b.sqrt ≤ cap ∧ a < b ∧ b < a + width) &&
      jumps cap width finish b rest

theorem prime_in_window {m cap width finish a p : ℕ} (xs : List ℕ)
    (covers : ∀ d, 2 ≤ d → d ≤ cap → d ∣ m) (unit : xs.prod.Coprime m)
    (bounds : jumps cap width finish a xs = true) (start : a ≤ p) (last : p < finish) :
    ∃ b, b.Prime ∧ p < b ∧ b < p + width := by
  induction xs generalizing a with
  | nil =>
    have small : finish ≤ a := of_decide_eq_true bounds
    omega
  | cons b tail ih =>
    simp only [jumps, Bool.and_eq_true, decide_eq_true_eq] at bounds
    obtain ⟨⟨two, root, _, short⟩, more⟩ := bounds
    obtain ⟨primeCandidate, tailUnit⟩ := Nat.coprime_mul_iff_left.mp unit
    by_cases ahead : p < b
    · exact ⟨b, prime_of_small_coprime covers root two primeCandidate, ahead, by omega⟩
    · exact ih tailUnit more (by omega)

end FinitePrimeCover



namespace GapPrefix

open FinitePrimeCover



def Window (a b : ℕ) : Prop :=
  ∀ p, a ≤ p → p < b → ∃ r : ℕ, r.Prime ∧ p < r ∧ r < p+330

set_option maxRecDepth 8000 in
lemma join {a b c : ℕ} (first : Window a b) (rest : Window b c) : Window a c := by
  intro p hp hq
  by_cases mid : p < b
  · exact first p hp mid
  · exact rest p (by omega) hq

private def modulus40 : ℕ := 815915283247897734345611269596115894272000000000
set_option maxRecDepth 8000 in
lemma cover40 (d : ℕ) (lo : 2 ≤ d) (hi : d ≤ 40) : d ∣ modulus40 := by
  have eq : Nat.factorial 40 = modulus40 := by decide +kernel
  rw [← eq]
  exact Nat.dvd_factorial (by omega) hi

private def modulus1001 : ℕ := 402789647337170867317246136356926989705094239074925347176343710340368450911027649612636252695456374205280468598807393254690298539867803367460225153499614535588421928591160833678742451354915921252299285456946271396995850437959540645019696372741142787347450281325324373824456300226871609431497826989489109522725791691167945698509282421538632966523376679891823696900982075223188279465194065489111498586522997573307838057934994706212934291477882221464914058745808179795130018969175605739824237247684512790169648013778158661520384916357285547219660337504067910087936301580874662367543921288988208261944834178369169805682489420504038334529389177845089679546075023305854006141256288633820079940395329251563788399404652902154519302928365169452383531030755684578503851488154092323576150311569325891190105926118761607100286827930472944913272420825078912158741589850136017030887975452922434889688775883386977825215904423682478943313806072144097432418695807412571292308739802481089407002523955080148184062810447564594783139830113821372260474145316521647368313934670783858482781506915288378941348078689691815657785305896912277993200639858696294199549107738635599538328374931258525869323348477334798827676297868823693023377418942304272267800509765805435653787530370118261219994752588866451072715583785495394684524593296728611334955079882857173250037068541860372512693170819259309411027837176612444692649174536429745421086287708588130082168792750697158901737130221751430550976429258055277255676893874108456870904122902259417224707137723406125811549952159629766771063079472679280213882978523785424760309678138268708239764925768714349554665438389311198715040908077757086900159389712443987670244241787904585093011546861502058550090914877900852701619648229332192401075747543562989953271508977501771085759521631427816116191761031257454497039673414248149210836002497114107565960458576525212556159634975715552638678172137468172843066451093984443636560722213668172225585711566558134467392654185460222589723312097599987253417831473939565071006344352518096564427781204200068323913056897090916602712260306869786107237077572445866572945760977721639408338430009976028970539150822336553856613962747814621747092348996915755983464741082000337526945990059365493439921937093368896754791416759604324895514660325913157843796039917819613717350380997781225472000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
set_option maxRecDepth 8000 in
lemma cover1001 (d : ℕ) (lo : 2 ≤ d) (hi : d ≤ 1001) : d ∣ modulus1001 := by
  have eq : Nat.factorial 1001 = modulus1001 := by decide +kernel
  rw [← eq]
  exact Nat.dvd_factorial (by omega) hi

set_option maxRecDepth 8000 in
lemma w0 : Window 0 1297 := by
  intro p hp hq
  apply prime_in_window (m := modulus40) (cap := 40) (width := 330)
    (finish := 1297) (a := 0)
    [317, 643, 971, 1297]
    cover40 _ _ hp hq
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8000 in
lemma w1 : Window 1297 21893 := by
  intro p hp hq
  apply prime_in_window (m := modulus1001) (cap := 1001) (width := 330)
    (finish := 21893) (a := 1297)
    [1621, 1949, 2273, 2593, 2917, 3229, 3557, 3881, 4201, 4523,
     4831, 5153, 5479, 5807, 6133, 6451, 6779, 7103, 7417, 7741,
     8069, 8389, 8713, 9041, 9349, 9677, 9973, 10301, 10627, 10949,
     11273, 11597, 11923, 12251, 12577, 12899, 13219, 13537, 13859, 14177,
     14503, 14831, 15149, 15473, 15797, 16111, 16433, 16759, 17077, 17401,
     17729, 18049, 18371, 18691, 19013, 19333, 19661, 19979, 20297, 20611,
     20939, 21247, 21569, 21893]
    cover1001 _ _ hp hq
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8000 in
lemma w2 : Window 21893 42409 := by
  intro p hp hq
  apply prime_in_window (m := modulus1001) (cap := 1001) (width := 330)
    (finish := 42409) (a := 21893)
    [22193, 22511, 22817, 23143, 23459, 23773, 24097, 24421, 24749, 25073,
     25391, 25717, 26041, 26357, 26683, 27011, 27337, 27653, 27967, 28289,
     28607, 28933, 29251, 29573, 29881, 30203, 30529, 30853, 31181, 31489,
     31817, 32143, 32467, 32789, 33113, 33427, 33751, 34061, 34381, 34703,
     35027, 35353, 35677, 35999, 36319, 36643, 36947, 37273, 37591, 37907,
     38231, 38557, 38873, 39199, 39521, 39847, 40169, 40493, 40819, 41143,
     41467, 41777, 42101, 42409]
    cover1001 _ _ hp hq
  · decide +kernel
  · decide +kernel

theorem initial : Window 0 42409 := join w0 (join w1 w2)
end GapPrefix



namespace SixGap

/-- The leaf marks the slots where `6*(t+i)+1` is a multiple of `p`.
The power of two determines the length of its repeating bit pattern. -/
inductive Filters where
  | leaf (p inverse depth : ℕ)
  | pair (left right : Filters)

def pattern (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => let y := pattern p n; y ||| (y <<< (p*2^n))

theorem pattern_multiple (p n j : ℕ) (h : j < 2^n) :
    (pattern p n).testBit (p*j) = true := by
  induction n generalizing j with
  | zero =>
    have : j=0 := by simpa using h
    simp [this,pattern]
  | succ n ih =>
    simp only [pattern,Nat.testBit_or,Bool.or_eq_true]
    by_cases l : j<2^n
    · exact Or.inl (ih j l)
    · right
      have base : 2^n ≤ j := by omega
      have le := Nat.mul_le_mul_left p base
      rw [Nat.testBit_shiftLeft, Bool.and_eq_true]
      refine ⟨by simpa using le, ?_⟩
      rw [← Nat.mul_sub]
      exact ih _ (by rw [pow_succ] at h; omega)

def Filters.prod : Filters → ℕ
  | .leaf p _ _ => p
  | .pair l r => l.prod*r.prod

/-- Primality of a sieve divisor needs trial factors only up to 200. -/
def primeTest (p : ℕ) : Bool :=
  if p ≤ 200 then decide p.Prime else decide (p < 201*201) && p.gcd (Nat.factorial 200) == 1

theorem primeTest_spec {p : ℕ} (ok : primeTest p = true) : p.Prime := by
  by_cases low : p ≤ 200
  · simpa [primeTest,low] using ok
  · simp only [primeTest,if_neg low,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
    have root : p.sqrt ≤ 200 := by
      have s := Nat.sqrt_lt.mpr ok.1
      omega
    apply Nat.prime_def_le_sqrt.mpr
    refine ⟨by omega,fun d two le dv => ?_⟩
    have dd := Nat.dvd_gcd dv (Nat.dvd_factorial (by omega) (le.trans root))
    rw [ok.2] at dd
    have := Nat.eq_one_of_dvd_one dd
    omega

def Filters.ok (size : ℕ) : Filters → Bool
  | .leaf p s n => primeTest p && decide (p.Coprime 6 ∧ 1 ≤ s ∧
      (6*s-1)%p=0 ∧ size+p ≤ p*2^n)
  | .pair l r => l.ok size && r.ok size

def Filters.mark (t : ℕ) : Filters → ℕ
  | .leaf p s n => pattern p n >>> ((t+s)%p)
  | .pair l r => l.mark t ||| r.mark t

theorem detect {f : Filters} {size t i q : ℕ} (cfg : f.ok size = true)
    (hi : i < size) (prime : q.Prime) (mem : q ∣ f.prod)
    (dv : q ∣ 6*(t+i)+1) : (f.mark t).testBit i = true := by
  induction f with
  | pair l r il ir =>
    simp only [Filters.ok,Bool.and_eq_true] at cfg
    simp only [Filters.mark,Nat.testBit_or,Bool.or_eq_true]
    exact (prime.dvd_mul.mp mem).imp (il cfg.1) (ir cfg.2)
  | leaf p s n =>
    change q ∣ p at mem
    simp only [Filters.ok,Bool.and_eq_true,decide_eq_true_eq] at cfg
    obtain ⟨test,cp,spos,inv,large⟩ := cfg
    have pp := primeTest_spec test
    obtain h | eq := pp.eq_one_or_self_of_dvd q mem
    · exact (prime.ne_one h).elim
    subst q
    have ds : p ∣ 6*s-1 := Nat.dvd_of_mod_eq_zero inv
    have both := Nat.dvd_add dv ds
    have e : 6*(t+i)+1+(6*s-1) = 6*(t+i+s) := by omega
    rw [e] at both
    have sm : p ∣ t+i+s := (pp.dvd_mul.mp both).resolve_left (pp.coprime_iff_not_dvd.mp cp)
    have shifted : p ∣ (t+s)%p+i := by
      apply Nat.dvd_of_mod_eq_zero
      rw [Nat.mod_add_mod]
      simpa [Nat.add_right_comm] using Nat.mod_eq_zero_of_dvd sm
    obtain ⟨j,eq⟩ := shifted
    have modlt := Nat.mod_lt (t+s) pp.pos
    have bound : p*j < p*2^n := by omega
    have jl : j < 2^n := by
      by_contra! hr
      have := Nat.mul_le_mul_left p hr
      omega
    simp only [Filters.mark,Nat.testBit_shiftRight]
    rw [eq]
    exact pattern_multiple p n j jl

/-- A balanced check that every possible trial divisor has a factor in the sieve. -/
def factors (m a : ℕ) : ℕ → Bool
  | 0 => !(a.gcd m == 1)
  | n+1 => factors m a n && factors m (a+2^n) n

theorem factor_spec {m a n : ℕ} (ok : factors m a n = true)
    {d : ℕ} (l : a ≤ d) (h : d < a+2^n) : ¬d.Coprime m := by
  induction n generalizing a with
  | zero =>
    simp only [pow_zero] at h
    have eq : d=a := by omega
    subst d
    simpa [factors,Nat.Coprime] using ok
  | succ n ih =>
    simp only [factors,Bool.and_eq_true] at ok
    rw [pow_succ] at h
    by_cases small : d<a+2^n
    · exact ih ok.1 l small
    · exact ih ok.2 (by omega) (by omega)

theorem primary {f : Filters} {size cap t i : ℕ}
    (cfg : f.ok size = true)
    (factor : ∀ d, 2 ≤ d → d ≤ cap → ¬d.Coprime (6*f.prod))
    (start : 2 ≤ 6*(t+i)+1) (hi : i<size)
    (root : (6*(t+i)+1).sqrt ≤ cap) (clear : (f.mark t).testBit i = false) :
    (6*(t+i)+1).Prime := by
  apply Nat.prime_def_le_sqrt.mpr
  refine ⟨start,fun d two le divides => ?_⟩
  obtain ⟨q,hq,hqd⟩ := Nat.exists_prime_and_dvd (by omega : d≠1)
  have divx := hqd.trans divides
  have small := (Nat.le_of_dvd (by omega) hqd).trans (le.trans root)
  have dm : q ∣ 6*f.prod := by
    by_contra h
    exact factor q hq.two_le small (hq.coprime_iff_not_dvd.mpr h)
  have no6 : ¬q ∣ 6 := by
    intro h6
    have base := h6.trans (Nat.dvd_mul_right 6 (t+i))
    have one := (Nat.dvd_add_iff_right base).mpr divx
    exact hq.ne_one (Nat.eq_one_of_dvd_one one)
  have hit := detect cfg hi hq ((hq.dvd_mul.mp dm).resolve_left no6) divx
  rw [clear] at hit
  contradiction

/-- Supplemental indices represent primes congruent to five modulo six. -/
def extras (t : ℕ) : List ℕ → ℕ × ℕ
  | [] => (0,1)
  | i::is => let r := extras t is; ((1 <<< i) ||| r.1, (6*(t+i)+5)*r.2)

theorem extra_unit {t i m : ℕ} (xs : List ℕ) (hit : (extras t xs).1.testBit i = true)
    (unit : (extras t xs).2.Coprime m) : (6*(t+i)+5).Coprime m := by
  induction xs with
  | nil => simp [extras] at hit
  | cons j js ih =>
    change ((1 <<< j) ||| (extras t js).1).testBit i = true at hit
    change ((6*(t+j)+5)*(extras t js).2).Coprime m at unit
    obtain ⟨left,right⟩ := Nat.coprime_mul_iff_left.mp unit
    rw [Nat.testBit_or,Bool.or_eq_true] at hit
    rcases hit with h | h
    · rw [Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at h
      have e : j=i := by simpa [eq_comm] using h
      simpa [e] using left
    · exact ih h right

def span (x : ℕ) : ℕ → ℕ
  | 0 => x
  | n+1 => let y := span x n; y ||| (y >>> (2^n))

theorem span_spec (x n j : ℕ) (hit : (span x n).testBit j = true) :
    ∃ k, k<2^n ∧ x.testBit (j+k)=true := by
  induction n generalizing j with
  | zero => exact ⟨0,by decide,by simpa [span] using hit⟩
  | succ n ih =>
    simp only [span,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftRight] at hit
    rcases hit with h | h
    · obtain ⟨k,le,yes⟩ := ih j h
      exact ⟨k,by rw [pow_succ]; omega,yes⟩
    · obtain ⟨k,le,yes⟩ := ih _ h
      exact ⟨2^n+k,by rw [pow_succ]; omega,by simpa [Nat.add_left_comm,Nat.add_assoc] using yes⟩

def fullMask (n : ℕ) : ℕ := 2^n-1

def verify (f : Filters) (t width : ℕ) (xs : List ℕ) : Bool :=
  let covered := fullMask (width+54)
  let available := ((covered ^^^ f.mark t) &&& covered) ||| (extras t xs).1
  let part := span (available >>> 1) 5
  ((part ||| (part >>> 22)) &&& fullMask width) == fullMask width

def Window (a b : ℕ) : Prop :=
  ∀ p, a ≤ p → p < b → ∃ r : ℕ, r.Prime ∧ p < r ∧ r < p+330

theorem join {a b c : ℕ} (l : Window a b) (r : Window b c) : Window a c := by
  intro p hp hq
  by_cases mid : p < b
  · exact l p hp mid
  · exact r p (by omega) hq

theorem checkBlock {f : Filters} {t width cap : ℕ} (xs : List ℕ)
    (cfg : f.ok (width+54)=true)
    (factor : ∀ d, 2 ≤ d → d ≤ cap → ¬d.Coprime (6*f.prod))
    (lo : 1 ≤ t) (bound : 6*(t+width+54)+6 ≤ (cap+1)*(cap+1))
    (unit : (extras t xs).2.Coprime (6*f.prod)) (check : verify f t width xs=true) :
    Window (6*t+1) (6*(t+width)+1) := by
  intro p hp hq
  let j := (p-1)/6-t
  have jlt : j<width := by dsimp [j]; omega
  have cell : 6*(t+j)+1 ≤ p ∧ p ≤ 6*(t+j)+6 := by dsimp [j]; omega
  let covered := fullMask (width+54)
  let av := ((covered ^^^ f.mark t) &&& covered) ||| (extras t xs).1
  let part := span (av >>> 1) 5
  have eq : ((part ||| (part >>> 22)) &&& fullMask width) = fullMask width := beq_iff_eq.mp check
  have h := congrArg (fun v : ℕ => v.testBit j) eq
  simp only [fullMask,Nat.testBit_and,Nat.testBit_or,Nat.testBit_shiftRight,
    Nat.testBit_two_pow_sub_one,decide_eq_true jlt,Bool.and_true,Bool.or_eq_true] at h
  have wit : ∃ k, 1≤k ∧ k≤54 ∧ av.testBit (j+k) = true := by
    rcases h with h | h
    · obtain ⟨k,le,yes⟩ := span_spec (av >>> 1) 5 j h
      simp only [Nat.testBit_shiftRight] at yes
      exact ⟨1+k,by omega,by norm_num at le; omega,by simpa [Nat.add_assoc,Nat.add_left_comm] using yes⟩
    · obtain ⟨k,le,yes⟩ := span_spec (av >>> 1) 5 (22+j) h
      simp only [Nat.testBit_shiftRight] at yes
      exact ⟨23+k,by omega,by norm_num at le; omega,by rwa [show 1+(22+j+k) = j+(23+k) by omega] at yes⟩
  obtain ⟨k,kl,ku,hit⟩ := wit
  let i := j+k
  have ilt : i<width+54 := by dsimp [i]; omega
  have inc : t+i = t+j+k := by dsimp [i]; omega
  change (((covered ^^^ f.mark t) &&& covered) ||| (extras t xs).1).testBit i = true at hit
  rw [Nat.testBit_or,Bool.or_eq_true] at hit
  rcases hit with good | extra
  · have coveredBit : covered.testBit i = true := by simp [covered,fullMask,ilt]
    rw [Nat.testBit_and,Nat.testBit_xor,coveredBit] at good
    have clear : (f.mark t).testBit i = false := by cases hh : (f.mark t).testBit i <;> simp_all
    have root : (6*(t+i)+1).sqrt ≤ cap := by
      have := Nat.sqrt_lt.mpr (show 6*(t+i)+1 < (cap+1)*(cap+1) by omega)
      omega
    exact ⟨_,primary cfg factor (by omega) ilt root clear,by omega,by omega⟩
  · have cp := extra_unit xs extra unit
    have rt : (6*(t+i)+5).sqrt ≤ cap := by
      have := Nat.sqrt_lt.mpr (show 6*(t+i)+5 < (cap+1)*(cap+1) by omega)
      omega
    have prime : (6*(t+i)+5).Prime := by
      apply Nat.prime_def_le_sqrt.mpr
      refine ⟨by omega,fun d two le dvd => ?_⟩
      exact factor d two (le.trans rt) (cp.coprime_dvd_left dvd)
    exact ⟨_,prime,by omega,by omega⟩

/-- Group nearby wheel primes by their offset from the base of a block. -/
def group (base depth : ℕ) : ℕ → ℕ → Filters
  | 0, code =>
    let p := base+2*(code%512)
    let s := ((if p%6=1 then 5 else 1)*p+1)/6
    .leaf p s depth
  | n+1, code => .pair (group base depth n code)
      (group base depth n (code >>> (9*2^n)))

/-- Return the highest set bit below a fixed bit-width by binary search. -/
def lastIndex (x a : ℕ) : ℕ → ℕ
  | 0 => a
  | k+1 =>
    let b := a+2^k
    lastIndex x (if x >>> b == 0 then a else b) k

def otherPrime (m t : ℕ) : ℕ → ℕ → ℕ
  | 0,j => j
  | n+1,j =>
    if (6*(t+j)+5).gcd m == 1 then j else otherPrime m t n (j+1)

/-- Fill the gaps from the highest uncovered slot downwards. Each chosen
witness is independently verified by the product and coverage checks. -/
def repairs (m t : ℕ) : ℕ → ℕ → List ℕ
  | 0,_ => []
  | n+1,holes => if holes == 0 then [] else
    let j := lastIndex holes 0 20
    let r := otherPrime m t 54 (j+1)
    r :: repairs m t n (holes &&& fullMask (r-54))

def primaryMask (f : Filters) (t w : ℕ) : ℕ :=
  let covered := fullMask (w+54)
  (covered ^^^ f.mark t) &&& covered

def reach (av : ℕ) : ℕ :=
  let half := span (av >>> 1) 5
  half ||| (half >>> 22)

theorem span_or (a b n : ℕ) : span (a ||| b) n = span a n ||| span b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [span,ih,Nat.shiftRight_or_distrib]
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_or]
    generalize (span a n).testBit i = a₁
    generalize (span b n).testBit i = b₁
    generalize (span a n >>> 2^n).testBit i = a₂
    generalize (span b n >>> 2^n).testBit i = b₂
    cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;> rfl

theorem reach_or (a b : ℕ) : reach (a ||| b) = reach a ||| reach b := by
  simp only [reach,Nat.shiftRight_or_distrib,span_or]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_or]
  generalize (span (a >>> 1) 5).testBit i = a₁
  generalize (span (b >>> 1) 5).testBit i = b₁
  generalize (span (a >>> 1) 5 >>> 22).testBit i = a₂
  generalize (span (b >>> 1) 5 >>> 22).testBit i = b₂
  cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;> rfl

theorem repaired {a b m : ℕ} (h : (b &&& (m ^^^ (a &&& m))) = (m ^^^ (a &&& m))) :
    ((a ||| b) &&& m) = m := by
  apply Nat.eq_of_testBit_eq
  intro i
  have atBit := congrArg (fun x : ℕ => x.testBit i) h
  simp only [Nat.testBit_or,Nat.testBit_and,Nat.testBit_xor] at atBit ⊢
  cases ha : a.testBit i <;> cases hb : b.testBit i <;> cases hm : m.testBit i <;> simp_all

def holes (f : Filters) (t w : ℕ) : ℕ :=
  let mask := fullMask w
  mask ^^^ (reach (primaryMask f t w) &&& mask)

def autoBlock (f : Filters) (t w : ℕ) : Bool :=
  let missing := holes f t w
  let xs := repairs (6*f.prod) t 256 missing
  (reach (extras t xs).1 &&& missing) == missing && (extras t xs).2.gcd (6*f.prod) == 1

theorem auto_spec {f : Filters} {t w cap : ℕ}
    (cfg : f.ok (w+54)=true)
    (factor : ∀ d, 2 ≤ d → d ≤ cap → ¬d.Coprime (6*f.prod))
    (lo : 1 ≤ t) (bound : 6*(t+w+54)+6 ≤ (cap+1)*(cap+1))
    (ok : autoBlock f t w = true) : Window (6*t+1) (6*(t+w)+1) := by
  let xs := repairs (6*f.prod) t 256 (holes f t w)
  simp only [autoBlock,Bool.and_eq_true,beq_iff_eq] at ok
  apply checkBlock xs cfg factor lo bound ok.2
  change (reach (primaryMask f t w ||| (extras t xs).1) &&& fullMask w) == fullMask w
  rw [reach_or]
  exact beq_iff_eq.mpr (repaired ok.1)

theorem tile_range (a w n : ℕ)
    (each : ∀ k, k<n → Window (6*(a+w*k)+1) (6*(a+w*k+w)+1)) :
    Window (6*a+1) (6*(a+w*n)+1) := by
  induction n with
  | zero =>
    intro p hp hq
    simp only [mul_zero,add_zero] at hq
    omega
  | succ n ih =>
    have l := ih fun k hk => each k (Nat.lt_succ_of_lt hk)
    have r := each n (Nat.lt_succ_self n)
    have e : a+w*(n+1) = a+w*n+w := by rw [Nat.mul_succ,Nat.add_assoc]
    rw [e]
    exact join l r

theorem ceiling_of_index {a w n cap k : ℕ} (hk : k<n)
    (bound : 6*(a+w*n+54)+6 ≤ (cap+1)*(cap+1)) :
    6*(a+w*k+w+54)+6 ≤ (cap+1)*(cap+1) := by
  have le := Nat.mul_le_mul_left w (Nat.succ_le_of_lt hk)
  rw [Nat.mul_succ] at le
  have pre : a+w*k+w+54 ≤ a+w*n+54 := by omega
  exact (Nat.add_le_add_right (Nat.mul_le_mul_left 6 pre) 6).trans bound

def wheel : Filters :=
  (Filters.pair (Filters.pair (Filters.pair (Filters.pair (Filters.pair (Filters.pair (group 5 17 1 0x200) (group 11 16 1 0x200)) (Filters.pair (group 17 15 2 0x300c0200) (Filters.pair (group 31 15 0 0x0) (group 37 14 2 0x280c0400)))) (Filters.pair (Filters.pair (group 53 14 1 0x600) (Filters.pair (group 61 14 0 0x0) (group 67 13 3 0x883c16080300c0400))) (Filters.pair (group 103 13 2 0x280c0400) (Filters.pair (group 127 12 4 0x1208c42200d8682e140903c180b030140400) (group 211 12 3 0xa03c1c0b048200c00))))) (Filters.pair (Filters.pair (Filters.pair (group 257 11 5 0x2e96cb057291449848231087e3d1d0dc6630170b450250f070361909034180a038180600) (Filters.pair (group 449 11 3 0xa84c1e09038180800) (group 499 11 1 0x400))) (Filters.pair (group 509 10 6 0x6c359a4cd64b1d7abb5d2e162af572b14aa04fa7538974b2411684411f8f8793a9cce06d34990c05b2b950a44c259208a43210f46e361a0c45c2d1509c441f0f06c30130801c0c00) (Filters.pair (group 947 10 3 0xc858240f060280600) (group 1009 10 0 0x0)))) (Filters.pair (Filters.pair (group 1013 9 6 0x72b7db8db6cb55a4d067b358cc15c2d162ae4ea69329348a411c8b4521d0a843d9d8e06d361a4cc642f168ae542792c8c451d0dc6830168a85027128703218098481a0a048100600) (Filters.pair (group 1481 9 6 0x75ba9c4e16c355a4cc63b1988c360af96eaf55a95409a4ca5d288b44215047e3c9e0e46d361a8bc5d2d9609c492311484401f8f07433188b45627120883e190a83c12060200c0200) (group 1973 9 3 0x983c1a0c0501c0600))) (Filters.pair (group 2017 9 1 0xa00) (Filters.pair (group 2029 8 6 0x7fbedeced70379b6d768b3998c5612fd72b65a2c560ae55a91429f4e26d308d4621908813f1e8f077379acd26830170b257259087c391c0d86632150a4461e0e86c3414088300a00) (group 2543 8 6 0x7bbc1dcea72b91acd56933d9ac6602ed6eb458ab1509f4ea692c9348a2904813f9f0f675381a4ce632f174b0552a1489c4b249208c43200f074391a0b44e25108643012038100600)))))) (Filters.pair (Filters.pair (Filters.pair (Filters.pair (group 3041 8 6 0x81c09fafa7cbd9e8f3773adcae16b355a6d26833188ba5babd5ca652a813e994ba45208d45a210a82409ccda6c351a4bc5a2c150a24b24918803f1e8c05027110602a13068280800) (Filters.pair (group 3571 8 5 0x3f1f4e871379a0c6622f950a24e25114823f1e0d4663216090421e0d05c2a12058180a00) (group 3833 8 4 0x1b8c4602d158a84e250e0602c0f050240e00))) (Filters.pair (group 3947 8 3 0x120843c1c0d8541400) (Filters.pair (group 4021 8 2 0x78380600) (group 4057 8 0 0x0)))) (Filters.pair (Filters.pair (group 4073 7 6 0x894260d037fbdde8ee76b85bede6e365a4cd6630d80bd5dae15eae542893e9648a391485421fce06c34990c65e2e968aa5427938924822900682b150a0421e0e06c260d050240600) (Filters.pair (group 4637 7 6 0x84c09fef1773add0e770b79b8d367b2582c05dae96eb5592bd50a652a813a994b251268d44214fc783a9c0c25a2c148a24e2612c923d1c8c05c2b1508436150903414070300c0200) (group 5171 7 6 0x874260b03803e5e8f378bc1dceb75389a4cd64b1d88c15a2c95eae542994a9c4d2652c8b4421d0a823e1ecf276391bcd8692d160a24c229087e371b0cc5a210f8783813068240800))) (Filters.pair (group 5717 7 6 0x8ac52230e84c01f8fa7bbcde2f07237db2d56833d94c6602ed74b5592bd50a551a81389348a1d0876379a4ce5d2d148a24c259208c43210fc7a371a0c05a2a128843e10068301400) (Filters.pair (group 6277 7 6 0x8b452271183c0a02fc7dbcde4e672375b0d56a33d9cc9633017ebc5a2ad4aa14c259269247a2912873f1e8d66631180ae56259207838198c05a2a14898421e0d05c28110602c0a00) (group 6841 7 6 0x9a4c651208ec5210ff7f3d9eaf0753a5c8dd6732d92c6612f574b95bac15aa84fa6d208f462190677391b0ca632e964ac502712c8e44208fc783b1b0d44c23108742a0f0702c1000))))) (Filters.pair (Filters.pair (Filters.pair (group 7459 7 6 0x89c2df8f67abbddaea73381bad4693459ecc62afd72b659a9d4a964aa4d1a8642204f4783a1c8de6b3497cb85a289289042208f87639198c85a2c1489c46200e860280f0702c1200) (Filters.pair (group 8011 7 4 0x259107035190b452271308c3a180a8380600) (group 8167 7 2 0x60180400))) (Filters.pair (group 8209 7 0 0x0) (Filters.pair (group 8219 6 6 0x87c2e110581c01f4f77a3c1daeb73b95c2de6b34d9acc6530d7cbd5aac558a25027d349749a34f879391c0d46933190aa542792c90431b8c45c2712890441b0c8581809038180200) (group 8779 6 6 0x8d4662f108742a02fc7dbe5dee773381bad76a34998c962afd7aba59ac55ca551271208c43a11067d3a9d0e46f37180be5c2b1449a4b240e46c2c150a4461e0e8682a14070300400)))) (Filters.pair (Filters.pair (group 9349 6 6 0x8a43617057fbf9f6f5793c1d4e771b75b6d86934590c561b0174b9572a94aa44e259268d462250e843f1dcca632f970ac512511c823e1d8e4702d160a852241188036180a8381600) (Filters.pair (group 9907 6 6 0x94ca2451d8b452271183c1608f67939dc2da6bb55a8cf65b198abf5bad968b056aa9509e4c23d128741a00fc7a3a9d0e26631180ba5c2b144a04d211046632108782a110602c1000) (group 10513 6 6 0x9acbe5d2c9147e3b178b446210b80bd5e0ed74b99bcda6ab518cc35eaf172b1572b554a75127d1e8a43204f071371b0d26331164ae4d259208a3f1d8e4642f160a84c1b0b8241000))) (Filters.pair (group 11149 6 6 0xa04f6773a94c8e3b1c8a44e1d0a843f9e4ec75381bcdb6bb2590bd5cac55cab5529d429f4aa4d2089419f4f47537198ca5a2b150a24b229047c381b0cc5e2d100601c0c058180a00) (Filters.pair (group 11801 6 6 0x9047a230f84415f4f4783b9d4e771385b8db6ab3592c65aad164ae55a7d389a4ca592888439f0f2783b1a4ce5d2d154a84f261188a421f8f46c33180ac421f098401e0d050180600) (group 12379 6 6 0x8cc421d0d8542209017fbb5cee16f375aed26732580bd5b2d156a75127d3692462250c83409e0ea74379a4cc632f95ca851281288a421f0ec7036190bc4e240e86c2a110782c0c00))))))) (Filters.pair (Filters.pair (Filters.pair (Filters.pair (Filters.pair (group 12953 6 6 0x99cb2491d8c4461706813fdf8f97a3a9d0e56fb79accf60b017abb5a2c958a94ea652890452150875399c0da693398cc2572a1389649230dc602d150a0381b0c8601e0d0501c0600) (group 13577 6 6 0x964aa47208f46e12ff7ebf1eef076b91c4d96c34da4c360ac962ac5429546a24ca5d2c9446a10fe7e399bcd4662e96cb457261249043210f074391b8d0662e120703215090280e00)) (Filters.pair (group 14197 6 6 0x92c8e3f1d8cc5a27108742e0f04813ede6ec73391bada6c35da8c662add6cb458ac15aaa54285329246a10fc7d3c1d4e26f359a4cc602f9589648208fc7c35180a8361a0b8300a00) (Filters.pair (group 14797 6 6 0x9148235198a42e1505813fdf6f67abc1daec74b9dbcda6bb4992c661af16cb055aa94ea24da61268f4622908803a9b8d85d2b1409a4b239087e32178b452241186c2e11078301000) (group 15383 6 6 0x93c9a411587432130681bf5f8f97bbb9b8d96ab499ecc6530d80bd5bac962af572b12c9448239168542209027b3b1c0da6431974b0542792080391b8b45427110783816078240800)))) (Filters.pair (Filters.pair (group 15991 6 6 0xa4d06813a9a4ca47208ec662d0d843edf0f579b9dcce46eb69aed56930d7aba5cacd5cab5226d1a8a41a04f0773a1c4ca6331180964a220f07035190c052271309046210a8200a00) (Filters.pair (group 16651 6 2 0x58140600) (group 16691 5 6 0xa0cfa7739984b6591b8943a0702803e9f2f6773a9bed86ab4198c960ad564af55aa550a55025d289148220fc7b3c1d8e66a3498cc05e2d1308c45210f06024110703213030100200))) (Filters.pair (group 17341 5 6 0x95c9a47228ec72331387415fef97c3cdd2e170375a4cc65b1984ba5baad54a44fa791e8d4320500783b9d0e46931964a84e259288e44208fc6c331689c4c1e0d0602e15090240a00) (Filters.pair (group 17957 5 6 0x8d462230c833f1f4f779bc5dceb72379b8d367b358cc05d2c962af562994a9c4b251268a44215047f3c9d4e06a30174b0572a948a246210f06833170b4562a0e0401e0c0501c0200) (group 18523 5 6 0xba5c2d765b1572b358ab52a93409ecd6692b8d45e2d1388c2202fe7abcddee470b69a8c662b0d84bc56aa13c8c44a1d087d3a9c4dc683117cb254271288a391788c401e078241000))))) (Filters.pair (Filters.pair (Filters.pair (group 19273 5 6 0x9a4a64d228ec72230e84411f8f579bc1dee971b79b4d56a33d98c254295449b4c2551e8c43a190275391b0d26631988be5c2b950a04e2692c9448208ec72361a8c83c17090381000) (Filters.pair (group 19891 5 6 0x9449a4b1489c3a09027f3edf2ef753a5cee470b75b4d865b197ab959aad54a44da491e8d43a05007e3b9d0e26f361a4c65a2b1409c45211047835198c858291208c3a17090381600) (group 20507 5 6 0xa0cfa7933964a647188ac520d02803fdfafc7bbb9dae471371b0d367b1988c35f2e96eaf55a5d2c8d42a10fc7b3c9e0ec70351a4c85d2b93886421e0d05c2b0e0582a120681c0200))) (Filters.pair (group 21157 5 6 0x964a647228ec5a2107813f1ecf573391c6de6eb61aed26732d92c85d2dd6cb456aad50a752a89368a419f4f4783a9c4de6e2f970a651281387e3c1c0b446200d848220f058180600) (Filters.pair (group 21767 5 6 0x99cb659239043a190681401fefd7e3d9e0e76ab4d94c461b057cb75aac958ab51a8938994b2511c8843a11047b3b1cce06930960aa51240fc7234180b854251206c3212080280600) (group 22391 5 6 0x9f4ee7336994b6471e8ec522309813fde6f075ba9ced5693418cc460af568af572a14aa34fa6932964822d047e3e1ece6723796cb4582793096461e0dc5c2d1387c38190a8240600)))) (Filters.pair (Filters.pair (group 23029 5 6 0xa04f65d2c95ca6451f8ec6a290d85c2a11047fbf9f6f075379aed164b0972ab5529136984aa491a864220cfa783798cb4572b150a0482290472331608c3a1a0a8441e0e060180a00) (Filters.pair (group 23671 5 6 0x8e45e290a83bfdfcf9783a5cee16eb6db4d86ab499ccb6430d7aba59ac15ca852a8536994b23d027b3c1dce46f361a0ca632e944a04e2511c823b198c05a29130904618048200600) (group 24247 5 6 0xb75b6d568b0d72a550a7d2a833b994ba59298fc66291185c1204fb79b9dc2de6d35da8ce602f16cad512612c8f4621d067e3a9c4de623015cac5328120843f1f0e05a29118440400))) (Filters.pair (group 24989 5 6 0xa3d16853c9b4ce652c94c9e4d1e8a44a16f1783b5d4e872b85b2d36932580bd5c2d162af532813e9d4e22108813f9f0f07332184b65a2b9489e45211007a36188a844180b0541800) (Filters.pair (group 25657 5 6 0x9f4c65f2e94ca2451d8a446150782405f8f87939dc8e370b75aac6602e96cb456aad54a24e24d1e8d4522506803d9d0d8693017cb8512411c88391a8cc5a2a130782e12058200a00) (group 26297 5 6 0x9c4be55299248e371a8a43e1906813f1e6f073b71b2d86ab49a0cf653258cc360b0174af562a14a9649a2908823c9b0cc643016ca24c2310c7e3c1b8cc602d128783215060280c00)))))) (Filters.pair (Filters.pair (Filters.pair (Filters.pair (group 26927 5 6 0xb5da2c159ab5228f3899cca5b2c91c622b1484c15fefc7d3c5e0eb6e3659ac95d2c962af56299469d4e2390e843f1b0c85b2d160a44b2491886421d0d05a2a108783610068301400) (Filters.pair (group 27673 5 6 0x9a4c65f2e8b4461b087fbf9eaef70b6db4d56a33d98c6602f566b156a91449b49a41188943a18f67a391b8d2592b9349648221047e3c1d8d4642f1689c4c23108803c0e060241000) (group 28297 5 6 0x91c7e3b1988c3a09027fbe1eced73b91c6d86ab3d96c861ae96eb65a2c15aa752a89429b4ca59268d45225067e3e9e8f06e36194c45a2992c8e44210e47035180b4361a058180a00))) (Filters.pair (group 28901 5 6 0xa75367d3b9ccb2471e8a43e190882bfdf4f97a3cde2e76fb6db0d566b258cc15c2bd56a550269329648a2d10853f1ecec73391bcc8582893c843f1e8f07436138783010068280800) (Filters.pair (group 29573 5 6 0xae55ea94ea2cfe773899cc255268dc6a311187432130681c09f2f376b91b8db6833582bb58ab9589a4ca59269145a11047b399b0bc5d2d15096481b8c4602d1107838130681c0800) (group 30271 5 6 0xa9d3e9b4aa04de632c95c9a47228ec722f1186c29fefb7b3cdc8dd6d361aad165b2186bd5d2dd68a14ca411e8d43204f677389bcdc6331164a04e210f076301308c34180a8481600)))) (Filters.pair (Filters.pair (group 30971 5 6 0x9f4ee652d954823d1d8c4461f0e81bfdfaf96ab4da4d0663056eb5592bd5ca84ca59289046a2d1485411f8f86f369a8d2672f16cb4582a130963c1b8d8622e140883e180a8180600) (Filters.pair (group 31627 5 6 0xaad4aa14f9ecee713197c96411a8cc5a230a81405ecf57639dc8e16eb69b0d76a32590bf5e2d962ad542951884401ece86f3717cac532411c7c39198c8602f1207828120782c1000) (group 32321 5 6 0x994aa4f268dc4a0b03803fde2f0773a9cee570b598ec66230574b75328d389648a411a85409f8f8793c1b0d4692e96cb055279247a3c1b0cc5c2d1407838190c05426100500c0200))) (Filters.pair (group 32939 5 6 0x9dce2612993c8e35158943a130581bd1daeb74389b6d267b3598ca6230d7aba5aabd5c9a4722108823f1e4f06f351a4b4572a1309043210e46e31168a84a1e0d8602c10078240200) (Filters.pair (group 33577 5 6 0xa3d027d3d97ca647228ec6a291388bc9e0e77238dbad261b016cb458ab54e9e4e24d1e8c449f8fa753a1b8d6623017cb4572b14490441f8cc46200f0682e150a048180b030140400) (group 34253 5 4 0x1c8d8622a128843c190c0581e0a038100600))))) (Filters.pair (Filters.pair (Filters.pair (group 34369 5 3 0x190b0461e0d0440c00) (Filters.pair (group 34471 5 0 0x0) (group 34483 4 6 0xa1cf675389a4be592b92c823b1c88439f2f077ba5c8da6bb3d90c5612dd6cb459aa14495462291284401ecee6e34998c45f2e150a64a208f878361a8c8421e0d8481e0e048200400))) (Filters.pair (group 35141 4 6 0xb4d8ebb5cacd3a974aa44ee6b3297c9e4d0c84bb9cee471385b0d664b1988c360af970b757a8134994a2351685411f8f06f3518cba5b2c1549646228fc7437158a03c0f048180800) (Filters.pair (group 35869 4 6 0xa852a93479d4e2632e964ae4d238d41202fc793b5d8e16f36daed4663218abf5d2d15caa50a7d248d4320cf077391accc6330150944823914823e1c8d8642f148803615078380a00) (group 36551 4 6 0x9b4c24d1e8dc4618ff7ebe5e8eb7539dc4df6b34d8cc45f2f574b85aabd5ca851a81329446a1d02793c1d8e672361a4c65e2a9449e49231087e3c198b856270e0602410050180800)))) (Filters.pair (Filters.pair (group 37181 4 6 0xa6d16793b9acb6591b8640e00ff78bb9d4e77136daacd6631d88c360af970b7592b950a551a81389a4ba350a823c9c8d8632f16cb458279388c42200fc602e1207c2a12050240800) (Filters.pair (group 37853 4 6 0xbbdcacd65b1582b344984be592a94c861d0681be5e0ee76ba9d0e16fb65acd26630580bd5bab958a852a893a964a215047336190c25d279208c45218e46e341886c2c12068240800) (group 38609 4 6 0x9acc2592791c7a2b14894260cff7e3e5eef4783adb6d96c33d9ac05c2d55eac51275389a49a3508813f1e4e67035184b657279188a401e0e46833188b454220f8782c15078280200))) (Filters.pair (group 39229 4 6 0xa3d12813d9d4d66531964ae511d8cc4e1d0a823f1f2f5783b5c2dd6db5d92c561af560aa53a85389246a3112873a1bcd6692f968a84d2411c8a411c8e05e2c15090400b030140400) (Filters.pair (group 39887 4 3 0x180b854210c8540e00) (group 39989 4 0 0x0))))))))
set_option maxRecDepth 64000 in
set_option maxHeartbeats 80000000 in
theorem configuration : wheel.ok (517184+54) = true := by decide +kernel
set_option maxRecDepth 32000 in
theorem trial (d : ℕ) (lo : 2 ≤ d) (hi : d ≤ 40000) : ¬d.Coprime (6*wheel.prod) := by
  by_cases h32770 : d < 32770
  · exact factor_spec (m := 6*wheel.prod) (a := 2) (n := 15) (by decide +kernel) (by omega) (by omega)
  by_cases h36866 : d < 36866
  · exact factor_spec (m := 6*wheel.prod) (a := 32770) (n := 12) (by decide +kernel) (by omega) (by omega)
  by_cases h38914 : d < 38914
  · exact factor_spec (m := 6*wheel.prod) (a := 36866) (n := 11) (by decide +kernel) (by omega) (by omega)
  by_cases h39938 : d < 39938
  · exact factor_spec (m := 6*wheel.prod) (a := 38914) (n := 10) (by decide +kernel) (by omega) (by omega)
  by_cases h39970 : d < 39970
  · exact factor_spec (m := 6*wheel.prod) (a := 39938) (n := 5) (by decide +kernel) (by omega) (by omega)
  by_cases h39986 : d < 39986
  · exact factor_spec (m := 6*wheel.prod) (a := 39970) (n := 4) (by decide +kernel) (by omega) (by omega)
  by_cases h39994 : d < 39994
  · exact factor_spec (m := 6*wheel.prod) (a := 39986) (n := 3) (by decide +kernel) (by omega) (by omega)
  by_cases h39998 : d < 39998
  · exact factor_spec (m := 6*wheel.prod) (a := 39994) (n := 2) (by decide +kernel) (by omega) (by omega)
  by_cases h40000 : d < 40000
  · exact factor_spec (m := 6*wheel.prod) (a := 39998) (n := 1) (by decide +kernel) (by omega) (by omega)
  exact factor_spec (m := 6*wheel.prod) (a := 40000) (n := 0) (by decide +kernel) (by omega) (by omega)
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 64000 in
theorem finite_check (k : Fin 512) : autoBlock wheel (7000+517184*(k:ℕ)) 517184 = true := by
  fin_cases k <;> decide +kernel

set_option maxRecDepth 6000 in
theorem checked_range : Window 42001 1588831249 := by
  apply tile_range 7000 517184 512
  intro k hk
  have bound := ceiling_of_index (a := 7000) (w := 517184) (cap := 40000) hk (by decide)
  exact auto_spec configuration trial ((show 1 ≤ 7000 by decide).trans (Nat.le_add_right ..))
    bound (finite_check ⟨k,hk⟩)
end SixGap

theorem OMA.solution : OMA.R_oeis_a002110_R1_H2_R1.H2 := by
  intro p hp _
  by_cases first : p < 42001
  · exact GapPrefix.initial p (Nat.zero_le p) (by omega)
  · exact SixGap.checked_range p (by omega) (by omega)
