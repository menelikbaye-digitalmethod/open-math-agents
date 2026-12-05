import OMAStatements.S_oeis_a257979

-- No prime has exactly nine Fibonacci–Kronecker witnesses.
-- Credit: @perturbedmuffin

namespace OMA.R_oeis_a257979_R1

open OMA.S_oeis_a257979

open QuadraticAlgebra

-- In the algebra with ω² = ω + 1, the coefficients of powers of ω are Fibonacci numbers.
lemma fib_quadratic_root {R : Type*} [CommRing R] (n : ℕ) :
    (QuadraticAlgebra.omega : QuadraticAlgebra R 1 1) ^ (n + 1) =
      ⟨(Nat.fib n : R), (Nat.fib (n + 1) : R)⟩ := by
  induction n with
  | zero => simp [QuadraticAlgebra.omega]
  | succ n ih =>
    rw [pow_succ', ih, QuadraticAlgebra.omega_mul_mk, Nat.fib_add_two]
    simp

lemma fib_mod_neighbours {p : ℕ} (hp : p.Prime) (hodd : p ≠ 2) :
    2 * (Nat.fib (p - 1) : ZMod p) = 1 - (jacobiSym (p : ℤ) 5 : ZMod p) ∧
    2 * (Nat.fib (p + 1) : ZMod p) = 1 + (jacobiSym (p : ℤ) 5 : ZMod p) := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let A := QuadraticAlgebra (ZMod p) 1 1
  let x : A := QuadraticAlgebra.omega
  let : CharP A p := charP_of_injective_algebraMap
    (QuadraticAlgebra.algebraMap_injective (R := ZMod p) (a := 1) (b := 1)) p
  have hpow (z : ZMod p) := congrArg (algebraMap (ZMod p) A) (ZMod.pow_card z)
  have ht : (2 : A)^p = 2 := by simpa only [map_pow, map_ofNat] using hpow 2
  have hdisc : (2*x - 1)^2 = (5 : A) := by
    ext <;> norm_num [x, A, pow_two]
  have hrecon : p - 1 + 1 = p := by have := hp.pos; omega
  have hfib : x^p = ⟨(Nat.fib (p - 1) : ZMod p), (Nat.fib p : ZMod p)⟩ := by
    simpa only [hrecon] using (fib_quadratic_root (R := ZMod p) (p - 1))
  have hodd' := hp.mod_two_eq_one_iff_ne_two.mpr hodd
  have hfrob : 2 * x^p - 1 = (2*x - 1) * algebraMap (ZMod p) A ((5 : ZMod p)^(p/2)) := calc
    _ = (2 * x - 1)^p := by rw [sub_pow_char, mul_pow, ht, one_pow]
    _ = (2*x - 1) * ((2*x - 1)^2)^(p/2) := by
      rw [← pow_mul, ← pow_succ']
      congr 1
      omega
    _ = _ := by rw [hdisc, map_pow, map_ofNat]
  have hchi : (jacobiSym (p : ℤ) 5 : ZMod p) = (5 : ZMod p)^(p/2) := by
    have hrec := legendreSym.quadratic_reciprocity_one_mod_four (p := 5) (q := p) (by decide) hodd
    rw [← jacobiSym.legendreSym.to_jacobiSym, ← hrec]
    simpa only [Nat.cast_ofNat, Int.cast_ofNat] using legendreSym.eq_pow p (5 : ℤ)
  rw [hfib, ← hchi] at hfrob
  have hr := congrArg QuadraticAlgebra.re hfrob
  have hi := congrArg QuadraticAlgebra.im hfrob
  norm_num [x, A] at hr hi
  constructor
  · linear_combination hr
  · have hrec : Nat.fib (p+1) = Nat.fib (p-1) + Nat.fib p := by
      have h := Nat.fib_add_two (n := p-1)
      rwa [show p-1+2 = p+1 by omega, hrecon] at h
    rw [hrec, Nat.cast_add]
    rcases hi with hi | hi
    · linear_combination hr + 2 * hi
    · linear_combination hr + ((Nat.fib p : ZMod p) - (jacobiSym (p : ℤ) 5 : ZMod p)) * hi

lemma fib_symbol_iff {p : ℕ} (hp : p.Prime) (hodd : p ≠ 2) {s : ℤ}
    (hs : s = 1 ∨ s = -1) :
    p ∣ Nat.fib (((p : ℤ) - s).toNat) ↔ s = jacobiSym (p : ℤ) 5 := by
  let : Fact p.Prime := ⟨hp⟩
  have ht : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    have := hp.two_le
    omega
  have hneg : (-1 : ZMod p) ≠ 1 := fun h => ht (by linear_combination -h)
  obtain ⟨hm, hplus⟩ := fib_mod_neighbours hp hodd
  rcases hs with rfl | rfl
  · rw [show (((p : ℤ) - 1).toNat = p - 1) by omega, ← ZMod.natCast_eq_zero_iff]
    have hiff : (Nat.fib (p - 1) : ZMod p) = 0 ↔ (jacobiSym (p : ℤ) 5 : ZMod p) = 1 := by
      constructor
      · intro h
        rw [h] at hm
        linear_combination hm
      · intro h
        rw [h, sub_self] at hm
        exact (mul_eq_zero.mp hm).resolve_left ht
    rw [hiff]
    rcases jacobiSym.trichotomy (p : ℤ) 5 with h | h | h <;> rw [h] <;> norm_num [hneg]
  · rw [show (((p : ℤ) - -1).toNat = p + 1) by omega, ← ZMod.natCast_eq_zero_iff]
    have hiff : (Nat.fib (p + 1) : ZMod p) = 0 ↔ (jacobiSym (p : ℤ) 5 : ZMod p) = -1 := by
      constructor
      · intro h
        rw [h] at hplus
        linear_combination -hplus
      · intro h
        rw [h, add_neg_cancel] at hplus
        exact (mul_eq_zero.mp hplus).resolve_left ht
    rw [hiff]
    rcases jacobiSym.trichotomy (p : ℤ) 5 with h | h | h <;> rw [h] <;> norm_num [hneg.symm]

open OMA.S_oeis_a257979

-- A negative Jacobi symbol must have a negative prime factor in its denominator.
lemma prime_factor_negative (a : ℤ) (n : ℕ) (hn : jacobiSym a n = -1) :
    ∃ k : ℕ, k.Prime ∧ k ∣ n ∧ jacobiSym a k = -1 := by
  induction n using induction_on_primes with
  | zero => simp at hn
  | one => simp at hn
  | prime_mul q n hq ih =>
    by_cases h : n = 0
    · simp [h] at hn
    rw [jacobiSym.mul_right' a hq.ne_zero h] at hn
    rcases jacobiSym.trichotomy a q with hq' | hq' | hq'
    · simp [hq'] at hn
    · obtain ⟨k,hk,hd,hv⟩ := ih (by simpa [hq'] using hn)
      exact ⟨k,hk,dvd_mul_of_dvd_right hd _,hv⟩
    · exact ⟨q,hq,dvd_mul_right _ _,hq'⟩

lemma jacobi_add_multiple {p b c : ℕ} (h : c ∣ p-b) (hle : b ≤ p) :
    jacobiSym (p : ℤ) c = jacobiSym (b : ℤ) c := by
  apply jacobiSym.mod_left'
  apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
  apply Int.emod_eq_zero_of_dvd
  exact_mod_cast (show (c : ℤ) ∣ (p : ℤ) - b by
    rw [← Nat.cast_sub hle]
    exact_mod_cast h)

lemma positive_factor {p n x : ℕ} (hp : p.Prime) (hx : 0 < x) (hxp : x < p)
    (hn : 1 < n) (odd : Odd n) (he : n + x^2 = p) :
    ∃ k : ℕ, k.Prime ∧ k ∣ n ∧ kron p k = 1 := by
  obtain ⟨k,hk,hd⟩ := Nat.exists_prime_and_dvd (n := n) (by omega)
  have hk2 : k ≠ 2 := by rintro rfl; exact odd.not_two_dvd_nat hd
  have hpn : x.Coprime n := by
    apply (Nat.coprime_add_mul_right_right x n x).mp
    rw [← pow_two, he]
    exact (Nat.coprime_of_lt_prime hx.ne' hxp hp).symm
  have hxc : (x : ℤ).gcd k = 1 := by
    simpa [Int.gcd] using hpn.of_dvd_right hd
  refine ⟨k,hk,hd,?_⟩
  rw [kron, if_neg hk2, jacobi_add_multiple (b:=x^2) (by simpa [← he] using hd) (by omega)]
  simpa using (jacobiSym.sq_one' (a := (x : ℤ)) hxc)

lemma negative_factor {p n x : ℕ} (hp : p.Prime) (hx : 0 < x) (hxp : x < p)
    (odd : Odd n) (he : n + 5*x^2 = p) (hs : jacobiSym (p : ℤ) 5 = -1) :
    ∃ k : ℕ, k.Prime ∧ k ∣ n ∧ kron p k = -1 := by
  have hpn : x.Coprime n := by
    apply (Nat.coprime_add_mul_right_right x n (5*x)).mp
    convert (Nat.coprime_of_lt_prime hx.ne' hxp hp).symm using 1
    nlinarith
  have hxc : (x : ℤ).gcd n = 1 := by simpa [Int.gcd] using hpn
  have hchar : jacobiSym (p : ℤ) n = -1 := by
    rw [jacobi_add_multiple (b:=5*x^2) (by simp [← he]) (by omega)]
    push_cast
    rw [jacobiSym.mul_left, jacobiSym.sq_one' hxc, mul_one]
    rw [show (5 : ℤ) = ((5 : ℕ) : ℤ) by rfl,
      jacobiSym.quadratic_reciprocity_one_mod_four (a:=5) (by decide) odd]
    rw [← jacobi_add_multiple (p:=p) (b:=n) (by rw [← he]; simp) (by omega)]
    exact hs
  obtain ⟨k,hk,hd,hv⟩ := prime_factor_negative _ _ hchar
  have hk2 : k ≠ 2 := by rintro rfl; exact odd.not_two_dvd_nat hd
  exact ⟨k,hk,hd,by simpa [kron,hk2] using hv⟩

-- A witness prime can occur at only two opposite residue classes of the square parameter.
lemma two_roots {p k D : ℕ} (hk : k.Prime) (hpk : ¬ k ∣ p) :
    ∃ r : ℕ, 0 < r ∧ r < k ∧ ∀ i : ℕ,
      (D : ZMod k) * (i : ZMod k) ^ 2 = (p : ZMod k) →
        i % k = r ∨ i % k = k - r := by
  let : Fact k.Prime := ⟨hk⟩
  have hp : (p : ZMod k) ≠ 0 := fun h => hpk ((ZMod.natCast_eq_zero_iff p k).mp h)
  by_cases hex : ∃ t : ℕ, (D : ZMod k) * (t : ZMod k) ^ 2 = p
  · obtain ⟨t, ht⟩ := hex
    have hprod : (D : ZMod k) * (t : ZMod k) ^ 2 ≠ 0 := ht.trans_ne hp
    have hD := left_ne_zero_of_mul hprod
    have ht' : (t : ZMod k) ≠ 0 := by
      intro hzero
      simp [hzero] at hprod
    let : NeZero (t : ZMod k) := ⟨ht'⟩
    refine ⟨(t : ZMod k).val, ZMod.val_pos.mpr ht', ZMod.val_lt _, ?_⟩
    intro i hi
    have hs := mul_left_cancel₀ hD (hi.trans ht.symm)
    obtain h | h := sq_eq_sq_iff_eq_or_eq_neg.mp hs
    · exact Or.inl (by simpa only [ZMod.val_natCast] using congrArg ZMod.val h)
    · exact Or.inr (by simpa only [ZMod.val_neg_of_ne_zero, ZMod.val_natCast] using congrArg ZMod.val h)
  · exact ⟨1, Nat.zero_lt_one, hk.one_lt, fun i hi => (hex ⟨i, hi⟩).elim⟩

open OMA.S_oeis_a257979

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
-- This initial check uses the exact counting function, including its convention at k = 2.
lemma small_primes {p : ℕ} (hp : p.Prime) (hle : p ≤ 113) : c p ≠ 9 := by
  have all : ∀ s : Fin 114, s.val.Prime → c s.val ≠ 9 := by decide +kernel
  exact all ⟨p,by omega⟩ hp

namespace Cover
open Finset
def opposite (k r i : ℕ) : Prop := i % k = r ∨ i % k = k-r
instance (k r i : ℕ) : Decidable (opposite k r i) := inferInstanceAs (Decidable (_ ∨ _))
def avoiding (k r i : ℕ) : Bool := r == 0 || !decide (opposite k r i)
-- For each of the small prime moduli, record its normalized class or zero when absent.
structure Choice where
  a : Fin 2
  b : Fin 3
  c : Fin 4
  d : Fin 6
deriving DecidableEq
def Choice.ok (t : Choice) (i : ℕ) : Bool :=
  avoiding 3 t.a i && avoiding 5 t.b i && avoiding 7 t.c i && avoiding 11 t.d i
def survivors (t : Choice) := (Icc 1 180).filter (fun i => t.ok i)
def used (t : Choice) : ℕ := (if t.a = 0 then 0 else 1) + (if t.b = 0 then 0 else 1) +
  (if t.c = 0 then 0 else 1) + (if t.d = 0 then 0 else 1)
def progression (k z : ℕ) : List ℕ := List.range' z ((180-z)/k+1) k
def row (t : Choice) (k z : ℕ) : ℕ :=
  ((progression k z ++ progression k (k-z)).filter (fun i => i ≤ 180 && t.ok i)).length

-- Each index i occupies the low bit of byte i, so reducing a mask modulo 255 counts its elements.
def pack (l : List ℕ) : ℕ :=
  l.foldr (fun i n => (1 <<< (8*i)) ||| n) 0

def smallMask : ℕ → ℕ → ℕ
  | 3, 0 => 30541723494863886174440041341448522322364924689313627344773434233310711333362012719508725198667170705112351986627398477946825197010126018212431388776812828169967142841204640848865137627872463008964559148312724137144948657299211508890953013116134420273092398057756387583399419002490021260755329055089155794103242931362213162114794587611319924770808818795024702938682281071103726649281980752145780650821927080158407923593464759439130880
  | 3, 1 => 30422421700779712801181015447740190581346156953457934456052646724032203698618589600500415159969171482228247682817521417942989924631125176380008564663067583283129917669678952816731653209007793165769935226297975302113163333557690414583276285738285005502369300672003444388698863461875671170867132445006655937901450439252716881618943931629435693611474271557015775717621661457538854128666330621382607279380265577269031989430810366978293760
  | 5, 0 => 30541723494863886174440041341448522322364924689313627344773434233310711333362012719508725198667170705112351986627398477946825197010126018212431388776812828169967142841204640848865137627872463008964559148312724137144948657299211508890953013116134420273092398057756387583399419002490021260755329055089155794103242931362213162114794587611319924770808818795024702938682281071103726649281980752145780650821927080158407923593464759439130880
  | 5, 1 => 30422885910095107761352622267924495167062771318097248588282569145968358401983651948382000500129810714806444283050900586903823109099093337611957729139061219478408238178696096934401703314586345112313289060924086626870706997663545439065193146336036534364335827556618500106778900639895055797165365827459726089610601196961242116654793515577428437043520330203122743568611428586422144709534822351755860673205184337348437760931439446140715008
  | 5, 2 => 30541257472258521561861337288464926008709230823364401797345213748600617395609330310271605033185245425819474849755788308676945622026513261572157476660465584533609870746818798302916046174245814425432708760874242937368134486792222790674697218537379421746834502467181927952051632468876499544502835518129349204064026064524899876662093797573779503808228805420849569261215052654932428951995246900787807894364919893654534631798892395654807808
  | 7, 0 => 30541723494863886174440041341448522322364924689313627344773434233310711333362012719508725198667170705112351986627398477946825197010126018212431388776812828169967142841204640848865137627872463008964559148312724137144948657299211508890953013116134420273092398057756387583399419002490021260755329055089155794103242931362213162114794587611319924770808818795024702938682281071103726649281980752145780650821927080158407923593464759439130880
  | 7, 1 => 30541723487780506488386686086738122643143938931172753681728124148923466878622384303682986976572057775885921855468951086530746480587847408168251941367994482784465583339317764746511103084317736013120645241686770278705651361347134643091415440340821595465603662603977815212356308711479483216810935044200990552103825531051655943658583382085654847234871136023911886141942656850901223252294431843111358710922949483685627926347494072189517824
  | 7, 2 => 119301794084281033216831527724956641502162110689837265536200858617035214682751389728770135447831223745033031865308932539574142726209304148392337982747528229504369522216539860469383823071992055510708935822961741436774427366220643097276728871577351382079385179607974752998829064876532495947241560167809505728247786400226938080633544506054361592021418105629089674982629732040567097384106060894233580667257620742845092091012170500800768
  | 7, 3 => 30422421707890653856979323188964442225333615928416464460315709447478362241185393321821439947274205663105795199010494709260312179901063922368305318450021254560727724481043783113030372336684691366923472374911621531895315646118885753132873615913784477569455821851864841901124598594959054315950701822070362199491885893983645608410765157500951701487253579528216821977981508859544464860319099424945517234974136829065281530234529880029069568
  | 11, 0 => 30541723494863886174440041341448522322364924689313627344773434233310711333362012719508725198667170705112351986627398477946825197010126018212431388776812828169967142841204640848865137627872463008964559148312724137144948657299211508890953013116134420273092398057756387583399419002490021260755329055089155794103242931362213162114794587611319924770808818795024702938682281071103726649281980752145780650821927080158407923593464759439130880
  | 11, 1 => 30541721681518686544781121300806101361911295817213843583649351902059733750230499055829420948175491976816803493362096833927157636469163826038731576917304496670228541018969233422090658211878552577176556981824361273434209847955540041126541588278354481887805428059879057170523371058961342976412836801098196291953620548481758480582603429023568252537188843803187849381002575926666265842899320352332035623988486139946668625214198231068639232
  | 11, 2 => 30541259285575944503515313295583871434813671995012187008613518612025822952684039565313119831252085246472973583725262452638137610751585738754952012167449850814841240976747210464400107026509870618608101272378386073168966230400392189738653421649770152314098212217166485781379804124886529335090283786827715966694838651458451876069383283278096361622514694632747573844833291428232880246869550258625673369700176187631062800998425280429162752
  | 11, 3 => 30422885917178487025216531921811157277168366739407570047645992845234619367695375576479478807430506844154219265059541174093608614480954246304780009824518632627181406808179833015152466569256148882974515162032674114941779999190063760701230352285496275734152971826179052375339919158909127934511603551072373230375555579661404548498076948986287776497584984321407613435497790024812044194323011254196748791420257693945860895757487788292899072
  | 11, 4 => 119303607401812053719703626477263182389543153172579079991450439193884269139991956877296415780539540262885962214440274238891028525188112077143490399829347370605613469932262647285937102135919168815107927232850071710523480685468433082885327795264006011488236480831377156530591502120833803471005742304193750334123897141388078633550100660434498144609037107914352461429748445154287697608536296112368519415527331233821158350915339970216192
  | 11, 5 => 30541723494863886174433573978617633255904076327960750805154449197514696009784960835013099812371635265269245821806704391026085767131684174960543952955572030695950278361577512811562650453357962968282089564057325122029076490242919183518491312022439033424218574068250023957910968029091029876316178645949816391279931898668731645823194796419111777095378741202476044822648325300219218046839286910308992313638359933051526898618575294851776768
  | _, _ => 0

def bitsSurv (t : Choice) := smallMask 3 t.a &&& smallMask 5 t.b &&& smallMask 7 t.c &&& smallMask 11 t.d

-- Geometric series marking all multiples of k through 180.
def stripe (k : ℕ) := if k=0 ∨ 180<k then 1 else
  (2^(8*k*(180/k+1))-1)/(2^(8*k)-1)

def bitsRow (k z : ℕ) := ((stripe k) <<< (8*z)) ||| ((stripe k) <<< (8*(k-z)))
def fastRow (s k z : ℕ) := (s &&& bitsRow k z) % 255

def rawCap (t : Choice) (k : ℕ) := (Icc 1 (k/2)).sup (fastRow (bitsSurv t) k)
def moduli : Finset ℕ := (Icc 13 360).filter Nat.Prime
def table : List ℕ := [
9,8,8,8,9,8,7,7,8,7,7,7,7,8,7,8,7,7,7,7,7,7,7,7,
6,6,6,6,6,6,6,6,6,6,6,6,5,6,5,6,6,5,6,5,5,6,6,6,
6,6,6,6,6,6,6,5,6,5,6,6,6,6,5,5,6,6,6,5,6,6,5,5,
3,4,4,4,4,4,4,4,4,4,4,4,3,4,3,4,3,4,3,4,3,3,3,4,
3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,
3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3
]
-- This threshold bounds the contribution of each remaining prime, with the excess counted separately.
def threshold (t : Choice) := table[(t.a.val*3*4*6+t.b.val*4*6+t.c.val*6+t.d.val)]!
def cap (t : Choice) (k : ℕ) : ℕ :=
  if 2 * (180/k+1) ≤ threshold t then threshold t else rawCap t k
def excess (t : Choice) := ∑ k ∈ moduli, (cap t k - threshold t)
def Cert (t : Choice) : Prop := 1 ≤ threshold t ∧
  (9-used t)*threshold t + excess t < (survivors t).card
instance (t : Choice) : Decidable (Cert t) := inferInstanceAs (Decidable (_ ∧ _))


lemma mem_progression {k z i : ℕ} (hi : i ≤ 180) (h : i % k = z) :
    i ∈ progression k z := by
  rw [progression, List.mem_range']
  refine ⟨i/k, ?_, ?_⟩
  · have h1 : i - z = k*(i/k) := by have := Nat.mod_add_div i k; omega
    by_cases hk : k=0
    · simp [hk]
    have h2 : i/k = (i-z)/k := by rw [h1, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hk)]
    exact Nat.lt_succ_of_le (h2 ▸ Nat.div_le_div_right (Nat.sub_le_sub_right hi z))
  · have hh := Nat.mod_add_div i k
    omega

lemma bit_pack (l : List ℕ) (j : ℕ) : (pack l).testBit j = true ↔ ∃ i ∈ l, 8*i=j := by
  induction l with
  | nil => simp [pack]
  | cons i l ih =>
    change ((1 <<< (8*i)) ||| pack l).testBit j = true ↔ _
    simp only [Nat.testBit_or, Bool.or_eq_true, ih, List.mem_cons]
    rw [show 1 <<< (8*i) = 2^(8*i) by simp [Nat.shiftLeft_eq], Nat.testBit_two_pow]
    simp only [decide_eq_true_eq]
    aesop

def sumBits (s : Finset ℕ) := ∑ i ∈ s, 2^(8*i)

lemma sumBits_bit (s : Finset ℕ) (j : ℕ) : (sumBits s).testBit j = true ↔ ∃ i ∈ s, 8*i=j := by
  let f : ℕ ↪ ℕ := ⟨fun i => 8*i, by intro a b h; dsimp at h; omega⟩
  have hsum : sumBits s = ∑ i ∈ s.map f, 2^i := by rw [sumBits, Finset.sum_map]; rfl
  rw [hsum, ← Nat.mem_bitIndices, ← List.mem_toFinset, Finset.toFinset_bitIndices_sum_two_pow]
  exact Finset.mem_map

lemma sumBits_mod (s : Finset ℕ) (h : s.card <255) : sumBits s % 255 = s.card := by
  have step (i : ℕ) : (2^(8*i)) % 255 = 1 := by
    rw [pow_mul, Nat.pow_mod]
    norm_num
  rw [sumBits, Finset.sum_nat_mod]
  simp only [step, sum_const, smul_eq_mul, mul_one]
  exact Nat.mod_eq_of_lt h

lemma bitsSurv_ok (t : Choice) : bitsSurv t = pack ((List.range' 1 180).filter t.ok) := by
  let mask := fun k v => pack ((List.range' 1 180).filter (avoiding k v))
  have h3 : ∀ a : Fin 2, smallMask 3 a = mask 3 a := by decide +kernel
  have h5 : ∀ a : Fin 3, smallMask 5 a = mask 5 a := by decide +kernel
  have h7 : ∀ a : Fin 4, smallMask 7 a = mask 7 a := by decide +kernel
  have h11 : ∀ a : Fin 6, smallMask 11 a = mask 11 a := by decide +kernel
  apply Nat.eq_of_testBit_eq
  intro j
  apply Bool.eq_iff_iff.mpr
  simp only [bitsSurv, h3, h5, h7, h11, mask, Nat.testBit_and, Bool.and_eq_true,
    bit_pack, List.mem_filter, Choice.ok]
  constructor
  · rintro ⟨⟨⟨⟨a,⟨ha,ha'⟩,ea⟩,b,⟨_,hb⟩,eb⟩,c,⟨_,hc⟩,ec⟩,d,⟨_,hd⟩,ed⟩
    obtain rfl : a=b := by omega
    obtain rfl : a=c := by omega
    obtain rfl : a=d := by omega
    exact ⟨a,⟨ha,⟨⟨ha',hb⟩,hc⟩,hd⟩,ea⟩
  · rintro ⟨a,⟨ha,⟨⟨ha',hb⟩,hc⟩,hd⟩,e⟩
    exact ⟨⟨⟨⟨a,⟨ha,ha'⟩,e⟩,⟨a,⟨ha,hb⟩,e⟩⟩,⟨a,⟨ha,hc⟩,e⟩⟩,a,⟨ha,hd⟩,e⟩

lemma stripe_ok (k : ℕ) : stripe k = pack (List.range' 0 (180/k+1) k) := by
  by_cases h : k < 181
  · have hall : ∀ a : Fin 181, stripe a.val = pack (List.range' 0 (180/a.val+1) a.val) := by decide +kernel
    exact hall ⟨k,h⟩
  · have : 180 < k := by omega
    simp [stripe, this, Nat.div_eq_of_lt this, pack, List.range'_succ]

lemma bitsRow_spec (k z j : ℕ) : (bitsRow k z).testBit j = true ↔
    ∃ i ∈ ((List.range' 0 (180/k+1) k).map (·+z) ++ (List.range' 0 (180/k+1) k).map (·+(k-z))), 8*i=j := by
  simp only [bitsRow, stripe_ok, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
    Bool.and_eq_true, decide_eq_true_eq, bit_pack, List.mem_append, List.mem_map]
  constructor
  · rintro (⟨_,a,ha,e⟩ | ⟨_,a,ha,e⟩)
    · exact ⟨a+z,Or.inl ⟨a,ha,rfl⟩,by omega⟩
    · exact ⟨a+(k-z),Or.inr ⟨a,ha,rfl⟩,by omega⟩
  · rintro ⟨_,(⟨a,ha,rfl⟩|⟨a,ha,rfl⟩),e⟩
    · exact Or.inl ⟨by omega,a,ha,by omega⟩
    · exact Or.inr ⟨by omega,a,ha,by omega⟩

lemma overlap_count (t : Choice) (k z : ℕ) :
    ((survivors t).filter (opposite k z)).card ≤ fastRow (bitsSurv t) k z := by
  let s := ((List.range' 1 180).filter t.ok).toFinset ∩
    ((List.range' 0 (180/k+1) k).map (·+z) ++ (List.range' 0 (180/k+1) k).map (·+(k-z))).toFinset
  have he : bitsSurv t &&& bitsRow k z = sumBits s := by
    apply Nat.eq_of_testBit_eq
    intro j
    apply Bool.eq_iff_iff.mpr
    simp only [Nat.testBit_and, Bool.and_eq_true, bitsSurv_ok, bitsRow_spec, bit_pack, sumBits_bit,
      s, Finset.mem_inter, List.mem_toFinset]
    constructor
    · rintro ⟨⟨a,ha,e⟩,b,hb,f⟩
      have := (show a=b by omega)
      exact ⟨a,⟨ha,this ▸ hb⟩,e⟩
    · rintro ⟨a,⟨ha,hb⟩,e⟩
      exact ⟨⟨a,ha,e⟩,a,hb,e⟩
  have hs : s.card < 255 := by
    have h := Finset.card_le_card (s := s) (t := ((List.range' 1 180).filter t.ok).toFinset) Finset.inter_subset_left
    have h' := List.toFinset_card_le ((List.range' 1 180).filter t.ok)
    have h'' := List.length_filter_le t.ok (List.range' 1 180)
    simp only [List.length_range'] at h''
    omega
  rw [fastRow, he, sumBits_mod _ hs]
  apply Finset.card_le_card
  intro i hi
  simp only [survivors, Finset.mem_filter, Finset.mem_Icc] at hi
  obtain ⟨⟨⟨hlo,hhi⟩,hok⟩,hop⟩ := hi
  refine Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr (List.mem_filter.mpr ⟨?_,hok⟩),
    List.mem_toFinset.mpr ?_⟩
  · rw [List.mem_range']
    exact ⟨i-1,by omega,by omega⟩
  · rcases hop with left|right
    all_goals
      have hd : i/k < 180/k+1 := Nat.lt_succ_of_le (Nat.div_le_div_right hhi)
      have hm : k*(i/k) ∈ List.range' 0 (180/k+1) k := List.mem_range'.mpr ⟨i/k,hd,by omega⟩
      have he := Nat.mod_add_div i k
    · exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨_,hm,by omega⟩))
    · exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨_,hm,by omega⟩))

lemma card_le_row (t : Choice) (k z : ℕ) :
    ((survivors t).filter (opposite k z)).card ≤ row t k z := by
  apply le_trans (card_le_card (t := ((progression k z ++ progression k (k-z)).filter
      (fun i => i ≤ 180 && t.ok i)).toFinset) ?_) (List.toFinset_card_le _)
  intro i hi
  simp only [mem_filter, survivors, mem_Icc] at hi
  simp only [List.mem_toFinset, List.mem_filter, List.mem_append]
  constructor
  · rcases hi.2 with h|h
    · exact Or.inl (mem_progression hi.1.1.2 h)
    · exact Or.inr (mem_progression hi.1.1.2 h)
  · simp [hi.1.1.2,hi.1.2]

lemma norm_le_half {k z : ℕ} (hz : z < k) : min z (k-z) ≤ k/2 := by omega
lemma opp_norm {k z i : ℕ} (hz : z < k) :
    opposite k z i ↔ opposite k (min z (k-z)) i := by
  unfold opposite
  by_cases h : z ≤ k-z
  · simp [h]
  · simp [h, Nat.min_def]
    omega

lemma row_bound (t : Choice) (k z : ℕ) : row t k z ≤ 2 * (180/k+1) := by
  unfold row
  refine (List.length_filter_le _ _).trans ?_
  simp only [progression, List.length_append, List.length_range']
  have h1 : (180-z)/k ≤ 180/k := Nat.div_le_div_right (Nat.sub_le 180 z)
  have h2 : (180-(k-z))/k ≤ 180/k := Nat.div_le_div_right (Nat.sub_le 180 (k-z))
  omega

lemma card_le_cap (t : Choice) {k z : ℕ} (hpos : 0 < z) (hz : z < k) :
    ((survivors t).filter (opposite k z)).card ≤ cap t k := by
  have he : (survivors t).filter (opposite k z) =
      (survivors t).filter (opposite k (min z (k-z))) :=
    filter_congr (fun _ _ => opp_norm hz)
  rw [he]
  unfold cap
  split
  · exact (card_le_row _ _ _).trans ((row_bound _ _ _).trans (by assumption))
  · exact (overlap_count _ _ _).trans (le_sup (f := fastRow (bitsSurv t) k) (mem_Icc.mpr ⟨by omega, norm_le_half hz⟩))

def primesFast : List ℕ := [13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359]

def maxFast (sv k : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => max (maxFast sv k n) (fastRow sv k (n+1))
def excessFast (t : Choice) : ℕ :=
  let s := bitsSurv t
  let tau := threshold t
  (primesFast.map fun k => if 2 * (180/k+1) ≤ tau then 0 else maxFast s k (k/2)-tau).sum
def checkFast (t : Choice) : Bool :=
  1 ≤ threshold t && (9-used t)*threshold t + excessFast t < bitsSurv t % 255

lemma maxFast_spec (sv k n : ℕ) :
    (Icc 1 n).sup (fastRow sv k) = maxFast sv k n := by
  induction n with
  | zero => simp [maxFast]
  | succ n ih =>
    have he : Icc 1 (n+1) = insert (n+1) (Icc 1 n) := by
      ext i
      simp only [mem_Icc, mem_insert]
      omega
    rw [he, sup_insert, ih, maxFast]
    exact max_comm _ _

lemma survivor_count (t : Choice) : bitsSurv t % 255 = (survivors t).card := by
  have h : bitsSurv t = sumBits (survivors t) := by
    apply Nat.eq_of_testBit_eq
    intro j
    apply Bool.eq_iff_iff.mpr
    simp only [bitsSurv_ok, bit_pack, sumBits_bit, List.mem_filter, survivors, mem_filter,
      ← List.toFinset_range'_1_1, List.mem_toFinset]
  rw [h]
  apply sumBits_mod
  have := Finset.card_filter_le (p := fun i => t.ok i) (s := Icc 1 180)
  change ((Icc 1 180).filter fun i => t.ok i).card < 255
  simp only [Nat.card_Icc] at this
  omega

lemma excessFast_ok (t : Choice) : excess t = excessFast t := by
  have hmod : moduli = primesFast.toFinset := by decide +kernel
  have hn : primesFast.Nodup := by decide
  unfold excess excessFast
  rw [hmod, List.sum_toFinset _ hn]
  congr 1
  apply List.map_congr_left
  intro k _
  simp only [cap, rawCap, maxFast_spec]
  split <;> simp_all

lemma cert_of_check {t : Choice} (h : checkFast t) : Cert t := by
  simpa only [checkFast, Bool.and_eq_true, decide_eq_true_eq, ← excessFast_ok, survivor_count, Cert] using h
lemma card_le_one_large (t : Choice) {k z : ℕ} (hk : 360 < k) :
    ((survivors t).filter (opposite k z)).card ≤ 1 := by
  rw [card_le_one]
  intro i hi j hj
  simp only [mem_filter, survivors, mem_Icc, opposite] at hi hj
  rcases hi with ⟨⟨⟨_,hi⟩,_⟩,hi'⟩
  rcases hj with ⟨⟨⟨_,hj⟩,_⟩,hj'⟩
  rw [Nat.mod_eq_of_lt (by omega)] at hi' hj'
  rcases hi' with h|h <;> rcases hj' with h'|h' <;> omega

def small : Finset ℕ := {3,5,7,11}
def picked (s : Finset ℕ) (r : ℕ → ℕ) (k : ℕ) : Fin (k/2+1) :=
  ⟨if k ∈ s then min (r k) (k - r k) else 0, by split <;> omega⟩
def chooseState (s : Finset ℕ) (r : ℕ → ℕ) : Choice :=
  ⟨picked s r 3, picked s r 5, picked s r 7, picked s r 11⟩

lemma picked_size (s : Finset ℕ) (r : ℕ → ℕ)
    (hr : ∀ k ∈ s, 0 < r k ∧ r k < k) (k : ℕ) :
    (if (picked s r k).val = 0 then 0 else 1 : ℕ) = (if k ∈ s then 1 else 0) := by
  by_cases h : k ∈ s
  · have := hr k h
    have hpos : min (r k) (k-r k) ≠ 0 := by omega
    simp [picked,h,hpos]
  · simp [picked,h]

lemma used_chooseState (s : Finset ℕ) (r : ℕ → ℕ)
    (hr : ∀ k ∈ s, 0 < r k ∧ r k < k) :
    used (chooseState s r) = (s ∩ small).card := by
  unfold used chooseState
  simp only [Fin.ext_iff, Fin.val_zero, picked_size s r hr]
  rw [inter_comm]
  by_cases a : 3 ∈ s <;> by_cases b : 5 ∈ s <;>
    by_cases c : 7 ∈ s <;> by_cases d : 11 ∈ s <;>
    simp [small, a, b, c, d, inter_comm ({11} : Finset ℕ) s]

lemma avoids_picked (s : Finset ℕ) (r : ℕ → ℕ)
    (hr : ∀ k ∈ s, 0 < r k ∧ r k < k) {k i : ℕ} (hk : k ∈ s)
    (h : avoiding k (picked s r k) i) : ¬opposite k (r k) i := by
  have h1 := hr k hk
  have hn : min (r k) (k-r k) ≠ 0 := by omega
  simp [avoiding, picked, hk, hn] at h
  exact fun hc => h ((opp_norm h1.2).mp hc)

lemma avoids_chooseState (s : Finset ℕ) (r : ℕ → ℕ)
    (hr : ∀ k ∈ s, 0 < r k ∧ r k < k) {i k : ℕ}
    (hi : i ∈ survivors (chooseState s r)) (hk : k ∈ s) (hs : k ∈ small) :
    ¬opposite k (r k) i := by
  have h := (mem_filter.mp hi).2
  simp only [Choice.ok, chooseState, Bool.and_eq_true] at h
  simp only [small,mem_insert,mem_singleton] at hs
  rcases hs with rfl|rfl|rfl|rfl
  · exact avoids_picked s r hr hk h.1.1.1
  · exact avoids_picked s r hr hk h.1.1.2
  · exact avoids_picked s r hr hk h.1.2
  · exact avoids_picked s r hr hk h.2

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem cert_all (t : Choice) : Cert t := by
  apply cert_of_check
  rcases t with ⟨a,b,c,d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> decide +kernel
end Cover

open Finset

-- Sum the sizes of the covering sets, accounting for each modulus at most once.
lemma sum_cover_bound {α : Type*} [DecidableEq α] (a : Finset α) (s m : Finset ℕ)
    (hit : ℕ → α → Prop) [∀ k, DecidablePred (hit k)] (cap : ℕ → ℕ) (t : ℕ)
    (hc : ∀ i ∈ a, ∃ k ∈ s, hit k i)
    (hbound : ∀ k ∈ s, (a.filter (hit k)).card ≤ if k ∈ m then cap k else t) :
    a.card ≤ s.card*t + ∑ k ∈ m, (cap k-t) := by
  have hsub : a ⊆ s.biUnion (fun k => a.filter (hit k)) := by
    intro i hi
    obtain ⟨k,hk,hv⟩ := hc i hi
    exact mem_biUnion.mpr ⟨k,hk,mem_filter.mpr ⟨hi,hv⟩⟩
  let excess := fun k => if k ∈ m then cap k - t else 0
  calc
    a.card ≤ (s.biUnion (fun k => a.filter (hit k))).card := card_le_card hsub
    _ ≤ ∑ k ∈ s, (a.filter (hit k)).card := card_biUnion_le
    _ ≤ ∑ k ∈ s, (t + excess k) := by
      apply sum_le_sum
      intro k hk
      have hb := hbound k hk
      by_cases h : k ∈ m <;> simp [h,excess] at * <;> omega
    _ = s.card*t + ∑ k ∈ s, excess k := by simp [sum_add_distrib]
    _ ≤ s.card*t + ∑ k ∈ m, (cap k-t) := by
      apply Nat.add_le_add_left
      calc
        ∑ k ∈ s, excess k = ∑ k ∈ s.filter (· ∈ m), (cap k-t) := by
          simp [excess,sum_filter]
        _ ≤ _ := by
          apply sum_le_sum_of_subset_of_nonneg
          · intro k hk
            exact (mem_filter.mp hk).2
          · intros
            omega

namespace Cover

lemma cover_contradiction (s : Finset ℕ) (hs : ∀ k ∈ s, k.Prime ∧ k ≠ 2) (r : ℕ → ℕ)
    (hr : ∀ k ∈ s, 0 < r k ∧ r k < k)
    (hc : ∀ i ∈ Icc 1 180, ∃ k ∈ s, opposite k (r k) i)
    (t : Choice) (cert : Cert t) (hused : used t = (({3,5,7,11} : Finset ℕ) ∩ s).card)
    (avoid : ∀ i ∈ survivors t, ∀ k ∈ s, k ∈ ({3,5,7,11} : Finset ℕ) →
      ¬opposite k (r k) i) : 10 ≤ s.card := by
  by_contra! hf
  let small : Finset ℕ := {3,5,7,11}
  let rem := s \ small
  have hrem : rem.card ≤ 9-used t := by
    change (s \ small).card ≤ _
    rw [card_sdiff, hused]
    apply Nat.sub_le_sub_right (by omega)
  have hcov : ∀ i ∈ survivors t, ∃ k ∈ rem, opposite k (r k) i := by
    intro i hi
    obtain ⟨k,hk,hopp⟩ := hc i (mem_filter.mp hi).1
    exact ⟨k,mem_sdiff.mpr ⟨hk,fun h => avoid i hi k hk h hopp⟩,hopp⟩
  have hb : ∀ k ∈ rem, ((survivors t).filter (opposite k (r k))).card ≤
      if k ∈ moduli then cap t k else threshold t := by
    intro k hk
    obtain ⟨hks,hout⟩ := mem_sdiff.mp hk
    obtain ⟨hpos,hlt⟩ := hr k hks
    split_ifs with hm
    · exact card_le_cap t hpos hlt
    · apply (card_le_one_large t ?_).trans cert.1
      by_contra! hsmall
      have h13 : 13 ≤ k := by
        by_contra! hh
        have hprime := (hs k hks).1
        have h2 := (hs k hks).2
        interval_cases k <;> norm_num [small] at *
      exact hm (mem_filter.mpr ⟨mem_Icc.mpr ⟨h13,hsmall⟩,(hs k hks).1⟩)
  have bound := sum_cover_bound (survivors t) rem moduli (fun k => opposite k (r k))
    (cap t) (threshold t) hcov hb
  have up := Nat.mul_le_mul_right (threshold t) hrem
  have contra := cert.2
  unfold excess at contra
  omega

end Cover

lemma ten_of_cover (s : Finset ℕ) (hs : ∀ k ∈ s, k.Prime ∧ k ≠ 2) (r : ℕ → ℕ)
    (hr : ∀ k ∈ s, 0 < r k ∧ r k < k)
    (hc : ∀ i ∈ Finset.Icc 1 180, ∃ k ∈ s, i % k = r k ∨ i % k = k-r k) :
    10 ≤ s.card := by
  apply Cover.cover_contradiction s hs r hr hc (Cover.chooseState s r)
    (Cover.cert_all _)
  · simpa [Cover.small,Finset.inter_comm] using Cover.used_chooseState s r hr
  · exact fun _ hi _ hk hs' => Cover.avoids_chooseState s r hr hi hk hs'

-- Bit i of a repeated residue mask records the residue of i modulo its period.
lemma repeated_bits (m k t i : ℕ) (hm : m < 2^k) :
    let v := (List.range t).foldl (fun acc j => acc ||| (acc <<< (k*2^j))) m
    v < 2^(k*2^t) ∧ (i < k*2^t → v.testBit i = m.testBit (i%k)) := by
  induction t generalizing i with
  | zero =>
    simp [hm]
    intro hi
    rw [Nat.mod_eq_of_lt hi]
  | succ t ih =>
    rw [List.range_succ, List.foldl_append]
    let a := (List.range t).foldl (fun acc j => acc ||| (acc <<< (k*2^j))) m
    let w := k*2^t
    have ha : a < 2^w := (ih i).1
    have hw : k*2^(t+1) = w+w := by dsimp [w]; ring
    change a ||| (a <<< w) < 2^(k*2^(t+1)) ∧ _
    rw [hw]
    constructor
    · apply Nat.or_lt_two_pow
      · exact ha.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
      · rw [Nat.shiftLeft_eq, pow_add]
        exact Nat.mul_lt_mul_of_pos_right ha (by positivity)
    · intro hi
      change (a ||| (a <<< w)).testBit i = _
      rw [Nat.testBit_or, Nat.testBit_shiftLeft]
      by_cases h : i < w
      · simpa [show ¬i ≥ w by omega] using (show a.testBit i = m.testBit (i%k) from (ih i).2 h)
      · have hz := Nat.testBit_lt_two_pow (ha.trans_le (Nat.pow_le_pow_right (by decide) (by omega : w ≤ i)))
        have he : (i-w)%k = i%k := by
          have hs : i = (i-w) + k*2^t := by dsimp [w] at *; omega
          conv_rhs => rw [hs, Nat.add_mul_mod_self_left]
        simp only [show i ≥ w by omega, decide_true, Bool.true_and, hz, Bool.false_or]
        exact ((ih (i-w)).2 (by omega : i-w < w)).trans (congrArg m.testBit he)

-- After processing the list, bit p in row j records whether at least j masks contain p.
lemma threshold_fold {α : Type*} (l : List α) (mask : α → ℕ) (limit p : ℕ) (hp : p < limit) :
    let init := (2^limit-1) :: List.replicate 10 0
    let step := fun (k : α) (xs : List ℕ) =>
      List.ofFn fun i : Fin 11 => if i.val = 0 then 2^limit-1 else
        xs[i.val]! ||| (xs[i.val-1]! &&& mask k)
    ∀ j : Fin 11, ((l.foldr step init)[j.val]!).testBit p = decide (j.val ≤ l.countP (fun k => (mask k).testBit p)) := by
  intro init step
  induction l with
  | nil =>
    intro j
    fin_cases j <;> simp [init,List.replicate_succ,Nat.testBit_two_pow_sub_one,hp]
  | cons k ks ih =>
    intro j
    simp only [List.foldr_cons, step, List.getElem!_eq_getElem?_getD, List.getElem?_ofFn, j.isLt,
      ↓reduceDIte, Option.getD_some, List.countP_cons]
    by_cases hz : j.val = 0
    · simp [hz,hp]
    · obtain ⟨u,hu⟩ : ∃ u, j.val = u + 1 := Nat.exists_eq_succ_of_ne_zero hz
      have uj : u < 11 := by have := j.isLt; omega
      have h1 := ih j
      have h0 := ih ⟨u,uj⟩
      simp only [List.getElem!_eq_getElem?_getD] at h1 h0
      simp only [hu, Nat.add_one_sub_one] at *
      simp only [Nat.succ_ne_zero, if_false, Nat.testBit_or, Nat.testBit_and]
      simp only [step, List.getElem!_eq_getElem?_getD] at h0 h1
      rw [h1,h0]
      cases (mask k).testBit p <;> simp <;> omega

open OMA.S_oeis_a257979

-- Each residue mask is checked against Euler’s criterion before it is used.
def sievePrimes : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211]

-- Bit r is set exactly when r is a nonzero square modulo the listed prime.
-- The theorem sieve_tables verifies every entry using Euler’s criterion.
def sieveResidues : ℕ → ℕ
  | 3 => 2
  | 5 => 18
  | 7 => 22
  | 11 => 570
  | 13 => 5658
  | 17 => 107286
  | 19 => 199410
  | 23 => 340830
  | 29 => 332473074
  | 31 => 303908790
  | 37 => 96068509338
  | 41 => 1870503675702
  | 43 => 3678700564050
  | 47 => 4626135339998
  | 53 => 5310023542746834
  | 59 => 156326468341437114
  | 61 => 1662926210933060154
  | 67 => 61808106872519771730
  | 71 => 20052041432995567486
  | 73 => 9059857384996697084766
  | 79 => 89932533647391829339958
  | 83 => 2911111237809585785085594
  | 89 => 526807005835216593886842678
  | 97 => 152076272278209298711361952606
  | 101 => 1550432784880709368503235994226
  | 103 => 1760368345969468176824550810518
  | 107 => 50079290986288516948354744811034
  | 109 => 473022961816146413042658758988474
  | 113 => 8586949319576899938239170417650582
  | 127 => 30790515292689894969866990722818747158
  | 131 => 736595995152387833549853625256200223418
  | 137 => 144045494737659012533968429665233398647702
  | 139 => 264983527547230301571683161851591864167154
  | 149 => 441852139177177952668163358831104772057793266
  | 151 => 425021430996567349671854096638566139059703606
  | 157 => 126304807362733370595828809000324029340048915994
  | 163 => 4897055654650805677578640992142773019711325193810
  | 167 => 6058870142380879454330449817022811454536025988062
  | 173 => 6959499201072490563778903106400207980707536372360786
  | 179 => 213639904063009026037015904849907732195616726489756218
  | 181 => 2211898081514375631961044640985059119846564062529976890
  | 191 => 26252236807386378396776436556232156846523662924177192830
  | 193 => 12141444129520299540464513365627305638510449038044929807326
  | 197 => 118293807873742757827437296739134280345237452048103702628050
  | 199 => 113609121299519182719251449131805282219309388139817713625014
  | 211 => 1276851644109113882183330310376468972669945505335701621656087154
  | _ => 0

def repeatMask (m k t : ℕ) : ℕ :=
  (List.range t).foldl (fun acc j => acc ||| (acc <<< (k*2^j))) m

def sieveMask (k : ℕ) : ℕ :=
  let full := 2^648002 - 1
  let positive := repeatMask (sieveResidues k) k ((648002/k).log2+1)
  let five := repeatMask 18 5 17
  (full ^^^ (positive ^^^ five)) &&& (full ^^^ (2^(k+1)-1))

-- Entry i contains all positions having at least i distinct witnesses so far.
def sieveThreshold : ℕ :=
  let init := (2^648002-1) :: List.replicate 10 0
  let step := fun (k : ℕ) (xs : List ℕ) =>
    List.ofFn fun i : Fin 11 => if i.val = 0 then 2^648002-1 else
      xs[i.val]! ||| (xs[i.val-1]! &&& sieveMask k)
  (sievePrimes.foldr step init)[10]!

def sieveDomain : ℕ := repeatMask 650 10 16 &&& ((2^648002-1) ^^^ (2^114-1))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
lemma sieve_tables : ∀ k ∈ sievePrimes, k.Prime ∧ 2 < k ∧ sieveResidues k < 2^k ∧
    648002 ≤ k*2^((648002/k).log2+1) ∧ ∀ r : Fin k, (sieveResidues k).testBit r.val =
      decide ((r.val^(k/2))%k=1) := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
lemma sieve_computation : sieveThreshold &&& sieveDomain = sieveDomain := by decide +kernel

lemma sieve_domain_bit {p : ℕ} (hp : p.Prime) (hlo : 113<p) (hhi : p<648002) :
    sieveDomain.testBit p = true := by
  have vals : ∀ r : Fin 10, r.val%2 ≠ 0 → r.val%5 ≠ 0 → (650 : ℕ).testBit r.val := by decide
  have h2 : p%2≠0 := fun h => (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (Nat.dvd_of_mod_eq_zero h) |> (by omega : 2 ≠ p)
  have h5 : p%5≠0 := fun h => (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hp).mp (Nat.dvd_of_mod_eq_zero h) |> (by omega : 5 ≠ p)
  have bit := vals ⟨p%10,Nat.mod_lt _ (by decide)⟩ (by simpa [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 10)] using h2)
    (by simpa [Nat.mod_mod_of_dvd _ (by decide : 5 ∣ 10)] using h5)
  have rep := (repeated_bits 650 10 16 p (by decide)).2 (by norm_num; omega)
  change (repeatMask 650 10 16 &&& ((2^648002-1) ^^^ (2^114-1))).testBit p = true
  simpa only [repeatMask, Nat.testBit_and, Nat.testBit_xor,Nat.testBit_two_pow_sub_one, decide_eq_true hhi,
    decide_eq_false (by omega : ¬p<114), Bool.xor_false, Bool.and_true] using rep.trans bit

lemma table_jacobi_bit {p k : ℕ} (hp : p.Prime) (hkp : k<p) (hk : k∈sievePrimes) :
    (sieveResidues k).testBit (p%k) = decide (jacobiSym (p : ℤ) k = 1) := by
  obtain ⟨hprime, _, _, _, ht⟩ := sieve_tables k hk
  let : Fact k.Prime := ⟨hprime⟩
  have hz : (p : ZMod k) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => hkp.ne ((Nat.prime_dvd_prime_iff_eq hprime hp).mp h)
  rw [ht ⟨p%k,Nat.mod_lt _ hprime.pos⟩]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym.eq_one_iff' _ hz, ZMod.euler_criterion _ hz]
  rw [← Nat.cast_pow, ← (Nat.cast_one (R := ZMod k)), ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt hprime.one_lt,
    ← Nat.pow_mod]

lemma finite_mask_sound {p k : ℕ} (hp : p.Prime) (hlo : 113<p) (hhi : p<648002)
    (hk : k∈sievePrimes) (hm : (sieveMask k).testBit p) :
    k<p ∧ k.Prime ∧ kron p k = jacobiSym (p : ℤ) 5 := by
  obtain ⟨hprime,hodd,hbase,hlen,_⟩ := sieve_tables k hk
  have hr := (repeated_bits (sieveResidues k) k ((648002/k).log2+1) p hbase).2 (lt_of_lt_of_le hhi hlen)
  have hf := (repeated_bits 18 5 17 p (by decide)).2 (by norm_num; omega)
  simp only [sieveMask,repeatMask,Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,
    decide_eq_true hhi, hr, hf, Bool.and_eq_true] at hm
  have hklt : k<p := by
    by_contra! h
    have : p<k+1 := by omega
    simp [this] at hm
  have h5mem : 5∈sievePrimes := by decide
  have hb := table_jacobi_bit hp hklt hk
  have hf' := table_jacobi_bit hp (by omega : 5<p) h5mem
  change (18 : ℕ).testBit (p%5) = _ at hf'
  have sign {q : ℕ} (hq : q.Prime) (hlt : q<p) :
      jacobiSym (p : ℤ) q = 1 ∨ jacobiSym (p : ℤ) q = -1 := by
    apply jacobiSym.eq_one_or_neg_one
    simpa [Int.gcd] using (Nat.coprime_of_lt_prime hq.ne_zero hlt hp)
  refine ⟨hklt,hprime,?_⟩
  rw [kron, if_neg (by omega)]
  rcases sign hprime hklt with hs|hs <;>
    rcases sign Nat.prime_five (by omega) with ht|ht <;>
    simp_all

lemma finite_prime_counts {p : ℕ} (hp : p.Prime) (hlo : 113 < p) (hhi : p ≤ 648001) :
    10 ≤ ((Finset.range p).filter fun k => k.Prime ∧ kron p k = jacobiSym (p : ℤ) 5).card := by
  have bound : p < 648002 := by omega
  have hdom := sieve_domain_bit hp hlo bound
  have hcomp := congrArg (fun a : ℕ => a.testBit p) sieve_computation
  simp only [Nat.testBit_and,hdom,Bool.and_true] at hcomp
  have ht := threshold_fold sievePrimes sieveMask 648002 p bound (10 : Fin 11)
  change sieveThreshold.testBit p = decide (10 ≤ sievePrimes.countP (fun k => (sieveMask k).testBit p)) at ht
  have hn : sievePrimes.Nodup := by decide
  have hc := of_decide_eq_true (ht.symm.trans hcomp)
  have count_eq := hn.card_eq_countP (P := fun k => (sieveMask k).testBit p)
  simp only [Bool.decide_coe] at count_eq
  rw [← count_eq] at hc
  apply hc.trans (Finset.card_le_card ?_)
  intro k hk
  obtain ⟨hb,hm⟩ := Finset.mem_filter.mp hk
  obtain ⟨hkp,hprime,he⟩ := finite_mask_sound hp hlo bound (List.mem_toFinset.mp hb) hm
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkp,hprime,he⟩

-- Factor p − d(2i)². Use d = 1 for the positive sign and d = 5 for the negative sign.
lemma shifted_factor {p i d : ℕ} (hp : p.Prime) (hlarge : 648001 < p)
    (hi : i ∈ Finset.Icc 1 180) (hcase :
      (d = 1 ∧ jacobiSym (p : ℤ) 5 = 1) ∨ (d = 5 ∧ jacobiSym (p : ℤ) 5 = -1)) :
    ∃ k : ℕ, k.Prime ∧ k < p ∧ k ≠ 2 ∧ kron p k = jacobiSym (p : ℤ) 5 ∧
      ((4*d : ℕ) : ZMod k) * (i : ZMod k)^2 = (p : ZMod k) := by
  obtain ⟨hpos,hbound⟩ := Finset.mem_Icc.mp hi
  have hsq : i ^ 2 ≤ 180 ^ 2 := Nat.pow_le_pow_left hbound 2
  have hd : 1 ≤ d ∧ d ≤ 5 := by rcases hcase with ⟨rfl,_⟩|⟨rfl,_⟩ <;> omega
  have hx : 0 < 2*i := by omega
  have hxp : 2*i < p := by omega
  let n := p - d*(2*i)^2
  have ht : d*(2*i)^2 ≤ 648000 := by
    calc
      d*(2*i)^2 ≤ 5*(2*i)^2 := Nat.mul_le_mul_right _ hd.2
      _ = 20*i^2 := by ring
      _ ≤ 648000 := by omega
  have he : n + d*(2*i)^2 = p := Nat.sub_add_cancel (by omega)
  have hn : 1 < n := by omega
  have hnlt : n < p := Nat.sub_lt hp.pos (Nat.mul_pos hd.1 (pow_pos hx _))
  have hodd : Odd n := by
    have hop := hp.odd_of_ne_two (by omega)
    have heven : Even (d*(2*i)^2) := by
      refine ⟨d*(2*i^2),?_⟩
      ring
    rcases heven with ⟨v,hv⟩
    rcases hop with ⟨u,hu⟩
    exact Nat.odd_iff.mpr (by omega)
  obtain ⟨k,hk,hkn,hv⟩ : ∃ k : ℕ, k.Prime ∧ k ∣ n ∧ kron p k = jacobiSym (p : ℤ) 5 := by
    rcases hcase with ⟨rfl,hs⟩ | ⟨rfl,hs⟩
    · simpa [hs] using positive_factor hp hx hxp hn hodd (by simpa using he)
    · simpa [hs] using negative_factor hp hx hxp hodd he hs
  have hz := (ZMod.natCast_eq_zero_iff n k).mpr hkn
  have heq := congrArg (fun t : ℕ => (t : ZMod k)) he
  push_cast at heq ⊢
  rw [hz,zero_add] at heq
  refine ⟨k,hk,(Nat.le_of_dvd (by omega) hkn).trans_lt hnlt,?_,hv,?_⟩
  · rintro rfl
    exact hodd.not_two_dvd_nat hkn
  · linear_combination heq

lemma many_for_large_primes {p : ℕ} (hp : p.Prime) (hlarge : 648001 < p) :
    10 ≤ ((Finset.range p).filter fun k => k.Prime ∧ kron p k = jacobiSym (p : ℤ) 5).card := by
  have h5 : ((p : ℤ).gcd 5) = 1 := by
    have h := Nat.coprime_of_lt_prime (by decide : 5 ≠ 0) (by omega : 5 < p) hp
    simpa [Int.gcd] using h
  obtain ⟨d,hd⟩ : ∃ d : ℕ, (d=1 ∧ jacobiSym (p : ℤ) 5=1) ∨
      (d=5 ∧ jacobiSym (p : ℤ) 5 = -1) := by
    rcases jacobiSym.eq_one_or_neg_one h5 with h | h
    · exact ⟨1,Or.inl ⟨rfl,h⟩⟩
    · exact ⟨5,Or.inr ⟨rfl,h⟩⟩
  let s := (Finset.range p).filter fun k => k.Prime ∧ k ≠ 2 ∧ kron p k = jacobiSym (p : ℤ) 5
  have mem {k : ℕ} : k ∈ s ↔ k < p ∧ k.Prime ∧ k ≠ 2 ∧ kron p k = jacobiSym (p : ℤ) 5 := by
    simp [s]
  have roots (k : ℕ) : ∃ r : ℕ, (k ∈ s → 0 < r ∧ r < k) ∧
      ∀ i : ℕ, k ∈ s → ((4*d : ℕ) : ZMod k) * (i : ZMod k)^2 = (p : ZMod k) →
        i%k = r ∨ i%k = k-r := by
    by_cases h : k ∈ s
    · obtain ⟨hlt,hk,hk2,_⟩ := mem.mp h
      have hpk : ¬k ∣ p := by
        intro hdiv
        have hkmin := hk.two_le
        rcases (Nat.dvd_prime hp).mp hdiv with hh | hh <;> omega
      obtain ⟨r,hpos,hlt',hh⟩ := two_roots (D:=4*d) hk hpk
      exact ⟨r,fun _ => ⟨hpos,hlt'⟩,fun i _ => hh i⟩
    · exact ⟨0,by simp [h],by simp [h]⟩
  choose r hr hroot using roots
  have hc : ∀ i ∈ Finset.Icc 1 180, ∃ k ∈ s, i%k=r k ∨ i%k=k-r k := by
    intro i hi
    obtain ⟨k,hk,hkp,hk2,hv,he⟩ := shifted_factor hp hlarge hi hd
    have h := mem.mpr ⟨hkp,hk,hk2,hv⟩
    exact ⟨k,h,hroot k i h he⟩
  apply (ten_of_cover s (fun k h => ⟨(mem.mp h).2.1,(mem.mp h).2.2.1⟩) r hr hc).trans
  apply Finset.card_le_card
  intro k h
  obtain ⟨hlt,hk,_,hv⟩ := mem.mp h
  simp [hlt,hk,hv]

lemma witness_count {p : ℕ} (hp : p.Prime) (hlarge : 113 < p)
    (hm : 10 ≤ ((Finset.range p).filter fun k => k.Prime ∧ kron p k = jacobiSym (p : ℤ) 5).card) :
    c p ≠ 9 := by
  have h5 : ((p : ℤ).gcd 5) = 1 := by
    have h := Nat.coprime_of_lt_prime (by decide : 5 ≠ 0) (by omega : 5 < p) hp
    simpa [Int.gcd] using h
  suffices 10 ≤ c p by omega
  apply hm.trans
  apply Finset.card_le_card
  intro k hk
  obtain ⟨hk',hprime,he⟩ := Finset.mem_filter.mp hk
  refine Finset.mem_filter.mpr ⟨hk',hprime,?_⟩
  rw [he]
  exact (fib_symbol_iff hp (by omega) (jacobiSym.eq_one_or_neg_one h5)).mpr rfl

end OMA.R_oeis_a257979_R1

theorem OMA.solution : type_of% @OMA.S_oeis_a257979.main := by
  intro p hp
  by_cases h : p ≤ 113
  · exact OMA.R_oeis_a257979_R1.small_primes hp h
  apply OMA.R_oeis_a257979_R1.witness_count hp (by omega)
  by_cases hf : p ≤ 648001
  · exact OMA.R_oeis_a257979_R1.finite_prime_counts hp (by omega) hf
  · exact OMA.R_oeis_a257979_R1.many_for_large_primes hp (by omega)

