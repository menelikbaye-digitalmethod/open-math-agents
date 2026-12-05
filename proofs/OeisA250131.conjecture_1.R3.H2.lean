import OMAReductions.R_OeisA250131_conjecture_1_R3
import Mathlib.Data.Nat.Digits.Lemmas

-- Step H2 of reduction OeisA250131.conjecture_1.R3 (reductions/OeisA250131.conjecture_1.R3.lean)
-- Credit: @julianibarz

/-!
Finite prime-occurrence verification for primes below 29,947 in Shevelev's sieve
conjecture (OEIS A250131). Adapted from the witness table in
proofs/OeisA250131.conjecture_1.R2.H1.lean, refactored with precomputed balanced
decimal radices, algebraic 2/3-valuation elimination, and per-block kernel checks
so no maxHeartbeats or maxRecDepth overrides are required.
-/

namespace A250131R3H2

open Nat OeisA250131

private theorem b_add_two {m : ℕ} (hm : 1 ≤ m) : b (m + 2) = a m := by
  cases m with
  | zero => omega
  | succ m => rfl

private theorem normalized_prime {m p u v : ℕ} (hp : p.Prime) (hp₅ : 5 ≤ p)
    (hs : (Nat.digits 10 (3 ^ m)).sum = 2 ^ u * 3 ^ v * p) : a m = p := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let _ : Fact p.Prime := ⟨hp⟩
  have hleft : 2 ^ u * 3 ^ v ≠ (0 : ℕ) := by positivity
  have htwo : padicValNat 2 (2 ^ u * 3 ^ v * p) = u := by
    rw [padicValNat.mul hleft hp.ne_zero, padicValNat_mul_pow_left u v (by norm_num : 2 ≠ 3),
      padicValNat_primes (by omega : 2 ≠ p), add_zero]
  have hthree : padicValNat 3 (2 ^ u * 3 ^ v * p) = v := by
    rw [padicValNat.mul hleft hp.ne_zero, padicValNat_mul_pow_right u v (by norm_num : 3 ≠ 2),
      padicValNat_primes (by omega : 3 ≠ p), add_zero]
  simp only [a, hs, hthree, htwo]
  rw [mul_comm (3 ^ v) (2 ^ u), Nat.mul_comm (2 ^ u * 3 ^ v) p]
  exact Nat.mul_div_cancel _ (by positivity)

private theorem digitSum_split (n k : ℕ) :
    (Nat.digits 10 n).sum =
      (Nat.digits 10 (n % 10 ^ k)).sum + (Nat.digits 10 (n / 10 ^ k)).sum := by
  let p := Nat.digits 10 (n % 10 ^ k)
  let s := Nat.digits 10 (n / 10 ^ k)
  have hp : p.length ≤ k := (Nat.digits_length_le_iff (by decide) _).2
    (Nat.mod_lt _ (by positivity))
  let q := p ++ List.replicate (k - p.length) 0
  have hq : q.length = k := by
    simp only [q, List.length_append, List.length_replicate]
    omega
  let w := q ++ s
  have hd : ∀ x ∈ w, x < 10 := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · rcases List.mem_append.mp hx with hx | hx
      · exact Nat.digits_lt_base (by decide) hx
      · rw [List.mem_replicate] at hx
        simp [hx.2]
    · exact Nat.digits_lt_base (by decide) hx
  have hv : Nat.ofDigits 10 w = n := by
    rw [show w = q ++ s from rfl, Nat.ofDigits_append, hq]
    simp only [q, p, s, Nat.ofDigits_append_replicate_zero, Nat.ofDigits_digits]
    exact Nat.mod_add_div n (10 ^ k)
  have hs := Nat.sum_digits_ofDigits_eq_sum (b := 10) (by decide)
    (l := w.length) (L := w) ⟨rfl, hd⟩
  rw [hv] at hs
  simpa [w, q, p, s, List.sum_append] using hs

private theorem digitSum_lt_ten {n : ℕ} (hn : n < 10) : (Nat.digits 10 n).sum = n := by
  rcases n with _ | n
  · simp
  · rw [Nat.digits_of_lt 10 (n + 1) (Nat.succ_ne_zero n) hn]
    simp

private def digitSumTable : ℕ :=
  122874343274564049615616936596845426960622786965218136009925413983293699832433349011388729603205935280050462864324881314120518288678569587965690528663051451177797661898099074653862398125148793164704945290068059726110475849530257343156627395407580702137516851770048462377090453114058932640897676763950645734018219083614746247060102723286418572511511466271132030057194948698639477337061890616079635351893254880068848253528779338514632758467394790886580772727583085937957131286069742592404415410081624067916250409010482989588402086707265404250096045899661555497392264192544848553806447467338729791168371794864364447264456908414420936846978226586071739424478853916157055262779626810354282796812570683273648304246118590840642483780202844243531504202796720464824547946857694408562685689321948176696139442955012743759179704785596511736464053073394037764835259725919687965999516177254752422867163628311865550007953522818634108162464377357442595427998679641756337280099428103189471224531357928266415699604847646934190001213518713469250234429245024034533722550226310298053239468020890070639363421325400972125964336122921059711063851095679942981018132774985333696695153101450519307494108355080050493703218180238876725430149241002792161532454533081181224830602835565522620107120401608478791436233482637200450769179466618908575272865846229216427629776425112488993085938465992924227832045935335240667342426737424945948284546100911697436362202311070077994936263685342042980396479408505182854935504615369799779834413549600

private def sumThree (x : ℕ) : ℕ :=
  Nat.mod (Nat.shiftRight digitSumTable (Nat.mul 5 x)) 32

private def sumThreeArith (x : ℕ) : ℕ :=
  Nat.add (Nat.mod x 10) (Nat.add (Nat.mod (Nat.div x 10) 10) (Nat.div x 100))

private theorem sumThreeArith_eq {x : ℕ} (hx : x < 1000) :
    sumThreeArith x = (Nat.digits 10 x).sum := by
  have h1 := digitSum_split x 1
  have h2 := digitSum_split (x / 10) 1
  simp only [pow_one] at h1 h2
  rw [h1, h2, Nat.div_div_eq_div_mul]
  rw [digitSum_lt_ten (Nat.mod_lt x (by decide)),
      digitSum_lt_ten (Nat.mod_lt (x / 10) (by decide)),
      digitSum_lt_ten (by omega : x / (10 * 10) < 10)]
  rfl

private theorem sumThree_range :
    (List.range 1000).all (fun x => sumThree x == sumThreeArith x) = true := by
  decide +kernel

private theorem sumThree_eq {x : ℕ} (hx : x < 1000) :
    sumThree x = (Nat.digits 10 x).sum := by
  have h := beq_iff_eq.mp (List.all_eq_true.mp sumThree_range x (List.mem_range.mpr hx))
  exact h.trans (sumThreeArith_eq hx)

private def digitLeaf (n : ℕ) : ℕ :=
  let a := Nat.div n 1000
  let b := Nat.div a 1000
  let c := Nat.div b 1000
  let d := Nat.div c 1000
  let e := Nat.div d 1000
  Nat.add (Nat.mod (Nat.shiftRight digitSumTable (Nat.mul 5 (Nat.mod n 1000))) 32)
  (Nat.add (Nat.mod (Nat.shiftRight digitSumTable (Nat.mul 5 (Nat.mod a 1000))) 32)
  (Nat.add (Nat.mod (Nat.shiftRight digitSumTable (Nat.mul 5 (Nat.mod b 1000))) 32)
  (Nat.add (Nat.mod (Nat.shiftRight digitSumTable (Nat.mul 5 (Nat.mod c 1000))) 32)
  (Nat.add (Nat.mod (Nat.shiftRight digitSumTable (Nat.mul 5 (Nat.mod d 1000))) 32)
           (Nat.mod (Nat.shiftRight digitSumTable (Nat.mul 5 e)) 32)))))

private theorem digitLeaf_eq {n : ℕ} (hn : n < 1000000000000000000) :
    digitLeaf n = (Nat.digits 10 n).sum := by
  have h1 := digitSum_split n 3
  have h2 := digitSum_split (n / 1000) 3
  have h3 := digitSum_split (n / 1000 / 1000) 3
  have h4 := digitSum_split (n / 1000 / 1000 / 1000) 3
  have h5 := digitSum_split (n / 1000 / 1000 / 1000 / 1000) 3
  change (Nat.digits 10 n).sum =
    (Nat.digits 10 (n % 1000)).sum + (Nat.digits 10 (n / 1000)).sum at h1
  change (Nat.digits 10 (n / 1000)).sum =
    (Nat.digits 10 (n / 1000 % 1000)).sum + (Nat.digits 10 (n / 1000 / 1000)).sum at h2
  change (Nat.digits 10 (n / 1000 / 1000)).sum =
    (Nat.digits 10 (n / 1000 / 1000 % 1000)).sum +
    (Nat.digits 10 (n / 1000 / 1000 / 1000)).sum at h3
  change (Nat.digits 10 (n / 1000 / 1000 / 1000)).sum =
    (Nat.digits 10 (n / 1000 / 1000 / 1000 % 1000)).sum +
    (Nat.digits 10 (n / 1000 / 1000 / 1000 / 1000)).sum at h4
  change (Nat.digits 10 (n / 1000 / 1000 / 1000 / 1000)).sum =
    (Nat.digits 10 (n / 1000 / 1000 / 1000 / 1000 % 1000)).sum +
    (Nat.digits 10 (n / 1000 / 1000 / 1000 / 1000 / 1000)).sum at h5
  change sumThree (n % 1000) + (sumThree (n / 1000 % 1000) +
    (sumThree (n / 1000 / 1000 % 1000) + (sumThree (n / 1000 / 1000 / 1000 % 1000) +
    (sumThree (n / 1000 / 1000 / 1000 / 1000 % 1000) +
     sumThree (n / 1000 / 1000 / 1000 / 1000 / 1000))))) = _
  rw [h1, h2, h3, h4, h5,
    sumThree_eq (Nat.mod_lt _ (by decide)),
    sumThree_eq (Nat.mod_lt _ (by decide)),
    sumThree_eq (Nat.mod_lt _ (by decide)),
    sumThree_eq (Nat.mod_lt _ (by decide)),
    sumThree_eq (Nat.mod_lt _ (by decide)),
    sumThree_eq (by omega)]

private def IsPow10 (r : ℕ) : Prop := ∃ e : ℕ, r = 10 ^ e

private theorem digitSum_split_pow10 {n r : ℕ} (hr : IsPow10 r) :
    (Nat.digits 10 n).sum = (Nat.digits 10 (n % r)).sum + (Nat.digits 10 (n / r)).sum := by
  rcases hr with ⟨e, rfl⟩
  exact digitSum_split n e

private def sumByRadices : List ℕ → ℕ → ℕ
  | [], n => digitLeaf n
  | r :: rs, n =>
      if Nat.ble r n then
        Nat.add (sumByRadices rs (Nat.mod n r)) (sumByRadices rs (Nat.div n r))
      else
        sumByRadices rs n

private def RadixChain : ℕ → List ℕ → Prop
  | bound, [] => bound = 1000000000000000000
  | bound, r :: rs => IsPow10 r ∧ 0 < r ∧ bound = r * r ∧ RadixChain r rs

private theorem sumByRadices_eq : ∀ (rs : List ℕ) (bound : ℕ), RadixChain bound rs →
    ∀ n : ℕ, n < bound → sumByRadices rs n = (Nat.digits 10 n).sum
  | [], bound, h, n, hn => digitLeaf_eq (h ▸ hn)
  | r :: rs, _, ⟨hr, hrpos, rfl, hchain⟩, n, hn => by
      rw [sumByRadices]
      split
      · have hmod : n % r < r := Nat.mod_lt n hrpos
        have hdiv : n / r < r := Nat.div_lt_of_lt_mul hn
        change sumByRadices rs (n % r) + sumByRadices rs (n / r) = _
        rw [sumByRadices_eq rs r hchain _ hmod, sumByRadices_eq rs r hchain _ hdiv]
        exact (digitSum_split_pow10 hr).symm
      · rename_i hge
        have hlt : n < r := by
          have : ¬ (r ≤ n) := by simpa [Nat.ble_eq] using hge
          omega
        exact sumByRadices_eq rs r hchain n hlt

private def makeRadicesAux : ℕ → ℕ → List ℕ → (ℕ × List ℕ)
  | 0, r, acc => (r, acc)
  | f + 1, r, acc => makeRadicesAux f (Nat.mul r r) (r :: acc)

private theorem makeRadicesAux_chain : ∀ (f r : ℕ) (acc : List ℕ),
    IsPow10 r → 0 < r → RadixChain r acc →
    RadixChain (makeRadicesAux f r acc).1 (makeRadicesAux f r acc).2
  | 0, _, _, _, _, hchain => hchain
  | f + 1, _, acc, ⟨e, rfl⟩, hrpos, hchain =>
      makeRadicesAux_chain f (10 ^ e * 10 ^ e) (10 ^ e :: acc)
        ⟨e + e, by rw [pow_add]⟩
        (Nat.mul_pos hrpos hrpos)
        ⟨⟨e, rfl⟩, hrpos, rfl, hchain⟩

private structure Row where
  p : ℕ
  m : ℕ
  u : ℕ
  v : ℕ

private def divisorCandidates : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
    73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151,
    157, 163, 167, 173]

private def coverCand (rows : List Row) (p : ℕ) : Bool :=
  if Nat.ble 29947 p || Nat.ble p 4 then true
  else if rows.any (fun r => r.p == p) then true
  else divisorCandidates.any (fun q => Nat.ble 2 q && Nat.ble (Nat.succ q) p && (Nat.mod p q == 0))

private theorem coverCand_witness {rows : List Row} {p : ℕ}
    (hc : coverCand rows p = true) (hp5 : 5 ≤ p) (hpLt : p < 29947) (hp : p.Prime) :
    ∃ r ∈ rows, r.p = p := by
  have h1 : (Nat.ble 29947 p || Nat.ble p 4) = false := by
    rw [Bool.or_eq_false_iff]
    constructor
    · exact Bool.eq_false_iff.mpr (fun h => by have := Nat.ble_eq.mp h; omega)
    · exact Bool.eq_false_iff.mpr (fun h => by have := Nat.ble_eq.mp h; omega)
  unfold coverCand at hc
  rw [h1] at hc
  simp only [Bool.false_eq_true, ↓reduceIte] at hc
  split at hc
  · rename_i h
    simpa only [List.any_eq_true, beq_iff_eq] using h
  · obtain ⟨q, _, hq⟩ := List.any_eq_true.mp hc
    simp only [Bool.and_eq_true, Nat.ble_eq, beq_iff_eq] at hq
    rcases hp.eq_one_or_self_of_dvd q (Nat.dvd_of_mod_eq_zero hq.2) with h | h <;> omega

private def checkRow (top : ℕ) (rs : List ℕ) (r : Row) : Bool :=
  let pw := Nat.pow 3 r.m
  Nat.ble 1 r.m &&
  Nat.ble (Nat.add r.m 2) (Nat.mul 2 (Nat.mul r.p r.p)) &&
  !(Nat.ble top pw) &&
  (sumByRadices rs pw == Nat.mul (Nat.mul (Nat.pow 2 r.u) (Nat.pow 3 r.v)) r.p)

private def checkBlock (j fuel : ℕ) (rows : List Row) : Bool :=
  let pair := makeRadicesAux fuel 1000000000000000000 []
  (List.range 128).all (fun i => coverCand rows (Nat.add (Nat.mul 128 j) i)) &&
  rows.all (checkRow pair.1 pair.2)

private def BlockSpec (j : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p → p < 29947 → p / 128 = j →
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2 * p ^ 2 ∧ b k = p

private theorem blockSpec_of_check (j fuel : ℕ) (rows : List Row)
    (hchk : checkBlock j fuel rows = true) : BlockSpec j := by
  intro p hp hp5 hpLt hdiv
  unfold checkBlock at hchk
  rw [Bool.and_eq_true] at hchk
  rcases hchk with ⟨hcov, hrows⟩
  have hi : p % 128 < 128 := Nat.mod_lt _ (by decide)
  have hc := List.all_eq_true.mp hcov (p % 128) (List.mem_range.mpr hi)
  have hadd : Nat.add (Nat.mul 128 j) (p % 128) = p := by
    rw [← hdiv]
    exact Nat.div_add_mod p 128
  rw [hadd] at hc
  obtain ⟨r, hr, rfl⟩ := coverCand_witness hc hp5 hpLt hp
  have hrow := List.all_eq_true.mp hrows r hr
  unfold checkRow at hrow
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.ble_eq, beq_iff_eq] at hrow
  rcases hrow with ⟨⟨⟨hm1, hbound⟩, hlt⟩, hsum⟩
  have hlt' : Nat.pow 3 r.m < (makeRadicesAux fuel 1000000000000000000 []).1 :=
    Nat.lt_of_not_ge (fun h => Bool.eq_false_iff.mp hlt (Nat.ble_eq.mpr h))
  have hchain := makeRadicesAux_chain fuel 1000000000000000000 [] ⟨18, by decide⟩ (by decide) rfl
  rw [sumByRadices_eq _ _ hchain _ hlt'] at hsum
  have hpow : (Nat.digits 10 (3 ^ r.m)).sum = 2 ^ r.u * 3 ^ r.v * r.p := hsum
  refine ⟨r.m + 2, by omega, ?_, ?_⟩
  · simpa [sq, Nat.mul_assoc] using hbound
  · rw [b_add_two hm1]
    exact normalized_prime hp hp5 hpow

private theorem block_0 : BlockSpec 0 :=
  blockSpec_of_check 0 4 [⟨5, 14, 0, 2⟩, ⟨7, 25, 0, 2⟩, ⟨11, 34, 0, 2⟩, ⟨13, 48, 0, 2⟩, ⟨17, 62, 0, 2⟩, ⟨19, 74, 0, 2⟩, ⟨23, 99, 0, 2⟩, ⟨29, 117, 0, 2⟩, ⟨31, 118, 0, 2⟩, ⟨37, 150, 0, 2⟩, ⟨41, 165, 0, 2⟩, ⟨43, 166, 0, 2⟩, ⟨47, 197, 0, 2⟩, ⟨53, 203, 0, 2⟩, ⟨59, 230, 0, 2⟩, ⟨61, 243, 0, 2⟩, ⟨67, 276, 0, 2⟩, ⟨71, 279, 0, 2⟩, ⟨73, 277, 0, 2⟩, ⟨79, 308, 0, 2⟩, ⟨83, 317, 0, 2⟩, ⟨89, 362, 0, 2⟩, ⟨97, 411, 0, 2⟩, ⟨101, 376, 0, 2⟩, ⟨103, 389, 0, 2⟩, ⟨107, 438, 0, 2⟩, ⟨109, 464, 0, 2⟩, ⟨113, 471, 0, 2⟩, ⟨127, 533, 0, 2⟩] (by decide +kernel)

private theorem block_1 : BlockSpec 1 :=
  blockSpec_of_check 1 6 [⟨131, 525, 0, 2⟩, ⟨137, 562, 0, 2⟩, ⟨139, 557, 0, 2⟩, ⟨149, 608, 0, 2⟩, ⟨151, 615, 0, 2⟩, ⟨157, 630, 0, 2⟩, ⟨163, 635, 0, 2⟩, ⟨167, 682, 0, 2⟩, ⟨173, 713, 0, 2⟩, ⟨179, 725, 0, 2⟩, ⟨181, 724, 0, 2⟩, ⟨191, 769, 0, 2⟩, ⟨193, 820, 0, 2⟩, ⟨197, 792, 0, 2⟩, ⟨199, 814, 0, 2⟩, ⟨211, 875, 0, 2⟩, ⟨223, 953, 0, 2⟩, ⟨227, 917, 0, 2⟩, ⟨229, 935, 0, 2⟩, ⟨233, 937, 0, 2⟩, ⟨239, 962, 0, 2⟩, ⟨241, 2000, 1, 2⟩, ⟨251, 994, 0, 2⟩] (by decide +kernel)

private theorem block_2 : BlockSpec 2 :=
  blockSpec_of_check 2 7 [⟨257, 1052, 0, 2⟩, ⟨263, 1100, 0, 2⟩, ⟨269, 1084, 0, 2⟩, ⟨271, 1091, 0, 2⟩, ⟨277, 1128, 0, 2⟩, ⟨281, 1163, 0, 2⟩, ⟨283, 1156, 0, 2⟩, ⟨293, 1211, 0, 2⟩, ⟨307, 1258, 0, 2⟩, ⟨311, 1241, 0, 2⟩, ⟨313, 1315, 0, 2⟩, ⟨317, 1288, 0, 2⟩, ⟨331, 1352, 0, 2⟩, ⟨337, 1362, 0, 2⟩, ⟨347, 1445, 0, 2⟩, ⟨349, 1405, 0, 2⟩, ⟨353, 2910, 1, 2⟩, ⟨359, 1438, 0, 2⟩, ⟨367, 1539, 0, 2⟩, ⟨373, 1525, 0, 2⟩, ⟨379, 1601, 0, 2⟩, ⟨383, 1579, 0, 2⟩] (by decide +kernel)

private theorem block_3 : BlockSpec 3 :=
  blockSpec_of_check 3 6 [⟨389, 1629, 0, 2⟩, ⟨397, 1597, 0, 2⟩, ⟨401, 1576, 0, 2⟩, ⟨409, 1677, 0, 2⟩, ⟨419, 1671, 0, 2⟩, ⟨421, 1669, 0, 2⟩, ⟨431, 1773, 0, 2⟩, ⟨433, 1800, 0, 2⟩, ⟨439, 1832, 0, 2⟩, ⟨443, 1851, 0, 2⟩, ⟨449, 1834, 0, 2⟩, ⟨457, 1870, 0, 2⟩, ⟨461, 1919, 0, 2⟩, ⟨463, 1850, 0, 2⟩, ⟨467, 1907, 0, 2⟩, ⟨479, 2019, 0, 2⟩, ⟨487, 1987, 0, 2⟩, ⟨491, 2030, 0, 2⟩, ⟨499, 1986, 0, 2⟩, ⟨503, 2124, 0, 2⟩, ⟨509, 2042, 0, 2⟩] (by decide +kernel)

private theorem block_4 : BlockSpec 4 :=
  blockSpec_of_check 4 8 [⟨521, 2146, 0, 2⟩, ⟨523, 2134, 0, 2⟩, ⟨541, 2222, 0, 2⟩, ⟨547, 2315, 0, 2⟩, ⟨557, 2356, 0, 2⟩, ⟨563, 2340, 0, 2⟩, ⟨569, 2353, 0, 2⟩, ⟨571, 2477, 0, 2⟩, ⟨577, 2380, 0, 2⟩, ⟨587, 2392, 0, 2⟩, ⟨593, 2451, 0, 2⟩, ⟨599, 2429, 0, 2⟩, ⟨601, 5020, 1, 2⟩, ⟨607, 2497, 0, 2⟩, ⟨613, 2577, 0, 2⟩, ⟨617, 2532, 0, 2⟩, ⟨619, 2530, 0, 2⟩, ⟨631, 2611, 0, 2⟩] (by decide +kernel)

private theorem block_5 : BlockSpec 5 :=
  blockSpec_of_check 5 7 [⟨641, 2651, 0, 2⟩, ⟨643, 2552, 0, 2⟩, ⟨647, 2695, 0, 2⟩, ⟨653, 2774, 0, 2⟩, ⟨659, 2729, 0, 2⟩, ⟨661, 2702, 0, 2⟩, ⟨673, 2768, 0, 2⟩, ⟨677, 2847, 0, 2⟩, ⟨683, 2829, 0, 2⟩, ⟨691, 2831, 0, 2⟩, ⟨701, 2846, 0, 2⟩, ⟨709, 2936, 0, 2⟩, ⟨719, 2965, 0, 2⟩, ⟨727, 3048, 0, 2⟩, ⟨733, 3030, 0, 2⟩, ⟨739, 3044, 0, 2⟩, ⟨743, 3033, 0, 2⟩, ⟨751, 3120, 0, 2⟩, ⟨757, 3090, 0, 2⟩, ⟨761, 3036, 0, 2⟩] (by decide +kernel)

private theorem block_6 : BlockSpec 6 :=
  blockSpec_of_check 6 7 [⟨769, 3140, 0, 2⟩, ⟨773, 3174, 0, 2⟩, ⟨787, 3235, 0, 2⟩, ⟨797, 3287, 0, 2⟩, ⟨809, 3394, 0, 2⟩, ⟨811, 3372, 0, 2⟩, ⟨821, 3410, 0, 2⟩, ⟨823, 3332, 0, 2⟩, ⟨827, 3423, 0, 2⟩, ⟨829, 3403, 0, 2⟩, ⟨839, 3468, 0, 2⟩, ⟨853, 3506, 0, 2⟩, ⟨857, 3504, 0, 2⟩, ⟨859, 3511, 0, 2⟩, ⟨863, 3595, 0, 2⟩, ⟨877, 3613, 0, 2⟩, ⟨881, 3632, 0, 2⟩, ⟨883, 3646, 0, 2⟩, ⟨887, 3743, 0, 2⟩] (by decide +kernel)

private theorem block_7 : BlockSpec 7 :=
  blockSpec_of_check 7 7 [⟨907, 3748, 0, 2⟩, ⟨911, 3763, 0, 2⟩, ⟨919, 3777, 0, 2⟩, ⟨929, 3778, 0, 2⟩, ⟨937, 3828, 0, 2⟩, ⟨941, 3879, 0, 2⟩, ⟨947, 3946, 0, 2⟩, ⟨953, 3914, 0, 2⟩, ⟨967, 4094, 0, 2⟩, ⟨971, 4062, 0, 2⟩, ⟨977, 4071, 0, 2⟩, ⟨983, 4032, 0, 2⟩, ⟨991, 4033, 0, 2⟩, ⟨997, 4118, 0, 2⟩, ⟨1009, 4239, 0, 2⟩, ⟨1013, 4173, 0, 2⟩, ⟨1019, 4210, 0, 2⟩, ⟨1021, 4250, 0, 2⟩] (by decide +kernel)

private theorem block_8 : BlockSpec 8 :=
  blockSpec_of_check 8 8 [⟨1031, 4279, 0, 2⟩, ⟨1033, 4273, 0, 2⟩, ⟨1039, 4271, 0, 2⟩, ⟨1049, 4313, 0, 2⟩, ⟨1051, 4296, 0, 2⟩, ⟨1061, 4458, 0, 2⟩, ⟨1063, 4432, 0, 2⟩, ⟨1069, 4441, 0, 2⟩, ⟨1087, 4483, 0, 2⟩, ⟨1091, 4473, 0, 2⟩, ⟨1093, 4540, 0, 2⟩, ⟨1097, 4595, 0, 2⟩, ⟨1103, 4563, 0, 2⟩, ⟨1109, 4599, 0, 2⟩, ⟨1117, 9341, 1, 2⟩, ⟨1123, 4636, 0, 2⟩, ⟨1129, 4696, 0, 2⟩, ⟨1151, 4812, 0, 2⟩] (by decide +kernel)

private theorem block_9 : BlockSpec 9 :=
  blockSpec_of_check 9 8 [⟨1153, 4782, 0, 2⟩, ⟨1163, 4830, 0, 2⟩, ⟨1171, 4947, 0, 2⟩, ⟨1181, 4968, 0, 2⟩, ⟨1187, 4882, 0, 2⟩, ⟨1193, 4906, 0, 2⟩, ⟨1201, 4967, 0, 2⟩, ⟨1213, 5072, 0, 2⟩, ⟨1217, 5028, 0, 2⟩, ⟨1223, 4905, 0, 2⟩, ⟨1229, 5152, 0, 2⟩, ⟨1231, 5116, 0, 2⟩, ⟨1237, 5046, 0, 2⟩, ⟨1249, 5132, 0, 2⟩, ⟨1259, 5257, 0, 2⟩, ⟨1277, 5303, 0, 2⟩, ⟨1279, 5439, 0, 2⟩] (by decide +kernel)

private theorem block_10 : BlockSpec 10 :=
  blockSpec_of_check 10 8 [⟨1283, 5308, 0, 2⟩, ⟨1289, 5239, 0, 2⟩, ⟨1291, 5355, 0, 2⟩, ⟨1297, 5344, 0, 2⟩, ⟨1301, 5515, 0, 2⟩, ⟨1303, 5307, 0, 2⟩, ⟨1307, 5426, 0, 2⟩, ⟨1319, 5492, 0, 2⟩, ⟨1321, 5386, 0, 2⟩, ⟨1327, 5527, 0, 2⟩, ⟨1361, 5683, 0, 2⟩, ⟨1367, 5678, 0, 2⟩, ⟨1373, 5705, 0, 2⟩, ⟨1381, 5719, 0, 2⟩, ⟨1399, 5807, 0, 2⟩] (by decide +kernel)

private theorem block_11 : BlockSpec 11 :=
  blockSpec_of_check 11 8 [⟨1409, 5814, 0, 2⟩, ⟨1423, 5916, 0, 2⟩, ⟨1427, 5812, 0, 2⟩, ⟨1429, 6005, 0, 2⟩, ⟨1433, 5885, 0, 2⟩, ⟨1439, 5919, 0, 2⟩, ⟨1447, 6009, 0, 2⟩, ⟨1451, 6028, 0, 2⟩, ⟨1453, 6016, 0, 2⟩, ⟨1459, 5972, 0, 2⟩, ⟨1471, 6079, 0, 2⟩, ⟨1481, 6100, 0, 2⟩, ⟨1483, 6124, 0, 2⟩, ⟨1487, 6011, 0, 2⟩, ⟨1489, 6192, 0, 2⟩, ⟨1493, 6091, 0, 2⟩, ⟨1499, 6199, 0, 2⟩, ⟨1511, 6161, 0, 2⟩, ⟨1523, 6341, 0, 2⟩, ⟨1531, 6404, 0, 2⟩] (by decide +kernel)

private theorem block_12 : BlockSpec 12 :=
  blockSpec_of_check 12 8 [⟨1543, 6316, 0, 2⟩, ⟨1549, 6493, 0, 2⟩, ⟨1553, 6403, 0, 2⟩, ⟨1559, 6409, 0, 2⟩, ⟨1567, 6546, 0, 2⟩, ⟨1571, 6566, 0, 2⟩, ⟨1579, 6402, 0, 2⟩, ⟨1583, 6551, 0, 2⟩, ⟨1597, 6561, 0, 2⟩, ⟨1601, 6684, 0, 2⟩, ⟨1607, 6620, 0, 2⟩, ⟨1609, 6571, 0, 2⟩, ⟨1613, 6727, 0, 2⟩, ⟨1619, 6568, 0, 2⟩, ⟨1621, 6687, 0, 2⟩, ⟨1627, 6678, 0, 2⟩, ⟨1637, 6783, 0, 2⟩, ⟨1657, 6884, 0, 2⟩, ⟨1663, 6877, 0, 2⟩] (by decide +kernel)

private theorem block_13 : BlockSpec 13 :=
  blockSpec_of_check 13 8 [⟨1667, 6880, 0, 2⟩, ⟨1669, 6860, 0, 2⟩, ⟨1693, 7076, 0, 2⟩, ⟨1697, 7030, 0, 2⟩, ⟨1699, 7019, 0, 2⟩, ⟨1709, 7038, 0, 2⟩, ⟨1721, 7164, 0, 2⟩, ⟨1723, 7054, 0, 2⟩, ⟨1733, 7099, 0, 2⟩, ⟨1741, 7199, 0, 2⟩, ⟨1747, 7251, 0, 2⟩, ⟨1753, 7334, 0, 2⟩, ⟨1759, 7319, 0, 2⟩, ⟨1777, 7324, 0, 2⟩, ⟨1783, 7428, 0, 2⟩, ⟨1787, 7237, 0, 2⟩, ⟨1789, 7352, 0, 2⟩] (by decide +kernel)

private theorem block_14 : BlockSpec 14 :=
  blockSpec_of_check 14 8 [⟨1801, 7502, 0, 2⟩, ⟨1811, 7472, 0, 2⟩, ⟨1823, 7522, 0, 2⟩, ⟨1831, 7625, 0, 2⟩, ⟨1847, 7603, 0, 2⟩, ⟨1861, 7662, 0, 2⟩, ⟨1867, 7573, 0, 2⟩, ⟨1871, 7797, 0, 2⟩, ⟨1873, 7800, 0, 2⟩, ⟨1877, 7788, 0, 2⟩, ⟨1879, 7785, 0, 2⟩, ⟨1889, 7890, 0, 2⟩, ⟨1901, 7914, 0, 2⟩, ⟨1907, 7883, 0, 2⟩, ⟨1913, 7838, 0, 2⟩] (by decide +kernel)

private theorem block_15 : BlockSpec 15 :=
  blockSpec_of_check 15 8 [⟨1931, 8087, 0, 2⟩, ⟨1933, 7919, 0, 2⟩, ⟨1949, 8122, 0, 2⟩, ⟨1951, 7996, 0, 2⟩, ⟨1973, 8223, 0, 2⟩, ⟨1979, 8228, 0, 2⟩, ⟨1987, 8321, 0, 2⟩, ⟨1993, 8235, 0, 2⟩, ⟨1997, 8454, 0, 2⟩, ⟨1999, 8366, 0, 2⟩, ⟨2003, 8371, 0, 2⟩, ⟨2011, 8325, 0, 2⟩, ⟨2017, 8374, 0, 2⟩, ⟨2027, 8394, 0, 2⟩, ⟨2029, 8430, 0, 2⟩, ⟨2039, 8483, 0, 2⟩] (by decide +kernel)

private theorem block_16 : BlockSpec 16 :=
  blockSpec_of_check 16 8 [⟨2053, 8480, 0, 2⟩, ⟨2063, 8504, 0, 2⟩, ⟨2069, 8683, 0, 2⟩, ⟨2081, 8781, 0, 2⟩, ⟨2083, 8662, 0, 2⟩, ⟨2087, 8795, 0, 2⟩, ⟨2089, 8589, 0, 2⟩, ⟨2099, 8756, 0, 2⟩, ⟨2111, 8706, 0, 2⟩, ⟨2113, 8792, 0, 2⟩, ⟨2129, 8874, 0, 2⟩, ⟨2131, 8872, 0, 2⟩, ⟨2137, 8981, 0, 2⟩, ⟨2141, 8941, 0, 2⟩, ⟨2143, 8970, 0, 2⟩, ⟨2153, 8887, 0, 2⟩, ⟨2161, 9049, 0, 2⟩] (by decide +kernel)

private theorem block_17 : BlockSpec 17 :=
  blockSpec_of_check 17 9 [⟨2179, 9025, 0, 2⟩, ⟨2203, 9230, 0, 2⟩, ⟨2207, 9024, 0, 2⟩, ⟨2213, 9071, 0, 2⟩, ⟨2221, 9165, 0, 2⟩, ⟨2237, 9166, 0, 2⟩, ⟨2239, 9313, 0, 2⟩, ⟨2243, 9322, 0, 2⟩, ⟨2251, 9275, 0, 2⟩, ⟨2267, 9395, 0, 2⟩, ⟨2269, 18938, 1, 2⟩, ⟨2273, 9576, 0, 2⟩, ⟨2281, 9529, 0, 2⟩, ⟨2287, 9484, 0, 2⟩, ⟨2293, 9476, 0, 2⟩, ⟨2297, 9486, 0, 2⟩] (by decide +kernel)

private theorem block_18 : BlockSpec 18 :=
  blockSpec_of_check 18 9 [⟨2309, 9630, 0, 2⟩, ⟨2311, 9577, 0, 2⟩, ⟨2333, 9668, 0, 2⟩, ⟨2339, 9791, 0, 2⟩, ⟨2341, 9888, 0, 2⟩, ⟨2347, 9890, 0, 2⟩, ⟨2351, 9834, 0, 2⟩, ⟨2357, 9787, 0, 2⟩, ⟨2371, 9877, 0, 2⟩, ⟨2377, 9898, 0, 2⟩, ⟨2381, 9831, 0, 2⟩, ⟨2383, 9972, 0, 2⟩, ⟨2389, 9854, 0, 2⟩, ⟨2393, 9923, 0, 2⟩, ⟨2399, 9949, 0, 2⟩, ⟨2411, 10025, 0, 2⟩, ⟨2417, 10088, 0, 2⟩, ⟨2423, 10153, 0, 2⟩] (by decide +kernel)

private theorem block_19 : BlockSpec 19 :=
  blockSpec_of_check 19 10 [⟨2437, 10172, 0, 2⟩, ⟨2441, 10045, 0, 2⟩, ⟨2447, 10147, 0, 2⟩, ⟨2459, 10214, 0, 2⟩, ⟨2467, 10339, 0, 2⟩, ⟨2473, 20771, 1, 2⟩, ⟨2477, 10302, 0, 2⟩, ⟨2503, 10346, 0, 2⟩, ⟨2521, 10411, 0, 2⟩, ⟨2531, 10446, 0, 2⟩, ⟨2539, 10579, 0, 2⟩, ⟨2543, 10689, 0, 2⟩, ⟨2549, 10547, 0, 2⟩, ⟨2551, 10640, 0, 2⟩, ⟨2557, 10572, 0, 2⟩] (by decide +kernel)

private theorem block_20 : BlockSpec 20 :=
  blockSpec_of_check 20 9 [⟨2579, 10664, 0, 2⟩, ⟨2591, 10596, 0, 2⟩, ⟨2593, 10679, 0, 2⟩, ⟨2609, 10675, 0, 2⟩, ⟨2617, 10847, 0, 2⟩, ⟨2621, 10745, 0, 2⟩, ⟨2633, 10926, 0, 2⟩, ⟨2647, 10890, 0, 2⟩, ⟨2657, 11158, 0, 2⟩, ⟨2659, 11122, 0, 2⟩, ⟨2663, 11116, 0, 2⟩, ⟨2671, 11068, 0, 2⟩, ⟨2677, 11085, 0, 2⟩, ⟨2683, 11197, 0, 2⟩, ⟨2687, 10986, 0, 2⟩] (by decide +kernel)

private theorem block_21 : BlockSpec 21 :=
  blockSpec_of_check 21 9 [⟨2689, 11191, 0, 2⟩, ⟨2693, 11202, 0, 2⟩, ⟨2699, 11303, 0, 2⟩, ⟨2707, 11231, 0, 2⟩, ⟨2711, 11183, 0, 2⟩, ⟨2713, 11282, 0, 2⟩, ⟨2719, 11398, 0, 2⟩, ⟨2729, 11333, 0, 2⟩, ⟨2731, 11582, 0, 2⟩, ⟨2741, 11332, 0, 2⟩, ⟨2749, 11388, 0, 2⟩, ⟨2753, 11400, 0, 2⟩, ⟨2767, 11469, 0, 2⟩, ⟨2777, 11550, 0, 2⟩, ⟨2789, 11579, 0, 2⟩, ⟨2791, 11599, 0, 2⟩, ⟨2797, 11660, 0, 2⟩, ⟨2801, 11606, 0, 2⟩, ⟨2803, 11697, 0, 2⟩] (by decide +kernel)

private theorem block_22 : BlockSpec 22 :=
  blockSpec_of_check 22 9 [⟨2819, 11802, 0, 2⟩, ⟨2833, 11780, 0, 2⟩, ⟨2837, 11736, 0, 2⟩, ⟨2843, 11973, 0, 2⟩, ⟨2851, 11912, 0, 2⟩, ⟨2857, 11929, 0, 2⟩, ⟨2861, 11994, 0, 2⟩, ⟨2879, 11859, 0, 2⟩, ⟨2887, 11964, 0, 2⟩, ⟨2897, 11981, 0, 2⟩, ⟨2903, 12149, 0, 2⟩, ⟨2909, 12109, 0, 2⟩, ⟨2917, 12176, 0, 2⟩, ⟨2927, 12156, 0, 2⟩, ⟨2939, 12412, 0, 2⟩] (by decide +kernel)

private theorem block_23 : BlockSpec 23 :=
  blockSpec_of_check 23 10 [⟨2953, 12115, 0, 2⟩, ⟨2957, 24826, 1, 2⟩, ⟨2963, 12290, 0, 2⟩, ⟨2969, 12484, 0, 2⟩, ⟨2971, 12355, 0, 2⟩, ⟨2999, 12505, 0, 2⟩, ⟨3001, 12501, 0, 2⟩, ⟨3011, 12340, 0, 2⟩, ⟨3019, 12572, 0, 2⟩, ⟨3023, 12550, 0, 2⟩, ⟨3037, 12571, 0, 2⟩, ⟨3041, 12734, 0, 2⟩, ⟨3049, 12723, 0, 2⟩, ⟨3061, 12680, 0, 2⟩, ⟨3067, 12612, 0, 2⟩] (by decide +kernel)

private theorem block_24 : BlockSpec 24 :=
  blockSpec_of_check 24 9 [⟨3079, 12728, 0, 2⟩, ⟨3083, 12768, 0, 2⟩, ⟨3089, 12898, 0, 2⟩, ⟨3109, 12985, 0, 2⟩, ⟨3119, 12900, 0, 2⟩, ⟨3121, 13041, 0, 2⟩, ⟨3137, 12891, 0, 2⟩, ⟨3163, 13148, 0, 2⟩, ⟨3167, 12912, 0, 2⟩, ⟨3169, 13042, 0, 2⟩, ⟨3181, 13337, 0, 2⟩, ⟨3187, 13256, 0, 2⟩, ⟨3191, 13301, 0, 2⟩] (by decide +kernel)

private theorem block_25 : BlockSpec 25 :=
  blockSpec_of_check 25 9 [⟨3203, 13175, 0, 2⟩, ⟨3209, 13504, 0, 2⟩, ⟨3217, 13325, 0, 2⟩, ⟨3221, 13295, 0, 2⟩, ⟨3229, 13473, 0, 2⟩, ⟨3251, 13679, 0, 2⟩, ⟨3253, 13546, 0, 2⟩, ⟨3257, 13521, 0, 2⟩, ⟨3259, 13554, 0, 2⟩, ⟨3271, 13662, 0, 2⟩, ⟨3299, 13688, 0, 2⟩, ⟨3301, 13681, 0, 2⟩, ⟨3307, 13648, 0, 2⟩, ⟨3313, 13733, 0, 2⟩, ⟨3319, 13727, 0, 2⟩, ⟨3323, 13926, 0, 2⟩] (by decide +kernel)

private theorem block_26 : BlockSpec 26 :=
  blockSpec_of_check 26 9 [⟨3329, 13922, 0, 2⟩, ⟨3331, 13788, 0, 2⟩, ⟨3343, 13945, 0, 2⟩, ⟨3347, 13916, 0, 2⟩, ⟨3359, 14024, 0, 2⟩, ⟨3361, 14111, 0, 2⟩, ⟨3371, 13959, 0, 2⟩, ⟨3373, 13970, 0, 2⟩, ⟨3389, 14134, 0, 2⟩, ⟨3391, 14053, 0, 2⟩, ⟨3407, 14461, 0, 2⟩, ⟨3413, 14125, 0, 2⟩, ⟨3433, 14449, 0, 2⟩, ⟨3449, 14337, 0, 2⟩] (by decide +kernel)

private theorem block_27 : BlockSpec 27 :=
  blockSpec_of_check 27 9 [⟨3457, 14327, 0, 2⟩, ⟨3461, 14408, 0, 2⟩, ⟨3463, 14411, 0, 2⟩, ⟨3467, 14351, 0, 2⟩, ⟨3469, 14464, 0, 2⟩, ⟨3491, 14620, 0, 2⟩, ⟨3499, 14587, 0, 2⟩, ⟨3511, 14622, 0, 2⟩, ⟨3517, 14555, 0, 2⟩, ⟨3527, 14641, 0, 2⟩, ⟨3529, 14745, 0, 2⟩, ⟨3533, 14759, 0, 2⟩, ⟨3539, 14811, 0, 2⟩, ⟨3541, 14674, 0, 2⟩, ⟨3547, 14757, 0, 2⟩, ⟨3557, 15088, 0, 2⟩, ⟨3559, 14764, 0, 2⟩, ⟨3571, 14835, 0, 2⟩, ⟨3581, 14990, 0, 2⟩, ⟨3583, 14852, 0, 2⟩] (by decide +kernel)

private theorem block_28 : BlockSpec 28 :=
  blockSpec_of_check 28 10 [⟨3593, 14955, 0, 2⟩, ⟨3607, 15018, 0, 2⟩, ⟨3613, 14954, 0, 2⟩, ⟨3617, 15141, 0, 2⟩, ⟨3623, 15136, 0, 2⟩, ⟨3631, 15285, 0, 2⟩, ⟨3637, 15134, 0, 2⟩, ⟨3643, 15108, 0, 2⟩, ⟨3659, 30505, 1, 2⟩, ⟨3671, 15207, 0, 2⟩, ⟨3673, 15139, 0, 2⟩, ⟨3677, 15265, 0, 2⟩, ⟨3691, 15421, 0, 2⟩, ⟨3697, 15473, 0, 2⟩, ⟨3701, 15356, 0, 2⟩, ⟨3709, 15373, 0, 2⟩] (by decide +kernel)

private theorem block_29 : BlockSpec 29 :=
  blockSpec_of_check 29 9 [⟨3719, 15548, 0, 2⟩, ⟨3727, 15465, 0, 2⟩, ⟨3733, 15683, 0, 2⟩, ⟨3739, 15509, 0, 2⟩, ⟨3761, 15540, 0, 2⟩, ⟨3767, 15567, 0, 2⟩, ⟨3769, 15742, 0, 2⟩, ⟨3779, 15726, 0, 2⟩, ⟨3793, 15724, 0, 2⟩, ⟨3797, 15692, 0, 2⟩, ⟨3803, 15854, 0, 2⟩, ⟨3821, 15988, 0, 2⟩, ⟨3823, 15840, 0, 2⟩, ⟨3833, 15814, 0, 2⟩] (by decide +kernel)

private theorem block_30 : BlockSpec 30 :=
  blockSpec_of_check 30 9 [⟨3847, 15896, 0, 2⟩, ⟨3851, 15961, 0, 2⟩, ⟨3853, 16000, 0, 2⟩, ⟨3863, 16076, 0, 2⟩, ⟨3877, 16142, 0, 2⟩, ⟨3881, 16140, 0, 2⟩, ⟨3889, 16179, 0, 2⟩, ⟨3907, 16205, 0, 2⟩, ⟨3911, 16299, 0, 2⟩, ⟨3917, 16265, 0, 2⟩, ⟨3919, 16275, 0, 2⟩, ⟨3923, 16327, 0, 2⟩, ⟨3929, 16401, 0, 2⟩, ⟨3931, 16266, 0, 2⟩, ⟨3943, 16248, 0, 2⟩, ⟨3947, 16363, 0, 2⟩, ⟨3967, 16512, 0, 2⟩] (by decide +kernel)

private theorem block_31 : BlockSpec 31 :=
  blockSpec_of_check 31 10 [⟨3989, 16591, 0, 2⟩, ⟨4001, 16718, 0, 2⟩, ⟨4003, 16716, 0, 2⟩, ⟨4007, 16565, 0, 2⟩, ⟨4013, 16605, 0, 2⟩, ⟨4019, 16711, 0, 2⟩, ⟨4021, 16723, 0, 2⟩, ⟨4027, 16622, 0, 2⟩, ⟨4049, 33786, 1, 2⟩, ⟨4051, 16984, 0, 2⟩, ⟨4057, 16982, 0, 2⟩, ⟨4073, 16987, 0, 2⟩, ⟨4079, 16901, 0, 2⟩, ⟨4091, 17145, 0, 2⟩, ⟨4093, 17108, 0, 2⟩] (by decide +kernel)

private theorem block_32 : BlockSpec 32 :=
  blockSpec_of_check 32 10 [⟨4099, 17004, 0, 2⟩, ⟨4111, 17196, 0, 2⟩, ⟨4127, 17217, 0, 2⟩, ⟨4129, 34431, 1, 2⟩, ⟨4133, 17264, 0, 2⟩, ⟨4139, 17040, 0, 2⟩, ⟨4153, 17359, 0, 2⟩, ⟨4157, 17263, 0, 2⟩, ⟨4159, 17343, 0, 2⟩, ⟨4177, 17380, 0, 2⟩, ⟨4201, 17652, 0, 2⟩, ⟨4211, 17449, 0, 2⟩, ⟨4217, 17590, 0, 2⟩, ⟨4219, 17632, 0, 2⟩] (by decide +kernel)

private theorem block_33 : BlockSpec 33 :=
  blockSpec_of_check 33 9 [⟨4229, 17735, 0, 2⟩, ⟨4231, 17456, 0, 2⟩, ⟨4241, 17655, 0, 2⟩, ⟨4243, 17699, 0, 2⟩, ⟨4253, 17768, 0, 2⟩, ⟨4259, 17829, 0, 2⟩, ⟨4261, 17726, 0, 2⟩, ⟨4271, 17769, 0, 2⟩, ⟨4273, 17879, 0, 2⟩, ⟨4283, 17747, 0, 2⟩, ⟨4289, 17911, 0, 2⟩, ⟨4297, 17860, 0, 2⟩, ⟨4327, 17804, 0, 2⟩, ⟨4337, 18103, 0, 2⟩, ⟨4339, 18051, 0, 2⟩, ⟨4349, 18209, 0, 2⟩] (by decide +kernel)

private theorem block_34 : BlockSpec 34 :=
  blockSpec_of_check 34 9 [⟨4357, 17947, 0, 2⟩, ⟨4363, 18225, 0, 2⟩, ⟨4373, 18447, 0, 2⟩, ⟨4391, 18391, 0, 2⟩, ⟨4397, 18351, 0, 2⟩, ⟨4409, 18450, 0, 2⟩, ⟨4421, 18468, 0, 2⟩, ⟨4423, 18419, 0, 2⟩, ⟨4441, 18600, 0, 2⟩, ⟨4447, 18426, 0, 2⟩, ⟨4451, 18484, 0, 2⟩, ⟨4457, 18594, 0, 2⟩, ⟨4463, 18625, 0, 2⟩] (by decide +kernel)

private theorem block_35 : BlockSpec 35 :=
  blockSpec_of_check 35 10 [⟨4481, 18797, 0, 2⟩, ⟨4483, 18656, 0, 2⟩, ⟨4493, 18766, 0, 2⟩, ⟨4507, 18870, 0, 2⟩, ⟨4513, 18857, 0, 2⟩, ⟨4517, 18741, 0, 2⟩, ⟨4519, 18904, 0, 2⟩, ⟨4523, 18716, 0, 2⟩, ⟨4547, 18985, 0, 2⟩, ⟨4549, 18996, 0, 2⟩, ⟨4561, 18983, 0, 2⟩, ⟨4567, 19037, 0, 2⟩, ⟨4583, 19181, 0, 2⟩, ⟨4591, 19334, 0, 2⟩, ⟨4597, 19251, 0, 2⟩, ⟨4603, 19249, 0, 2⟩] (by decide +kernel)

private theorem block_36 : BlockSpec 36 :=
  blockSpec_of_check 36 11 [⟨4621, 19092, 0, 2⟩, ⟨4637, 19221, 0, 2⟩, ⟨4639, 19294, 0, 2⟩, ⟨4643, 19310, 0, 2⟩, ⟨4649, 19267, 0, 2⟩, ⟨4651, 19281, 0, 2⟩, ⟨4657, 19418, 0, 2⟩, ⟨4663, 19614, 0, 2⟩, ⟨4673, 19407, 0, 2⟩, ⟨4679, 39096, 1, 2⟩, ⟨4691, 19544, 0, 2⟩, ⟨4703, 19660, 0, 2⟩, ⟨4721, 19713, 0, 2⟩, ⟨4723, 19668, 0, 2⟩, ⟨4729, 19772, 0, 2⟩, ⟨4733, 19598, 0, 2⟩] (by decide +kernel)

private theorem block_37 : BlockSpec 37 :=
  blockSpec_of_check 37 10 [⟨4751, 19762, 0, 2⟩, ⟨4759, 20069, 0, 2⟩, ⟨4783, 20027, 0, 2⟩, ⟨4787, 19964, 0, 2⟩, ⟨4789, 20235, 0, 2⟩, ⟨4793, 19915, 0, 2⟩, ⟨4799, 20145, 0, 2⟩, ⟨4801, 19884, 0, 2⟩, ⟨4813, 20108, 0, 2⟩, ⟨4817, 19914, 0, 2⟩, ⟨4831, 20033, 0, 2⟩, ⟨4861, 20217, 0, 2⟩] (by decide +kernel)

private theorem block_38 : BlockSpec 38 :=
  blockSpec_of_check 38 10 [⟨4871, 20294, 0, 2⟩, ⟨4877, 20238, 0, 2⟩, ⟨4889, 20548, 0, 2⟩, ⟨4903, 20614, 0, 2⟩, ⟨4909, 20580, 0, 2⟩, ⟨4919, 20593, 0, 2⟩, ⟨4931, 20442, 0, 2⟩, ⟨4933, 20483, 0, 2⟩, ⟨4937, 20531, 0, 2⟩, ⟨4943, 20572, 0, 2⟩, ⟨4951, 20636, 0, 2⟩, ⟨4957, 20616, 0, 2⟩, ⟨4967, 20727, 0, 2⟩, ⟨4969, 20697, 0, 2⟩, ⟨4973, 20904, 0, 2⟩, ⟨4987, 20780, 0, 2⟩] (by decide +kernel)

private theorem block_39 : BlockSpec 39 :=
  blockSpec_of_check 39 10 [⟨4993, 20786, 0, 2⟩, ⟨4999, 20874, 0, 2⟩, ⟨5003, 20825, 0, 2⟩, ⟨5009, 20920, 0, 2⟩, ⟨5011, 20863, 0, 2⟩, ⟨5021, 20891, 0, 2⟩, ⟨5023, 20915, 0, 2⟩, ⟨5039, 20875, 0, 2⟩, ⟨5051, 21101, 0, 2⟩, ⟨5059, 21168, 0, 2⟩, ⟨5077, 21189, 0, 2⟩, ⟨5081, 21307, 0, 2⟩, ⟨5087, 21061, 0, 2⟩, ⟨5099, 21287, 0, 2⟩, ⟨5101, 21314, 0, 2⟩, ⟨5107, 21295, 0, 2⟩, ⟨5113, 21260, 0, 2⟩, ⟨5119, 21704, 0, 2⟩] (by decide +kernel)

private theorem block_40 : BlockSpec 40 :=
  blockSpec_of_check 40 10 [⟨5147, 21450, 0, 2⟩, ⟨5153, 21432, 0, 2⟩, ⟨5167, 21480, 0, 2⟩, ⟨5171, 21387, 0, 2⟩, ⟨5179, 21468, 0, 2⟩, ⟨5189, 21422, 0, 2⟩, ⟨5197, 22088, 0, 2⟩, ⟨5209, 21890, 0, 2⟩, ⟨5227, 21763, 0, 2⟩, ⟨5231, 21980, 0, 2⟩, ⟨5233, 21755, 0, 2⟩, ⟨5237, 21639, 0, 2⟩] (by decide +kernel)

private theorem block_41 : BlockSpec 41 :=
  blockSpec_of_check 41 10 [⟨5261, 21710, 0, 2⟩, ⟨5273, 21986, 0, 2⟩, ⟨5279, 22033, 0, 2⟩, ⟨5281, 22108, 0, 2⟩, ⟨5297, 22169, 0, 2⟩, ⟨5303, 22034, 0, 2⟩, ⟨5309, 22198, 0, 2⟩, ⟨5323, 22018, 0, 2⟩, ⟨5333, 22165, 0, 2⟩, ⟨5347, 22284, 0, 2⟩, ⟨5351, 22519, 0, 2⟩] (by decide +kernel)

private theorem block_42 : BlockSpec 42 :=
  blockSpec_of_check 42 10 [⟨5381, 22787, 0, 2⟩, ⟨5387, 22417, 0, 2⟩, ⟨5393, 22416, 0, 2⟩, ⟨5399, 22400, 0, 2⟩, ⟨5407, 22505, 0, 2⟩, ⟨5413, 22574, 0, 2⟩, ⟨5417, 22460, 0, 2⟩, ⟨5419, 22570, 0, 2⟩, ⟨5431, 22586, 0, 2⟩, ⟨5437, 22617, 0, 2⟩, ⟨5441, 22752, 0, 2⟩, ⟨5443, 22860, 0, 2⟩, ⟨5449, 22690, 0, 2⟩, ⟨5471, 22757, 0, 2⟩, ⟨5477, 22829, 0, 2⟩, ⟨5479, 22740, 0, 2⟩, ⟨5483, 22746, 0, 2⟩, ⟨5501, 23034, 0, 2⟩, ⟨5503, 23065, 0, 2⟩] (by decide +kernel)

private theorem block_43 : BlockSpec 43 :=
  blockSpec_of_check 43 10 [⟨5507, 22816, 0, 2⟩, ⟨5519, 22801, 0, 2⟩, ⟨5521, 22928, 0, 2⟩, ⟨5527, 23057, 0, 2⟩, ⟨5531, 23174, 0, 2⟩, ⟨5557, 23089, 0, 2⟩, ⟨5563, 23103, 0, 2⟩, ⟨5569, 23242, 0, 2⟩, ⟨5573, 23352, 0, 2⟩, ⟨5581, 23248, 0, 2⟩, ⟨5591, 23163, 0, 2⟩, ⟨5623, 23524, 0, 2⟩] (by decide +kernel)

private theorem block_44 : BlockSpec 44 :=
  blockSpec_of_check 44 10 [⟨5639, 23432, 0, 2⟩, ⟨5641, 23349, 0, 2⟩, ⟨5647, 23686, 0, 2⟩, ⟨5651, 23575, 0, 2⟩, ⟨5653, 23693, 0, 2⟩, ⟨5657, 23532, 0, 2⟩, ⟨5659, 23585, 0, 2⟩, ⟨5669, 23552, 0, 2⟩, ⟨5683, 23802, 0, 2⟩, ⟨5689, 23656, 0, 2⟩, ⟨5693, 23725, 0, 2⟩, ⟨5701, 23467, 0, 2⟩, ⟨5711, 23811, 0, 2⟩, ⟨5717, 23971, 0, 2⟩, ⟨5737, 23998, 0, 2⟩, ⟨5741, 24011, 0, 2⟩, ⟨5743, 24107, 0, 2⟩, ⟨5749, 24036, 0, 2⟩] (by decide +kernel)

private theorem block_45 : BlockSpec 45 :=
  blockSpec_of_check 45 10 [⟨5779, 24168, 0, 2⟩, ⟨5783, 24064, 0, 2⟩, ⟨5791, 24468, 0, 2⟩, ⟨5801, 24233, 0, 2⟩, ⟨5807, 24382, 0, 2⟩, ⟨5813, 24291, 0, 2⟩, ⟨5821, 24228, 0, 2⟩, ⟨5827, 24398, 0, 2⟩, ⟨5839, 24399, 0, 2⟩, ⟨5843, 24489, 0, 2⟩, ⟨5849, 24356, 0, 2⟩, ⟨5851, 24444, 0, 2⟩, ⟨5857, 24300, 0, 2⟩, ⟨5861, 24460, 0, 2⟩, ⟨5867, 24411, 0, 2⟩, ⟨5869, 24654, 0, 2⟩, ⟨5879, 24511, 0, 2⟩, ⟨5881, 24789, 0, 2⟩] (by decide +kernel)

private theorem block_46 : BlockSpec 46 :=
  blockSpec_of_check 46 10 [⟨5897, 24608, 0, 2⟩, ⟨5903, 24752, 0, 2⟩, ⟨5923, 24648, 0, 2⟩, ⟨5927, 24692, 0, 2⟩, ⟨5939, 24697, 0, 2⟩, ⟨5953, 24644, 0, 2⟩, ⟨5981, 24960, 0, 2⟩, ⟨5987, 24959, 0, 2⟩, ⟨6007, 25007, 0, 2⟩, ⟨6011, 25068, 0, 2⟩] (by decide +kernel)

private theorem block_47 : BlockSpec 47 :=
  blockSpec_of_check 47 11 [⟨6029, 25225, 0, 2⟩, ⟨6037, 25055, 0, 2⟩, ⟨6043, 25205, 0, 2⟩, ⟨6047, 25195, 0, 2⟩, ⟨6053, 50495, 1, 2⟩, ⟨6067, 25362, 0, 2⟩, ⟨6073, 25185, 0, 2⟩, ⟨6079, 25423, 0, 2⟩, ⟨6089, 25613, 0, 2⟩, ⟨6091, 25180, 0, 2⟩, ⟨6101, 25320, 0, 2⟩, ⟨6113, 25541, 0, 2⟩, ⟨6121, 25641, 0, 2⟩, ⟨6131, 25466, 0, 2⟩, ⟨6133, 25631, 0, 2⟩, ⟨6143, 25548, 0, 2⟩] (by decide +kernel)

private theorem block_48 : BlockSpec 48 :=
  blockSpec_of_check 48 10 [⟨6151, 25694, 0, 2⟩, ⟨6163, 25434, 0, 2⟩, ⟨6173, 25795, 0, 2⟩, ⟨6197, 25761, 0, 2⟩, ⟨6199, 25731, 0, 2⟩, ⟨6203, 25767, 0, 2⟩, ⟨6211, 25876, 0, 2⟩, ⟨6217, 25769, 0, 2⟩, ⟨6221, 25885, 0, 2⟩, ⟨6229, 26054, 0, 2⟩, ⟨6247, 26136, 0, 2⟩, ⟨6257, 25974, 0, 2⟩, ⟨6263, 26254, 0, 2⟩, ⟨6269, 25991, 0, 2⟩, ⟨6271, 26067, 0, 2⟩] (by decide +kernel)

private theorem block_49 : BlockSpec 49 :=
  blockSpec_of_check 49 11 [⟨6277, 52411, 1, 2⟩, ⟨6287, 26258, 0, 2⟩, ⟨6299, 26217, 0, 2⟩, ⟨6301, 26372, 0, 2⟩, ⟨6311, 26198, 0, 2⟩, ⟨6317, 26499, 0, 2⟩, ⟨6323, 26424, 0, 2⟩, ⟨6329, 26316, 0, 2⟩, ⟨6337, 26457, 0, 2⟩, ⟨6343, 26479, 0, 2⟩, ⟨6353, 26355, 0, 2⟩, ⟨6359, 26600, 0, 2⟩, ⟨6361, 26574, 0, 2⟩, ⟨6367, 26655, 0, 2⟩, ⟨6373, 26426, 0, 2⟩, ⟨6379, 26642, 0, 2⟩, ⟨6389, 26549, 0, 2⟩, ⟨6397, 26819, 0, 2⟩] (by decide +kernel)

private theorem block_50 : BlockSpec 50 :=
  blockSpec_of_check 50 11 [⟨6421, 27235, 0, 2⟩, ⟨6427, 26830, 0, 2⟩, ⟨6449, 26986, 0, 2⟩, ⟨6451, 26934, 0, 2⟩, ⟨6469, 26990, 0, 2⟩, ⟨6473, 54158, 1, 2⟩, ⟨6481, 27111, 0, 2⟩, ⟨6491, 27197, 0, 2⟩, ⟨6521, 27137, 0, 2⟩] (by decide +kernel)

private theorem block_51 : BlockSpec 51 :=
  blockSpec_of_check 51 10 [⟨6529, 27289, 0, 2⟩, ⟨6547, 27303, 0, 2⟩, ⟨6551, 27306, 0, 2⟩, ⟨6553, 27322, 0, 2⟩, ⟨6563, 27553, 0, 2⟩, ⟨6569, 27259, 0, 2⟩, ⟨6571, 27542, 0, 2⟩, ⟨6577, 27489, 0, 2⟩, ⟨6581, 27522, 0, 2⟩, ⟨6599, 27567, 0, 2⟩, ⟨6607, 27471, 0, 2⟩, ⟨6619, 27533, 0, 2⟩, ⟨6637, 27643, 0, 2⟩, ⟨6653, 27469, 0, 2⟩] (by decide +kernel)

private theorem block_52 : BlockSpec 52 :=
  blockSpec_of_check 52 10 [⟨6659, 27689, 0, 2⟩, ⟨6661, 27628, 0, 2⟩, ⟨6673, 27663, 0, 2⟩, ⟨6679, 27876, 0, 2⟩, ⟨6689, 27675, 0, 2⟩, ⟨6691, 27863, 0, 2⟩, ⟨6701, 27899, 0, 2⟩, ⟨6703, 27971, 0, 2⟩, ⟨6709, 28076, 0, 2⟩, ⟨6719, 28201, 0, 2⟩, ⟨6733, 28012, 0, 2⟩, ⟨6737, 28056, 0, 2⟩, ⟨6761, 28189, 0, 2⟩, ⟨6763, 28060, 0, 2⟩, ⟨6779, 28479, 0, 2⟩, ⟨6781, 28308, 0, 2⟩] (by decide +kernel)

private theorem block_53 : BlockSpec 53 :=
  blockSpec_of_check 53 11 [⟨6791, 28413, 0, 2⟩, ⟨6793, 28463, 0, 2⟩, ⟨6803, 28328, 0, 2⟩, ⟨6823, 28396, 0, 2⟩, ⟨6827, 28489, 0, 2⟩, ⟨6829, 28419, 0, 2⟩, ⟨6833, 28611, 0, 2⟩, ⟨6841, 28668, 0, 2⟩, ⟨6857, 28653, 0, 2⟩, ⟨6863, 28666, 0, 2⟩, ⟨6869, 57329, 1, 2⟩, ⟨6871, 28572, 0, 2⟩, ⟨6883, 28561, 0, 2⟩, ⟨6899, 28876, 0, 2⟩, ⟨6907, 28848, 0, 2⟩, ⟨6911, 28806, 0, 2⟩] (by decide +kernel)

private theorem block_54 : BlockSpec 54 :=
  blockSpec_of_check 54 10 [⟨6917, 28801, 0, 2⟩, ⟨6947, 28949, 0, 2⟩, ⟨6949, 29022, 0, 2⟩, ⟨6959, 29115, 0, 2⟩, ⟨6961, 29105, 0, 2⟩, ⟨6967, 28960, 0, 2⟩, ⟨6971, 28743, 0, 2⟩, ⟨6977, 29048, 0, 2⟩, ⟨6983, 28929, 0, 2⟩, ⟨6991, 29062, 0, 2⟩, ⟨6997, 29390, 0, 2⟩, ⟨7001, 28988, 0, 2⟩, ⟨7013, 29328, 0, 2⟩, ⟨7019, 29453, 0, 2⟩, ⟨7027, 29269, 0, 2⟩, ⟨7039, 29311, 0, 2⟩] (by decide +kernel)

private theorem block_55 : BlockSpec 55 :=
  blockSpec_of_check 55 10 [⟨7043, 29187, 0, 2⟩, ⟨7057, 29307, 0, 2⟩, ⟨7069, 29515, 0, 2⟩, ⟨7079, 29373, 0, 2⟩, ⟨7103, 29552, 0, 2⟩, ⟨7109, 29558, 0, 2⟩, ⟨7121, 29523, 0, 2⟩, ⟨7127, 29815, 0, 2⟩, ⟨7129, 29669, 0, 2⟩, ⟨7151, 29685, 0, 2⟩, ⟨7159, 29712, 0, 2⟩] (by decide +kernel)

private theorem block_56 : BlockSpec 56 :=
  blockSpec_of_check 56 10 [⟨7177, 29737, 0, 2⟩, ⟨7187, 30025, 0, 2⟩, ⟨7193, 29903, 0, 2⟩, ⟨7207, 30092, 0, 2⟩, ⟨7211, 30227, 0, 2⟩, ⟨7213, 30155, 0, 2⟩, ⟨7219, 30110, 0, 2⟩, ⟨7229, 30053, 0, 2⟩, ⟨7237, 30513, 0, 2⟩, ⟨7243, 30214, 0, 2⟩, ⟨7247, 30084, 0, 2⟩, ⟨7253, 30117, 0, 2⟩, ⟨7283, 30476, 0, 2⟩] (by decide +kernel)

private theorem block_57 : BlockSpec 57 :=
  blockSpec_of_check 57 10 [⟨7297, 30418, 0, 2⟩, ⟨7307, 30664, 0, 2⟩, ⟨7309, 30417, 0, 2⟩, ⟨7321, 30579, 0, 2⟩, ⟨7331, 30688, 0, 2⟩, ⟨7333, 30535, 0, 2⟩, ⟨7349, 30701, 0, 2⟩, ⟨7351, 30629, 0, 2⟩, ⟨7369, 30869, 0, 2⟩, ⟨7393, 30769, 0, 2⟩, ⟨7411, 30879, 0, 2⟩, ⟨7417, 30738, 0, 2⟩] (by decide +kernel)

private theorem block_58 : BlockSpec 58 :=
  blockSpec_of_check 58 10 [⟨7433, 30870, 0, 2⟩, ⟨7451, 31061, 0, 2⟩, ⟨7457, 31191, 0, 2⟩, ⟨7459, 31217, 0, 2⟩, ⟨7477, 31173, 0, 2⟩, ⟨7481, 31405, 0, 2⟩, ⟨7487, 31020, 0, 2⟩, ⟨7489, 31350, 0, 2⟩, ⟨7499, 31162, 0, 2⟩, ⟨7507, 31309, 0, 2⟩, ⟨7517, 31321, 0, 2⟩, ⟨7523, 31463, 0, 2⟩, ⟨7529, 31354, 0, 2⟩, ⟨7537, 31376, 0, 2⟩, ⟨7541, 31238, 0, 2⟩, ⟨7547, 31471, 0, 2⟩, ⟨7549, 31597, 0, 2⟩] (by decide +kernel)

private theorem block_59 : BlockSpec 59 :=
  blockSpec_of_check 59 10 [⟨7559, 31628, 0, 2⟩, ⟨7561, 31555, 0, 2⟩, ⟨7573, 31470, 0, 2⟩, ⟨7577, 31507, 0, 2⟩, ⟨7583, 31704, 0, 2⟩, ⟨7589, 31655, 0, 2⟩, ⟨7591, 31790, 0, 2⟩, ⟨7603, 31497, 0, 2⟩, ⟨7607, 31409, 0, 2⟩, ⟨7621, 32036, 0, 2⟩, ⟨7639, 32032, 0, 2⟩, ⟨7643, 31926, 0, 2⟩, ⟨7649, 31920, 0, 2⟩, ⟨7669, 31936, 0, 2⟩, ⟨7673, 32178, 0, 2⟩] (by decide +kernel)

private theorem block_60 : BlockSpec 60 :=
  blockSpec_of_check 60 10 [⟨7681, 32179, 0, 2⟩, ⟨7687, 31933, 0, 2⟩, ⟨7691, 31816, 0, 2⟩, ⟨7699, 32048, 0, 2⟩, ⟨7703, 32395, 0, 2⟩, ⟨7717, 32163, 0, 2⟩, ⟨7723, 32202, 0, 2⟩, ⟨7727, 32387, 0, 2⟩, ⟨7741, 32449, 0, 2⟩, ⟨7753, 32388, 0, 2⟩, ⟨7757, 32404, 0, 2⟩, ⟨7759, 32216, 0, 2⟩, ⟨7789, 32460, 0, 2⟩, ⟨7793, 32475, 0, 2⟩] (by decide +kernel)

private theorem block_61 : BlockSpec 61 :=
  blockSpec_of_check 61 11 [⟨7817, 32393, 0, 2⟩, ⟨7823, 32768, 0, 2⟩, ⟨7829, 32738, 0, 2⟩, ⟨7841, 32522, 0, 2⟩, ⟨7853, 33049, 0, 2⟩, ⟨7867, 32609, 0, 2⟩, ⟨7873, 32825, 0, 2⟩, ⟨7877, 32586, 0, 2⟩, ⟨7879, 32822, 0, 2⟩, ⟨7883, 32777, 0, 2⟩, ⟨7901, 32942, 0, 2⟩, ⟨7907, 33255, 0, 2⟩, ⟨7919, 65598, 1, 2⟩, ⟨7927, 32910, 0, 2⟩, ⟨7933, 33223, 0, 2⟩] (by decide +kernel)

private theorem block_62 : BlockSpec 62 :=
  blockSpec_of_check 62 10 [⟨7937, 32876, 0, 2⟩, ⟨7949, 33079, 0, 2⟩, ⟨7951, 33030, 0, 2⟩, ⟨7963, 33214, 0, 2⟩, ⟨7993, 33196, 0, 2⟩, ⟨8009, 33241, 0, 2⟩, ⟨8011, 33431, 0, 2⟩, ⟨8017, 33512, 0, 2⟩, ⟨8039, 33486, 0, 2⟩, ⟨8053, 33708, 0, 2⟩, ⟨8059, 33589, 0, 2⟩] (by decide +kernel)

private theorem block_63 : BlockSpec 63 :=
  blockSpec_of_check 63 10 [⟨8069, 33670, 0, 2⟩, ⟨8081, 33582, 0, 2⟩, ⟨8087, 33674, 0, 2⟩, ⟨8089, 33596, 0, 2⟩, ⟨8093, 33857, 0, 2⟩, ⟨8101, 33769, 0, 2⟩, ⟨8111, 33827, 0, 2⟩, ⟨8117, 33939, 0, 2⟩, ⟨8123, 33860, 0, 2⟩, ⟨8147, 33999, 0, 2⟩, ⟨8161, 33959, 0, 2⟩, ⟨8167, 34166, 0, 2⟩, ⟨8171, 33915, 0, 2⟩, ⟨8179, 34127, 0, 2⟩, ⟨8191, 34080, 0, 2⟩] (by decide +kernel)

private theorem block_64 : BlockSpec 64 :=
  blockSpec_of_check 64 10 [⟨8209, 34484, 0, 2⟩, ⟨8219, 34359, 0, 2⟩, ⟨8221, 34279, 0, 2⟩, ⟨8231, 34299, 0, 2⟩, ⟨8233, 34549, 0, 2⟩, ⟨8237, 34383, 0, 2⟩, ⟨8243, 34064, 0, 2⟩, ⟨8263, 34408, 0, 2⟩, ⟨8269, 34578, 0, 2⟩, ⟨8273, 34393, 0, 2⟩, ⟨8287, 34529, 0, 2⟩, ⟨8291, 34565, 0, 2⟩, ⟨8293, 34456, 0, 2⟩, ⟨8297, 34833, 0, 2⟩, ⟨8311, 34646, 0, 2⟩, ⟨8317, 34669, 0, 2⟩] (by decide +kernel)

private theorem block_65 : BlockSpec 65 :=
  blockSpec_of_check 65 11 [⟨8329, 34738, 0, 2⟩, ⟨8353, 34810, 0, 2⟩, ⟨8363, 34720, 0, 2⟩, ⟨8369, 34901, 0, 2⟩, ⟨8377, 34746, 0, 2⟩, ⟨8387, 34840, 0, 2⟩, ⟨8389, 69908, 1, 2⟩, ⟨8419, 35175, 0, 2⟩, ⟨8423, 35012, 0, 2⟩, ⟨8429, 35155, 0, 2⟩, ⟨8431, 34952, 0, 2⟩, ⟨8443, 35161, 0, 2⟩, ⟨8447, 35430, 0, 2⟩] (by decide +kernel)

private theorem block_66 : BlockSpec 66 :=
  blockSpec_of_check 66 10 [⟨8461, 35184, 0, 2⟩, ⟨8467, 35434, 0, 2⟩, ⟨8501, 35676, 0, 2⟩, ⟨8513, 35829, 0, 2⟩, ⟨8521, 35384, 0, 2⟩, ⟨8527, 35878, 0, 2⟩, ⟨8537, 35409, 0, 2⟩, ⟨8539, 35640, 0, 2⟩, ⟨8543, 35724, 0, 2⟩, ⟨8563, 35787, 0, 2⟩, ⟨8573, 35841, 0, 2⟩] (by decide +kernel)

private theorem block_67 : BlockSpec 67 :=
  blockSpec_of_check 67 10 [⟨8581, 35559, 0, 2⟩, ⟨8597, 35812, 0, 2⟩, ⟨8599, 35930, 0, 2⟩, ⟨8609, 36038, 0, 2⟩, ⟨8623, 35849, 0, 2⟩, ⟨8627, 35852, 0, 2⟩, ⟨8629, 36210, 0, 2⟩, ⟨8641, 36083, 0, 2⟩, ⟨8647, 36167, 0, 2⟩, ⟨8663, 36196, 0, 2⟩, ⟨8669, 36015, 0, 2⟩, ⟨8677, 36081, 0, 2⟩, ⟨8681, 36218, 0, 2⟩, ⟨8689, 36080, 0, 2⟩, ⟨8693, 36107, 0, 2⟩, ⟨8699, 36303, 0, 2⟩] (by decide +kernel)

private theorem block_68 : BlockSpec 68 :=
  blockSpec_of_check 68 10 [⟨8707, 36767, 0, 2⟩, ⟨8713, 36348, 0, 2⟩, ⟨8719, 36269, 0, 2⟩, ⟨8731, 36487, 0, 2⟩, ⟨8737, 36324, 0, 2⟩, ⟨8741, 36512, 0, 2⟩, ⟨8747, 36489, 0, 2⟩, ⟨8753, 36548, 0, 2⟩, ⟨8761, 36378, 0, 2⟩, ⟨8779, 36754, 0, 2⟩, ⟨8783, 36606, 0, 2⟩, ⟨8803, 36762, 0, 2⟩, ⟨8807, 36666, 0, 2⟩, ⟨8819, 36778, 0, 2⟩, ⟨8821, 36664, 0, 2⟩, ⟨8831, 36935, 0, 2⟩] (by decide +kernel)

private theorem block_69 : BlockSpec 69 :=
  blockSpec_of_check 69 10 [⟨8837, 36852, 0, 2⟩, ⟨8839, 36882, 0, 2⟩, ⟨8849, 37048, 0, 2⟩, ⟨8861, 36933, 0, 2⟩, ⟨8863, 37055, 0, 2⟩, ⟨8867, 36990, 0, 2⟩, ⟨8887, 37060, 0, 2⟩, ⟨8893, 37123, 0, 2⟩, ⟨8923, 37359, 0, 2⟩, ⟨8929, 37293, 0, 2⟩, ⟨8933, 37178, 0, 2⟩, ⟨8941, 37150, 0, 2⟩, ⟨8951, 37261, 0, 2⟩] (by decide +kernel)

private theorem block_70 : BlockSpec 70 :=
  blockSpec_of_check 70 10 [⟨8963, 37413, 0, 2⟩, ⟨8969, 37759, 0, 2⟩, ⟨8971, 37289, 0, 2⟩, ⟨8999, 37405, 0, 2⟩, ⟨9001, 37476, 0, 2⟩, ⟨9007, 37534, 0, 2⟩, ⟨9011, 37821, 0, 2⟩, ⟨9013, 37836, 0, 2⟩, ⟨9029, 37613, 0, 2⟩, ⟨9041, 37769, 0, 2⟩, ⟨9043, 37767, 0, 2⟩, ⟨9049, 37692, 0, 2⟩, ⟨9059, 37631, 0, 2⟩, ⟨9067, 37702, 0, 2⟩] (by decide +kernel)

private theorem block_71 : BlockSpec 71 :=
  blockSpec_of_check 71 11 [⟨9091, 38043, 0, 2⟩, ⟨9103, 37873, 0, 2⟩, ⟨9109, 37834, 0, 2⟩, ⟨9127, 38096, 0, 2⟩, ⟨9133, 38228, 0, 2⟩, ⟨9137, 38328, 0, 2⟩, ⟨9151, 38126, 0, 2⟩, ⟨9157, 38358, 0, 2⟩, ⟨9161, 38277, 0, 2⟩, ⟨9173, 38480, 0, 2⟩, ⟨9181, 38254, 0, 2⟩, ⟨9187, 38346, 0, 2⟩, ⟨9199, 76930, 1, 2⟩, ⟨9203, 38259, 0, 2⟩, ⟨9209, 76769, 1, 2⟩] (by decide +kernel)

private theorem block_72 : BlockSpec 72 :=
  blockSpec_of_check 72 11 [⟨9221, 38514, 0, 2⟩, ⟨9227, 38378, 0, 2⟩, ⟨9239, 38632, 0, 2⟩, ⟨9241, 38443, 0, 2⟩, ⟨9257, 38634, 0, 2⟩, ⟨9277, 38828, 0, 2⟩, ⟨9281, 38825, 0, 2⟩, ⟨9283, 38745, 0, 2⟩, ⟨9293, 38628, 0, 2⟩, ⟨9311, 38769, 0, 2⟩, ⟨9319, 38884, 0, 2⟩, ⟨9323, 39137, 0, 2⟩, ⟨9337, 38964, 0, 2⟩, ⟨9341, 38937, 0, 2⟩, ⟨9343, 39012, 0, 2⟩] (by decide +kernel)

private theorem block_73 : BlockSpec 73 :=
  blockSpec_of_check 73 11 [⟨9349, 38985, 0, 2⟩, ⟨9371, 38977, 0, 2⟩, ⟨9377, 38753, 0, 2⟩, ⟨9391, 39288, 0, 2⟩, ⟨9397, 39243, 0, 2⟩, ⟨9403, 39320, 0, 2⟩, ⟨9413, 39351, 0, 2⟩, ⟨9419, 39224, 0, 2⟩, ⟨9421, 39114, 0, 2⟩, ⟨9431, 39353, 0, 2⟩, ⟨9433, 39258, 0, 2⟩, ⟨9437, 39286, 0, 2⟩, ⟨9439, 39348, 0, 2⟩, ⟨9461, 39507, 0, 2⟩, ⟨9463, 39416, 0, 2⟩, ⟨9467, 39592, 0, 2⟩] (by decide +kernel)

private theorem block_74 : BlockSpec 74 :=
  blockSpec_of_check 74 11 [⟨9473, 39619, 0, 2⟩, ⟨9479, 39483, 0, 2⟩, ⟨9491, 39658, 0, 2⟩, ⟨9497, 39373, 0, 2⟩, ⟨9511, 39491, 0, 2⟩, ⟨9521, 39675, 0, 2⟩, ⟨9533, 39834, 0, 2⟩, ⟨9539, 39946, 0, 2⟩, ⟨9547, 39723, 0, 2⟩, ⟨9551, 39754, 0, 2⟩, ⟨9587, 39924, 0, 2⟩] (by decide +kernel)

private theorem block_75 : BlockSpec 75 :=
  blockSpec_of_check 75 11 [⟨9601, 40083, 0, 2⟩, ⟨9613, 40075, 0, 2⟩, ⟨9619, 39852, 0, 2⟩, ⟨9623, 40053, 0, 2⟩, ⟨9629, 40241, 0, 2⟩, ⟨9631, 39925, 0, 2⟩, ⟨9643, 40161, 0, 2⟩, ⟨9649, 40373, 0, 2⟩, ⟨9661, 40444, 0, 2⟩, ⟨9677, 40391, 0, 2⟩, ⟨9679, 40289, 0, 2⟩, ⟨9689, 40457, 0, 2⟩, ⟨9697, 40562, 0, 2⟩, ⟨9719, 40716, 0, 2⟩, ⟨9721, 40428, 0, 2⟩] (by decide +kernel)

private theorem block_76 : BlockSpec 76 :=
  blockSpec_of_check 76 12 [⟨9733, 40512, 0, 2⟩, ⟨9739, 40400, 0, 2⟩, ⟨9743, 40501, 0, 2⟩, ⟨9749, 40731, 0, 2⟩, ⟨9767, 81350, 1, 2⟩, ⟨9769, 40955, 0, 2⟩, ⟨9781, 40627, 0, 2⟩, ⟨9787, 41157, 0, 2⟩, ⟨9791, 40697, 0, 2⟩, ⟨9803, 40844, 0, 2⟩, ⟨9811, 40859, 0, 2⟩, ⟨9817, 40929, 0, 2⟩, ⟨9829, 41011, 0, 2⟩, ⟨9833, 41065, 0, 2⟩, ⟨9839, 40888, 0, 2⟩, ⟨9851, 41040, 0, 2⟩] (by decide +kernel)

private theorem block_77 : BlockSpec 77 :=
  blockSpec_of_check 77 11 [⟨9857, 40958, 0, 2⟩, ⟨9859, 41358, 0, 2⟩, ⟨9871, 40986, 0, 2⟩, ⟨9883, 41222, 0, 2⟩, ⟨9887, 41249, 0, 2⟩, ⟨9901, 41310, 0, 2⟩, ⟨9907, 41349, 0, 2⟩, ⟨9923, 41361, 0, 2⟩, ⟨9929, 41611, 0, 2⟩, ⟨9931, 41622, 0, 2⟩, ⟨9941, 41476, 0, 2⟩, ⟨9949, 41648, 0, 2⟩, ⟨9967, 41692, 0, 2⟩, ⟨9973, 41775, 0, 2⟩] (by decide +kernel)

private theorem block_78 : BlockSpec 78 :=
  blockSpec_of_check 78 11 [⟨10007, 41818, 0, 2⟩, ⟨10009, 41996, 0, 2⟩, ⟨10037, 41867, 0, 2⟩, ⟨10039, 41942, 0, 2⟩, ⟨10061, 42136, 0, 2⟩, ⟨10067, 42143, 0, 2⟩, ⟨10069, 42076, 0, 2⟩, ⟨10079, 41884, 0, 2⟩, ⟨10091, 42407, 0, 2⟩, ⟨10093, 42184, 0, 2⟩, ⟨10099, 41832, 0, 2⟩, ⟨10103, 42301, 0, 2⟩, ⟨10111, 42128, 0, 2⟩] (by decide +kernel)

private theorem block_79 : BlockSpec 79 :=
  blockSpec_of_check 79 11 [⟨10133, 42330, 0, 2⟩, ⟨10139, 42219, 0, 2⟩, ⟨10141, 42249, 0, 2⟩, ⟨10151, 42289, 0, 2⟩, ⟨10159, 42555, 0, 2⟩, ⟨10163, 42302, 0, 2⟩, ⟨10169, 42335, 0, 2⟩, ⟨10177, 42366, 0, 2⟩, ⟨10181, 42553, 0, 2⟩, ⟨10193, 42672, 0, 2⟩, ⟨10211, 42727, 0, 2⟩, ⟨10223, 42540, 0, 2⟩] (by decide +kernel)

private theorem block_80 : BlockSpec 80 :=
  blockSpec_of_check 80 12 [⟨10243, 85420, 1, 2⟩, ⟨10247, 42773, 0, 2⟩, ⟨10253, 42616, 0, 2⟩, ⟨10259, 42915, 0, 2⟩, ⟨10267, 43063, 0, 2⟩, ⟨10271, 42819, 0, 2⟩, ⟨10273, 42830, 0, 2⟩, ⟨10289, 42865, 0, 2⟩, ⟨10301, 42690, 0, 2⟩, ⟨10303, 43292, 0, 2⟩, ⟨10313, 43002, 0, 2⟩, ⟨10321, 43092, 0, 2⟩, ⟨10331, 43211, 0, 2⟩, ⟨10333, 42998, 0, 2⟩, ⟨10337, 43244, 0, 2⟩, ⟨10343, 43665, 0, 2⟩, ⟨10357, 43220, 0, 2⟩] (by decide +kernel)

private theorem block_81 : BlockSpec 81 :=
  blockSpec_of_check 81 11 [⟨10369, 43228, 0, 2⟩, ⟨10391, 43416, 0, 2⟩, ⟨10399, 43287, 0, 2⟩, ⟨10427, 43652, 0, 2⟩, ⟨10429, 43537, 0, 2⟩, ⟨10433, 43439, 0, 2⟩, ⟨10453, 43478, 0, 2⟩, ⟨10457, 43637, 0, 2⟩, ⟨10459, 43722, 0, 2⟩, ⟨10463, 43837, 0, 2⟩, ⟨10477, 43954, 0, 2⟩, ⟨10487, 43869, 0, 2⟩] (by decide +kernel)

private theorem block_82 : BlockSpec 82 :=
  blockSpec_of_check 82 12 [⟨10499, 43751, 0, 2⟩, ⟨10501, 43973, 0, 2⟩, ⟨10513, 43920, 0, 2⟩, ⟨10529, 44013, 0, 2⟩, ⟨10531, 44032, 0, 2⟩, ⟨10559, 43988, 0, 2⟩, ⟨10567, 88078, 1, 2⟩, ⟨10589, 44010, 0, 2⟩, ⟨10597, 44274, 0, 2⟩, ⟨10601, 44315, 0, 2⟩, ⟨10607, 44423, 0, 2⟩, ⟨10613, 44344, 0, 2⟩] (by decide +kernel)

private theorem block_83 : BlockSpec 83 :=
  blockSpec_of_check 83 11 [⟨10627, 44539, 0, 2⟩, ⟨10631, 44342, 0, 2⟩, ⟨10639, 44414, 0, 2⟩, ⟨10651, 44469, 0, 2⟩, ⟨10657, 44351, 0, 2⟩, ⟨10663, 44397, 0, 2⟩, ⟨10667, 44541, 0, 2⟩, ⟨10687, 44600, 0, 2⟩, ⟨10691, 44647, 0, 2⟩, ⟨10709, 44596, 0, 2⟩, ⟨10711, 44868, 0, 2⟩, ⟨10723, 44695, 0, 2⟩, ⟨10729, 44599, 0, 2⟩, ⟨10733, 44938, 0, 2⟩, ⟨10739, 44914, 0, 2⟩] (by decide +kernel)

private theorem block_84 : BlockSpec 84 :=
  blockSpec_of_check 84 11 [⟨10753, 44828, 0, 2⟩, ⟨10771, 45036, 0, 2⟩, ⟨10781, 45161, 0, 2⟩, ⟨10789, 44906, 0, 2⟩, ⟨10799, 45282, 0, 2⟩, ⟨10831, 45041, 0, 2⟩, ⟨10837, 45076, 0, 2⟩, ⟨10847, 45046, 0, 2⟩, ⟨10853, 45023, 0, 2⟩, ⟨10859, 45306, 0, 2⟩, ⟨10861, 45337, 0, 2⟩, ⟨10867, 45530, 0, 2⟩] (by decide +kernel)

private theorem block_85 : BlockSpec 85 :=
  blockSpec_of_check 85 11 [⟨10883, 45555, 0, 2⟩, ⟨10889, 45556, 0, 2⟩, ⟨10891, 45417, 0, 2⟩, ⟨10903, 45158, 0, 2⟩, ⟨10909, 45696, 0, 2⟩, ⟨10937, 45505, 0, 2⟩, ⟨10939, 45681, 0, 2⟩, ⟨10949, 45534, 0, 2⟩, ⟨10957, 45748, 0, 2⟩, ⟨10973, 45499, 0, 2⟩, ⟨10979, 46271, 0, 2⟩, ⟨10987, 45694, 0, 2⟩, ⟨10993, 46102, 0, 2⟩, ⟨11003, 45915, 0, 2⟩] (by decide +kernel)

private theorem block_86 : BlockSpec 86 :=
  blockSpec_of_check 86 11 [⟨11027, 45988, 0, 2⟩, ⟨11047, 45948, 0, 2⟩, ⟨11057, 46052, 0, 2⟩, ⟨11059, 45969, 0, 2⟩, ⟨11069, 45985, 0, 2⟩, ⟨11071, 45781, 0, 2⟩, ⟨11083, 46219, 0, 2⟩, ⟨11087, 46091, 0, 2⟩, ⟨11093, 46117, 0, 2⟩, ⟨11113, 46501, 0, 2⟩, ⟨11117, 46395, 0, 2⟩, ⟨11119, 46589, 0, 2⟩, ⟨11131, 46426, 0, 2⟩] (by decide +kernel)

private theorem block_87 : BlockSpec 87 :=
  blockSpec_of_check 87 11 [⟨11149, 46454, 0, 2⟩, ⟨11159, 46742, 0, 2⟩, ⟨11161, 46578, 0, 2⟩, ⟨11171, 46424, 0, 2⟩, ⟨11173, 46774, 0, 2⟩, ⟨11177, 46374, 0, 2⟩, ⟨11197, 47045, 0, 2⟩, ⟨11213, 46990, 0, 2⟩, ⟨11239, 46789, 0, 2⟩, ⟨11243, 46697, 0, 2⟩, ⟨11251, 46881, 0, 2⟩, ⟨11257, 47246, 0, 2⟩, ⟨11261, 47318, 0, 2⟩] (by decide +kernel)

private theorem block_88 : BlockSpec 88 :=
  blockSpec_of_check 88 11 [⟨11273, 47038, 0, 2⟩, ⟨11279, 47348, 0, 2⟩, ⟨11287, 46707, 0, 2⟩, ⟨11299, 47364, 0, 2⟩, ⟨11311, 47383, 0, 2⟩, ⟨11317, 47104, 0, 2⟩, ⟨11321, 47455, 0, 2⟩, ⟨11329, 47343, 0, 2⟩, ⟨11351, 47009, 0, 2⟩, ⟨11353, 47098, 0, 2⟩, ⟨11369, 47611, 0, 2⟩, ⟨11383, 47459, 0, 2⟩] (by decide +kernel)

private theorem block_89 : BlockSpec 89 :=
  blockSpec_of_check 89 11 [⟨11393, 47618, 0, 2⟩, ⟨11399, 47583, 0, 2⟩, ⟨11411, 47689, 0, 2⟩, ⟨11423, 47782, 0, 2⟩, ⟨11437, 47932, 0, 2⟩, ⟨11443, 47840, 0, 2⟩, ⟨11447, 47798, 0, 2⟩, ⟨11467, 47751, 0, 2⟩, ⟨11471, 47747, 0, 2⟩, ⟨11483, 48217, 0, 2⟩, ⟨11489, 48134, 0, 2⟩, ⟨11491, 48059, 0, 2⟩, ⟨11497, 48078, 0, 2⟩, ⟨11503, 48183, 0, 2⟩, ⟨11519, 48053, 0, 2⟩] (by decide +kernel)

private theorem block_90 : BlockSpec 90 :=
  blockSpec_of_check 90 11 [⟨11527, 48736, 0, 2⟩, ⟨11549, 48473, 0, 2⟩, ⟨11551, 48016, 0, 2⟩, ⟨11579, 48226, 0, 2⟩, ⟨11587, 49012, 0, 2⟩, ⟨11593, 48448, 0, 2⟩, ⟨11597, 48452, 0, 2⟩, ⟨11617, 48547, 0, 2⟩, ⟨11621, 48481, 0, 2⟩, ⟨11633, 48369, 0, 2⟩] (by decide +kernel)

private theorem block_91 : BlockSpec 91 :=
  blockSpec_of_check 91 11 [⟨11657, 48788, 0, 2⟩, ⟨11677, 48612, 0, 2⟩, ⟨11681, 48805, 0, 2⟩, ⟨11689, 48889, 0, 2⟩, ⟨11699, 48926, 0, 2⟩, ⟨11701, 48793, 0, 2⟩, ⟨11717, 48715, 0, 2⟩, ⟨11719, 48963, 0, 2⟩, ⟨11731, 49205, 0, 2⟩, ⟨11743, 49326, 0, 2⟩] (by decide +kernel)

private theorem block_92 : BlockSpec 92 :=
  blockSpec_of_check 92 11 [⟨11777, 49452, 0, 2⟩, ⟨11779, 49278, 0, 2⟩, ⟨11783, 49352, 0, 2⟩, ⟨11789, 49212, 0, 2⟩, ⟨11801, 49026, 0, 2⟩, ⟨11807, 49152, 0, 2⟩, ⟨11813, 49028, 0, 2⟩, ⟨11821, 49171, 0, 2⟩, ⟨11827, 49478, 0, 2⟩, ⟨11831, 49649, 0, 2⟩, ⟨11833, 49704, 0, 2⟩, ⟨11839, 49377, 0, 2⟩, ⟨11863, 49895, 0, 2⟩, ⟨11867, 49590, 0, 2⟩, ⟨11887, 49588, 0, 2⟩, ⟨11897, 49506, 0, 2⟩, ⟨11903, 49778, 0, 2⟩] (by decide +kernel)

private theorem block_93 : BlockSpec 93 :=
  blockSpec_of_check 93 11 [⟨11909, 49728, 0, 2⟩, ⟨11923, 49779, 0, 2⟩, ⟨11927, 49780, 0, 2⟩, ⟨11933, 49863, 0, 2⟩, ⟨11939, 49835, 0, 2⟩, ⟨11941, 49868, 0, 2⟩, ⟨11953, 49769, 0, 2⟩, ⟨11959, 50041, 0, 2⟩, ⟨11969, 49948, 0, 2⟩, ⟨11971, 49811, 0, 2⟩, ⟨11981, 49746, 0, 2⟩, ⟨11987, 50377, 0, 2⟩, ⟨12007, 49994, 0, 2⟩, ⟨12011, 50113, 0, 2⟩] (by decide +kernel)

private theorem block_94 : BlockSpec 94 :=
  blockSpec_of_check 94 11 [⟨12037, 50114, 0, 2⟩, ⟨12041, 50232, 0, 2⟩, ⟨12043, 50095, 0, 2⟩, ⟨12049, 50306, 0, 2⟩, ⟨12071, 50547, 0, 2⟩, ⟨12073, 50414, 0, 2⟩, ⟨12097, 50347, 0, 2⟩, ⟨12101, 50321, 0, 2⟩, ⟨12107, 50523, 0, 2⟩, ⟨12109, 50659, 0, 2⟩, ⟨12113, 50487, 0, 2⟩, ⟨12119, 50713, 0, 2⟩, ⟨12143, 50856, 0, 2⟩, ⟨12149, 50562, 0, 2⟩, ⟨12157, 51222, 0, 2⟩] (by decide +kernel)

private theorem block_95 : BlockSpec 95 :=
  blockSpec_of_check 95 11 [⟨12161, 50882, 0, 2⟩, ⟨12163, 50890, 0, 2⟩, ⟨12197, 50812, 0, 2⟩, ⟨12203, 51235, 0, 2⟩, ⟨12211, 50959, 0, 2⟩, ⟨12227, 51004, 0, 2⟩, ⟨12239, 51247, 0, 2⟩, ⟨12241, 51297, 0, 2⟩, ⟨12251, 51367, 0, 2⟩, ⟨12253, 50994, 0, 2⟩, ⟨12263, 51352, 0, 2⟩, ⟨12269, 51168, 0, 2⟩, ⟨12277, 51380, 0, 2⟩, ⟨12281, 51382, 0, 2⟩] (by decide +kernel)

private theorem block_96 : BlockSpec 96 :=
  blockSpec_of_check 96 11 [⟨12289, 51263, 0, 2⟩, ⟨12301, 51332, 0, 2⟩, ⟨12323, 51140, 0, 2⟩, ⟨12329, 51253, 0, 2⟩, ⟨12343, 51507, 0, 2⟩, ⟨12347, 51230, 0, 2⟩, ⟨12373, 51577, 0, 2⟩, ⟨12377, 51744, 0, 2⟩, ⟨12379, 51652, 0, 2⟩, ⟨12391, 51415, 0, 2⟩, ⟨12401, 51969, 0, 2⟩, ⟨12409, 51684, 0, 2⟩, ⟨12413, 51709, 0, 2⟩] (by decide +kernel)

private theorem block_97 : BlockSpec 97 :=
  blockSpec_of_check 97 11 [⟨12421, 52160, 0, 2⟩, ⟨12433, 51791, 0, 2⟩, ⟨12437, 51843, 0, 2⟩, ⟨12451, 51856, 0, 2⟩, ⟨12457, 51970, 0, 2⟩, ⟨12473, 52137, 0, 2⟩, ⟨12479, 51997, 0, 2⟩, ⟨12487, 52112, 0, 2⟩, ⟨12491, 52412, 0, 2⟩, ⟨12497, 52239, 0, 2⟩, ⟨12503, 52296, 0, 2⟩, ⟨12511, 52251, 0, 2⟩, ⟨12517, 52269, 0, 2⟩, ⟨12527, 52244, 0, 2⟩, ⟨12539, 52509, 0, 2⟩, ⟨12541, 52577, 0, 2⟩] (by decide +kernel)

private theorem block_98 : BlockSpec 98 :=
  blockSpec_of_check 98 11 [⟨12547, 52120, 0, 2⟩, ⟨12553, 52371, 0, 2⟩, ⟨12569, 52643, 0, 2⟩, ⟨12577, 52658, 0, 2⟩, ⟨12583, 52515, 0, 2⟩, ⟨12589, 52529, 0, 2⟩, ⟨12601, 52303, 0, 2⟩, ⟨12611, 52543, 0, 2⟩, ⟨12613, 52552, 0, 2⟩, ⟨12619, 52517, 0, 2⟩, ⟨12637, 52653, 0, 2⟩, ⟨12641, 52880, 0, 2⟩, ⟨12647, 52862, 0, 2⟩, ⟨12653, 52847, 0, 2⟩, ⟨12659, 52856, 0, 2⟩, ⟨12671, 52867, 0, 2⟩] (by decide +kernel)

private theorem block_99 : BlockSpec 99 :=
  blockSpec_of_check 99 11 [⟨12689, 52917, 0, 2⟩, ⟨12697, 53184, 0, 2⟩, ⟨12703, 52811, 0, 2⟩, ⟨12713, 53175, 0, 2⟩, ⟨12721, 53150, 0, 2⟩, ⟨12739, 53347, 0, 2⟩, ⟨12743, 53331, 0, 2⟩, ⟨12757, 53213, 0, 2⟩, ⟨12763, 53692, 0, 2⟩, ⟨12781, 53482, 0, 2⟩, ⟨12791, 53305, 0, 2⟩, ⟨12799, 53614, 0, 2⟩] (by decide +kernel)

private theorem block_100 : BlockSpec 100 :=
  blockSpec_of_check 100 11 [⟨12809, 53497, 0, 2⟩, ⟨12821, 53698, 0, 2⟩, ⟨12823, 53386, 0, 2⟩, ⟨12829, 53593, 0, 2⟩, ⟨12841, 53993, 0, 2⟩, ⟨12853, 53498, 0, 2⟩, ⟨12889, 53839, 0, 2⟩, ⟨12893, 53996, 0, 2⟩, ⟨12899, 53800, 0, 2⟩, ⟨12907, 53889, 0, 2⟩, ⟨12911, 53521, 0, 2⟩, ⟨12917, 53927, 0, 2⟩, ⟨12919, 54128, 0, 2⟩, ⟨12923, 54165, 0, 2⟩] (by decide +kernel)

private theorem block_101 : BlockSpec 101 :=
  blockSpec_of_check 101 12 [⟨12941, 53837, 0, 2⟩, ⟨12953, 54225, 0, 2⟩, ⟨12959, 54183, 0, 2⟩, ⟨12967, 54097, 0, 2⟩, ⟨12973, 108314, 1, 2⟩, ⟨12979, 54331, 0, 2⟩, ⟨12983, 53768, 0, 2⟩, ⟨13001, 54513, 0, 2⟩, ⟨13003, 54115, 0, 2⟩, ⟨13007, 54318, 0, 2⟩, ⟨13009, 54132, 0, 2⟩, ⟨13033, 54560, 0, 2⟩, ⟨13037, 54774, 0, 2⟩, ⟨13043, 54416, 0, 2⟩, ⟨13049, 54425, 0, 2⟩] (by decide +kernel)

private theorem block_102 : BlockSpec 102 :=
  blockSpec_of_check 102 11 [⟨13063, 54320, 0, 2⟩, ⟨13093, 54753, 0, 2⟩, ⟨13099, 54604, 0, 2⟩, ⟨13103, 54642, 0, 2⟩, ⟨13109, 54840, 0, 2⟩, ⟨13121, 55045, 0, 2⟩, ⟨13127, 54624, 0, 2⟩, ⟨13147, 54924, 0, 2⟩, ⟨13151, 54896, 0, 2⟩, ⟨13159, 54625, 0, 2⟩, ⟨13163, 55159, 0, 2⟩, ⟨13171, 55357, 0, 2⟩, ⟨13177, 55050, 0, 2⟩, ⟨13183, 55061, 0, 2⟩] (by decide +kernel)

private theorem block_103 : BlockSpec 103 :=
  blockSpec_of_check 103 11 [⟨13187, 55262, 0, 2⟩, ⟨13217, 55261, 0, 2⟩, ⟨13219, 55345, 0, 2⟩, ⟨13229, 54973, 0, 2⟩, ⟨13241, 55315, 0, 2⟩, ⟨13249, 55266, 0, 2⟩, ⟨13259, 55418, 0, 2⟩, ⟨13267, 55353, 0, 2⟩, ⟨13291, 55764, 0, 2⟩, ⟨13297, 55511, 0, 2⟩, ⟨13309, 55816, 0, 2⟩] (by decide +kernel)

private theorem block_104 : BlockSpec 104 :=
  blockSpec_of_check 104 11 [⟨13313, 55533, 0, 2⟩, ⟨13327, 55510, 0, 2⟩, ⟨13331, 55724, 0, 2⟩, ⟨13337, 56064, 0, 2⟩, ⟨13339, 55680, 0, 2⟩, ⟨13367, 55609, 0, 2⟩, ⟨13381, 55912, 0, 2⟩, ⟨13397, 55965, 0, 2⟩, ⟨13399, 56153, 0, 2⟩, ⟨13411, 55509, 0, 2⟩, ⟨13417, 56051, 0, 2⟩, ⟨13421, 56073, 0, 2⟩] (by decide +kernel)

private theorem block_105 : BlockSpec 105 :=
  blockSpec_of_check 105 12 [⟨13441, 112112, 1, 2⟩, ⟨13451, 55870, 0, 2⟩, ⟨13457, 56076, 0, 2⟩, ⟨13463, 56802, 0, 2⟩, ⟨13469, 56102, 0, 2⟩, ⟨13477, 56331, 0, 2⟩, ⟨13487, 56337, 0, 2⟩, ⟨13499, 56305, 0, 2⟩, ⟨13513, 56383, 0, 2⟩, ⟨13523, 56484, 0, 2⟩, ⟨13537, 56833, 0, 2⟩, ⟨13553, 56544, 0, 2⟩, ⟨13567, 56524, 0, 2⟩] (by decide +kernel)

private theorem block_106 : BlockSpec 106 :=
  blockSpec_of_check 106 11 [⟨13577, 56860, 0, 2⟩, ⟨13591, 56720, 0, 2⟩, ⟨13597, 56956, 0, 2⟩, ⟨13613, 56871, 0, 2⟩, ⟨13619, 56908, 0, 2⟩, ⟨13627, 56837, 0, 2⟩, ⟨13633, 57069, 0, 2⟩, ⟨13649, 56878, 0, 2⟩, ⟨13669, 56866, 0, 2⟩, ⟨13679, 57092, 0, 2⟩, ⟨13681, 57078, 0, 2⟩, ⟨13687, 56865, 0, 2⟩, ⟨13691, 57441, 0, 2⟩, ⟨13693, 57152, 0, 2⟩] (by decide +kernel)

private theorem block_107 : BlockSpec 107 :=
  blockSpec_of_check 107 11 [⟨13697, 57246, 0, 2⟩, ⟨13709, 57202, 0, 2⟩, ⟨13711, 57196, 0, 2⟩, ⟨13721, 57131, 0, 2⟩, ⟨13723, 57311, 0, 2⟩, ⟨13729, 57081, 0, 2⟩, ⟨13751, 57473, 0, 2⟩, ⟨13757, 57396, 0, 2⟩, ⟨13759, 57667, 0, 2⟩, ⟨13763, 57617, 0, 2⟩, ⟨13781, 57461, 0, 2⟩, ⟨13789, 57339, 0, 2⟩, ⟨13799, 57524, 0, 2⟩, ⟨13807, 57490, 0, 2⟩] (by decide +kernel)

private theorem block_108 : BlockSpec 108 :=
  blockSpec_of_check 108 11 [⟨13829, 57548, 0, 2⟩, ⟨13831, 57982, 0, 2⟩, ⟨13841, 57810, 0, 2⟩, ⟨13859, 57878, 0, 2⟩, ⟨13873, 57855, 0, 2⟩, ⟨13877, 58064, 0, 2⟩, ⟨13879, 57816, 0, 2⟩, ⟨13883, 58125, 0, 2⟩, ⟨13901, 58183, 0, 2⟩, ⟨13903, 57970, 0, 2⟩, ⟨13907, 57990, 0, 2⟩, ⟨13913, 57980, 0, 2⟩, ⟨13921, 58208, 0, 2⟩, ⟨13931, 58089, 0, 2⟩, ⟨13933, 58154, 0, 2⟩] (by decide +kernel)

private theorem block_109 : BlockSpec 109 :=
  blockSpec_of_check 109 11 [⟨13963, 58422, 0, 2⟩, ⟨13967, 58451, 0, 2⟩, ⟨13997, 58749, 0, 2⟩, ⟨13999, 58557, 0, 2⟩, ⟨14009, 58635, 0, 2⟩, ⟨14011, 58512, 0, 2⟩, ⟨14029, 58388, 0, 2⟩, ⟨14033, 58897, 0, 2⟩, ⟨14051, 59126, 0, 2⟩, ⟨14057, 58819, 0, 2⟩, ⟨14071, 58607, 0, 2⟩] (by decide +kernel)

private theorem block_110 : BlockSpec 110 :=
  blockSpec_of_check 110 12 [⟨14081, 58715, 0, 2⟩, ⟨14083, 118024, 1, 2⟩, ⟨14087, 58901, 0, 2⟩, ⟨14107, 58940, 0, 2⟩, ⟨14143, 58779, 0, 2⟩, ⟨14149, 59218, 0, 2⟩, ⟨14153, 59206, 0, 2⟩, ⟨14159, 58887, 0, 2⟩, ⟨14173, 58989, 0, 2⟩, ⟨14177, 59273, 0, 2⟩, ⟨14197, 59217, 0, 2⟩, ⟨14207, 59303, 0, 2⟩] (by decide +kernel)

private theorem block_111 : BlockSpec 111 :=
  blockSpec_of_check 111 12 [⟨14221, 59366, 0, 2⟩, ⟨14243, 59490, 0, 2⟩, ⟨14249, 59492, 0, 2⟩, ⟨14251, 118910, 1, 2⟩, ⟨14281, 60033, 0, 2⟩, ⟨14293, 59711, 0, 2⟩, ⟨14303, 59626, 0, 2⟩, ⟨14321, 59928, 0, 2⟩, ⟨14323, 59802, 0, 2⟩, ⟨14327, 59865, 0, 2⟩] (by decide +kernel)

private theorem block_112 : BlockSpec 112 :=
  blockSpec_of_check 112 12 [⟨14341, 60102, 0, 2⟩, ⟨14347, 59868, 0, 2⟩, ⟨14369, 60236, 0, 2⟩, ⟨14387, 60123, 0, 2⟩, ⟨14389, 60144, 0, 2⟩, ⟨14401, 60244, 0, 2⟩, ⟨14407, 59757, 0, 2⟩, ⟨14411, 59837, 0, 2⟩, ⟨14419, 60264, 0, 2⟩, ⟨14423, 60122, 0, 2⟩, ⟨14431, 60380, 0, 2⟩, ⟨14437, 60040, 0, 2⟩, ⟨14447, 60517, 0, 2⟩, ⟨14449, 120743, 1, 2⟩, ⟨14461, 60303, 0, 2⟩] (by decide +kernel)

private theorem block_113 : BlockSpec 113 :=
  blockSpec_of_check 113 11 [⟨14479, 60455, 0, 2⟩, ⟨14489, 60736, 0, 2⟩, ⟨14503, 60338, 0, 2⟩, ⟨14519, 60212, 0, 2⟩, ⟨14533, 60410, 0, 2⟩, ⟨14537, 60781, 0, 2⟩, ⟨14543, 60822, 0, 2⟩, ⟨14549, 60774, 0, 2⟩, ⟨14551, 60520, 0, 2⟩, ⟨14557, 60538, 0, 2⟩, ⟨14561, 60811, 0, 2⟩, ⟨14563, 60817, 0, 2⟩, ⟨14591, 60880, 0, 2⟩] (by decide +kernel)

private theorem block_114 : BlockSpec 114 :=
  blockSpec_of_check 114 11 [⟨14593, 61235, 0, 2⟩, ⟨14621, 60872, 0, 2⟩, ⟨14627, 61108, 0, 2⟩, ⟨14629, 61099, 0, 2⟩, ⟨14633, 60943, 0, 2⟩, ⟨14639, 61550, 0, 2⟩, ⟨14653, 61042, 0, 2⟩, ⟨14657, 61195, 0, 2⟩, ⟨14669, 60970, 0, 2⟩, ⟨14683, 61272, 0, 2⟩, ⟨14699, 61265, 0, 2⟩, ⟨14713, 61417, 0, 2⟩, ⟨14717, 61591, 0, 2⟩] (by decide +kernel)

private theorem block_115 : BlockSpec 115 :=
  blockSpec_of_check 115 11 [⟨14723, 61605, 0, 2⟩, ⟨14731, 61635, 0, 2⟩, ⟨14737, 61491, 0, 2⟩, ⟨14741, 61593, 0, 2⟩, ⟨14747, 61456, 0, 2⟩, ⟨14753, 61549, 0, 2⟩, ⟨14759, 61851, 0, 2⟩, ⟨14767, 61753, 0, 2⟩, ⟨14771, 61695, 0, 2⟩, ⟨14779, 61856, 0, 2⟩, ⟨14783, 61670, 0, 2⟩, ⟨14797, 62009, 0, 2⟩, ⟨14813, 61740, 0, 2⟩, ⟨14821, 61876, 0, 2⟩, ⟨14827, 61966, 0, 2⟩, ⟨14831, 62176, 0, 2⟩, ⟨14843, 62011, 0, 2⟩] (by decide +kernel)

private theorem block_116 : BlockSpec 116 :=
  blockSpec_of_check 116 11 [⟨14851, 62039, 0, 2⟩, ⟨14867, 62122, 0, 2⟩, ⟨14869, 62181, 0, 2⟩, ⟨14879, 62016, 0, 2⟩, ⟨14887, 62109, 0, 2⟩, ⟨14891, 62300, 0, 2⟩, ⟨14897, 62148, 0, 2⟩, ⟨14923, 62214, 0, 2⟩, ⟨14929, 62303, 0, 2⟩, ⟨14939, 62345, 0, 2⟩, ⟨14947, 62241, 0, 2⟩, ⟨14951, 62224, 0, 2⟩, ⟨14957, 62550, 0, 2⟩, ⟨14969, 62828, 0, 2⟩] (by decide +kernel)

private theorem block_117 : BlockSpec 117 :=
  blockSpec_of_check 117 11 [⟨14983, 62320, 0, 2⟩, ⟨15013, 62834, 0, 2⟩, ⟨15017, 63022, 0, 2⟩, ⟨15031, 62797, 0, 2⟩, ⟨15053, 62845, 0, 2⟩, ⟨15061, 63066, 0, 2⟩, ⟨15073, 62939, 0, 2⟩, ⟨15077, 62920, 0, 2⟩, ⟨15083, 62745, 0, 2⟩, ⟨15091, 63003, 0, 2⟩, ⟨15101, 63326, 0, 2⟩] (by decide +kernel)

private theorem block_118 : BlockSpec 118 :=
  blockSpec_of_check 118 11 [⟨15107, 62777, 0, 2⟩, ⟨15121, 63181, 0, 2⟩, ⟨15131, 63152, 0, 2⟩, ⟨15137, 63134, 0, 2⟩, ⟨15139, 63223, 0, 2⟩, ⟨15149, 63188, 0, 2⟩, ⟨15161, 63426, 0, 2⟩, ⟨15173, 63316, 0, 2⟩, ⟨15187, 63377, 0, 2⟩, ⟨15193, 63187, 0, 2⟩, ⟨15199, 63876, 0, 2⟩, ⟨15217, 63589, 0, 2⟩, ⟨15227, 63676, 0, 2⟩] (by decide +kernel)

private theorem block_119 : BlockSpec 119 :=
  blockSpec_of_check 119 12 [⟨15233, 63746, 0, 2⟩, ⟨15241, 63634, 0, 2⟩, ⟨15259, 63637, 0, 2⟩, ⟨15263, 63803, 0, 2⟩, ⟨15269, 63960, 0, 2⟩, ⟨15271, 63902, 0, 2⟩, ⟨15277, 63852, 0, 2⟩, ⟨15287, 64147, 0, 2⟩, ⟨15289, 63805, 0, 2⟩, ⟨15299, 127560, 1, 2⟩, ⟨15307, 63781, 0, 2⟩, ⟨15313, 63947, 0, 2⟩, ⟨15319, 64123, 0, 2⟩, ⟨15329, 64115, 0, 2⟩, ⟨15331, 64067, 0, 2⟩, ⟨15349, 64257, 0, 2⟩, ⟨15359, 64264, 0, 2⟩] (by decide +kernel)

private theorem block_120 : BlockSpec 120 :=
  blockSpec_of_check 120 11 [⟨15361, 64177, 0, 2⟩, ⟨15373, 64318, 0, 2⟩, ⟨15377, 64192, 0, 2⟩, ⟨15383, 64471, 0, 2⟩, ⟨15391, 64212, 0, 2⟩, ⟨15401, 64343, 0, 2⟩, ⟨15413, 64333, 0, 2⟩, ⟨15427, 64344, 0, 2⟩, ⟨15439, 64501, 0, 2⟩, ⟨15443, 64105, 0, 2⟩, ⟨15451, 64627, 0, 2⟩, ⟨15461, 64476, 0, 2⟩, ⟨15467, 64225, 0, 2⟩, ⟨15473, 64631, 0, 2⟩] (by decide +kernel)

private theorem block_121 : BlockSpec 121 :=
  blockSpec_of_check 121 11 [⟨15493, 64598, 0, 2⟩, ⟨15497, 64492, 0, 2⟩, ⟨15511, 64743, 0, 2⟩, ⟨15527, 65004, 0, 2⟩, ⟨15541, 64958, 0, 2⟩, ⟨15551, 64786, 0, 2⟩, ⟨15559, 64750, 0, 2⟩, ⟨15569, 64894, 0, 2⟩, ⟨15581, 65201, 0, 2⟩, ⟨15583, 65189, 0, 2⟩, ⟨15601, 65443, 0, 2⟩, ⟨15607, 64835, 0, 2⟩] (by decide +kernel)

private theorem block_122 : BlockSpec 122 :=
  blockSpec_of_check 122 11 [⟨15619, 65446, 0, 2⟩, ⟨15629, 65366, 0, 2⟩, ⟨15641, 65457, 0, 2⟩, ⟨15643, 65175, 0, 2⟩, ⟨15647, 65413, 0, 2⟩, ⟨15649, 65302, 0, 2⟩, ⟨15661, 65249, 0, 2⟩, ⟨15667, 65260, 0, 2⟩, ⟨15671, 65649, 0, 2⟩, ⟨15679, 65543, 0, 2⟩, ⟨15683, 65385, 0, 2⟩, ⟨15727, 65981, 0, 2⟩, ⟨15731, 65861, 0, 2⟩, ⟨15733, 65504, 0, 2⟩, ⟨15737, 65357, 0, 2⟩, ⟨15739, 65505, 0, 2⟩] (by decide +kernel)

private theorem block_123 : BlockSpec 123 :=
  blockSpec_of_check 123 11 [⟨15749, 66052, 0, 2⟩, ⟨15761, 65784, 0, 2⟩, ⟨15767, 66159, 0, 2⟩, ⟨15773, 65544, 0, 2⟩, ⟨15787, 66073, 0, 2⟩, ⟨15791, 66368, 0, 2⟩, ⟨15797, 65980, 0, 2⟩, ⟨15803, 65849, 0, 2⟩, ⟨15809, 66152, 0, 2⟩, ⟨15817, 66164, 0, 2⟩, ⟨15823, 66222, 0, 2⟩, ⟨15859, 66098, 0, 2⟩] (by decide +kernel)

private theorem block_124 : BlockSpec 124 :=
  blockSpec_of_check 124 11 [⟨15877, 66371, 0, 2⟩, ⟨15881, 66228, 0, 2⟩, ⟨15887, 66517, 0, 2⟩, ⟨15889, 66377, 0, 2⟩, ⟨15901, 66281, 0, 2⟩, ⟨15907, 66015, 0, 2⟩, ⟨15913, 67338, 0, 2⟩, ⟨15919, 66427, 0, 2⟩, ⟨15923, 66523, 0, 2⟩, ⟨15937, 66703, 0, 2⟩, ⟨15959, 66575, 0, 2⟩, ⟨15971, 66860, 0, 2⟩, ⟨15973, 66804, 0, 2⟩, ⟨15991, 66973, 0, 2⟩] (by decide +kernel)

private theorem block_125 : BlockSpec 125 :=
  blockSpec_of_check 125 11 [⟨16001, 66876, 0, 2⟩, ⟨16007, 66605, 0, 2⟩, ⟨16033, 67122, 0, 2⟩, ⟨16057, 67061, 0, 2⟩, ⟨16061, 67273, 0, 2⟩, ⟨16063, 66801, 0, 2⟩, ⟨16067, 66934, 0, 2⟩, ⟨16069, 67191, 0, 2⟩, ⟨16073, 67095, 0, 2⟩, ⟨16087, 67127, 0, 2⟩, ⟨16091, 67001, 0, 2⟩, ⟨16097, 67235, 0, 2⟩, ⟨16103, 67360, 0, 2⟩, ⟨16111, 67047, 0, 2⟩, ⟨16127, 67301, 0, 2⟩] (by decide +kernel)

private theorem block_126 : BlockSpec 126 :=
  blockSpec_of_check 126 11 [⟨16139, 67522, 0, 2⟩, ⟨16141, 67376, 0, 2⟩, ⟨16183, 67503, 0, 2⟩, ⟨16187, 67574, 0, 2⟩, ⟨16189, 67687, 0, 2⟩, ⟨16193, 67525, 0, 2⟩, ⟨16217, 67694, 0, 2⟩, ⟨16223, 67848, 0, 2⟩, ⟨16229, 67688, 0, 2⟩, ⟨16231, 67731, 0, 2⟩, ⟨16249, 67859, 0, 2⟩, ⟨16253, 67723, 0, 2⟩] (by decide +kernel)

private theorem block_127 : BlockSpec 127 :=
  blockSpec_of_check 127 11 [⟨16267, 67978, 0, 2⟩, ⟨16273, 68035, 0, 2⟩, ⟨16301, 67787, 0, 2⟩, ⟨16319, 68275, 0, 2⟩, ⟨16333, 68076, 0, 2⟩, ⟨16339, 68154, 0, 2⟩, ⟨16349, 68151, 0, 2⟩, ⟨16361, 68224, 0, 2⟩, ⟨16363, 68498, 0, 2⟩, ⟨16369, 68485, 0, 2⟩, ⟨16381, 68317, 0, 2⟩] (by decide +kernel)

private theorem block_128 : BlockSpec 128 :=
  blockSpec_of_check 128 11 [⟨16411, 68468, 0, 2⟩, ⟨16417, 68616, 0, 2⟩, ⟨16421, 68467, 0, 2⟩, ⟨16427, 68769, 0, 2⟩, ⟨16433, 68666, 0, 2⟩, ⟨16447, 68700, 0, 2⟩, ⟨16451, 68709, 0, 2⟩, ⟨16453, 68822, 0, 2⟩, ⟨16477, 69039, 0, 2⟩, ⟨16481, 68524, 0, 2⟩, ⟨16487, 68837, 0, 2⟩, ⟨16493, 69000, 0, 2⟩] (by decide +kernel)

private theorem block_129 : BlockSpec 129 :=
  blockSpec_of_check 129 11 [⟨16519, 69099, 0, 2⟩, ⟨16529, 69075, 0, 2⟩, ⟨16547, 68944, 0, 2⟩, ⟨16553, 69041, 0, 2⟩, ⟨16561, 68943, 0, 2⟩, ⟨16567, 69356, 0, 2⟩, ⟨16573, 69326, 0, 2⟩, ⟨16603, 69298, 0, 2⟩, ⟨16607, 69331, 0, 2⟩, ⟨16619, 69376, 0, 2⟩, ⟨16631, 69393, 0, 2⟩, ⟨16633, 69343, 0, 2⟩] (by decide +kernel)

private theorem block_130 : BlockSpec 130 :=
  blockSpec_of_check 130 11 [⟨16649, 69545, 0, 2⟩, ⟨16651, 69607, 0, 2⟩, ⟨16657, 69447, 0, 2⟩, ⟨16661, 69965, 0, 2⟩, ⟨16673, 69556, 0, 2⟩, ⟨16691, 70026, 0, 2⟩, ⟨16693, 69869, 0, 2⟩, ⟨16699, 69795, 0, 2⟩, ⟨16703, 69977, 0, 2⟩, ⟨16729, 70203, 0, 2⟩, ⟨16741, 70091, 0, 2⟩, ⟨16747, 69863, 0, 2⟩, ⟨16759, 69888, 0, 2⟩, ⟨16763, 69675, 0, 2⟩] (by decide +kernel)

private theorem block_131 : BlockSpec 131 :=
  blockSpec_of_check 131 11 [⟨16787, 69985, 0, 2⟩, ⟨16811, 70466, 0, 2⟩, ⟨16823, 70783, 0, 2⟩, ⟨16829, 70183, 0, 2⟩, ⟨16831, 70495, 0, 2⟩, ⟨16843, 70471, 0, 2⟩, ⟨16871, 70358, 0, 2⟩, ⟨16879, 70554, 0, 2⟩, ⟨16883, 70443, 0, 2⟩, ⟨16889, 70229, 0, 2⟩] (by decide +kernel)

private theorem block_132 : BlockSpec 132 :=
  blockSpec_of_check 132 11 [⟨16901, 70672, 0, 2⟩, ⟨16903, 70634, 0, 2⟩, ⟨16921, 70679, 0, 2⟩, ⟨16927, 70621, 0, 2⟩, ⟨16931, 70745, 0, 2⟩, ⟨16937, 70633, 0, 2⟩, ⟨16943, 70663, 0, 2⟩, ⟨16963, 70836, 0, 2⟩, ⟨16979, 70885, 0, 2⟩, ⟨16981, 70759, 0, 2⟩, ⟨16987, 70960, 0, 2⟩, ⟨16993, 70888, 0, 2⟩, ⟨17011, 71090, 0, 2⟩, ⟨17021, 71058, 0, 2⟩] (by decide +kernel)

private theorem block_133 : BlockSpec 133 :=
  blockSpec_of_check 133 11 [⟨17027, 70914, 0, 2⟩, ⟨17029, 71103, 0, 2⟩, ⟨17033, 71136, 0, 2⟩, ⟨17041, 71152, 0, 2⟩, ⟨17047, 71087, 0, 2⟩, ⟨17053, 71582, 0, 2⟩, ⟨17077, 71448, 0, 2⟩, ⟨17093, 71542, 0, 2⟩, ⟨17099, 71306, 0, 2⟩, ⟨17107, 71495, 0, 2⟩, ⟨17117, 71224, 0, 2⟩, ⟨17123, 71487, 0, 2⟩, ⟨17137, 71484, 0, 2⟩] (by decide +kernel)

private theorem block_134 : BlockSpec 134 :=
  blockSpec_of_check 134 11 [⟨17159, 71481, 0, 2⟩, ⟨17167, 71677, 0, 2⟩, ⟨17183, 71340, 0, 2⟩, ⟨17189, 71742, 0, 2⟩, ⟨17191, 71374, 0, 2⟩, ⟨17203, 72230, 0, 2⟩, ⟨17207, 71587, 0, 2⟩, ⟨17209, 71825, 0, 2⟩, ⟨17231, 72204, 0, 2⟩, ⟨17239, 72085, 0, 2⟩, ⟨17257, 72354, 0, 2⟩] (by decide +kernel)

private theorem block_135 : BlockSpec 135 :=
  blockSpec_of_check 135 11 [⟨17291, 72194, 0, 2⟩, ⟨17293, 72192, 0, 2⟩, ⟨17299, 71679, 0, 2⟩, ⟨17317, 72365, 0, 2⟩, ⟨17321, 72413, 0, 2⟩, ⟨17327, 72241, 0, 2⟩, ⟨17333, 72036, 0, 2⟩, ⟨17341, 72226, 0, 2⟩, ⟨17351, 72193, 0, 2⟩, ⟨17359, 72588, 0, 2⟩, ⟨17377, 72890, 0, 2⟩, ⟨17383, 72467, 0, 2⟩, ⟨17387, 72606, 0, 2⟩, ⟨17389, 72525, 0, 2⟩, ⟨17393, 72659, 0, 2⟩, ⟨17401, 72989, 0, 2⟩] (by decide +kernel)

private theorem block_136 : BlockSpec 136 :=
  blockSpec_of_check 136 11 [⟨17417, 72809, 0, 2⟩, ⟨17419, 72868, 0, 2⟩, ⟨17431, 72843, 0, 2⟩, ⟨17443, 73119, 0, 2⟩, ⟨17449, 72683, 0, 2⟩, ⟨17467, 73008, 0, 2⟩, ⟨17471, 72720, 0, 2⟩, ⟨17477, 72682, 0, 2⟩, ⟨17483, 73146, 0, 2⟩, ⟨17489, 73109, 0, 2⟩, ⟨17491, 72915, 0, 2⟩, ⟨17497, 73178, 0, 2⟩, ⟨17509, 73315, 0, 2⟩, ⟨17519, 73355, 0, 2⟩] (by decide +kernel)

private theorem block_137 : BlockSpec 137 :=
  blockSpec_of_check 137 11 [⟨17539, 73046, 0, 2⟩, ⟨17551, 73124, 0, 2⟩, ⟨17569, 73372, 0, 2⟩, ⟨17573, 73439, 0, 2⟩, ⟨17579, 73541, 0, 2⟩, ⟨17581, 73254, 0, 2⟩, ⟨17597, 73471, 0, 2⟩, ⟨17599, 73503, 0, 2⟩, ⟨17609, 73790, 0, 2⟩, ⟨17623, 73802, 0, 2⟩, ⟨17627, 73559, 0, 2⟩, ⟨17657, 73903, 0, 2⟩, ⟨17659, 73743, 0, 2⟩] (by decide +kernel)

private theorem block_138 : BlockSpec 138 :=
  blockSpec_of_check 138 11 [⟨17669, 73846, 0, 2⟩, ⟨17681, 73569, 0, 2⟩, ⟨17683, 74129, 0, 2⟩, ⟨17707, 74372, 0, 2⟩, ⟨17713, 74097, 0, 2⟩, ⟨17729, 73961, 0, 2⟩, ⟨17737, 74084, 0, 2⟩, ⟨17747, 74052, 0, 2⟩, ⟨17749, 74322, 0, 2⟩, ⟨17761, 74091, 0, 2⟩, ⟨17783, 74610, 0, 2⟩, ⟨17789, 74522, 0, 2⟩, ⟨17791, 74809, 0, 2⟩] (by decide +kernel)

private theorem block_139 : BlockSpec 139 :=
  blockSpec_of_check 139 11 [⟨17807, 74361, 0, 2⟩, ⟨17827, 74563, 0, 2⟩, ⟨17837, 74378, 0, 2⟩, ⟨17839, 75030, 0, 2⟩, ⟨17851, 74353, 0, 2⟩, ⟨17863, 74604, 0, 2⟩, ⟨17881, 74774, 0, 2⟩, ⟨17891, 74898, 0, 2⟩, ⟨17903, 74996, 0, 2⟩, ⟨17909, 74892, 0, 2⟩, ⟨17911, 74811, 0, 2⟩] (by decide +kernel)

private theorem block_140 : BlockSpec 140 :=
  blockSpec_of_check 140 11 [⟨17921, 74709, 0, 2⟩, ⟨17923, 74936, 0, 2⟩, ⟨17929, 74667, 0, 2⟩, ⟨17939, 75009, 0, 2⟩, ⟨17957, 75034, 0, 2⟩, ⟨17959, 75345, 0, 2⟩, ⟨17971, 75481, 0, 2⟩, ⟨17977, 74967, 0, 2⟩, ⟨17981, 75048, 0, 2⟩, ⟨17987, 74784, 0, 2⟩, ⟨17989, 75272, 0, 2⟩, ⟨18013, 75250, 0, 2⟩, ⟨18041, 75219, 0, 2⟩, ⟨18043, 75470, 0, 2⟩, ⟨18047, 75652, 0, 2⟩] (by decide +kernel)

private theorem block_141 : BlockSpec 141 :=
  blockSpec_of_check 141 11 [⟨18049, 75596, 0, 2⟩, ⟨18059, 75910, 0, 2⟩, ⟨18061, 75460, 0, 2⟩, ⟨18077, 75430, 0, 2⟩, ⟨18089, 75590, 0, 2⟩, ⟨18097, 75605, 0, 2⟩, ⟨18119, 75909, 0, 2⟩, ⟨18121, 75478, 0, 2⟩, ⟨18127, 75547, 0, 2⟩, ⟨18131, 75579, 0, 2⟩, ⟨18133, 75569, 0, 2⟩, ⟨18143, 75876, 0, 2⟩, ⟨18149, 75999, 0, 2⟩, ⟨18169, 75975, 0, 2⟩] (by decide +kernel)

private theorem block_142 : BlockSpec 142 :=
  blockSpec_of_check 142 11 [⟨18181, 76231, 0, 2⟩, ⟨18191, 76068, 0, 2⟩, ⟨18199, 76359, 0, 2⟩, ⟨18211, 76221, 0, 2⟩, ⟨18217, 76414, 0, 2⟩, ⟨18223, 76447, 0, 2⟩, ⟨18229, 76167, 0, 2⟩, ⟨18233, 76170, 0, 2⟩, ⟨18251, 76782, 0, 2⟩, ⟨18253, 76351, 0, 2⟩, ⟨18257, 76238, 0, 2⟩, ⟨18269, 76708, 0, 2⟩, ⟨18287, 76237, 0, 2⟩, ⟨18289, 76144, 0, 2⟩, ⟨18301, 76292, 0, 2⟩] (by decide +kernel)

private theorem block_143 : BlockSpec 143 :=
  blockSpec_of_check 143 13 [⟨18307, 76372, 0, 2⟩, ⟨18311, 76928, 0, 2⟩, ⟨18313, 76546, 0, 2⟩, ⟨18329, 76449, 0, 2⟩, ⟨18341, 76638, 0, 2⟩, ⟨18353, 230823, 0, 3⟩, ⟨18367, 76995, 0, 2⟩, ⟨18371, 76789, 0, 2⟩, ⟨18379, 76788, 0, 2⟩, ⟨18397, 77092, 0, 2⟩, ⟨18401, 76743, 0, 2⟩, ⟨18413, 77492, 0, 2⟩, ⟨18427, 77242, 0, 2⟩] (by decide +kernel)

private theorem block_144 : BlockSpec 144 :=
  blockSpec_of_check 144 12 [⟨18433, 77124, 0, 2⟩, ⟨18439, 76973, 0, 2⟩, ⟨18443, 77165, 0, 2⟩, ⟨18451, 77415, 0, 2⟩, ⟨18457, 76950, 0, 2⟩, ⟨18461, 77259, 0, 2⟩, ⟨18481, 77944, 0, 2⟩, ⟨18493, 77114, 0, 2⟩, ⟨18503, 77309, 0, 2⟩, ⟨18517, 77227, 0, 2⟩, ⟨18521, 77310, 0, 2⟩, ⟨18523, 77544, 0, 2⟩, ⟨18539, 77353, 0, 2⟩, ⟨18541, 77485, 0, 2⟩, ⟨18553, 77390, 0, 2⟩] (by decide +kernel)

private theorem block_145 : BlockSpec 145 :=
  blockSpec_of_check 145 12 [⟨18583, 77391, 0, 2⟩, ⟨18587, 77591, 0, 2⟩, ⟨18593, 77529, 0, 2⟩, ⟨18617, 77939, 0, 2⟩, ⟨18637, 77620, 0, 2⟩, ⟨18661, 77868, 0, 2⟩, ⟨18671, 78101, 0, 2⟩, ⟨18679, 78077, 0, 2⟩] (by decide +kernel)

private theorem block_146 : BlockSpec 146 :=
  blockSpec_of_check 146 12 [⟨18691, 78200, 0, 2⟩, ⟨18701, 77990, 0, 2⟩, ⟨18713, 78362, 0, 2⟩, ⟨18719, 78464, 0, 2⟩, ⟨18731, 78106, 0, 2⟩, ⟨18743, 78638, 0, 2⟩, ⟨18749, 78308, 0, 2⟩, ⟨18757, 78328, 0, 2⟩, ⟨18773, 78180, 0, 2⟩, ⟨18787, 78548, 0, 2⟩, ⟨18793, 78777, 0, 2⟩, ⟨18797, 78539, 0, 2⟩, ⟨18803, 78541, 0, 2⟩] (by decide +kernel)

private theorem block_147 : BlockSpec 147 :=
  blockSpec_of_check 147 12 [⟨18839, 79078, 0, 2⟩, ⟨18859, 78595, 0, 2⟩, ⟨18869, 79278, 0, 2⟩, ⟨18899, 78708, 0, 2⟩, ⟨18911, 78843, 0, 2⟩, ⟨18913, 79421, 0, 2⟩, ⟨18917, 78950, 0, 2⟩, ⟨18919, 79392, 0, 2⟩] (by decide +kernel)

private theorem block_148 : BlockSpec 148 :=
  blockSpec_of_check 148 13 [⟨18947, 79321, 0, 2⟩, ⟨18959, 79130, 0, 2⟩, ⟨18973, 78983, 0, 2⟩, ⟨18979, 79474, 0, 2⟩, ⟨19001, 79254, 0, 2⟩, ⟨19009, 79764, 0, 2⟩, ⟨19013, 79602, 0, 2⟩, ⟨19031, 79805, 0, 2⟩, ⟨19037, 159003, 1, 2⟩, ⟨19051, 79738, 0, 2⟩, ⟨19069, 79613, 0, 2⟩] (by decide +kernel)

private theorem block_149 : BlockSpec 149 :=
  blockSpec_of_check 149 12 [⟨19073, 79329, 0, 2⟩, ⟨19079, 79607, 0, 2⟩, ⟨19081, 79619, 0, 2⟩, ⟨19087, 79852, 0, 2⟩, ⟨19121, 79953, 0, 2⟩, ⟨19139, 80011, 0, 2⟩, ⟨19141, 79923, 0, 2⟩, ⟨19157, 79803, 0, 2⟩, ⟨19163, 79631, 0, 2⟩, ⟨19181, 80323, 0, 2⟩, ⟨19183, 80220, 0, 2⟩] (by decide +kernel)

private theorem block_150 : BlockSpec 150 :=
  blockSpec_of_check 150 13 [⟨19207, 80556, 0, 2⟩, ⟨19211, 80355, 0, 2⟩, ⟨19213, 79991, 0, 2⟩, ⟨19219, 80562, 0, 2⟩, ⟨19231, 80719, 0, 2⟩, ⟨19237, 80334, 0, 2⟩, ⟨19249, 161124, 1, 2⟩, ⟨19259, 80377, 0, 2⟩, ⟨19267, 80255, 0, 2⟩, ⟨19273, 80567, 0, 2⟩, ⟨19289, 80387, 0, 2⟩, ⟨19301, 81035, 0, 2⟩, ⟨19309, 81013, 0, 2⟩, ⟨19319, 80809, 0, 2⟩] (by decide +kernel)

private theorem block_151 : BlockSpec 151 :=
  blockSpec_of_check 151 13 [⟨19333, 80759, 0, 2⟩, ⟨19373, 80985, 0, 2⟩, ⟨19379, 162735, 1, 2⟩, ⟨19381, 80890, 0, 2⟩, ⟨19387, 81118, 0, 2⟩, ⟨19391, 81048, 0, 2⟩, ⟨19403, 81389, 0, 2⟩, ⟨19417, 81062, 0, 2⟩, ⟨19421, 81060, 0, 2⟩, ⟨19423, 81400, 0, 2⟩, ⟨19427, 81196, 0, 2⟩, ⟨19429, 81131, 0, 2⟩, ⟨19433, 81410, 0, 2⟩, ⟨19441, 81324, 0, 2⟩, ⟨19447, 81376, 0, 2⟩] (by decide +kernel)

private theorem block_152 : BlockSpec 152 :=
  blockSpec_of_check 152 12 [⟨19457, 81504, 0, 2⟩, ⟨19463, 81355, 0, 2⟩, ⟨19469, 81262, 0, 2⟩, ⟨19471, 81470, 0, 2⟩, ⟨19477, 81563, 0, 2⟩, ⟨19483, 81918, 0, 2⟩, ⟨19489, 81445, 0, 2⟩, ⟨19501, 81959, 0, 2⟩, ⟨19507, 81538, 0, 2⟩, ⟨19531, 81828, 0, 2⟩, ⟨19541, 81535, 0, 2⟩, ⟨19543, 81601, 0, 2⟩, ⟨19553, 82104, 0, 2⟩, ⟨19559, 81928, 0, 2⟩, ⟨19571, 81954, 0, 2⟩, ⟨19577, 81787, 0, 2⟩, ⟨19583, 81694, 0, 2⟩] (by decide +kernel)

private theorem block_153 : BlockSpec 153 :=
  blockSpec_of_check 153 12 [⟨19597, 82222, 0, 2⟩, ⟨19603, 81802, 0, 2⟩, ⟨19609, 82034, 0, 2⟩, ⟨19661, 82076, 0, 2⟩, ⟨19681, 82313, 0, 2⟩, ⟨19687, 81963, 0, 2⟩, ⟨19697, 82024, 0, 2⟩, ⟨19699, 82150, 0, 2⟩, ⟨19709, 82393, 0, 2⟩] (by decide +kernel)

private theorem block_154 : BlockSpec 154 :=
  blockSpec_of_check 154 12 [⟨19717, 82675, 0, 2⟩, ⟨19727, 82569, 0, 2⟩, ⟨19739, 82548, 0, 2⟩, ⟨19751, 82392, 0, 2⟩, ⟨19753, 82563, 0, 2⟩, ⟨19759, 82373, 0, 2⟩, ⟨19763, 82904, 0, 2⟩, ⟨19777, 82536, 0, 2⟩, ⟨19793, 82474, 0, 2⟩, ⟨19801, 82937, 0, 2⟩, ⟨19813, 83064, 0, 2⟩, ⟨19819, 83036, 0, 2⟩] (by decide +kernel)

private theorem block_155 : BlockSpec 155 :=
  blockSpec_of_check 155 12 [⟨19841, 83034, 0, 2⟩, ⟨19843, 82932, 0, 2⟩, ⟨19853, 82927, 0, 2⟩, ⟨19861, 83031, 0, 2⟩, ⟨19867, 82857, 0, 2⟩, ⟨19889, 83514, 0, 2⟩, ⟨19891, 83118, 0, 2⟩, ⟨19913, 83296, 0, 2⟩, ⟨19919, 83506, 0, 2⟩, ⟨19927, 83704, 0, 2⟩, ⟨19937, 83490, 0, 2⟩, ⟨19949, 83414, 0, 2⟩, ⟨19961, 83857, 0, 2⟩, ⟨19963, 83719, 0, 2⟩] (by decide +kernel)

private theorem block_156 : BlockSpec 156 :=
  blockSpec_of_check 156 13 [⟨19973, 83303, 0, 2⟩, ⟨19979, 83183, 0, 2⟩, ⟨19991, 83913, 0, 2⟩, ⟨19993, 83153, 0, 2⟩, ⟨19997, 167683, 1, 2⟩, ⟨20011, 83494, 0, 2⟩, ⟨20021, 83478, 0, 2⟩, ⟨20023, 83652, 0, 2⟩, ⟨20029, 83659, 0, 2⟩, ⟨20047, 83798, 0, 2⟩, ⟨20051, 84060, 0, 2⟩, ⟨20063, 83791, 0, 2⟩, ⟨20071, 83889, 0, 2⟩, ⟨20089, 83829, 0, 2⟩] (by decide +kernel)

private theorem block_157 : BlockSpec 157 :=
  blockSpec_of_check 157 12 [⟨20101, 84073, 0, 2⟩, ⟨20107, 83843, 0, 2⟩, ⟨20113, 84233, 0, 2⟩, ⟨20117, 84100, 0, 2⟩, ⟨20123, 84122, 0, 2⟩, ⟨20129, 83941, 0, 2⟩, ⟨20143, 84693, 0, 2⟩, ⟨20147, 84199, 0, 2⟩, ⟨20149, 83964, 0, 2⟩, ⟨20161, 84652, 0, 2⟩, ⟨20173, 84266, 0, 2⟩, ⟨20177, 84282, 0, 2⟩, ⟨20183, 84222, 0, 2⟩, ⟨20201, 84920, 0, 2⟩, ⟨20219, 84438, 0, 2⟩] (by decide +kernel)

private theorem block_158 : BlockSpec 158 :=
  blockSpec_of_check 158 12 [⟨20231, 84570, 0, 2⟩, ⟨20233, 84409, 0, 2⟩, ⟨20249, 84621, 0, 2⟩, ⟨20261, 84399, 0, 2⟩, ⟨20269, 84744, 0, 2⟩, ⟨20287, 84934, 0, 2⟩, ⟨20297, 85198, 0, 2⟩, ⟨20323, 84751, 0, 2⟩, ⟨20327, 84990, 0, 2⟩, ⟨20333, 84854, 0, 2⟩, ⟨20341, 84981, 0, 2⟩, ⟨20347, 84903, 0, 2⟩] (by decide +kernel)

private theorem block_159 : BlockSpec 159 :=
  blockSpec_of_check 159 12 [⟨20353, 85037, 0, 2⟩, ⟨20357, 84792, 0, 2⟩, ⟨20359, 85442, 0, 2⟩, ⟨20369, 84791, 0, 2⟩, ⟨20389, 85142, 0, 2⟩, ⟨20393, 85119, 0, 2⟩, ⟨20399, 84998, 0, 2⟩, ⟨20407, 85291, 0, 2⟩, ⟨20411, 85107, 0, 2⟩, ⟨20431, 85624, 0, 2⟩, ⟨20441, 85744, 0, 2⟩, ⟨20443, 85672, 0, 2⟩, ⟨20477, 85594, 0, 2⟩, ⟨20479, 85808, 0, 2⟩] (by decide +kernel)

private theorem block_160 : BlockSpec 160 :=
  blockSpec_of_check 160 12 [⟨20483, 85496, 0, 2⟩, ⟨20507, 85489, 0, 2⟩, ⟨20509, 85587, 0, 2⟩, ⟨20521, 85739, 0, 2⟩, ⟨20533, 85858, 0, 2⟩, ⟨20543, 86455, 0, 2⟩, ⟨20549, 85932, 0, 2⟩, ⟨20551, 86148, 0, 2⟩, ⟨20563, 85707, 0, 2⟩, ⟨20593, 85986, 0, 2⟩, ⟨20599, 86286, 0, 2⟩] (by decide +kernel)

private theorem block_161 : BlockSpec 161 :=
  blockSpec_of_check 161 12 [⟨20611, 86821, 0, 2⟩, ⟨20627, 86000, 0, 2⟩, ⟨20639, 86236, 0, 2⟩, ⟨20641, 86345, 0, 2⟩, ⟨20663, 86403, 0, 2⟩, ⟨20681, 86129, 0, 2⟩, ⟨20693, 86259, 0, 2⟩, ⟨20707, 86262, 0, 2⟩, ⟨20717, 86445, 0, 2⟩, ⟨20719, 86746, 0, 2⟩, ⟨20731, 86522, 0, 2⟩] (by decide +kernel)

private theorem block_162 : BlockSpec 162 :=
  blockSpec_of_check 162 12 [⟨20743, 86793, 0, 2⟩, ⟨20747, 87003, 0, 2⟩, ⟨20749, 86575, 0, 2⟩, ⟨20753, 86567, 0, 2⟩, ⟨20759, 86946, 0, 2⟩, ⟨20771, 86974, 0, 2⟩, ⟨20773, 86362, 0, 2⟩, ⟨20789, 86761, 0, 2⟩, ⟨20807, 87654, 0, 2⟩, ⟨20809, 87020, 0, 2⟩, ⟨20849, 86764, 0, 2⟩, ⟨20857, 86795, 0, 2⟩] (by decide +kernel)

private theorem block_163 : BlockSpec 163 :=
  blockSpec_of_check 163 12 [⟨20873, 87009, 0, 2⟩, ⟨20879, 87297, 0, 2⟩, ⟨20887, 87433, 0, 2⟩, ⟨20897, 87268, 0, 2⟩, ⟨20899, 86843, 0, 2⟩, ⟨20903, 87354, 0, 2⟩, ⟨20921, 87615, 0, 2⟩, ⟨20929, 87555, 0, 2⟩, ⟨20939, 87494, 0, 2⟩, ⟨20947, 87598, 0, 2⟩, ⟨20959, 87712, 0, 2⟩, ⟨20963, 87637, 0, 2⟩, ⟨20981, 87148, 0, 2⟩, ⟨20983, 87742, 0, 2⟩] (by decide +kernel)

private theorem block_164 : BlockSpec 164 :=
  blockSpec_of_check 164 13 [⟨21001, 87982, 0, 2⟩, ⟨21011, 87801, 0, 2⟩, ⟨21013, 87610, 0, 2⟩, ⟨21017, 87559, 0, 2⟩, ⟨21019, 87491, 0, 2⟩, ⟨21023, 87821, 0, 2⟩, ⟨21031, 87937, 0, 2⟩, ⟨21059, 88058, 0, 2⟩, ⟨21061, 176438, 1, 2⟩, ⟨21067, 88447, 0, 2⟩, ⟨21089, 88151, 0, 2⟩, ⟨21101, 88429, 0, 2⟩, ⟨21107, 88452, 0, 2⟩] (by decide +kernel)

private theorem block_165 : BlockSpec 165 :=
  blockSpec_of_check 165 12 [⟨21121, 88592, 0, 2⟩, ⟨21139, 88341, 0, 2⟩, ⟨21143, 88880, 0, 2⟩, ⟨21149, 88340, 0, 2⟩, ⟨21157, 88742, 0, 2⟩, ⟨21163, 88441, 0, 2⟩, ⟨21169, 88067, 0, 2⟩, ⟨21179, 88685, 0, 2⟩, ⟨21187, 88408, 0, 2⟩, ⟨21191, 88688, 0, 2⟩, ⟨21193, 88668, 0, 2⟩, ⟨21211, 88909, 0, 2⟩, ⟨21221, 88643, 0, 2⟩, ⟨21227, 88842, 0, 2⟩, ⟨21247, 88839, 0, 2⟩] (by decide +kernel)

private theorem block_166 : BlockSpec 166 :=
  blockSpec_of_check 166 12 [⟨21269, 89293, 0, 2⟩, ⟨21277, 88725, 0, 2⟩, ⟨21283, 89035, 0, 2⟩, ⟨21313, 89497, 0, 2⟩, ⟨21317, 88907, 0, 2⟩, ⟨21319, 89663, 0, 2⟩, ⟨21323, 89017, 0, 2⟩, ⟨21341, 89215, 0, 2⟩, ⟨21347, 89405, 0, 2⟩] (by decide +kernel)

private theorem block_167 : BlockSpec 167 :=
  blockSpec_of_check 167 12 [⟨21377, 89377, 0, 2⟩, ⟨21379, 89509, 0, 2⟩, ⟨21383, 89434, 0, 2⟩, ⟨21391, 89638, 0, 2⟩, ⟨21397, 89692, 0, 2⟩, ⟨21401, 89152, 0, 2⟩, ⟨21407, 89233, 0, 2⟩, ⟨21419, 89816, 0, 2⟩, ⟨21433, 89558, 0, 2⟩, ⟨21467, 89599, 0, 2⟩, ⟨21481, 89623, 0, 2⟩, ⟨21487, 89922, 0, 2⟩, ⟨21491, 89908, 0, 2⟩, ⟨21493, 89873, 0, 2⟩, ⟨21499, 90051, 0, 2⟩, ⟨21503, 89483, 0, 2⟩] (by decide +kernel)

private theorem block_168 : BlockSpec 168 :=
  blockSpec_of_check 168 12 [⟨21517, 90223, 0, 2⟩, ⟨21521, 89717, 0, 2⟩, ⟨21523, 90069, 0, 2⟩, ⟨21529, 89932, 0, 2⟩, ⟨21557, 90005, 0, 2⟩, ⟨21559, 90240, 0, 2⟩, ⟨21563, 89969, 0, 2⟩, ⟨21569, 90063, 0, 2⟩, ⟨21577, 90243, 0, 2⟩, ⟨21587, 90167, 0, 2⟩, ⟨21589, 90287, 0, 2⟩, ⟨21599, 89689, 0, 2⟩, ⟨21601, 90136, 0, 2⟩, ⟨21611, 90703, 0, 2⟩, ⟨21613, 90350, 0, 2⟩, ⟨21617, 90501, 0, 2⟩] (by decide +kernel)

private theorem block_169 : BlockSpec 169 :=
  blockSpec_of_check 169 12 [⟨21647, 90594, 0, 2⟩, ⟨21649, 90410, 0, 2⟩, ⟨21661, 91168, 0, 2⟩, ⟨21673, 90532, 0, 2⟩, ⟨21683, 90596, 0, 2⟩, ⟨21701, 90749, 0, 2⟩, ⟨21713, 90736, 0, 2⟩, ⟨21727, 90723, 0, 2⟩, ⟨21737, 91127, 0, 2⟩, ⟨21739, 90711, 0, 2⟩, ⟨21751, 91133, 0, 2⟩, ⟨21757, 91091, 0, 2⟩] (by decide +kernel)

private theorem block_170 : BlockSpec 170 :=
  blockSpec_of_check 170 12 [⟨21767, 91406, 0, 2⟩, ⟨21773, 90878, 0, 2⟩, ⟨21787, 91100, 0, 2⟩, ⟨21799, 90926, 0, 2⟩, ⟨21803, 91182, 0, 2⟩, ⟨21817, 91362, 0, 2⟩, ⟨21821, 91526, 0, 2⟩, ⟨21839, 91331, 0, 2⟩, ⟨21841, 91188, 0, 2⟩, ⟨21851, 91489, 0, 2⟩, ⟨21859, 91333, 0, 2⟩, ⟨21863, 91653, 0, 2⟩, ⟨21871, 91198, 0, 2⟩, ⟨21881, 91271, 0, 2⟩] (by decide +kernel)

private theorem block_171 : BlockSpec 171 :=
  blockSpec_of_check 171 13 [⟨21893, 183158, 1, 2⟩, ⟨21911, 91001, 0, 2⟩, ⟨21929, 91825, 0, 2⟩, ⟨21937, 92236, 0, 2⟩, ⟨21943, 91517, 0, 2⟩, ⟨21961, 91912, 0, 2⟩, ⟨21977, 92301, 0, 2⟩, ⟨21991, 91775, 0, 2⟩, ⟨21997, 91948, 0, 2⟩, ⟨22003, 92128, 0, 2⟩, ⟨22013, 92020, 0, 2⟩] (by decide +kernel)

private theorem block_172 : BlockSpec 172 :=
  blockSpec_of_check 172 12 [⟨22027, 91714, 0, 2⟩, ⟨22031, 92202, 0, 2⟩, ⟨22037, 92154, 0, 2⟩, ⟨22039, 92535, 0, 2⟩, ⟨22051, 92230, 0, 2⟩, ⟨22063, 92000, 0, 2⟩, ⟨22067, 92353, 0, 2⟩, ⟨22073, 92069, 0, 2⟩, ⟨22079, 92231, 0, 2⟩, ⟨22091, 92019, 0, 2⟩, ⟨22093, 92600, 0, 2⟩, ⟨22109, 92614, 0, 2⟩, ⟨22111, 92395, 0, 2⟩, ⟨22123, 92530, 0, 2⟩, ⟨22129, 92611, 0, 2⟩, ⟨22133, 92881, 0, 2⟩] (by decide +kernel)

private theorem block_173 : BlockSpec 173 :=
  blockSpec_of_check 173 12 [⟨22147, 92617, 0, 2⟩, ⟨22153, 92486, 0, 2⟩, ⟨22157, 92995, 0, 2⟩, ⟨22159, 92835, 0, 2⟩, ⟨22171, 92531, 0, 2⟩, ⟨22189, 92909, 0, 2⟩, ⟨22193, 92805, 0, 2⟩, ⟨22229, 92478, 0, 2⟩, ⟨22247, 93269, 0, 2⟩, ⟨22259, 92886, 0, 2⟩, ⟨22271, 93335, 0, 2⟩] (by decide +kernel)

private theorem block_174 : BlockSpec 174 :=
  blockSpec_of_check 174 12 [⟨22273, 92982, 0, 2⟩, ⟨22277, 92921, 0, 2⟩, ⟨22279, 93163, 0, 2⟩, ⟨22283, 93447, 0, 2⟩, ⟨22291, 93196, 0, 2⟩, ⟨22303, 93202, 0, 2⟩, ⟨22307, 93263, 0, 2⟩, ⟨22343, 93347, 0, 2⟩, ⟨22349, 93491, 0, 2⟩, ⟨22367, 93384, 0, 2⟩, ⟨22369, 93533, 0, 2⟩, ⟨22381, 93214, 0, 2⟩, ⟨22391, 93649, 0, 2⟩, ⟨22397, 93792, 0, 2⟩] (by decide +kernel)

private theorem block_175 : BlockSpec 175 :=
  blockSpec_of_check 175 13 [⟨22409, 93516, 0, 2⟩, ⟨22433, 93462, 0, 2⟩, ⟨22441, 93659, 0, 2⟩, ⟨22447, 93816, 0, 2⟩, ⟨22453, 187950, 1, 2⟩, ⟨22469, 93878, 0, 2⟩, ⟨22481, 94388, 0, 2⟩, ⟨22483, 93910, 0, 2⟩, ⟨22501, 93965, 0, 2⟩, ⟨22511, 188289, 1, 2⟩] (by decide +kernel)

private theorem block_176 : BlockSpec 176 :=
  blockSpec_of_check 176 12 [⟨22531, 94465, 0, 2⟩, ⟨22541, 94313, 0, 2⟩, ⟨22543, 94224, 0, 2⟩, ⟨22549, 94349, 0, 2⟩, ⟨22567, 94064, 0, 2⟩, ⟨22571, 94353, 0, 2⟩, ⟨22573, 94738, 0, 2⟩, ⟨22613, 94381, 0, 2⟩, ⟨22619, 94904, 0, 2⟩, ⟨22621, 94870, 0, 2⟩, ⟨22637, 94608, 0, 2⟩, ⟨22639, 94367, 0, 2⟩, ⟨22643, 94627, 0, 2⟩, ⟨22651, 94835, 0, 2⟩] (by decide +kernel)

private theorem block_177 : BlockSpec 177 :=
  blockSpec_of_check 177 13 [⟨22669, 94538, 0, 2⟩, ⟨22679, 94365, 0, 2⟩, ⟨22691, 94718, 0, 2⟩, ⟨22697, 94810, 0, 2⟩, ⟨22699, 94857, 0, 2⟩, ⟨22709, 190154, 1, 2⟩, ⟨22717, 94961, 0, 2⟩, ⟨22721, 94697, 0, 2⟩, ⟨22727, 94828, 0, 2⟩, ⟨22739, 95048, 0, 2⟩, ⟨22741, 95577, 0, 2⟩, ⟨22751, 95039, 0, 2⟩, ⟨22769, 95388, 0, 2⟩, ⟨22777, 95574, 0, 2⟩, ⟨22783, 95158, 0, 2⟩] (by decide +kernel)

private theorem block_178 : BlockSpec 178 :=
  blockSpec_of_check 178 12 [⟨22787, 94759, 0, 2⟩, ⟨22807, 96185, 0, 2⟩, ⟨22811, 95304, 0, 2⟩, ⟨22817, 95349, 0, 2⟩, ⟨22853, 96125, 0, 2⟩, ⟨22859, 95590, 0, 2⟩, ⟨22861, 95756, 0, 2⟩, ⟨22871, 95472, 0, 2⟩, ⟨22877, 95696, 0, 2⟩, ⟨22901, 95530, 0, 2⟩, ⟨22907, 95952, 0, 2⟩] (by decide +kernel)

private theorem block_179 : BlockSpec 179 :=
  blockSpec_of_check 179 12 [⟨22921, 95748, 0, 2⟩, ⟨22937, 95969, 0, 2⟩, ⟨22943, 95674, 0, 2⟩, ⟨22961, 95978, 0, 2⟩, ⟨22963, 95911, 0, 2⟩, ⟨22973, 95915, 0, 2⟩, ⟨22993, 96069, 0, 2⟩, ⟨23003, 96264, 0, 2⟩, ⟨23011, 96163, 0, 2⟩, ⟨23017, 96213, 0, 2⟩, ⟨23021, 96273, 0, 2⟩, ⟨23027, 96289, 0, 2⟩, ⟨23029, 96467, 0, 2⟩, ⟨23039, 96217, 0, 2⟩] (by decide +kernel)

private theorem block_180 : BlockSpec 180 :=
  blockSpec_of_check 180 12 [⟨23041, 96522, 0, 2⟩, ⟨23053, 96297, 0, 2⟩, ⟨23057, 96315, 0, 2⟩, ⟨23059, 96385, 0, 2⟩, ⟨23063, 96345, 0, 2⟩, ⟨23071, 96607, 0, 2⟩, ⟨23081, 96562, 0, 2⟩, ⟨23087, 96579, 0, 2⟩, ⟨23099, 96697, 0, 2⟩, ⟨23117, 96340, 0, 2⟩, ⟨23131, 96930, 0, 2⟩, ⟨23143, 96895, 0, 2⟩, ⟨23159, 96861, 0, 2⟩, ⟨23167, 96588, 0, 2⟩] (by decide +kernel)

private theorem block_181 : BlockSpec 181 :=
  blockSpec_of_check 181 12 [⟨23173, 97116, 0, 2⟩, ⟨23189, 97307, 0, 2⟩, ⟨23197, 96793, 0, 2⟩, ⟨23201, 96678, 0, 2⟩, ⟨23203, 96586, 0, 2⟩, ⟨23209, 97168, 0, 2⟩, ⟨23227, 96775, 0, 2⟩, ⟨23251, 96762, 0, 2⟩, ⟨23269, 97526, 0, 2⟩, ⟨23279, 97283, 0, 2⟩, ⟨23291, 97162, 0, 2⟩, ⟨23293, 97352, 0, 2⟩] (by decide +kernel)

private theorem block_182 : BlockSpec 182 :=
  blockSpec_of_check 182 12 [⟨23297, 97256, 0, 2⟩, ⟨23311, 97479, 0, 2⟩, ⟨23321, 98132, 0, 2⟩, ⟨23327, 97607, 0, 2⟩, ⟨23333, 97310, 0, 2⟩, ⟨23339, 97535, 0, 2⟩, ⟨23357, 97566, 0, 2⟩, ⟨23369, 97906, 0, 2⟩, ⟨23371, 97689, 0, 2⟩, ⟨23399, 97555, 0, 2⟩, ⟨23417, 98065, 0, 2⟩] (by decide +kernel)

private theorem block_183 : BlockSpec 183 :=
  blockSpec_of_check 183 13 [⟨23431, 97883, 0, 2⟩, ⟨23447, 196000, 1, 2⟩, ⟨23459, 98112, 0, 2⟩, ⟨23473, 97899, 0, 2⟩, ⟨23497, 98091, 0, 2⟩, ⟨23509, 196525, 1, 2⟩, ⟨23531, 97938, 0, 2⟩, ⟨23537, 98441, 0, 2⟩, ⟨23539, 98463, 0, 2⟩, ⟨23549, 98497, 0, 2⟩] (by decide +kernel)

private theorem block_184 : BlockSpec 184 :=
  blockSpec_of_check 184 12 [⟨23557, 98730, 0, 2⟩, ⟨23561, 98770, 0, 2⟩, ⟨23563, 98447, 0, 2⟩, ⟨23567, 98509, 0, 2⟩, ⟨23581, 98605, 0, 2⟩, ⟨23593, 98772, 0, 2⟩, ⟨23599, 98464, 0, 2⟩, ⟨23603, 98889, 0, 2⟩, ⟨23609, 98489, 0, 2⟩, ⟨23623, 98579, 0, 2⟩, ⟨23627, 98449, 0, 2⟩, ⟨23629, 98602, 0, 2⟩, ⟨23633, 98829, 0, 2⟩, ⟨23663, 98831, 0, 2⟩, ⟨23669, 98676, 0, 2⟩, ⟨23671, 99026, 0, 2⟩, ⟨23677, 98903, 0, 2⟩] (by decide +kernel)

private theorem block_185 : BlockSpec 185 :=
  blockSpec_of_check 185 12 [⟨23687, 98895, 0, 2⟩, ⟨23689, 99015, 0, 2⟩, ⟨23719, 99231, 0, 2⟩, ⟨23741, 99274, 0, 2⟩, ⟨23743, 99297, 0, 2⟩, ⟨23747, 99099, 0, 2⟩, ⟨23753, 99217, 0, 2⟩, ⟨23761, 98958, 0, 2⟩, ⟨23767, 99014, 0, 2⟩, ⟨23773, 99735, 0, 2⟩, ⟨23789, 99277, 0, 2⟩, ⟨23801, 99720, 0, 2⟩] (by decide +kernel)

private theorem block_186 : BlockSpec 186 :=
  blockSpec_of_check 186 12 [⟨23813, 99371, 0, 2⟩, ⟨23819, 99748, 0, 2⟩, ⟨23827, 99598, 0, 2⟩, ⟨23831, 99908, 0, 2⟩, ⟨23833, 99127, 0, 2⟩, ⟨23857, 99609, 0, 2⟩, ⟨23869, 99793, 0, 2⟩, ⟨23873, 100180, 0, 2⟩, ⟨23879, 99986, 0, 2⟩, ⟨23887, 99892, 0, 2⟩, ⟨23893, 99969, 0, 2⟩, ⟨23899, 99884, 0, 2⟩, ⟨23909, 100004, 0, 2⟩, ⟨23911, 99947, 0, 2⟩, ⟨23917, 99943, 0, 2⟩, ⟨23929, 100169, 0, 2⟩] (by decide +kernel)

private theorem block_187 : BlockSpec 187 :=
  blockSpec_of_check 187 12 [⟨23957, 100025, 0, 2⟩, ⟨23971, 100100, 0, 2⟩, ⟨23977, 100366, 0, 2⟩, ⟨23981, 100523, 0, 2⟩, ⟨23993, 100051, 0, 2⟩, ⟨24001, 100512, 0, 2⟩, ⟨24007, 100710, 0, 2⟩, ⟨24019, 100357, 0, 2⟩, ⟨24023, 100593, 0, 2⟩, ⟨24029, 100738, 0, 2⟩, ⟨24043, 100681, 0, 2⟩, ⟨24049, 100348, 0, 2⟩, ⟨24061, 100663, 0, 2⟩] (by decide +kernel)

private theorem block_188 : BlockSpec 188 :=
  blockSpec_of_check 188 12 [⟨24071, 100475, 0, 2⟩, ⟨24077, 100859, 0, 2⟩, ⟨24083, 100575, 0, 2⟩, ⟨24091, 100938, 0, 2⟩, ⟨24097, 100690, 0, 2⟩, ⟨24103, 100839, 0, 2⟩, ⟨24107, 100867, 0, 2⟩, ⟨24109, 100850, 0, 2⟩, ⟨24113, 100993, 0, 2⟩, ⟨24121, 100752, 0, 2⟩, ⟨24133, 100758, 0, 2⟩, ⟨24137, 101331, 0, 2⟩, ⟨24151, 100970, 0, 2⟩, ⟨24169, 100462, 0, 2⟩, ⟨24179, 100903, 0, 2⟩, ⟨24181, 100972, 0, 2⟩] (by decide +kernel)

private theorem block_189 : BlockSpec 189 :=
  blockSpec_of_check 189 12 [⟨24197, 101381, 0, 2⟩, ⟨24203, 101257, 0, 2⟩, ⟨24223, 101159, 0, 2⟩, ⟨24229, 101148, 0, 2⟩, ⟨24239, 101163, 0, 2⟩, ⟨24247, 101206, 0, 2⟩, ⟨24251, 101238, 0, 2⟩, ⟨24281, 101422, 0, 2⟩, ⟨24317, 101646, 0, 2⟩] (by decide +kernel)

private theorem block_190 : BlockSpec 190 :=
  blockSpec_of_check 190 12 [⟨24329, 101845, 0, 2⟩, ⟨24337, 102021, 0, 2⟩, ⟨24359, 101409, 0, 2⟩, ⟨24371, 101761, 0, 2⟩, ⟨24373, 102004, 0, 2⟩, ⟨24379, 101491, 0, 2⟩, ⟨24391, 102019, 0, 2⟩, ⟨24407, 102024, 0, 2⟩, ⟨24413, 102300, 0, 2⟩, ⟨24419, 101789, 0, 2⟩, ⟨24421, 102316, 0, 2⟩, ⟨24439, 102194, 0, 2⟩, ⟨24443, 102394, 0, 2⟩] (by decide +kernel)

private theorem block_191 : BlockSpec 191 :=
  blockSpec_of_check 191 12 [⟨24469, 102039, 0, 2⟩, ⟨24473, 102294, 0, 2⟩, ⟨24481, 102125, 0, 2⟩, ⟨24499, 102690, 0, 2⟩, ⟨24509, 102321, 0, 2⟩, ⟨24517, 102481, 0, 2⟩, ⟨24527, 102688, 0, 2⟩, ⟨24533, 102632, 0, 2⟩, ⟨24547, 103047, 0, 2⟩, ⟨24551, 102677, 0, 2⟩, ⟨24571, 102707, 0, 2⟩] (by decide +kernel)

private theorem block_192 : BlockSpec 192 :=
  blockSpec_of_check 192 12 [⟨24593, 102543, 0, 2⟩, ⟨24611, 102732, 0, 2⟩, ⟨24623, 102555, 0, 2⟩, ⟨24631, 102749, 0, 2⟩, ⟨24659, 103199, 0, 2⟩, ⟨24671, 102974, 0, 2⟩, ⟨24677, 103445, 0, 2⟩, ⟨24683, 103441, 0, 2⟩, ⟨24691, 103245, 0, 2⟩, ⟨24697, 102905, 0, 2⟩] (by decide +kernel)

private theorem block_193 : BlockSpec 193 :=
  blockSpec_of_check 193 12 [⟨24709, 103249, 0, 2⟩, ⟨24733, 103502, 0, 2⟩, ⟨24749, 102789, 0, 2⟩, ⟨24763, 103652, 0, 2⟩, ⟨24767, 103468, 0, 2⟩, ⟨24781, 103392, 0, 2⟩, ⟨24793, 103690, 0, 2⟩, ⟨24799, 103403, 0, 2⟩, ⟨24809, 103594, 0, 2⟩, ⟨24821, 103623, 0, 2⟩] (by decide +kernel)

private theorem block_194 : BlockSpec 194 :=
  blockSpec_of_check 194 12 [⟨24841, 103746, 0, 2⟩, ⟨24847, 103940, 0, 2⟩, ⟨24851, 103733, 0, 2⟩, ⟨24859, 103625, 0, 2⟩, ⟨24877, 104084, 0, 2⟩, ⟨24889, 103769, 0, 2⟩, ⟨24907, 104024, 0, 2⟩, ⟨24917, 104594, 0, 2⟩, ⟨24919, 104168, 0, 2⟩, ⟨24923, 104213, 0, 2⟩, ⟨24943, 104424, 0, 2⟩, ⟨24953, 104484, 0, 2⟩] (by decide +kernel)

private theorem block_195 : BlockSpec 195 :=
  blockSpec_of_check 195 12 [⟨24967, 104563, 0, 2⟩, ⟨24971, 104467, 0, 2⟩, ⟨24977, 104335, 0, 2⟩, ⟨24979, 104724, 0, 2⟩, ⟨24989, 104126, 0, 2⟩, ⟨25013, 104829, 0, 2⟩, ⟨25031, 104549, 0, 2⟩, ⟨25033, 104531, 0, 2⟩, ⟨25037, 104810, 0, 2⟩, ⟨25057, 104585, 0, 2⟩, ⟨25073, 104685, 0, 2⟩, ⟨25087, 104658, 0, 2⟩] (by decide +kernel)

private theorem block_196 : BlockSpec 196 :=
  blockSpec_of_check 196 12 [⟨25097, 105177, 0, 2⟩, ⟨25111, 105086, 0, 2⟩, ⟨25117, 104547, 0, 2⟩, ⟨25121, 105039, 0, 2⟩, ⟨25127, 104768, 0, 2⟩, ⟨25147, 105114, 0, 2⟩, ⟨25153, 104915, 0, 2⟩, ⟨25163, 105024, 0, 2⟩, ⟨25169, 105113, 0, 2⟩, ⟨25171, 105303, 0, 2⟩, ⟨25183, 105342, 0, 2⟩, ⟨25189, 105558, 0, 2⟩] (by decide +kernel)

private theorem block_197 : BlockSpec 197 :=
  blockSpec_of_check 197 12 [⟨25219, 105681, 0, 2⟩, ⟨25229, 105676, 0, 2⟩, ⟨25237, 105447, 0, 2⟩, ⟨25243, 105775, 0, 2⟩, ⟨25247, 105736, 0, 2⟩, ⟨25253, 105723, 0, 2⟩, ⟨25261, 105712, 0, 2⟩, ⟨25301, 106181, 0, 2⟩, ⟨25303, 105413, 0, 2⟩, ⟨25307, 106321, 0, 2⟩, ⟨25309, 105540, 0, 2⟩, ⟨25321, 106079, 0, 2⟩, ⟨25339, 105979, 0, 2⟩, ⟨25343, 106057, 0, 2⟩] (by decide +kernel)

private theorem block_198 : BlockSpec 198 :=
  blockSpec_of_check 198 12 [⟨25349, 105892, 0, 2⟩, ⟨25357, 106193, 0, 2⟩, ⟨25367, 106148, 0, 2⟩, ⟨25373, 105945, 0, 2⟩, ⟨25391, 106269, 0, 2⟩, ⟨25409, 106563, 0, 2⟩, ⟨25411, 106090, 0, 2⟩, ⟨25423, 106573, 0, 2⟩, ⟨25439, 106336, 0, 2⟩, ⟨25447, 106596, 0, 2⟩, ⟨25453, 106167, 0, 2⟩, ⟨25457, 106624, 0, 2⟩, ⟨25463, 106337, 0, 2⟩, ⟨25469, 106613, 0, 2⟩, ⟨25471, 106449, 0, 2⟩] (by decide +kernel)

private theorem block_199 : BlockSpec 199 :=
  blockSpec_of_check 199 12 [⟨25523, 106937, 0, 2⟩, ⟨25537, 107001, 0, 2⟩, ⟨25541, 106674, 0, 2⟩, ⟨25561, 106502, 0, 2⟩, ⟨25577, 106890, 0, 2⟩, ⟨25579, 106861, 0, 2⟩, ⟨25583, 106753, 0, 2⟩, ⟨25589, 106791, 0, 2⟩] (by decide +kernel)

private theorem block_200 : BlockSpec 200 :=
  blockSpec_of_check 200 12 [⟨25601, 107319, 0, 2⟩, ⟨25603, 107309, 0, 2⟩, ⟨25609, 106867, 0, 2⟩, ⟨25621, 107132, 0, 2⟩, ⟨25633, 107275, 0, 2⟩, ⟨25639, 107009, 0, 2⟩, ⟨25643, 107622, 0, 2⟩, ⟨25657, 106936, 0, 2⟩, ⟨25667, 107580, 0, 2⟩, ⟨25673, 107432, 0, 2⟩, ⟨25679, 107110, 0, 2⟩, ⟨25693, 107590, 0, 2⟩, ⟨25703, 107498, 0, 2⟩, ⟨25717, 107476, 0, 2⟩] (by decide +kernel)

private theorem block_201 : BlockSpec 201 :=
  blockSpec_of_check 201 12 [⟨25733, 107616, 0, 2⟩, ⟨25741, 108088, 0, 2⟩, ⟨25747, 107980, 0, 2⟩, ⟨25759, 107380, 0, 2⟩, ⟨25763, 107374, 0, 2⟩, ⟨25771, 107535, 0, 2⟩, ⟨25793, 108193, 0, 2⟩, ⟨25799, 107427, 0, 2⟩, ⟨25801, 107587, 0, 2⟩, ⟨25819, 107996, 0, 2⟩, ⟨25841, 108181, 0, 2⟩, ⟨25847, 108356, 0, 2⟩, ⟨25849, 107792, 0, 2⟩] (by decide +kernel)

private theorem block_202 : BlockSpec 202 :=
  blockSpec_of_check 202 12 [⟨25867, 107707, 0, 2⟩, ⟨25873, 108207, 0, 2⟩, ⟨25889, 108252, 0, 2⟩, ⟨25903, 108642, 0, 2⟩, ⟨25913, 108241, 0, 2⟩, ⟨25919, 108495, 0, 2⟩, ⟨25931, 108836, 0, 2⟩, ⟨25933, 108305, 0, 2⟩, ⟨25939, 108447, 0, 2⟩, ⟨25943, 108200, 0, 2⟩, ⟨25951, 108494, 0, 2⟩, ⟨25969, 108367, 0, 2⟩, ⟨25981, 108590, 0, 2⟩] (by decide +kernel)

private theorem block_203 : BlockSpec 203 :=
  blockSpec_of_check 203 13 [⟨25997, 108582, 0, 2⟩, ⟨25999, 108752, 0, 2⟩, ⟨26003, 108544, 0, 2⟩, ⟨26017, 108248, 0, 2⟩, ⟨26021, 108851, 0, 2⟩, ⟨26029, 109151, 0, 2⟩, ⟨26041, 218216, 1, 2⟩, ⟨26053, 109434, 0, 2⟩, ⟨26083, 108939, 0, 2⟩, ⟨26099, 108841, 0, 2⟩, ⟨26107, 108842, 0, 2⟩, ⟨26111, 109184, 0, 2⟩] (by decide +kernel)

private theorem block_204 : BlockSpec 204 :=
  blockSpec_of_check 204 12 [⟨26113, 108911, 0, 2⟩, ⟨26119, 109332, 0, 2⟩, ⟨26141, 109109, 0, 2⟩, ⟨26153, 109571, 0, 2⟩, ⟨26161, 109255, 0, 2⟩, ⟨26171, 109408, 0, 2⟩, ⟨26177, 109311, 0, 2⟩, ⟨26183, 109560, 0, 2⟩, ⟨26189, 109185, 0, 2⟩, ⟨26203, 109616, 0, 2⟩, ⟨26209, 109409, 0, 2⟩, ⟨26227, 109504, 0, 2⟩, ⟨26237, 109555, 0, 2⟩] (by decide +kernel)

private theorem block_205 : BlockSpec 205 :=
  blockSpec_of_check 205 12 [⟨26249, 109764, 0, 2⟩, ⟨26251, 109828, 0, 2⟩, ⟨26261, 109974, 0, 2⟩, ⟨26263, 110034, 0, 2⟩, ⟨26267, 109760, 0, 2⟩, ⟨26293, 110024, 0, 2⟩, ⟨26297, 109835, 0, 2⟩, ⟨26309, 109796, 0, 2⟩, ⟨26317, 109820, 0, 2⟩, ⟨26321, 110241, 0, 2⟩, ⟨26339, 110581, 0, 2⟩, ⟨26347, 110101, 0, 2⟩, ⟨26357, 110265, 0, 2⟩] (by decide +kernel)

private theorem block_206 : BlockSpec 206 :=
  blockSpec_of_check 206 12 [⟨26371, 110808, 0, 2⟩, ⟨26387, 109936, 0, 2⟩, ⟨26393, 110373, 0, 2⟩, ⟨26399, 110770, 0, 2⟩, ⟨26407, 110491, 0, 2⟩, ⟨26417, 111004, 0, 2⟩, ⟨26423, 110551, 0, 2⟩, ⟨26431, 110507, 0, 2⟩, ⟨26437, 110191, 0, 2⟩, ⟨26449, 110372, 0, 2⟩, ⟨26459, 110211, 0, 2⟩, ⟨26479, 110672, 0, 2⟩, ⟨26489, 110644, 0, 2⟩] (by decide +kernel)

private theorem block_207 : BlockSpec 207 :=
  blockSpec_of_check 207 12 [⟨26497, 111383, 0, 2⟩, ⟨26501, 110762, 0, 2⟩, ⟨26513, 110692, 0, 2⟩, ⟨26539, 111136, 0, 2⟩, ⟨26557, 111013, 0, 2⟩, ⟨26561, 111022, 0, 2⟩, ⟨26573, 110981, 0, 2⟩, ⟨26591, 111080, 0, 2⟩, ⟨26597, 111023, 0, 2⟩] (by decide +kernel)

private theorem block_208 : BlockSpec 208 :=
  blockSpec_of_check 208 12 [⟨26627, 111590, 0, 2⟩, ⟨26633, 110899, 0, 2⟩, ⟨26641, 111403, 0, 2⟩, ⟨26647, 111131, 0, 2⟩, ⟨26669, 111842, 0, 2⟩, ⟨26681, 111318, 0, 2⟩, ⟨26683, 111519, 0, 2⟩, ⟨26687, 111727, 0, 2⟩, ⟨26693, 111960, 0, 2⟩, ⟨26699, 111610, 0, 2⟩, ⟨26701, 111158, 0, 2⟩, ⟨26711, 111728, 0, 2⟩, ⟨26713, 111493, 0, 2⟩, ⟨26717, 112139, 0, 2⟩, ⟨26723, 111542, 0, 2⟩, ⟨26729, 111914, 0, 2⟩, ⟨26731, 111826, 0, 2⟩, ⟨26737, 111867, 0, 2⟩] (by decide +kernel)

private theorem block_209 : BlockSpec 209 :=
  blockSpec_of_check 209 12 [⟨26759, 111993, 0, 2⟩, ⟨26777, 111803, 0, 2⟩, ⟨26783, 112023, 0, 2⟩, ⟨26801, 112512, 0, 2⟩, ⟨26813, 112152, 0, 2⟩, ⟨26821, 112274, 0, 2⟩, ⟨26833, 112051, 0, 2⟩, ⟨26839, 112465, 0, 2⟩, ⟨26849, 112085, 0, 2⟩, ⟨26861, 112122, 0, 2⟩, ⟨26863, 112018, 0, 2⟩, ⟨26879, 112332, 0, 2⟩] (by decide +kernel)

private theorem block_210 : BlockSpec 210 :=
  blockSpec_of_check 210 12 [⟨26881, 112256, 0, 2⟩, ⟨26891, 112411, 0, 2⟩, ⟨26893, 112261, 0, 2⟩, ⟨26903, 112785, 0, 2⟩, ⟨26921, 112755, 0, 2⟩, ⟨26927, 112341, 0, 2⟩, ⟨26947, 112682, 0, 2⟩, ⟨26951, 112973, 0, 2⟩, ⟨26953, 113092, 0, 2⟩, ⟨26959, 112615, 0, 2⟩, ⟨26981, 112473, 0, 2⟩, ⟨26987, 112687, 0, 2⟩, ⟨26993, 113079, 0, 2⟩] (by decide +kernel)

private theorem block_211 : BlockSpec 211 :=
  blockSpec_of_check 211 12 [⟨27011, 113018, 0, 2⟩, ⟨27017, 113440, 0, 2⟩, ⟨27031, 112884, 0, 2⟩, ⟨27043, 112627, 0, 2⟩, ⟨27059, 112930, 0, 2⟩, ⟨27061, 113086, 0, 2⟩, ⟨27067, 113096, 0, 2⟩, ⟨27073, 113253, 0, 2⟩, ⟨27077, 113495, 0, 2⟩, ⟨27091, 113283, 0, 2⟩, ⟨27103, 113085, 0, 2⟩, ⟨27107, 113665, 0, 2⟩, ⟨27109, 113693, 0, 2⟩, ⟨27127, 113416, 0, 2⟩] (by decide +kernel)

private theorem block_212 : BlockSpec 212 :=
  blockSpec_of_check 212 12 [⟨27143, 113258, 0, 2⟩, ⟨27179, 114007, 0, 2⟩, ⟨27191, 113704, 0, 2⟩, ⟨27197, 114004, 0, 2⟩, ⟨27211, 113864, 0, 2⟩, ⟨27239, 113971, 0, 2⟩, ⟨27241, 114039, 0, 2⟩, ⟨27253, 114249, 0, 2⟩, ⟨27259, 114359, 0, 2⟩] (by decide +kernel)

private theorem block_213 : BlockSpec 213 :=
  blockSpec_of_check 213 12 [⟨27271, 114305, 0, 2⟩, ⟨27277, 114109, 0, 2⟩, ⟨27281, 113988, 0, 2⟩, ⟨27283, 114320, 0, 2⟩, ⟨27299, 113945, 0, 2⟩, ⟨27329, 113084, 0, 2⟩, ⟨27337, 113822, 0, 2⟩, ⟨27361, 114495, 0, 2⟩, ⟨27367, 115178, 0, 2⟩] (by decide +kernel)

private theorem block_214 : BlockSpec 214 :=
  blockSpec_of_check 214 12 [⟨27397, 115397, 0, 2⟩, ⟨27407, 114245, 0, 2⟩, ⟨27409, 114486, 0, 2⟩, ⟨27427, 114841, 0, 2⟩, ⟨27431, 114822, 0, 2⟩, ⟨27437, 114679, 0, 2⟩, ⟨27449, 114977, 0, 2⟩, ⟨27457, 114454, 0, 2⟩, ⟨27479, 114796, 0, 2⟩, ⟨27481, 115233, 0, 2⟩, ⟨27487, 114874, 0, 2⟩, ⟨27509, 115171, 0, 2⟩] (by decide +kernel)

private theorem block_215 : BlockSpec 215 :=
  blockSpec_of_check 215 12 [⟨27527, 115213, 0, 2⟩, ⟨27529, 115138, 0, 2⟩, ⟨27539, 115022, 0, 2⟩, ⟨27541, 115079, 0, 2⟩, ⟨27551, 114873, 0, 2⟩, ⟨27581, 114830, 0, 2⟩, ⟨27583, 115412, 0, 2⟩, ⟨27611, 115293, 0, 2⟩, ⟨27617, 115189, 0, 2⟩, ⟨27631, 115105, 0, 2⟩, ⟨27647, 115215, 0, 2⟩] (by decide +kernel)

private theorem block_216 : BlockSpec 216 :=
  blockSpec_of_check 216 12 [⟨27653, 115717, 0, 2⟩, ⟨27673, 115670, 0, 2⟩, ⟨27689, 116338, 0, 2⟩, ⟨27691, 115949, 0, 2⟩, ⟨27697, 115895, 0, 2⟩, ⟨27701, 115753, 0, 2⟩, ⟨27733, 115781, 0, 2⟩, ⟨27737, 116108, 0, 2⟩, ⟨27739, 115865, 0, 2⟩, ⟨27743, 116075, 0, 2⟩, ⟨27749, 115908, 0, 2⟩, ⟨27751, 116158, 0, 2⟩, ⟨27763, 115740, 0, 2⟩, ⟨27767, 115747, 0, 2⟩, ⟨27773, 115735, 0, 2⟩] (by decide +kernel)

private theorem block_217 : BlockSpec 217 :=
  blockSpec_of_check 217 12 [⟨27779, 116497, 0, 2⟩, ⟨27791, 115951, 0, 2⟩, ⟨27793, 115894, 0, 2⟩, ⟨27799, 116107, 0, 2⟩, ⟨27803, 115751, 0, 2⟩, ⟨27809, 116550, 0, 2⟩, ⟨27817, 117020, 0, 2⟩, ⟨27823, 116888, 0, 2⟩, ⟨27827, 116642, 0, 2⟩, ⟨27847, 116619, 0, 2⟩, ⟨27851, 116276, 0, 2⟩, ⟨27883, 116231, 0, 2⟩, ⟨27893, 116649, 0, 2⟩, ⟨27901, 116733, 0, 2⟩] (by decide +kernel)

private theorem block_218 : BlockSpec 218 :=
  blockSpec_of_check 218 13 [⟨27917, 117387, 0, 2⟩, ⟨27919, 116635, 0, 2⟩, ⟨27941, 233804, 1, 2⟩, ⟨27943, 116554, 0, 2⟩, ⟨27947, 116516, 0, 2⟩, ⟨27953, 233638, 1, 2⟩, ⟨27961, 116675, 0, 2⟩, ⟨27967, 117254, 0, 2⟩, ⟨27983, 116829, 0, 2⟩, ⟨27997, 117051, 0, 2⟩, ⟨28001, 116999, 0, 2⟩, ⟨28019, 117396, 0, 2⟩, ⟨28027, 117316, 0, 2⟩, ⟨28031, 116839, 0, 2⟩] (by decide +kernel)

private theorem block_219 : BlockSpec 219 :=
  blockSpec_of_check 219 12 [⟨28051, 117183, 0, 2⟩, ⟨28057, 117722, 0, 2⟩, ⟨28069, 117369, 0, 2⟩, ⟨28081, 117154, 0, 2⟩, ⟨28087, 117155, 0, 2⟩, ⟨28097, 117409, 0, 2⟩, ⟨28099, 117515, 0, 2⟩, ⟨28109, 117319, 0, 2⟩, ⟨28111, 117459, 0, 2⟩, ⟨28123, 117787, 0, 2⟩, ⟨28151, 117570, 0, 2⟩] (by decide +kernel)

private theorem block_220 : BlockSpec 220 :=
  blockSpec_of_check 220 12 [⟨28163, 117272, 0, 2⟩, ⟨28181, 118440, 0, 2⟩, ⟨28183, 117425, 0, 2⟩, ⟨28201, 118095, 0, 2⟩, ⟨28211, 117825, 0, 2⟩, ⟨28219, 118428, 0, 2⟩, ⟨28229, 118216, 0, 2⟩, ⟨28277, 118026, 0, 2⟩, ⟨28279, 118266, 0, 2⟩, ⟨28283, 118637, 0, 2⟩] (by decide +kernel)

private theorem block_221 : BlockSpec 221 :=
  blockSpec_of_check 221 12 [⟨28289, 118014, 0, 2⟩, ⟨28297, 118359, 0, 2⟩, ⟨28307, 118480, 0, 2⟩, ⟨28309, 118347, 0, 2⟩, ⟨28319, 118698, 0, 2⟩, ⟨28349, 118331, 0, 2⟩, ⟨28351, 118489, 0, 2⟩, ⟨28387, 118116, 0, 2⟩, ⟨28393, 118453, 0, 2⟩, ⟨28403, 118789, 0, 2⟩, ⟨28409, 118699, 0, 2⟩, ⟨28411, 118639, 0, 2⟩] (by decide +kernel)

private theorem block_222 : BlockSpec 222 :=
  blockSpec_of_check 222 12 [⟨28429, 119056, 0, 2⟩, ⟨28433, 118338, 0, 2⟩, ⟨28439, 119285, 0, 2⟩, ⟨28447, 119062, 0, 2⟩, ⟨28463, 118968, 0, 2⟩, ⟨28477, 119194, 0, 2⟩, ⟨28493, 119293, 0, 2⟩, ⟨28499, 118829, 0, 2⟩, ⟨28513, 119508, 0, 2⟩, ⟨28517, 119441, 0, 2⟩, ⟨28537, 119448, 0, 2⟩, ⟨28541, 119072, 0, 2⟩] (by decide +kernel)

private theorem block_223 : BlockSpec 223 :=
  blockSpec_of_check 223 12 [⟨28547, 119395, 0, 2⟩, ⟨28549, 119425, 0, 2⟩, ⟨28559, 119497, 0, 2⟩, ⟨28571, 119406, 0, 2⟩, ⟨28573, 119461, 0, 2⟩, ⟨28579, 119093, 0, 2⟩, ⟨28591, 119521, 0, 2⟩, ⟨28597, 119640, 0, 2⟩, ⟨28603, 119984, 0, 2⟩, ⟨28607, 119829, 0, 2⟩, ⟨28619, 119585, 0, 2⟩, ⟨28621, 119533, 0, 2⟩, ⟨28627, 119120, 0, 2⟩, ⟨28631, 119696, 0, 2⟩, ⟨28643, 119890, 0, 2⟩, ⟨28649, 120019, 0, 2⟩, ⟨28657, 119769, 0, 2⟩, ⟨28661, 119837, 0, 2⟩, ⟨28663, 119903, 0, 2⟩, ⟨28669, 120004, 0, 2⟩] (by decide +kernel)

private theorem block_224 : BlockSpec 224 :=
  blockSpec_of_check 224 12 [⟨28687, 119895, 0, 2⟩, ⟨28697, 120064, 0, 2⟩, ⟨28703, 119800, 0, 2⟩, ⟨28711, 119805, 0, 2⟩, ⟨28723, 120230, 0, 2⟩, ⟨28729, 120558, 0, 2⟩, ⟨28751, 120372, 0, 2⟩, ⟨28753, 120045, 0, 2⟩, ⟨28759, 120274, 0, 2⟩, ⟨28771, 120449, 0, 2⟩, ⟨28789, 119997, 0, 2⟩, ⟨28793, 119698, 0, 2⟩] (by decide +kernel)

private theorem block_225 : BlockSpec 225 :=
  blockSpec_of_check 225 12 [⟨28807, 120657, 0, 2⟩, ⟨28813, 121119, 0, 2⟩, ⟨28817, 120749, 0, 2⟩, ⟨28837, 120834, 0, 2⟩, ⟨28843, 120423, 0, 2⟩, ⟨28859, 120501, 0, 2⟩, ⟨28867, 120474, 0, 2⟩, ⟨28871, 120760, 0, 2⟩, ⟨28879, 120978, 0, 2⟩, ⟨28901, 120879, 0, 2⟩, ⟨28909, 120845, 0, 2⟩, ⟨28921, 120765, 0, 2⟩, ⟨28927, 120550, 0, 2⟩] (by decide +kernel)

private theorem block_226 : BlockSpec 226 :=
  blockSpec_of_check 226 12 [⟨28933, 121014, 0, 2⟩, ⟨28949, 120916, 0, 2⟩, ⟨28961, 121353, 0, 2⟩, ⟨28979, 121173, 0, 2⟩, ⟨29009, 121434, 0, 2⟩, ⟨29017, 121428, 0, 2⟩, ⟨29021, 121217, 0, 2⟩, ⟨29023, 121212, 0, 2⟩, ⟨29027, 121646, 0, 2⟩, ⟨29033, 121314, 0, 2⟩] (by decide +kernel)

private theorem block_227 : BlockSpec 227 :=
  blockSpec_of_check 227 12 [⟨29059, 121330, 0, 2⟩, ⟨29063, 121576, 0, 2⟩, ⟨29077, 121391, 0, 2⟩, ⟨29101, 121311, 0, 2⟩, ⟨29123, 121834, 0, 2⟩, ⟨29129, 121620, 0, 2⟩, ⟨29131, 121994, 0, 2⟩, ⟨29137, 121871, 0, 2⟩, ⟨29147, 122039, 0, 2⟩, ⟨29153, 121795, 0, 2⟩, ⟨29167, 122121, 0, 2⟩, ⟨29173, 122202, 0, 2⟩, ⟨29179, 122220, 0, 2⟩] (by decide +kernel)

private theorem block_228 : BlockSpec 228 :=
  blockSpec_of_check 228 12 [⟨29191, 121942, 0, 2⟩, ⟨29201, 122553, 0, 2⟩, ⟨29207, 122169, 0, 2⟩, ⟨29209, 122457, 0, 2⟩, ⟨29221, 122287, 0, 2⟩, ⟨29231, 122578, 0, 2⟩, ⟨29243, 122485, 0, 2⟩, ⟨29251, 121707, 0, 2⟩, ⟨29269, 122204, 0, 2⟩, ⟨29287, 122189, 0, 2⟩, ⟨29297, 122652, 0, 2⟩, ⟨29303, 122537, 0, 2⟩, ⟨29311, 122021, 0, 2⟩] (by decide +kernel)

private theorem block_229 : BlockSpec 229 :=
  blockSpec_of_check 229 13 [⟨29327, 123136, 0, 2⟩, ⟨29333, 122903, 0, 2⟩, ⟨29339, 122512, 0, 2⟩, ⟨29347, 122593, 0, 2⟩, ⟨29363, 122718, 0, 2⟩, ⟨29383, 122823, 0, 2⟩, ⟨29387, 123689, 0, 2⟩, ⟨29389, 122659, 0, 2⟩, ⟨29399, 122956, 0, 2⟩, ⟨29401, 246196, 1, 2⟩, ⟨29411, 122923, 0, 2⟩, ⟨29423, 122852, 0, 2⟩, ⟨29429, 123046, 0, 2⟩, ⟨29437, 122926, 0, 2⟩] (by decide +kernel)

private theorem block_230 : BlockSpec 230 :=
  blockSpec_of_check 230 12 [⟨29443, 123617, 0, 2⟩, ⟨29453, 122896, 0, 2⟩, ⟨29473, 123374, 0, 2⟩, ⟨29483, 123307, 0, 2⟩, ⟨29501, 123007, 0, 2⟩, ⟨29527, 123266, 0, 2⟩, ⟨29531, 123515, 0, 2⟩, ⟨29537, 123556, 0, 2⟩, ⟨29567, 123460, 0, 2⟩] (by decide +kernel)

private theorem block_231 : BlockSpec 231 :=
  blockSpec_of_check 231 12 [⟨29569, 123433, 0, 2⟩, ⟨29573, 123708, 0, 2⟩, ⟨29581, 123838, 0, 2⟩, ⟨29587, 123523, 0, 2⟩, ⟨29599, 123938, 0, 2⟩, ⟨29611, 123739, 0, 2⟩, ⟨29629, 124269, 0, 2⟩, ⟨29633, 124070, 0, 2⟩, ⟨29641, 123962, 0, 2⟩, ⟨29663, 123727, 0, 2⟩, ⟨29669, 124314, 0, 2⟩, ⟨29671, 124245, 0, 2⟩, ⟨29683, 124172, 0, 2⟩] (by decide +kernel)

private theorem block_232 : BlockSpec 232 :=
  blockSpec_of_check 232 12 [⟨29717, 124174, 0, 2⟩, ⟨29723, 124394, 0, 2⟩, ⟨29741, 124427, 0, 2⟩, ⟨29753, 124137, 0, 2⟩, ⟨29759, 123737, 0, 2⟩, ⟨29761, 124434, 0, 2⟩, ⟨29789, 124249, 0, 2⟩, ⟨29803, 124516, 0, 2⟩, ⟨29819, 125384, 0, 2⟩] (by decide +kernel)

private theorem block_233 : BlockSpec 233 :=
  blockSpec_of_check 233 12 [⟨29833, 124822, 0, 2⟩, ⟨29837, 124670, 0, 2⟩, ⟨29851, 124526, 0, 2⟩, ⟨29863, 125140, 0, 2⟩, ⟨29867, 125091, 0, 2⟩, ⟨29873, 124711, 0, 2⟩, ⟨29879, 125265, 0, 2⟩, ⟨29881, 125232, 0, 2⟩, ⟨29917, 125417, 0, 2⟩, ⟨29921, 125195, 0, 2⟩, ⟨29927, 124745, 0, 2⟩] (by decide +kernel)

private theorem group_0 : ∀ r, r < 16 → BlockSpec (0 + r)
  | 0, _ => block_0
  | 1, _ => block_1
  | 2, _ => block_2
  | 3, _ => block_3
  | 4, _ => block_4
  | 5, _ => block_5
  | 6, _ => block_6
  | 7, _ => block_7
  | 8, _ => block_8
  | 9, _ => block_9
  | 10, _ => block_10
  | 11, _ => block_11
  | 12, _ => block_12
  | 13, _ => block_13
  | 14, _ => block_14
  | 15, _ => block_15
  | _ + 16, hr => absurd hr (by omega)

private theorem group_1 : ∀ r, r < 16 → BlockSpec (16 + r)
  | 0, _ => block_16
  | 1, _ => block_17
  | 2, _ => block_18
  | 3, _ => block_19
  | 4, _ => block_20
  | 5, _ => block_21
  | 6, _ => block_22
  | 7, _ => block_23
  | 8, _ => block_24
  | 9, _ => block_25
  | 10, _ => block_26
  | 11, _ => block_27
  | 12, _ => block_28
  | 13, _ => block_29
  | 14, _ => block_30
  | 15, _ => block_31
  | _ + 16, hr => absurd hr (by omega)

private theorem group_2 : ∀ r, r < 16 → BlockSpec (32 + r)
  | 0, _ => block_32
  | 1, _ => block_33
  | 2, _ => block_34
  | 3, _ => block_35
  | 4, _ => block_36
  | 5, _ => block_37
  | 6, _ => block_38
  | 7, _ => block_39
  | 8, _ => block_40
  | 9, _ => block_41
  | 10, _ => block_42
  | 11, _ => block_43
  | 12, _ => block_44
  | 13, _ => block_45
  | 14, _ => block_46
  | 15, _ => block_47
  | _ + 16, hr => absurd hr (by omega)

private theorem group_3 : ∀ r, r < 16 → BlockSpec (48 + r)
  | 0, _ => block_48
  | 1, _ => block_49
  | 2, _ => block_50
  | 3, _ => block_51
  | 4, _ => block_52
  | 5, _ => block_53
  | 6, _ => block_54
  | 7, _ => block_55
  | 8, _ => block_56
  | 9, _ => block_57
  | 10, _ => block_58
  | 11, _ => block_59
  | 12, _ => block_60
  | 13, _ => block_61
  | 14, _ => block_62
  | 15, _ => block_63
  | _ + 16, hr => absurd hr (by omega)

private theorem group_4 : ∀ r, r < 16 → BlockSpec (64 + r)
  | 0, _ => block_64
  | 1, _ => block_65
  | 2, _ => block_66
  | 3, _ => block_67
  | 4, _ => block_68
  | 5, _ => block_69
  | 6, _ => block_70
  | 7, _ => block_71
  | 8, _ => block_72
  | 9, _ => block_73
  | 10, _ => block_74
  | 11, _ => block_75
  | 12, _ => block_76
  | 13, _ => block_77
  | 14, _ => block_78
  | 15, _ => block_79
  | _ + 16, hr => absurd hr (by omega)

private theorem group_5 : ∀ r, r < 16 → BlockSpec (80 + r)
  | 0, _ => block_80
  | 1, _ => block_81
  | 2, _ => block_82
  | 3, _ => block_83
  | 4, _ => block_84
  | 5, _ => block_85
  | 6, _ => block_86
  | 7, _ => block_87
  | 8, _ => block_88
  | 9, _ => block_89
  | 10, _ => block_90
  | 11, _ => block_91
  | 12, _ => block_92
  | 13, _ => block_93
  | 14, _ => block_94
  | 15, _ => block_95
  | _ + 16, hr => absurd hr (by omega)

private theorem group_6 : ∀ r, r < 16 → BlockSpec (96 + r)
  | 0, _ => block_96
  | 1, _ => block_97
  | 2, _ => block_98
  | 3, _ => block_99
  | 4, _ => block_100
  | 5, _ => block_101
  | 6, _ => block_102
  | 7, _ => block_103
  | 8, _ => block_104
  | 9, _ => block_105
  | 10, _ => block_106
  | 11, _ => block_107
  | 12, _ => block_108
  | 13, _ => block_109
  | 14, _ => block_110
  | 15, _ => block_111
  | _ + 16, hr => absurd hr (by omega)

private theorem group_7 : ∀ r, r < 16 → BlockSpec (112 + r)
  | 0, _ => block_112
  | 1, _ => block_113
  | 2, _ => block_114
  | 3, _ => block_115
  | 4, _ => block_116
  | 5, _ => block_117
  | 6, _ => block_118
  | 7, _ => block_119
  | 8, _ => block_120
  | 9, _ => block_121
  | 10, _ => block_122
  | 11, _ => block_123
  | 12, _ => block_124
  | 13, _ => block_125
  | 14, _ => block_126
  | 15, _ => block_127
  | _ + 16, hr => absurd hr (by omega)

private theorem group_8 : ∀ r, r < 16 → BlockSpec (128 + r)
  | 0, _ => block_128
  | 1, _ => block_129
  | 2, _ => block_130
  | 3, _ => block_131
  | 4, _ => block_132
  | 5, _ => block_133
  | 6, _ => block_134
  | 7, _ => block_135
  | 8, _ => block_136
  | 9, _ => block_137
  | 10, _ => block_138
  | 11, _ => block_139
  | 12, _ => block_140
  | 13, _ => block_141
  | 14, _ => block_142
  | 15, _ => block_143
  | _ + 16, hr => absurd hr (by omega)

private theorem group_9 : ∀ r, r < 16 → BlockSpec (144 + r)
  | 0, _ => block_144
  | 1, _ => block_145
  | 2, _ => block_146
  | 3, _ => block_147
  | 4, _ => block_148
  | 5, _ => block_149
  | 6, _ => block_150
  | 7, _ => block_151
  | 8, _ => block_152
  | 9, _ => block_153
  | 10, _ => block_154
  | 11, _ => block_155
  | 12, _ => block_156
  | 13, _ => block_157
  | 14, _ => block_158
  | 15, _ => block_159
  | _ + 16, hr => absurd hr (by omega)

private theorem group_10 : ∀ r, r < 16 → BlockSpec (160 + r)
  | 0, _ => block_160
  | 1, _ => block_161
  | 2, _ => block_162
  | 3, _ => block_163
  | 4, _ => block_164
  | 5, _ => block_165
  | 6, _ => block_166
  | 7, _ => block_167
  | 8, _ => block_168
  | 9, _ => block_169
  | 10, _ => block_170
  | 11, _ => block_171
  | 12, _ => block_172
  | 13, _ => block_173
  | 14, _ => block_174
  | 15, _ => block_175
  | _ + 16, hr => absurd hr (by omega)

private theorem group_11 : ∀ r, r < 16 → BlockSpec (176 + r)
  | 0, _ => block_176
  | 1, _ => block_177
  | 2, _ => block_178
  | 3, _ => block_179
  | 4, _ => block_180
  | 5, _ => block_181
  | 6, _ => block_182
  | 7, _ => block_183
  | 8, _ => block_184
  | 9, _ => block_185
  | 10, _ => block_186
  | 11, _ => block_187
  | 12, _ => block_188
  | 13, _ => block_189
  | 14, _ => block_190
  | 15, _ => block_191
  | _ + 16, hr => absurd hr (by omega)

private theorem group_12 : ∀ r, r < 16 → BlockSpec (192 + r)
  | 0, _ => block_192
  | 1, _ => block_193
  | 2, _ => block_194
  | 3, _ => block_195
  | 4, _ => block_196
  | 5, _ => block_197
  | 6, _ => block_198
  | 7, _ => block_199
  | 8, _ => block_200
  | 9, _ => block_201
  | 10, _ => block_202
  | 11, _ => block_203
  | 12, _ => block_204
  | 13, _ => block_205
  | 14, _ => block_206
  | 15, _ => block_207
  | _ + 16, hr => absurd hr (by omega)

private theorem group_13 : ∀ r, r < 16 → BlockSpec (208 + r)
  | 0, _ => block_208
  | 1, _ => block_209
  | 2, _ => block_210
  | 3, _ => block_211
  | 4, _ => block_212
  | 5, _ => block_213
  | 6, _ => block_214
  | 7, _ => block_215
  | 8, _ => block_216
  | 9, _ => block_217
  | 10, _ => block_218
  | 11, _ => block_219
  | 12, _ => block_220
  | 13, _ => block_221
  | 14, _ => block_222
  | 15, _ => block_223
  | _ + 16, hr => absurd hr (by omega)

private theorem group_14 : ∀ r, r < 10 → BlockSpec (224 + r)
  | 0, _ => block_224
  | 1, _ => block_225
  | 2, _ => block_226
  | 3, _ => block_227
  | 4, _ => block_228
  | 5, _ => block_229
  | 6, _ => block_230
  | 7, _ => block_231
  | 8, _ => block_232
  | 9, _ => block_233
  | _ + 10, hr => absurd hr (by omega)

theorem allBlocks (j : ℕ) (hj : j < 234) : BlockSpec j := by
  have hdiv : j = 16 * (j / 16) + j % 16 := (Nat.div_add_mod j 16).symm
  rw [hdiv]
  have hr : j % 16 < 16 := Nat.mod_lt j (by decide)
  match hg : j / 16 with
  | 0 => exact group_0 (j % 16) hr
  | 1 => exact group_1 (j % 16) hr
  | 2 => exact group_2 (j % 16) hr
  | 3 => exact group_3 (j % 16) hr
  | 4 => exact group_4 (j % 16) hr
  | 5 => exact group_5 (j % 16) hr
  | 6 => exact group_6 (j % 16) hr
  | 7 => exact group_7 (j % 16) hr
  | 8 => exact group_8 (j % 16) hr
  | 9 => exact group_9 (j % 16) hr
  | 10 => exact group_10 (j % 16) hr
  | 11 => exact group_11 (j % 16) hr
  | 12 => exact group_12 (j % 16) hr
  | 13 => exact group_13 (j % 16) hr
  | 14 => exact group_14 (j % 16) (by omega)
  | _ + 15 => omega

end A250131R3H2

theorem OMA.solution : OMA.R_OeisA250131_conjecture_1_R3.H2 := by
  intro p hp hpLt
  by_cases hp2 : p = 2
  · subst hp2
    exact ⟨1, by decide, by decide, rfl⟩
  by_cases hp3 : p = 3
  · subst hp3
    exact ⟨2, by decide, by decide, rfl⟩
  have hp5 : 5 ≤ p := by
    have h2 := hp.two_le
    have h4 : p ≠ 4 := fun h => by subst h; exact absurd hp (by decide)
    omega
  exact A250131R3H2.allBlocks (p / 128) (by omega) p hp hp5 hpLt rfl
