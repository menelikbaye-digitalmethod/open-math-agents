import OMAReductions.R_oeis_a383442_R1

/-!
The table gives the first 1,024 visited positions of the square walk.
The checked state records the last integer and the bitset of used indices,
where the index order is the least-absolute-value order in the statement.
Each recorded move has square distance and every smaller index is rejected.
-/

open Set OMA.S_oeis_a383442

namespace SquareTailCoverage

private theorem decode_surjective : Function.Surjective dec := by
  intro m
  by_cases pos : 0 < m
  · let n := m.toNat
    have eq : (n : ℤ) = m := Int.toNat_of_nonneg pos.le
    refine ⟨2*n-1,?_⟩
    unfold dec
    rw [if_pos (by omega : (2*n-1)%2=1)]
    omega
  · let n := (-m).toNat
    have eq : (n : ℤ) = -m := Int.toNat_of_nonneg (by omega)
    refine ⟨2*n,?_⟩
    unfold dec
    rw [if_neg (by omega : (2*n)%2≠1)]
    omega

private noncomputable def term (S : Set ℕ) (n : ℕ) : ℤ := (H S n).headD 0

private def eligible (S : Set ℕ) (n : ℕ) : Set ℕ :=
  {i | dec i ∉ H S n ∧ (dec i-term S n).natAbs ∈ S}

private noncomputable def nextIndex (S : Set ℕ) (n : ℕ) : ℕ := sInf (eligible S n)

private theorem term_next (S : Set ℕ) (n : ℕ) :
    term S (n+1) = dec (nextIndex S n) := by
  simp only [term,H,List.headD_cons,nextIndex,eligible]

private theorem eligible_nonempty {S : Set ℕ} (steps : S.Infinite) (n : ℕ) :
    (eligible S n).Nonempty := by
  let shift (a : ℕ) : ℤ := term S n+(a:ℤ)
  have inj : Function.Injective shift := by
    intro a b eq
    dsimp [shift] at eq
    omega
  have infinite : (shift '' S).Infinite := steps.image inj.injOn
  have finite : {m : ℤ | m ∈ H S n}.Finite := by
    simpa using (H S n).toFinset.finite_toSet
  obtain ⟨m,hm,fresh⟩ : ∃ m ∈ shift '' S, m ∉ H S n := by
    by_contra! bad
    exact infinite (finite.subset bad)
  obtain ⟨d,dist,rfl⟩ := hm
  obtain ⟨i,eq⟩ := decode_surjective (shift d)
  refine ⟨i,?_⟩
  change dec i ∉ H S n ∧ (dec i-term S n).natAbs ∈ S
  rw [eq]
  refine ⟨fresh,?_⟩
  simpa [shift] using dist

private theorem nextIndex_eligible {S : Set ℕ} (steps : S.Infinite) (n : ℕ) :
    nextIndex S n ∈ eligible S n := Nat.sInf_mem (eligible_nonempty steps n)

private theorem position_in_history (S : Set ℕ) {m n : ℕ} (le : m ≤ n) :
    term S m ∈ H S n := by
  induction le with
  | refl =>
    cases m <;> simp [term,H]
  | step _ ih =>
    rw [H]
    exact List.mem_cons_of_mem _ ih

private theorem history_position (S : Set ℕ) (n : ℕ) {x : ℤ} (h : x ∈ H S n) :
    ∃ m : ℕ, term S m = x := by
  induction n with
  | zero =>
    refine ⟨0,?_⟩
    simpa [term,H,eq_comm] using h
  | succ n ih =>
    rw [H,List.mem_cons] at h
    rcases h with head | rest
    · exact ⟨n+1,head.symm⟩
    · exact ih rest

private theorem different_positions {S : Set ℕ} (steps : S.Infinite) {i j : ℕ}
    (before : i < j) : term S i ≠ term S j := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  intro same
  have ip := position_in_history S (by omega : i ≤ n)
  rw [same,term_next] at ip
  exact (nextIndex_eligible steps n).1 ip

private theorem nextIndex_injective {S : Set ℕ} (steps : S.Infinite) :
    Function.Injective (nextIndex S) := by
  intro i j eq
  have same : term S (i+1) = term S (j+1) := by
    rw [term_next,term_next,eq]
  rcases lt_trichotomy i j with low | eq | high
  · exact (different_positions steps (by omega : (i + 1) < (j + 1)) same).elim
  · exact eq
  · exact (different_positions steps (by omega : (j + 1) < (i + 1)) same.symm).elim

private theorem from_step_progression {S : Set ℕ} (steps : S.Infinite)
    (P : Set ℤ) (missing : (P ∩ (Set.range (term S))ᶜ).Finite)
    (reach : ∀ x : ℤ, {d : ℕ | d ∈ S ∧ x+(d:ℤ) ∈ P}.Infinite) :
    Function.Surjective (term S) := by
  intro x
  by_contra absent
  obtain ⟨i,code⟩ := decode_surjective x
  let shift (d : ℕ) : ℤ := x+(d:ℤ)
  have inj : Function.Injective shift := by
    intro a b eq
    dsimp [shift] at eq
    omega
  have infinite : (shift '' {d : ℕ | d ∈ S ∧ x+(d:ℤ) ∈ P}).Infinite :=
    (reach x).image inj.injOn
  have finiteStops : ((nextIndex S) ⁻¹' Set.Iio i).Finite :=
    (Set.finite_Iio i).preimage (nextIndex_injective steps).injOn
  apply infinite
  refine (missing.union (finiteStops.image (term S))).subset ?_
  rintro x' ⟨d,hd,rfl⟩
  by_cases visited : shift d ∈ Set.range (term S)
  · obtain ⟨n,atn⟩ := visited
    apply Or.inr
    refine ⟨n,?_,atn⟩
    have stillMissing : dec i ∉ H S n := by
      intro inH
      obtain ⟨k,fits⟩ := history_position S n inH
      exact absent ⟨k,fits.trans code⟩
    have eligibleHere : i ∈ eligible S n := by
      refine ⟨stillMissing,?_⟩
      rw [code,atn]
      have shape : x-shift d = -(d : ℤ) := by dsimp [shift]; ring
      rw [shape,Int.natAbs_neg,Int.natAbs_natCast]
      exact hd.1
    have le : nextIndex S n ≤ i := Nat.sInf_le eligibleHere
    have unequal : nextIndex S n ≠ i := by
      intro equal
      apply absent
      exact ⟨n+1, by rw [term_next,equal,code]⟩
    exact lt_of_le_of_ne le unequal
  · exact Or.inl ⟨hd.2,visited⟩

private def positiveEvens (cut : ℤ) : Set ℤ := {m : ℤ | cut < m ∧ m%2 = 0}

private theorem square_reach (cut x : ℤ) :
    {d : ℕ | d ∈ Sq ∧ x+(d:ℤ) ∈ positiveEvens cut}.Infinite := by
  let k := x.natAbs + cut.natAbs + 2
  let parity : ℕ := if x%2 = 0 then 0 else 1
  let root (n : ℕ) := 2*(n+k)+parity
  have root_pos (n : ℕ) : 1 ≤ root n := by dsimp [root,k]; omega
  have rise : StrictMono root := strictMono_nat_of_lt_succ fun n => by dsimp [root]; omega
  have squares : StrictMono (fun n => root n ^ 2) := by
    intro n m lt
    exact Nat.pow_lt_pow_left (rise lt) (by decide)
  refine (Set.infinite_range_of_injective squares.injective).mono ?_
  rintro d ⟨n,rfl⟩
  refine ⟨⟨root n,root_pos n,rfl⟩,?_⟩
  let u : ℤ := (n+k : ℕ)
  have rootCast : (root n : ℤ) = 2*u+(parity : ℤ) := by simp [root,u]
  have xLower : -(x.natAbs : ℤ) ≤ x := by
    rw [Int.natCast_natAbs]
    exact neg_abs_le x
  have cutUpper : cut ≤ (cut.natAbs : ℤ) := by
    rw [Int.natCast_natAbs]
    exact le_abs_self cut
  have rootLower : (x.natAbs : ℤ)+(cut.natAbs : ℤ)+1 ≤ (root n : ℤ) := by
    exact_mod_cast (show x.natAbs+cut.natAbs+1 ≤ root n by dsimp [root,k]; omega)
  have rootOrder : (root n : ℤ) ≤ (root n : ℤ)^2 := by
    have one : 1 ≤ (root n : ℤ) := by exact_mod_cast root_pos n
    have nonneg : 0 ≤ (root n : ℤ)*((root n : ℤ)-1) :=
      mul_nonneg (by omega) (by omega)
    nlinarith only [nonneg]
  change cut < x+((root n^2 : ℕ) : ℤ) ∧ (x+((root n^2 : ℕ) : ℤ))%2 = 0
  push_cast
  refine ⟨by omega,?_⟩
  rw [rootCast]
  by_cases xeven : x%2 = 0
  · have parityZero : (parity : ℤ) = 0 := by simp [parity,xeven]
    rw [parityZero,show x+(2*u+0)^2 = x+2*(2*u^2) by ring]
    omega
  · have parityOne : (parity : ℤ) = 1 := by simp [parity,xeven]
    rw [parityOne,show x+(2*u+1)^2 = x+1+2*(2*u^2+2*u) by ring]
    omega

theorem square_from_even_tail (cut : ℤ)
    (missed : {m : ℤ | cut < m ∧ m%2 = 0 ∧ ∀ n, b n ≠ m}.Finite) :
    ∀ m : ℤ, ∃ n, b n = m := by
  have infinite : Sq.Infinite := (square_reach cut 0).mono fun _ h => h.1
  apply from_step_progression infinite (positiveEvens cut) _ (square_reach cut)
  have same : positiveEvens cut ∩ (Set.range (term Sq))ᶜ =
      {m : ℤ | cut < m ∧ m%2 = 0 ∧ ∀ n, b n ≠ m} := by
    ext m
    simp only [positiveEvens,Set.mem_inter_iff,Set.mem_ofPred_eq,Set.mem_compl_iff,
      Set.mem_range,not_exists,term,b,and_assoc]
  rwa [same]

end SquareTailCoverage

namespace OMA.R_oeis_a383442_R1_H2_R1

open OMA.S_oeis_a383442

private theorem dec_injective : Function.Injective dec := by
  intro i j equal
  unfold dec at equal
  split at equal <;> split at equal <;> omega

private theorem decode_range {m : ℤ} {limit : ℕ}
    (low : -(limit : ℤ) ≤ m) (high : m ≤ limit) :
    ∃ i ≤ 2*limit, dec i = m := by
  by_cases positive : 0 < m
  · let a := m.toNat
    have eq : (a : ℤ) = m := Int.toNat_of_nonneg positive.le
    refine ⟨2*a-1,by omega,?_⟩
    unfold dec
    rw [if_pos (by omega : (2*a-1)%2 = 1)]
    omega
  · let a := (-m).toNat
    have eq : (a : ℤ) = -m := Int.toNat_of_nonneg (by omega)
    refine ⟨2*a,by omega,?_⟩
    unfold dec
    rw [if_neg (by omega : (2*a)%2 ≠ 1)]
    omega

private def squareStep (d : ℕ) : Bool := decide (0 < d ∧ d = d.sqrt ^ 2)

private theorem squareStep_iff {d : ℕ} : squareStep d = true ↔ d ∈ Sq := by
  simp only [squareStep,decide_eq_true_eq,Set.mem_ofPred_eq,Sq]
  constructor
  · rintro ⟨pos,eq⟩
    exact ⟨d.sqrt, by
      by_contra! h
      rw [show d.sqrt = 0 by omega] at eq
      omega,eq⟩
  · rintro ⟨k,k1,rfl⟩
    exact ⟨by positivity,by rw [Nat.sqrt_eq']⟩

private structure WalkState where
  used : ℕ
  last : ℤ
deriving DecidableEq

private def valid (s : WalkState) (i : ℕ) : Bool :=
  !(s.used.testBit i) && squareStep (dec i-s.last).natAbs

private def append (s : WalkState) (i : ℕ) : WalkState :=
  ⟨s.used ||| (1 <<< i),dec i⟩

private def checked_move (s : WalkState) (i : ℕ) : Bool :=
  valid s i && (List.range i).all (fun j => !valid s j)

private def replay (s : WalkState) : List ℕ → Option WalkState
  | [] => some s
  | i :: tail => if checked_move s i then replay (append s i) tail else none

private def Correct (s : WalkState) (n : ℕ) : Prop :=
  s.last = (H Sq n).headD 0 ∧
    ∀ i, s.used.testBit i = true ↔ dec i ∈ H Sq n

private theorem valid_iff {s : WalkState} {n i : ℕ} (good : Correct s n) :
    valid s i = true ↔ dec i ∉ H Sq n ∧ (dec i - (H Sq n).headD 0).natAbs ∈ Sq := by
  simp only [valid,Bool.and_eq_true,Bool.not_eq_true',squareStep_iff,good.1]
  exact and_congr_left' (by rw [← good.2]; cases s.used.testBit i <;> simp)

private theorem step_correct {s : WalkState} {n i : ℕ} (good : Correct s n)
    (ok : checked_move s i = true) : Correct (append s i) (n+1) := by
  let eligible : Set ℕ := {j | dec j ∉ H Sq n ∧ (dec j - (H Sq n).headD 0).natAbs ∈ Sq}
  have checks : valid s i = true ∧ (List.range i).all (fun j => !valid s j) = true := by
    simpa only [checked_move,Bool.and_eq_true] using ok
  have member : i ∈ eligible := (valid_iff good).mp checks.1
  have minimal : ∀ j ∈ eligible, i ≤ j := by
    intro j hj
    by_contra! early
    have no := List.all_eq_true.mp checks.2 j (List.mem_range.mpr early)
    simp only [(valid_iff good).mpr hj,Bool.not_true,Bool.false_eq_true] at no
  have least : sInf eligible = i :=
    le_antisymm (csInf_le' member) (le_csInf ⟨i,member⟩ minimal)
  have next : H Sq (n+1) = dec i :: H Sq n := by
    rw [H]
    change dec (sInf eligible) :: H Sq n = dec i :: H Sq n
    rw [least]
  refine ⟨by simp [append,next],?_⟩
  intro j
  simp only [append,Nat.testBit_lor,Bool.or_eq_true,Nat.shiftLeft_eq,Nat.one_mul,
    Nat.testBit_two_pow,decide_eq_true_eq,next,List.mem_cons,good.2]
  constructor
  · rintro (existing | rfl)
    · exact Or.inr existing
    · exact Or.inl rfl
  · rintro (equal | existing)
    · exact Or.inr (dec_injective equal.symm)
    · exact Or.inl existing

private theorem replay_sound {s result : WalkState} {rows : List ℕ} {n : ℕ}
    (good : Correct s n) (replayed : replay s rows = some result) :
    Correct result (n+rows.length) := by
  induction rows generalizing s n with
  | nil =>
    simp only [replay,Option.some.injEq] at replayed
    subst result
    simpa using good
  | cons i tail ih =>
    by_cases pass : checked_move s i = true
    · have next := step_correct good pass
      have rest : replay (append s i) tail = some result := by
        simpa only [replay,pass,if_true] using replayed
      simpa only [List.length_cons,Nat.add_right_comm,Nat.add_assoc] using ih next rest
    · simp [replay,pass] at replayed

private theorem start_correct : Correct ⟨1,0⟩ 0 := by
  refine ⟨by simp [H],?_⟩
  intro j
  have zero : dec 0 = 0 := by decide
  change (1 : ℕ).testBit j = true ↔ dec j ∈ H Sq 0
  rw [show (1 : ℕ) = 2^0 by rfl,Nat.testBit_two_pow,decide_eq_true_eq]
  simp only [H,List.mem_singleton]
  rw [← zero,dec_injective.eq_iff]
  exact eq_comm

private theorem recorded_appears (n : ℕ) {m : ℤ} (recorded : m ∈ H Sq n) :
    ∃ k : ℕ, b k = m := by
  induction n with
  | zero =>
    have eq : m = 0 := by simpa [H] using recorded
    exact ⟨0,by simp [b,H,eq]⟩
  | succ n ih =>
    rw [H,List.mem_cons] at recorded
    rcases recorded with first | prior
    · exact ⟨n+1,by simpa [b,H] using first.symm⟩
    · exact ih prior


private def state0 : WalkState := ⟨1,0⟩

private def rows1 : List ℕ := [1,3,4,2,5,7,9,8,6,11,13,15,16,14,12,10,18,20,22,24,25,17,19,21,23,26,28,30,32,34,36,35,27,29,31,33,38,40,42,44,46,48,49,41,39,37,45,43]

private def state1 : WalkState := ⟨985162418487295,22⟩

set_option maxRecDepth 11000 in
set_option maxHeartbeats 30000000 in
private theorem batch1 : replay state0 rows1 = some state1 := by decide +kernel


private def rows2 : List ℕ := [51,53,55,47,50,52,54,56,58,60,62,64,63,61,59,57,65,67,69,71,73,75,77,79,81,80,72,70,68,66,74,76,78,83,85,87,89,91,93,95,97,99,100,82,84,86,88,90]

private def state2 : WalkState := ⟨2114401587099429509527704174591,-45⟩

set_option maxRecDepth 11000 in
set_option maxHeartbeats 30000000 in
private theorem batch2 : replay state1 rows2 = some state2 := by decide +kernel


private def rows3 : List ℕ := [92,94,96,98,101,103,105,107,109,111,113,115,117,119,121,120,102,104,106,108,110,112,114,116,118,123,125,127,129,131,133,135,137,139,141,143,144,126,124,122,130,128,136,134,132,140,138,146]

private def state3 : WalkState := ⟨128229284891551083063830380067728078659387391,-73⟩

set_option maxRecDepth 11000 in
set_option maxHeartbeats 30000000 in
private theorem batch3 : replay state2 rows3 = some state3 := by decide +kernel


private def rows4 : List ℕ := [148,150,142,145,147,149,151,153,155,157,159,161,163,165,167,169,168,160,152,154,156,158,166,164,162,170,172,174,176,178,180,182,184,186,188,190,192,194,196,195,177,175,173,171,179,181,183,185]

private def state4 : WalkState := ⟨184193704047752913663806445887249961397503492573491512737791,93⟩

set_option maxRecDepth 11000 in
set_option maxHeartbeats 30000000 in
private theorem batch4 : replay state3 rows4 = some state4 := by decide +kernel


private def rows5 : List ℕ := [187,189,191,193,198,200,202,204,206,208,210,212,214,216,218,220,222,224,225,207,199,197,205,203,201,209,211,213,215,217,219,221,223,226,228,230,232,234,236,238,240,242,244,246,248,250,252,254]

private def state5 : WalkState := ⟨38597363150998589586925367788674676183142343351579239806594054618914003877887,-127⟩

set_option maxRecDepth 11000 in
set_option maxHeartbeats 30000000 in
private theorem batch5 : replay state4 rows5 = some state5 := by decide +kernel


private def rows6 : List ℕ := [256,255,237,229,227,235,233,231,239,241,243,245,247,249,251,253,258,260,262,264,266,268,270,272,274,276,278,280,282,284,286,288,289,257,259,261,263,265,267,269,271,273,275,277,279,281,283,285]

private def state6 : WalkState := ⟨1740631327434253247543837868513872940351596527790717011041623919126058239543866814365695,143⟩

set_option maxRecDepth 11000 in
set_option maxHeartbeats 30000000 in
private theorem batch6 : replay state5 rows6 = some state6 := by decide +kernel


private def rows7 : List ℕ := [287,290,292,294,296,298,300,302,304,306,308,310,312,314,316,318,320,322,324,323,291,293,295,297,299,301,303,305,307,309,311,313,315,317,319,321,326,328,330,332,334,336,338,340,342,344,346,348]

private def state7 : WalkState := ⟨764499561447218887026647843980927179407410885484941946383492492564084775466505344350172051281637489508351,-174⟩

set_option maxRecDepth 11000 in
set_option maxHeartbeats 30000000 in
private theorem batch7 : replay state6 rows7 = some state7 := by decide +kernel


private def rows8 : List ℕ := [350,352,354,356,358,360,361,329,327,325,333,331,339,337,335,343,341,349,347,345,353,351,359,357,355,363,365,367,369,371,373,375,377,379,381,383,385,387,389,391,393,395,397,399,400,368,366,364]

private def state8 : WalkState := ⟨4303749797603756014015571695546404578533112678616769434549505497286338857758267168854736837061984181181633929110685220863,-182⟩

set_option maxRecDepth 11000 in
set_option maxHeartbeats 30000000 in
private theorem batch8 : replay state7 rows8 = some state8 := by decide +kernel


private def rows9 : List ℕ := [362,370,372,374,376,378,380,382,384,386,388,390,392,394,396,398,401,403,405,407,409,411,413,415,417,419,421,423,425,427,429,431,433,435,437,439,441,440,408,406,404,402,410,412,414,416,418,420]

private def state9 : WalkState := ⟨10410454088439283745908100866122700548142914588538507863167926251909652062329016877882453903419017350661413847734555883688089123553279,-210⟩

set_option maxRecDepth 11000 in
set_option maxHeartbeats 30000000 in
private theorem batch9 : replay state8 rows9 = some state9 := by decide +kernel


private def rows10 : List ℕ := [422,424,426,428,430,432,434,436,438,443,445,447,449,451,453,455,457,459,461,463,465,467,469,471,473,475,477,479,481,483,484,452,444,442,450,448,446,454,456,458,460,462,464,466,468,470,472,474]

private def state10 : WalkState := ⟨83311664436558042674996376070105125784665712932371417588553751360002108279752494986960669125506941980327881224302539248522267850941006114111619071,-237⟩

set_option maxRecDepth 11000 in
set_option maxHeartbeats 30000000 in
private theorem batch10 : replay state9 rows10 = some state10 := by decide +kernel


private def rows11 : List ℕ := [476,478,480,482,485,487,489,491,493,495,497,499,501,503,505,507,509,511,513,515,517,519,521,523,525,527,529,528,496,488,486,494,492,490,498,500,502,504,506,508,510,512,514,516,518,520,522,524]

private def state11 : WalkState := ⟨3295102876862692663191312383559068744289328944068786596509342460409060728030874905018828627517498186389102229467910811857818554239863989030035533579735227432959,-262⟩

set_option maxRecDepth 11000 in
set_option maxHeartbeats 30000000 in
private theorem batch11 : replay state10 rows11 = some state11 := by decide +kernel


private def rows12 : List ℕ := [526,531,533,535,537,539,541,543,545,547,549,551,553,555,557,559,561,563,565,567,569,571,573,575,576,544,536,534,532,530,538,540,542,550,548,546,554,552,560,558,556,564,562,570,568,566,574,572]

private def state12 : WalkState := ⟨494660802946209068121005042039294380070262698202423679828126112185794450213063734340632802122486089979195342852032278678702730068613502419935092310203786335833213544297398271,-286⟩

set_option maxRecDepth 11000 in
set_option maxHeartbeats 30000000 in
private theorem batch12 : replay state11 rows12 = some state12 := by decide +kernel


private def rows13 : List ℕ := [579,577,585,583,581,589,587,595,593,591,599,597,605,603,601,609,607,615,613,611,619,617,625,623,621,628,578,580,582,584,586,588,590,592,594,596,598,600,602,604,606,608,610,612,614,616,618,620]

private def state13 : WalkState := ⟨1305324731146486821739531976423346898525208046125953654454953914041311788714030471755765765567027492459862416145399400895315753380215293311572836299816765076137159731205062375092375047372799,-310⟩

set_option maxRecDepth 11000 in
set_option maxHeartbeats 30000000 in
private theorem batch13 : replay state12 rows13 = some state13 := by decide +kernel


private def rows14 : List ℕ := [622,624,626,634,632,630,638,636,644,642,640,648,646,654,652,650,658,656,664,662,660,668,666,674,672,670,678,673,641,633,631,629,627,635,637,639,647,645,643,651,649,657,655,653,661,659,667,665]

private def state14 : WalkState := ⟨1398592912666806755260822634518907156781686844002740998604318003641970274580513247074120708822679551472448210049415651955400747194060144426259501307241820045600716101864576564925067713952498198030260895743,333⟩

set_option maxRecDepth 11000 in
set_option maxHeartbeats 30000000 in
private theorem batch14 : replay state13 rows14 = some state14 := by decide +kernel


private def rows15 : List ℕ := [663,671,669,677,675,676,684,682,680,688,686,694,692,690,698,696,704,702,700,708,706,714,712,710,718,716,724,722,720,728,726,731,681,679,687,685,683,691,689,697,695,693,701,699,707,705,703,711]

private def state15 : WalkState := ⟨13178743477793201887753862662297816845685117556327937645537611950878468150179332666684062294165895140407100494591538886271981084659879510163390085405850786316316694194242260239648031526203940622061536396810522326160375807,356⟩

set_option maxRecDepth 11000 in
set_option maxHeartbeats 30000000 in
private theorem batch15 : replay state14 rows15 = some state15 := by decide +kernel


private def rows16 : List ℕ := [709,717,715,713,721,719,727,725,723,734,732,730,738,736,744,742,740,748,746,754,752,750,758,756,764,762,760,768,766,774,772,770,778,776,784,782,780,787,737,729,747,739,741,733,735,743,745,753]

private def state16 : WalkState := ⟨949627706553879257149137839599521472609894109984303056569086636721902142292293599893209635687154899062487269968988383397444734037796748606467576129215797428641213209554136629054229215886567014398725183748166711047103140849551186132467711,377⟩

set_option maxRecDepth 11000 in
set_option maxHeartbeats 30000000 in
private theorem batch16 : replay state15 rows16 = some state16 := by decide +kernel


private def rows17 : List ℕ := [751,749,757,755,763,761,759,767,765,773,771,769,777,775,783,781,779,788,786,794,792,790,798,796,804,802,800,808,806,814,812,810,818,816,824,822,820,828,826,834,832,830,838,836,844,837,805,797]

private def state17 : WalkState := ⟨120665248510055380720071230999938394787021686003093209349883484115975198390700413709625407842510155626959244222382357128305360113888037456461406099007938893247613065761039895798620075039743025188412962172881947204435064020999871133420533586562229790048255,399⟩

set_option maxRecDepth 11000 in
set_option maxHeartbeats 30000000 in
private theorem batch17 : replay state16 rows17 = some state17 := by decide +kernel


private def rows18 : List ℕ := [789,791,793,785,803,795,813,811,809,801,799,807,815,817,819,821,823,825,827,829,831,833,835,843,841,839,842,840,848,846,854,852,850,858,856,864,862,860,868,866,874,872,870,878,876,884,882,880]

private def state18 : WalkState := ⟨171970876020802567347285656029907449077182168703021972146795017298127472440504317605605817481221193040699533072084727346190188194761230268018183805419048158742642956043009881324952612812142321992259337747853329347891081112235839944559839455245720359418597085945004031,-440⟩

set_option maxRecDepth 11000 in
set_option maxHeartbeats 30000000 in
private theorem batch18 : replay state17 rows18 = some state18 := by decide +kernel


private def rows19 : List ℕ := [888,886,894,892,890,898,896,903,853,845,847,849,851,859,857,855,863,861,869,867,865,873,871,879,877,875,883,881,889,887,885,893,891,899,897,895,904,902,900,908,906,914,912,910,918,916,924,922]

private def state19 : WalkState := ⟨180220739619971200694424633288854976951761533698748046781639122992576027468842700671943390901000909385447985409097038023158387071406799543755804049422610747488013848678779573533377116798096682827509544530312764661904222963572541702689717720832712290163250920294464645445980258303,-461⟩

set_option maxRecDepth 11000 in
set_option maxHeartbeats 30000000 in
private theorem batch19 : replay state18 rows19 = some state19 := by decide +kernel


private def rows20 : List ℕ := [920,928,926,934,932,930,938,936,944,942,940,948,946,954,952,950,958,956,964,957,907,905,913,911,909,901,919,917,915,923,921,929,927,925,933,931,939,937,935,943,941,949,947,945,953,951,959,961]

private def state20 : WalkState := ⟨184856425153743732555453222170007478271933428205005299025275600610258120477975645131144635780949382104680002629764533174604991128380571190196026196526930644551733923871049347785361541277576955142192167288808923624260223685647334034127126334830926941468326170421384264721208436066409120792575,481⟩

set_option maxRecDepth 11000 in
set_option maxHeartbeats 30000000 in
private theorem batch20 : replay state19 rows20 = some state20 := by decide +kernel


private def rows21 : List ℕ := [960,962,970,968,966,955,963,965,967,969,971,973,975,977,979,981,983,985,987,989,991,993,995,997,999,1001,1003,1005,1007,1009,1011,1013,1015,1017,1019,1021,1023,1024,974,972,980,978,976,984,982,990,988,986]

private def state21 : WalkState := ⟨299615522491004586277622054206353406762631603398736053941465937443144959524407217866036734632309413926029562952488711233045289547310318658395531056841811792680001924984065610583972750097677181091096767344461929122742030401538977121815113996160708863952038693477658409146899761678274045184689948553067985108991,-493⟩

set_option maxRecDepth 11000 in
set_option maxHeartbeats 30000000 in
private theorem batch21 : replay state20 rows21 = some state21 := by decide +kernel


private def rows22 : List ℕ := [994,992,1000,998,996,1004,1002,1010,1008,1006,1014,1012,1020,1018,1016]

private def state22 : WalkState := ⟨314596298600905283852628408388079328383145971314903650228502642026032182659626685482239835314213188036960199289774938375902882095425229089362483003619079717661093813493514599233528884302180664709042895166148760095466763694099310042579347943446447665035863393698026021919907680392339503533461873576842392240127,-508⟩

set_option maxRecDepth 11000 in
set_option maxHeartbeats 30000000 in
private theorem batch22 : replay state21 rows22 = some state22 := by decide +kernel


private theorem verified_trace : Correct state22 1023 := by
  have s0 : Correct state0 0 := start_correct
  have s1 : Correct state1 48 := replay_sound s0 batch1
  have s2 : Correct state2 96 := replay_sound s1 batch2
  have s3 : Correct state3 144 := replay_sound s2 batch3
  have s4 : Correct state4 192 := replay_sound s3 batch4
  have s5 : Correct state5 240 := replay_sound s4 batch5
  have s6 : Correct state6 288 := replay_sound s5 batch6
  have s7 : Correct state7 336 := replay_sound s6 batch7
  have s8 : Correct state8 384 := replay_sound s7 batch8
  have s9 : Correct state9 432 := replay_sound s8 batch9
  have s10 : Correct state10 480 := replay_sound s9 batch10
  have s11 : Correct state11 528 := replay_sound s10 batch11
  have s12 : Correct state12 576 := replay_sound s11 batch12
  have s13 : Correct state13 624 := replay_sound s12 batch13
  have s14 : Correct state14 672 := replay_sound s13 batch14
  have s15 : Correct state15 720 := replay_sound s14 batch15
  have s16 : Correct state16 768 := replay_sound s15 batch16
  have s17 : Correct state17 816 := replay_sound s16 batch17
  have s18 : Correct state18 864 := replay_sound s17 batch18
  have s19 : Correct state19 912 := replay_sound s18 batch19
  have s20 : Correct state20 960 := replay_sound s19 batch20
  have s21 : Correct state21 1008 := replay_sound s20 batch21
  have s22 : Correct state22 1023 := replay_sound s21 batch22
  exact s22

private theorem covered_bits :
    state22.used &&& ((2 : ℕ)^1021-1) = (2 : ℕ)^1021-1 := by decide +kernel

set_option maxRecDepth 18000 in
theorem within_range {m : ℤ} (low : -510 ≤ m) (high : m ≤ 510) :
    ∃ n : ℕ, b n = m := by
  obtain ⟨i,hi,decode⟩ := decode_range (limit := 510) low high
  let mask := (2 : ℕ)^1021-1
  have bit : mask.testBit i = true := by
    change ((2 : ℕ)^1021-1).testBit i = true
    rw [Nat.testBit_two_pow_sub_one]
    exact decide_eq_true (by omega)
  have bitEqual : (state22.used &&& mask).testBit i = mask.testBit i :=
    congrArg (fun x => x.testBit i) covered_bits
  rw [Nat.testBit_land,bit,Bool.and_true] at bitEqual
  have occurs := (verified_trace.2 i).mp bitEqual
  rw [decode] at occurs
  exact recorded_appears _ occurs

/-- At most finitely many multiples of four above 510 are missed. -/
def H1 : Prop := {m : ℤ | 510 < m ∧ m%4 = 0 ∧ ∀ n, b n ≠ m}.Finite

/-- At most finitely many even nonmultiples of four above 510 are missed. -/
def H2 : Prop := {m : ℤ | 510 < m ∧ m%4 = 2 ∧ ∀ n, b n ≠ m}.Finite

theorem main : H1 → H2 → OMA.R_oeis_a383442_R1.H2 := by
  intro zero two
  apply SquareTailCoverage.square_from_even_tail 510
  refine (zero.union two).subset ?_
  intro m h
  rcases h with ⟨large,even,missed⟩
  have residues : m%4 = 0 ∨ m%4 = 2 := by omega
  rcases residues with residue | residue
  · exact Or.inl ⟨large,residue,missed⟩
  · exact Or.inr ⟨large,residue,missed⟩

end OMA.R_oeis_a383442_R1_H2_R1

