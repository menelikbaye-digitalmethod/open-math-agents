import OMAReductions.R_oeis_a365020_R2

/-!
# OEIS A365020, step R2.H2: exactly 35 of the indices below 78 are terms

`k` is a term when `k ^ 5` is a sum of seven positive fifth powers. The 35 terms below `78`
come with explicit representations (table `W`). For the other 43 indices the claim is that no
representation exists; this is settled by a search `go` that is proved sound and complete here
(`go_sound`, `go_complete`) and evaluated by the kernel (`decide +kernel`).

The search lists the seven parts in nonincreasing order (any representation can be sorted),
tries the largest part from the top down, and stops as soon as `c` parts no larger than the
current one cannot reach the remainder. A remainder that must be a sum of two fifth powers is
first tested against two bitmasks of the residues of `a ^ 5 + b ^ 5` (`1 ≤ a, b ≤ 77`) modulo
the primes 16381 and 16369; the masks are only used as a necessary condition, checked for all
5929 pairs by `filt_all`.
-/

namespace OMA.Q5A365020R2H2

open OMA.S_oeis_a365020

/-! ## A verified search for sums of fifth powers -/

/-- Bitmask of the residues mod 16381 of `a ^ 5 + b ^ 5`, `1 ≤ a, b ≤ 77`. -/
def mask1 : ℕ := 0x20000100001040808001000801040b0000490200200810050a48e814801c2200000000410011081c00460689081a00b40800000004080002040030200018040042980800000000008014000c2008c850000300008800000844c1c02040290040940210004d11001418422240000100401842040029120000a00021010800008010c01800020003820000080428200244141000008608c052042240400104022020401400003400001098006023580a84000100040010175488080000800510402000003004000002821001220000900020a50200c502021405001803002000800004200028c00006206000040004004140400011201021400884280000001005001000080a8000804048020000181010040800608204100421010010011e0c008318401407238280090c0000404000481001661124990a000280aa00100000580480140201018800800010120800000820204930c60834212811103000020a02836100082010010448003a21830010c18100484204000910c0900044080001082009023000414005001108001000000c40830120110087a08000004600000200330008084410402020820804200000880000048404084083502040024005020080180244008280025832082000085200040200520360000a4081102294006284040202001004480040266810080401041080000018680000002006040800811400c0010020c0188200610708409002000808491000b00818001000000080801a60000808201000500102001e413c0040200420401030210800240e00020290102808684050000110004100a0000000001001011000c14025580082443021000200452a208200085108a82000006880840450054200956e010280008820842420024410018a00080e092c580080c820888880401e215020804a0400a80005021014002008003021d8205006b0120641cc78285000004848042a00280000040040312000180000688200040005200100010000000a168d41a04800520000540d000300803082000000141080000048001004449801230a1c0486004202002100ec08004040009400380024ca2410400000044c09008c1c1472114420210108008e04002300844000007082081020210410820220440602a012050c40144040401028000615000008464280810802204820100000201000210204608041804000170c11a90110000804200000000801815142544c0080a2000002020420004810401005840000000002002000804000408000000e79004738800001000000041490080930103080090020041410002410440600001c90a340022021050230081b1b42a0242022402000840006111020800012cc0840020091610000080060400404118030300204000080101653040910ea06040502232126649094000042244100202000e0340800104000000101004202004c00080188c0a808608030c000301001420020404000000040187008180155100107200000040000800c10910460428000002001000000006000000220ca101004009958c10a04012080000008020188008080000020000000001400218080507000080ab818090d998100002000be82008904000000000120201808018004340502600014084010060060710c002042082028282000001080000008140040680204000080a8080082606002104064883040105020000010004088000082040200040040046886060001000818804000c022900001001820800602000012c888144042d20001610800259e40840d240090300008010000c04000816000110000010028329c0081a048208020002402300420084802820001082006600800085803a200120840020a2060604801812447800030908022089730026008001408040420c0001080e0019412a002402e0070808408001025000008204001342c8204221008004004c8000076110011095210204020001201000000018221009200011000000438252a0c0050c80800000038306818180c00242240000000422040400001208a04000a390000453150100800000a0c608008200131000041004049020080000300220244408408013080000300840482078040424c08181020050840170002001400300ba28440004e14a80080000001011001400408000000102008080238d0008c4000034020012282e1c280440400d00000002010111200000040a000a0000035440440010850809401429913680d000080200100024810000800000984000901a9641010550000a040a2120044140a2061082a0001815000c0042021003aa20020848c00890350002001510000104060011840040800810144c0020100005100880046030e0888810080489101600210252a504100010000014000100020d8408001215095320474ea8c3200008080000004d0220020000000008412601801285800800008600042d0002805810083040449148114028020122020400940000000000002100009081710100020a0000021050002085082042060540001042020000820000020001042000000004640482819acd320980018000050100c0000c08010044082011080801410038004400204108850004c804000407000300000020688002608820a940040a80200000001142000042040050900400008208010000000000154000025a803000001008008a00122000011408000200201202f0882c408010000800010506200804000000000200a00c2008000049400422810400000410c020c0080025804000400800c40000190a20800008011921604000048d10040b800318a900c60a101815180081420000a10210208000300288201202053b4940446201111084

/-- Bitmask of the residues mod 16369 of `a ^ 5 + b ^ 5`, `1 ≤ a, b ≤ 77`. -/
def mask2 : ℕ := 0x18004a0000400010800213022980c0221144210000308940a2002035200108430401422808100452002040c00c1b402100000808040000002222a02004050001288c0207440950080812000a81030000800424040000105000000a000108301400000000959001240381450000a8006001402000110102408000001804132aa408840408c001220022228091400a3000804800004001201048048310181010084406c0000010850451050980801000402500013429060400049088610a0882001028921026420a28005840c004200a400050001d400400a0142280050061010c00040602380040008a00000255004404c00008007900408a008a62901080024040012b2001806080010a00081015004004211102400001002402030616700002701c90044020b0008008020000020021832022800002e0086001100e00250900050041218950011200c402000000d0400010228004000a000a0101054280100001141040a001281304008000602200a3010000120801088080860000582000800132550082100895500024080280155020588a010080904066b08002800610a00988000004820000013294028824348c1100044000601002000041402248031080010000200020844000280604000100a00040840021142020220e2500004400040821000004240024010008a000a110408000040002c84f40008a6242080850092000202d8b0020084050820089a1032c014014010010018040100002110408042c10040088000002280008124022c804200000004760002805080040020000450110510110020130808c08100000000822000050000040828450006022a020400828402810608a000442a1005004a48000022c22062800000800004010d418400000838e01060050408000e04048c000040080842800800000000800c000e00000460000a0012004918600081284400201420000000008808280402008000e02000000200800100a000140040c10002300802102a00000a000028a0202000600008c00208e2018092248110805081414045060004020040405204481c854080000004420101800a228a003800d2208200000001080082000f0453c050415200100180800800b4c820920850000040008000200200000005802884002891090045a00026010044488020104020110001800c8109110041080040229300a08108c4079006a980201810801914810004000401400400000c41311560004522801011740400a004001015400001001230a002282281008914a800280504080002008800810009440000000400442000400401018008000182020104000000000020b1045712a0002401194000010ab108d00041400000022848884008a0001216ce0400251402000000000020c15004020423000020055500451a3c7010814800441138080028002022883014280a0a01401200080020445180520020040040380004000000221000000000024581400040020400600000190000060422a860404801228400000020846400a80840040a201384220241128024c022030023007840000509000201103820070453a008012608000061b0800ac40a224490117a024a00c800002026000080205140066003000020428a000000220102020008018040400006048008a0505090008520022284d8008000108282401504cd000950104000c0032464802883090442c00a3010000cba00010002082046aac4804442041014020029012825d0011000052009428c0040468a00450000000ac00081c4000904020202860020000880010814120000002915000000000000001812514038ca800000820060000300141020304005240200840451100410820802018108228040000a2820224000080888500002880040028084c404108200d81404800008402814580008800082090102241c002038008008c00000b800840006000039000400298428000001440040426808a000000501400202000086c00480040400c0000000d504008200355908041180820000010000c0018020080ca0018080420898040040110a000c0e408c40410020214080200222201d100c82a0060028404010021000084141000022008821040000003800080000c0e5042120c800040220000831810000820048420000447018100410000021410a209820002002500002308002c801200115140028900004210182224000a2158155000808a00000b45289210098e4000a21140211004061800800846280400010400110540110138181911400028400080a00120092241001000010002801082860080241018140084080108245200000086001010420000002040810008080028001880004441004400c00240048000c0102004014002140002080880102080000000602440541113c140005000040040000000000010000050020000a000604080020400080288020020560000020063100e01000900042814800200004000101002003882003801028400010022906502000080a01110020000a0048005031445040874001a28c1a0102018021200000880410000604820610002105801130012c41101b40000c104580404c021804404000002902100474000a10000830cc04000816281108c04a00800a04d022008a00083001c000c8820008001810000802408b4010c80200840081400862020001c1140004142000b11005b402000045400140a6000d1004009084540880442044a20070040e2410884180a068019000042101002014020004214005574114298029154a04002a600a00900000a0024280808a040a002aa011a00422b1000000004080480000462404000211118ab9520c50229048a014

/-- A necessary condition for `t` to be a sum of two positive fifth powers below `78`. -/
def filt (t : ℕ) : Bool := Nat.testBit mask1 (t % 16381) && Nat.testBit mask2 (t % 16369)

/-- Try the largest part `y + 1 = m, m - 1, …`; stop once `c` parts of size at most `y + 1`
cannot reach `t`. -/
def loop (f : ℕ → ℕ → Bool) (c t : ℕ) (y : ℕ) : Bool :=
  Nat.rec (motive := fun _ => Bool) false
    (fun y r => Nat.ble t (c * (y + 1) ^ 5) &&
      ((Nat.ble ((y + 1) ^ 5) t && f (t - (y + 1) ^ 5) (y + 1)) || r)) y

/-- `go j t m`: is `t` a sum of `j` fifth powers of integers in `[1, m]`?
(Parts are tried in nonincreasing order; two-part sums are first filtered by `filt`.) -/
def go (j : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun t _ => t == 0)
    (fun j g t m => (!Nat.beq j 1 || filt t) && loop g (j + 1) t m) j

theorem loop_zero (f : ℕ → ℕ → Bool) (c t : ℕ) : loop f c t 0 = false := rfl

theorem loop_succ (f : ℕ → ℕ → Bool) (c t y : ℕ) :
    loop f c t (y + 1) = (Nat.ble t (c * (y + 1) ^ 5) &&
      ((Nat.ble ((y + 1) ^ 5) t && f (t - (y + 1) ^ 5) (y + 1)) || loop f c t y)) := rfl

theorem go_zero (t m : ℕ) : go 0 t m = (t == 0) := rfl

theorem go_succ (j t m : ℕ) :
    go (j + 1) t m = ((!Nat.beq j 1 || filt t) && loop (go j) (j + 1) t m) := rfl

theorem filt_all : ((List.range 77).all fun a => (List.range 77).all fun b =>
    filt ((a + 1) ^ 5 + (b + 1) ^ 5)) = true := by
  decide +kernel

theorem filt_ok (a b : ℕ) (ha : 0 < a) (ha' : a ≤ 77) (hb : 0 < b) (hb' : b ≤ 77) :
    filt (a ^ 5 + b ^ 5) = true := by
  have h := filt_all
  simp only [List.all_eq_true, List.mem_range] at h
  have := h (a - 1) (by omega) (b - 1) (by omega)
  rwa [Nat.sub_add_cancel ha, Nat.sub_add_cancel hb] at this

/-- `t` is a sum of `j` positive fifth powers. -/
def Rep (j t : ℕ) : Prop :=
  ∃ l : List ℕ, l.length = j ∧ (∀ x ∈ l, 0 < x) ∧ (l.map (· ^ 5)).sum = t

theorem loop_sound (f : ℕ → ℕ → Bool) (c t : ℕ) :
    ∀ m, loop f c t m = true → ∃ y, 0 < y ∧ y ^ 5 ≤ t ∧ f (t - y ^ 5) y = true := by
  intro m
  induction m with
  | zero => simp [loop_zero]
  | succ m ih =>
    intro h
    rw [loop_succ] at h
    simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq] at h
    rcases h.2 with ⟨h1, h2⟩ | h
    · exact ⟨m + 1, by omega, h1, h2⟩
    · exact ih h

theorem go_sound : ∀ j t m, go j t m = true → Rep j t := by
  intro j
  induction j with
  | zero =>
    intro t m h
    rw [go_zero, beq_iff_eq] at h
    exact ⟨[], rfl, by simp, by simp [h]⟩
  | succ j ih =>
    intro t m h
    rw [go_succ, Bool.and_eq_true] at h
    obtain ⟨y, hy, hyt, hf⟩ := loop_sound _ _ _ m h.2
    obtain ⟨l, hl, hpos, hsum⟩ := ih _ _ hf
    refine ⟨y :: l, by simp [hl], ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hy
      · exact hpos x hx
    · simp only [List.map_cons, List.sum_cons, hsum]
      omega

theorem loop_complete (f : ℕ → ℕ → Bool) (c t y : ℕ) (hy : 0 < y) (hc : t ≤ c * y ^ 5)
    (hyt : y ^ 5 ≤ t) (hf : f (t - y ^ 5) y = true) :
    ∀ m, y ≤ m → loop f c t m = true := by
  intro m
  induction m with
  | zero => intro h; omega
  | succ m ih =>
    intro hym
    have hp : c * y ^ 5 ≤ c * (m + 1) ^ 5 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hym 5)
    rw [loop_succ, Nat.ble_eq.mpr (le_trans hc hp), Bool.true_and]
    rcases Nat.lt_or_ge y (m + 1) with h | h
    · simp [ih (by omega)]
    · have : y = m + 1 := by omega
      subst this
      simp [Nat.ble_eq.mpr hyt, hf]

theorem go_complete : ∀ (l : List ℕ) (m : ℕ), m ≤ 77 → l.Pairwise (fun a b => b ≤ a) →
    (∀ x ∈ l, 0 < x) → (∀ x ∈ l, x ≤ m) → go l.length (l.map (· ^ 5)).sum m = true := by
  intro l
  induction l with
  | nil => intro m _ _ _ _; rfl
  | cons y l ih =>
    intro m hm hs hpos hle
    rw [List.pairwise_cons] at hs
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    rw [go_succ, Bool.and_eq_true]
    have hym : y ≤ m := hle y (by simp)
    have hy0 : 0 < y := hpos y (by simp)
    have hrest : (l.map (· ^ 5)).sum ≤ l.length * y ^ 5 := by
      have := List.sum_le_card_nsmul (l.map (· ^ 5)) (y ^ 5) (by
        intro x hx
        obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
        exact Nat.pow_le_pow_left (hs.1 z hz) 5)
      simpa using this
    constructor
    · match l, hs, hpos with
      | [], _, _ => rfl
      | [z], hs, hpos =>
        have hz : z ≤ y := hs.1 z (by simp)
        have hz0 : 0 < z := hpos z (by simp)
        simp [filt_ok y z hy0 (by omega) hz0 (by omega)]
      | _ :: _ :: _, _, _ => rfl
    · apply loop_complete _ _ _ y hy0 (by rw [Nat.add_mul]; omega) (by omega) _ m hym
      rw [Nat.add_sub_cancel_left]
      exact ih y (by omega) hs.2 (fun x hx => hpos x (by simp [hx])) hs.1

theorem isTerm_to_go (k : ℕ) (hk : k ≤ 77) : IsTerm k → go 7 (k ^ 5) k = true := by
  rintro ⟨y, hpos, hsum⟩
  let l0 : List ℕ := [y 0, y 1, y 2, y 3, y 4, y 5, y 6]
  let l := l0.mergeSort (fun a b => decide (b ≤ a))
  have hp : l.Perm l0 := List.mergeSort_perm _ _
  have hs : l.Pairwise (fun a b => b ≤ a) := by
    have := List.pairwise_mergeSort (le := fun a b : ℕ => decide (b ≤ a))
      (by intro a b c h1 h2; simp only [decide_eq_true_eq] at *; omega)
      (by intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) l0
    simpa using this
  have hsum0 : (l0.map (· ^ 5)).sum = k ^ 5 := by
    simp [l0, hsum, Fin.sum_univ_seven]; ring
  have hsum' : (l.map (· ^ 5)).sum = k ^ 5 := by
    rw [(hp.map _).sum_eq, hsum0]
  have hlen : l.length = 7 := by rw [hp.length_eq]; rfl
  have hpos' : ∀ x ∈ l, 0 < x := by
    intro x hx
    have hx0 := hp.subset hx
    simp only [l0, List.mem_cons, List.not_mem_nil, or_false] at hx0
    rcases hx0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hpos _
  have hle : ∀ x ∈ l, x ≤ k := by
    intro x hx
    have h1 : x ^ 5 ≤ k ^ 5 := by
      rw [← hsum']
      exact List.le_sum_of_mem (List.mem_map_of_mem hx)
    exact (Nat.pow_le_pow_iff_left (by norm_num)).mp h1
  have := go_complete l k hk hs hpos' hle
  rwa [hlen, hsum'] at this

theorem isTerm_of_list (k : ℕ) (l : List ℕ) (hl : l.length = 7) (hpos : ∀ x ∈ l, 0 < x)
    (hsum : (l.map (· ^ 5)).sum = k ^ 5) : IsTerm k := by
  match l, hl with
  | [a, b, c, d, e, f, g], _ =>
    refine ⟨![a, b, c, d, e, f, g], ?_, ?_⟩
    · intro i
      fin_cases i <;> simp <;> apply hpos <;> simp
    · rw [← hsum]
      simp [Fin.sum_univ_seven]
      ring

/-! ## The table below `78` -/

/-- Representations of `k ^ 5` as sums of seven positive fifth powers. -/
def W : List (ℕ × List ℕ) :=
  [ (23, [20, 18, 15, 14, 8, 7, 1]),
    (26, [22, 21, 19, 11, 5, 5, 3]),
    (30, [29, 19, 15, 14, 6, 6, 1]),
    (34, [30, 29, 13, 12, 5, 4, 1]),
    (35, [32, 25, 23, 19, 12, 8, 6]),
    (38, [37, 24, 18, 8, 5, 5, 1]),
    (40, [35, 31, 29, 14, 10, 10, 1]),
    (41, [40, 25, 18, 17, 11, 11, 9]),
    (42, [40, 28, 25, 16, 12, 7, 4]),
    (46, [40, 36, 30, 28, 16, 14, 2]),
    (49, [41, 38, 34, 32, 23, 17, 14]),
    (51, [44, 41, 31, 30, 24, 20, 11]),
    (52, [44, 44, 31, 27, 21, 18, 17]),
    (53, [48, 36, 34, 34, 24, 21, 6]),
    (54, [49, 43, 30, 21, 15, 14, 2]),
    (55, [50, 41, 37, 22, 13, 9, 3]),
    (56, [51, 44, 27, 26, 24, 23, 11]),
    (57, [52, 41, 38, 27, 24, 21, 4]),
    (58, [56, 39, 25, 20, 18, 14, 6]),
    (59, [56, 38, 34, 28, 27, 24, 2]),
    (60, [58, 38, 30, 28, 12, 12, 2]),
    (61, [58, 41, 32, 29, 26, 23, 2]),
    (62, [52, 48, 45, 36, 32, 19, 10]),
    (63, [58, 49, 32, 28, 17, 16, 13]),
    (64, [59, 48, 37, 28, 28, 12, 2]),
    (67, [64, 48, 29, 14, 13, 10, 9]),
    (68, [63, 53, 30, 27, 20, 17, 8]),
    (69, [62, 52, 48, 23, 23, 7, 4]),
    (70, [64, 50, 46, 38, 24, 16, 12]),
    (71, [69, 41, 35, 32, 31, 23, 20]),
    (72, [68, 46, 45, 39, 12, 7, 5]),
    (73, [64, 57, 50, 36, 30, 13, 3]),
    (74, [72, 48, 25, 25, 24, 17, 13]),
    (75, [63, 59, 57, 36, 19, 16, 5]),
    (76, [74, 48, 36, 16, 10, 10, 2]) ]

/-- The indices below `78` that are not terms. -/
def NT : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 27, 28, 29, 31, 32, 33, 36, 37, 39, 43, 44, 45, 47, 48, 50, 65, 66, 77]

theorem W_ok : (W.all fun r => r.2.length == 7 && r.2.all (fun x => decide (0 < x)) &&
    (r.2.map (· ^ 5)).sum == r.1 ^ 5) = true := by
  decide +kernel

theorem cover : ((List.range 78).all fun k => (W.map Prod.fst).contains k || NT.contains k) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem NT_ok : ∀ k ∈ NT, go 7 (k ^ 5) k = false := by
  have h1 : ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 27, 28, 29, 31, 32, 33, 36, 37, 39, 43, 44, 45, 47, 48, 50].all fun k => !go 7 (k ^ 5) k) = true := by decide +kernel
  have h65 : go 7 (65 ^ 5) 65 = false := by decide +kernel
  have h66 : go 7 (66 ^ 5) 66 = false := by decide +kernel
  have h77 : go 7 (77 ^ 5) 77 = false := by decide +kernel
  rw [List.all_eq_true] at h1
  intro k hk
  have hk' : k ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 27, 28, 29, 31, 32, 33, 36, 37, 39, 43, 44, 45, 47, 48, 50] ∨ k = 65 ∨ k = 66 ∨ k = 77 := by
    simp only [NT, List.mem_cons, List.not_mem_nil, or_false] at hk ⊢
    omega
  rcases hk' with h | rfl | rfl | rfl
  · simpa using h1 k h
  · exact h65
  · exact h66
  · exact h77

theorem isTerm_iff (k : ℕ) (hk : k < 78) : IsTerm k ↔ k ∈ W.map Prod.fst := by
  constructor
  · intro h
    have hc := cover
    simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, List.contains_iff_mem] at hc
    rcases hc k hk with h' | h'
    · exact h'
    · have := isTerm_to_go k (by omega) h
      rw [NT_ok k h'] at this
      exact absurd this Bool.false_ne_true
  · intro h
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h
    have hw := W_ok
    simp only [List.all_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hw
    obtain ⟨⟨hl, hp⟩, hs⟩ := hw r hr
    exact isTerm_of_list r.1 r.2 hl hp hs

theorem solution : OMA.R_oeis_a365020_R2.H2 := by
  classical
  unfold OMA.R_oeis_a365020_R2.H2
  rw [Nat.count_eq_card_filter_range]
  rw [Finset.filter_congr (q := fun k => k ∈ W.map Prod.fst)
    (fun k hk => isTerm_iff k (Finset.mem_range.mp hk))]
  decide +kernel

end OMA.Q5A365020R2H2

theorem OMA.solution : OMA.R_oeis_a365020_R2.H2 := OMA.Q5A365020R2H2.solution
