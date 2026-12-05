import OMAStatements.S_oeis_a397780

/-! # Decimal support certificates for OEIS A397780

Each row supplies a digit mask and a nonnegative witness. A witness need not
be minimal; the least eligible integer with the same support is a sequence term.
-/
namespace DigitSupports
open OMA.S_oeis_a397780

/-- Read at most the given number of decimal digits, least significant first. -/
private def readDigits : ℕ → ℕ → List ℕ
  | 0,_ => []
  | k+1,n => if n < 10 then [n] else n%10 :: readDigits k (n/10)

private theorem readDigits_eq (k n : ℕ) (hk : n<10^k) (hpos : 0<k) :
    readDigits k n=decimalDigits n := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    by_cases h : n<10
    · by_cases hn : n=0
      · simp [readDigits,decimalDigits,hn]
      · simp [readDigits,h,decimalDigits,hn]
    · have hn : n≠0 := by omega
      have hq : n/10≠0 := by omega
      have hk' : 0<k := by
        by_contra! he
        simp [show k=0 by omega] at hk
        omega
      have hbound : n/10<10^k := (Nat.div_lt_iff_lt_mul (by decide : 0<10)).mpr
        (by simpa only [pow_succ] using hk)
      simp only [readDigits,if_neg h,ih _ hbound hk',decimalDigits,if_neg hq,if_neg hn]
      exact (Nat.digits_eq_cons_digits_div (by decide : 1<10) hn).symm

private def fastDigits (n : ℕ) := readDigits (n.log2+1) n
private theorem fastDigits_eq (n : ℕ) : fastDigits n=decimalDigits n :=
  readDigits_eq _ _ (Nat.lt_log2_self.trans_le (Nat.pow_le_pow_left (by decide : 2≤10) _)) (by omega)

private def word (n : ℕ) := fastDigits n ++ fastDigits (n*n)
private theorem word_eq (n : ℕ) : word n=combined n := by simp [word,combined,fastDigits_eq]

/-- The bit of weight 2^d records that d occurs. -/
def mask (s : Finset ℕ) : ℕ := (((List.range 10).filter (fun d => d∈s)).map (2^·)).sum

private def seen (w : List ℕ) := (List.range 10).filter (fun d => w.contains d)

def rowOK (r : ℕ × ℕ) : Bool :=
  let w := word r.2
  let ds := seen w
  ((ds.map (2^·)).sum==r.1) && ds.all fun d => decide (d ≤ w.count d)

def rowHasSize (k : ℕ) (r : ℕ × ℕ) : Bool := (seen (word r.2)).length == k

private theorem decimal_lt {n d : ℕ} (h : d∈decimalDigits n) : d<10 := by
  by_cases hn : n=0
  · simp [hn,decimalDigits] at h
    omega
  · apply Nat.digits_lt_base (by decide : 1<10)
    simpa [decimalDigits,hn] using h

private theorem combined_lt {n d : ℕ} (h : d∈combined n) : d<10 := by
  rcases List.mem_append.mp h with h|h <;> exact decimal_lt h

private theorem seen_mem {n d : ℕ} : d∈seen (combined n) ↔ d∈support n := by
  simp only [seen,List.mem_filter,List.mem_range,List.contains_iff_mem,support,List.mem_toFinset]
  exact ⟨And.right, fun h => ⟨combined_lt h,h⟩⟩

theorem row_sound {r : ℕ×ℕ} (h : rowOK r=true) :
    mask (support r.2)=r.1 ∧ eligible r.2 := by
  simp only [rowOK,word_eq,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,decide_eq_true_eq] at h
  refine ⟨?_, fun d hd => h.2 d (seen_mem.mpr hd)⟩
  simpa [mask,seen,support,List.contains_iff_mem] using h.1

theorem size_sound {r : ℕ×ℕ} {k : ℕ} (h : rowHasSize k r=true) :
    (support r.2).card=k := by
  have hs : (seen (combined r.2)).toFinset=support r.2 := by
    ext d
    simpa only [List.mem_toFinset] using (seen_mem (n:=r.2) (d:=d))
  have hn : (seen (combined r.2)).Nodup := List.Nodup.filter _ List.nodup_range
  simpa only [rowHasSize,word_eq,beq_iff_eq,←List.toFinset_card_of_nodup hn,hs] using h

private noncomputable def first (s : Finset ℕ) : ℕ := sInf {n | eligible n ∧ support n=s}

private theorem first_spec {n : ℕ} (h : eligible n) :
    isTerm (first (support n)) ∧ support (first (support n))=support n := by
  let A := {m | eligible m ∧ support m=support n}
  have hf : first (support n)∈A := Nat.sInf_mem (⟨n,h,rfl⟩ : A.Nonempty)
  refine ⟨⟨hf.1, ?_⟩,hf.2⟩
  intro m hm he hs
  exact (Nat.not_le_of_gt hm) (Nat.sInf_le (show m∈A from ⟨he,hs.trans hf.2⟩))

theorem finite_terms : {n | isTerm n}.Finite := by
  have hi : Set.InjOn support {n | isTerm n} := by
    intro a ha b hb he
    rcases lt_trichotomy a b with h|h|h
    · exact False.elim (hb.2 a h ha.1 he)
    · exact h
    · exact False.elim (ha.2 b h hb.1 he.symm)
  apply Set.Finite.of_finite_image (f:=support) _ hi
  apply (Finset.finite_toSet (Finset.range 10).powerset).subset
  rintro _ ⟨n,_,rfl⟩
  apply Finset.mem_powerset.mpr
  intro d hd
  exact Finset.mem_range.mpr (combined_lt (List.mem_toFinset.mp hd))

private theorem table_bound (rows : List (ℕ×ℕ)) (P : ℕ → Prop)
    (hv : rows.all rowOK=true) (hn : (rows.map Prod.fst).Nodup)
    (hP : ∀ r∈rows, P (first (support r.2))) :
    rows.length ≤ {n | isTerm n ∧ P n}.ncard := by
  let w (i : Fin rows.length) := first (support rows[i.val].2)
  have hj (i : Fin rows.length) := row_sound (List.all_eq_true.mp hv _ (List.getElem_mem (n:=i.val) i.isLt))
  have hfirst (i : Fin rows.length) := first_spec (hj i).2
  have hinj : Function.Injective w := by
    intro i j he
    have hm : rows[i.val].1 = rows[j.val].1 := by
      rw [←(hj i).1,←(hj j).1,←(hfirst i).2,←(hfirst j).2]
      exact congrArg (fun m => mask (support m)) he
    let i' : Fin (rows.map Prod.fst).length := ⟨i.val,by simp⟩
    let j' : Fin (rows.map Prod.fst).length := ⟨j.val,by simp⟩
    have eq := (List.nodup_iff_injective_getElem.mp hn) (a₁:=i') (a₂:=j') (by simpa [i',j'] using hm)
    exact Fin.ext (congrArg (fun t : Fin (rows.map Prod.fst).length => t.val) eq)
  have hfin : {n | isTerm n ∧ P n}.Finite := finite_terms.subset (fun _ h => h.1)
  have hb := Set.ncard_le_ncard_of_injOn (s:=Set.univ) (t:={n | isTerm n ∧ P n}) w
    (fun i _ => ⟨(hfirst i).1,hP _ (List.getElem_mem (n:=i.val) i.isLt)⟩) hinj.injOn hfin
  simpa using hb

theorem term_count_ge (rows : List (ℕ×ℕ)) (hv : rows.all rowOK=true)
    (hn : (rows.map Prod.fst).Nodup) :
    rows.length ≤ {n | isTerm n}.ncard := by
  simpa using table_bound rows (fun _ => True) hv hn (fun _ _ => trivial)

end DigitSupports
namespace DigitSupports
open OMA.S_oeis_a397780
private def block00 : List (ℕ × ℕ) :=
  [(1, 0),
   (2, 1),
   (3, 10),
   (7, 1011),
   (15, 10010111),
   (23, 201102),
   (31, 321312),
   (37, 505),
   (39, 5015),
   (43, 550501),
   (45, 235235),
   (46, 33515),
   (47, 335150),
   (53, 452245),
   (55, 1025405),
   (59, 1055050451),
   (60, 2354235),
   (61, 23542350),
   (62, 21341332),
   (63, 213413320),
   (78, 33336363361),
   (79, 333363633610),
   (86, 6664414162),
   (87, 66644141620),
   (91, 6634306),
   (93, 2462442),
   (94, 16316132),
   (95, 163161320),
   (101, 256255),
   (102, 5162525125),
   (103, 51625251250),
   (107, 10056666)]

set_option maxRecDepth 100000 in
private theorem block00_valid : block00.all rowOK = true := by decide +kernel

private def block01 : List (ℕ × ℕ) :=
  [(108, 23523653335),
   (109, 235236533350),
   (110, 3356566),
   (111, 33565660),
   (114, 66645451116),
   (115, 666454511160),
   (116, 25625465),
   (117, 256254650),
   (118, 46524666),
   (119, 465246660),
   (121, 60443656),
   (122, 64463566),
   (123, 644635660),
   (124, 2333526656),
   (125, 23335266560),
   (126, 46425666),
   (127, 66533025),
   (143, 37113030101),
   (150, 2777177421),
   (151, 27771774210),
   (155, 10037304071),
   (157, 2702734302),
   (158, 377774171),
   (159, 3777741710),
   (165, 5002775005005),
   (167, 150700755),
   (171, 733315553751),
   (173, 5777000755),
   (174, 275232115),
   (175, 2752321150),
   (179, 71770575501),
   (181, 474402545)]

set_option maxRecDepth 100000 in
private theorem block01_valid : block01.all rowOK = true := by decide +kernel

private def block02 : List (ℕ × ℕ) :=
  [(182, 2777512271),
   (183, 27775122710),
   (186, 7357537313175771),
   (187, 73575373131757710),
   (188, 7372744235),
   (189, 73727442350),
   (190, 2734177312),
   (191, 7437454751),
   (199, 77627776),
   (203, 17636076),
   (205, 27760263026),
   (206, 266671376),
   (207, 2666713760),
   (211, 7747064074),
   (213, 264664074),
   (214, 1664766424),
   (215, 16647664240),
   (217, 63776467006),
   (218, 646331776),
   (219, 6463317760),
   (220, 4727236262),
   (221, 47272362620),
   (222, 3662612144),
   (223, 20777643376),
   (227, 717757666),
   (229, 756750076),
   (230, 266752275),
   (231, 2667522750),
   (233, 750757666),
   (234, 577637756),
   (235, 5776377560),
   (236, 5266666275)]

set_option maxRecDepth 100000 in
private theorem block02_valid : block02.all rowOK = true := by decide +kernel

private def block03 : List (ℕ × ℕ) :=
  [(237, 52666662750),
   (238, 75317576725),
   (239, 7250356731),
   (241, 77754457474),
   (242, 6675751776),
   (243, 66757517760),
   (244, 744766725),
   (245, 7447667250),
   (246, 162626774475),
   (247, 74246576774),
   (248, 6676476434),
   (249, 66764764340),
   (250, 561671767534),
   (251, 65656513346),
   (252, 7574544526),
   (253, 666736567526),
   (254, 64471523526),
   (255, 27700475746),
   (271, 1838828111),
   (275, 10004441414401),
   (277, 20020202002),
   (279, 102020022),
   (282, 338841141),
   (283, 3388411410),
   (285, 2882438),
   (286, 1218312128),
   (287, 12183121280),
   (293, 500000508805),
   (295, 500881805),
   (299, 3883501133151),
   (301, 2833528205),
   (302, 358123385)]

set_option maxRecDepth 100000 in
private theorem block03_valid : block03.all rowOK = true := by decide +kernel

private def block04 : List (ℕ × ℕ) :=
  [(303, 3581233850),
   (307, 104154155488),
   (309, 242504805),
   (310, 1552821888),
   (311, 15528218880),
   (313, 5480500300888),
   (314, 3848833388),
   (315, 38488333880),
   (316, 288588885),
   (317, 2885888850),
   (318, 5584425828),
   (319, 53158803112),
   (327, 2611288228101),
   (331, 101888668006),
   (333, 60688288686006),
   (334, 6231868361),
   (335, 62318683610),
   (338, 68444641),
   (339, 684446410),
   (341, 20640886808),
   (342, 6842281668),
   (343, 68422816680),
   (345, 66608038808),
   (346, 431838683844),
   (347, 4318386838440),
   (348, 8262462338),
   (349, 82624623380),
   (350, 18266484838),
   (351, 6214386844),
   (355, 81000068881551),
   (357, 82858680225),
   (358, 81151628615)]

set_option maxRecDepth 100000 in
private theorem block04_valid : block04.all rowOK = true := by decide +kernel

private def block05 : List (ℕ × ℕ) :=
  [(359, 811516286150),
   (361, 80808635063566),
   (362, 18885666156),
   (363, 188856661560),
   (364, 6235588656),
   (365, 62355886560),
   (366, 8156522156),
   (367, 368806562535),
   (369, 6844450648884),
   (370, 64548885884),
   (371, 645488858840),
   (372, 828664865),
   (373, 8286648650),
   (374, 216445486568),
   (375, 806516128888),
   (376, 58854538388),
   (377, 588545383880),
   (378, 558463638466),
   (379, 583685156104),
   (380, 58522348368656),
   (381, 82855685688),
   (382, 485354168482),
   (383, 485415886806),
   (391, 878001780811),
   (398, 878281781311),
   (399, 8782817813110),
   (403, 87800040878),
   (405, 8847478448),
   (406, 14747284878),
   (407, 147472848780),
   (409, 87774340088),
   (410, 87848433878)]

set_option maxRecDepth 100000 in
private theorem block05_valid : block05.all rowOK = true := by decide +kernel

private def block06 : List (ℕ × ℕ) :=
  [(411, 878484338780),
   (412, 882288778),
   (413, 8822887780),
   (414, 878474372841),
   (415, 878873324702),
   (419, 887585775501),
   (421, 2788778555),
   (422, 87851515515),
   (423, 878515155150),
   (427, 8818038777501),
   (428, 2787872885885),
   (429, 27878728858850),
   (430, 11777853587385),
   (431, 887838572705),
   (433, 75875480088),
   (434, 7181558875888),
   (435, 71815588758880),
   (436, 88574425478),
   (437, 885744254780),
   (438, 88174575828),
   (439, 72447071427888),
   (440, 88585753588),
   (441, 885857535880),
   (442, 857773738141),
   (443, 17543875888),
   (444, 88784877585),
   (445, 4873780744248),
   (446, 8577387354482),
   (447, 84351337777405),
   (451, 8160887008776),
   (453, 8786767826),
   (454, 87628868626)]

set_option maxRecDepth 100000 in
private theorem block06_valid : block06.all rowOK = true := by decide +kernel

private def block07 : List (ℕ × ℕ) :=
  [(455, 876288686260),
   (457, 8778773308876),
   (458, 17716768376),
   (459, 177167683760),
   (460, 62267678826),
   (461, 622676788260),
   (462, 8738828218861),
   (463, 87677663181),
   (465, 66787778880474),
   (466, 864741688474),
   (467, 8647416884740),
   (468, 278727226474),
   (469, 2787272264740),
   (470, 27778447846881),
   (471, 88680477618474),
   (472, 684388368376),
   (473, 6843883683760),
   (474, 881671417318474),
   (475, 8870648443478),
   (476, 8734282247378),
   (477, 276887788424),
   (478, 27883388688144),
   (479, 4667728373678),
   (481, 888077060766),
   (482, 817658716816),
   (483, 8176587168160),
   (484, 28786572875),
   (485, 287865728750),
   (486, 766628211881266),
   (487, 287761685688265),
   (488, 887567776756),
   (489, 8875677767560)]

set_option maxRecDepth 100000 in
private theorem block07_valid : block07.all rowOK = true := by decide +kernel

private def block08 : List (ℕ × ℕ) :=
  [(490, 8585853583876),
   (491, 7660717188076),
   (492, 85765837536765),
   (493, 826352378687850),
   (494, 7865225722626),
   (495, 76632305705126),
   (496, 667746775766),
   (497, 6677467757660),
   (498, 8157546678858),
   (499, 84017151676116),
   (500, 88687565456875),
   (501, 88648226478062),
   (502, 65456717666528),
   (503, 870672660524466),
   (504, 8587568565478),
   (505, 8766854487408),
   (506, 5883777346874),
   (507, 875133640471738),
   (508, 747232787446766),
   (509, 88226345446674),
   (510, 572875847447475),
   (511, 887345784751608),
   (527, 3032990923),
   (531, 104900499999),
   (535, 4999299),
   (539, 331949414993),
   (540, 4999932923),
   (541, 49999329230),
   (542, 1394393923),
   (543, 13943939230),
   (549, 50009995),
   (551, 999995505)]

set_option maxRecDepth 100000 in
private theorem block08_valid : block08.all rowOK = true := by decide +kernel

private def block09 : List (ℕ × ℕ) :=
  [(555, 30093111503),
   (557, 50950952203),
   (558, 22932993523),
   (559, 229329935230),
   (563, 995514919499),
   (565, 49994905),
   (566, 2441299229),
   (567, 24412992290),
   (569, 599950493),
   (570, 4399945449143),
   (571, 43999454491430),
   (572, 4999395523),
   (573, 49993955230),
   (574, 95913239511),
   (575, 4939149309345),
   (583, 99961026911),
   (585, 96936063),
   (587, 199909963),
   (589, 9969906036),
   (590, 1291999213),
   (591, 12919992130),
   (595, 44610166946),
   (596, 49999296962),
   (597, 499992969620),
   (598, 2499929292),
   (599, 24999292920),
   (601, 630003940063),
   (602, 13963141969),
   (603, 139631419690),
   (604, 499969236),
   (605, 4999692360),
   (606, 49996931369)]

set_option maxRecDepth 100000 in
private theorem block09_valid : block09.all rowOK = true := by decide +kernel

private def block10 : List (ℕ × ℕ) :=
  [(607, 603691499194),
   (611, 9516599166699),
   (613, 99952965265),
   (614, 511529659619),
   (615, 5115296596190),
   (617, 9953359563),
   (618, 995969663),
   (619, 9959696630),
   (620, 236566259923),
   (621, 2365662599230),
   (622, 263999915366),
   (623, 995339122663),
   (626, 441549165614),
   (627, 4415491656140),
   (628, 49999596925),
   (629, 499995969250),
   (630, 51956669415),
   (631, 9599111946699),
   (632, 96936549634),
   (633, 969365496340),
   (634, 9966515516143),
   (635, 996553619049),
   (636, 99963464593),
   (637, 2539565453563),
   (638, 496624253535),
   (639, 6595010966956),
   (647, 27799279077),
   (653, 3037930277997),
   (654, 17312192177),
   (655, 173121921770),
   (659, 1410947094747),
   (660, 499979277)]

set_option maxRecDepth 100000 in
private theorem block10_valid : block10.all rowOK = true := by decide +kernel

private def block11 : List (ℕ × ℕ) :=
  [(661, 4999792770),
   (662, 4471911777),
   (663, 44719117770),
   (665, 700339044997),
   (666, 9997174339479),
   (667, 99971743394790),
   (668, 49999477277),
   (669, 499994772770),
   (670, 27373339729),
   (671, 949093237743),
   (675, 979775075755000001),
   (677, 22929790577),
   (678, 99755797715),
   (679, 997557977150),
   (681, 5999799955753),
   (683, 1339319959911503),
   (684, 523392775777),
   (685, 5233927757770),
   (686, 5399771993123),
   (687, 959777733295539),
   (689, 747994504997),
   (690, 7719779447479),
   (691, 77197794474790),
   (692, 49957729727),
   (693, 499577297270),
   (694, 97955457222912),
   (695, 9957204472712507),
   (696, 59999477779357),
   (697, 599994777793570),
   (698, 955797777479),
   (699, 979773955757),
   (700, 243359247975773)]

set_option maxRecDepth 100000 in
private theorem block11_valid : block11.all rowOK = true := by decide +kernel

private def block12 : List (ℕ × ℕ) :=
  [(701, 7037970570943),
   (702, 97453543955939),
   (703, 97943727573297),
   (707, 10911906797676),
   (709, 2626799779027),
   (710, 2679172767161),
   (711, 26791727671610),
   (713, 7979960963397),
   (714, 199917399637),
   (715, 1999173996370),
   (716, 9663993676),
   (717, 96639936760),
   (718, 799619767313),
   (719, 996627923137),
   (721, 9697460996007),
   (722, 669174694469),
   (723, 6691746944690),
   (724, 49776497764),
   (725, 497764977640),
   (726, 4794991946776),
   (727, 67946149272747),
   (728, 999973373364),
   (729, 9999733733640),
   (730, 41673969949736),
   (731, 369431964196007),
   (732, 96937737634694),
   (733, 96422739940676),
   (734, 79997779327924),
   (735, 403690963747939),
   (737, 979799957009576),
   (738, 7595756551969),
   (739, 75957565519690)]

set_option maxRecDepth 100000 in
private theorem block12_valid : block12.all rowOK = true := by decide +kernel

private def block13 : List (ℕ × ℕ) :=
  [(740, 962579759277),
   (741, 9625797592770),
   (742, 72799696267619),
   (743, 79199909576966),
   (744, 75999973663),
   (745, 759999736630),
   (746, 193957669957576),
   (747, 3956979976769),
   (748, 5977229265967366),
   (749, 99699336695656),
   (750, 7956927596565),
   (751, 627675677999556),
   (752, 676444969676),
   (753, 6764449696760),
   (754, 76155614497419),
   (755, 9745499174776),
   (756, 54294775294469777),
   (757, 74560092949007297),
   (758, 122444999724762),
   (759, 7476997565976747),
   (760, 7744649375366),
   (761, 739567304547963),
   (762, 676139763596976),
   (763, 95171770534990963),
   (764, 2397444467956773),
   (765, 9729629779734477),
   (766, 7469374652497773),
   (767, 9797576739545063),
   (771, 90099999990009999),
   (775, 8999899901),
   (779, 8999399891),
   (781, 938099083303)]

set_option maxRecDepth 100000 in
private theorem block13_valid : block13.all rowOK = true := by decide +kernel

private def block14 : List (ℕ × ℕ) :=
  [(782, 29988318391),
   (783, 299883183910),
   (785, 9989999048998),
   (787, 444981891991),
   (789, 28999990498),
   (790, 4999891288),
   (791, 49998912880),
   (792, 943394898438),
   (793, 9433948984380),
   (794, 948388891391),
   (795, 9483888913910),
   (796, 49894833228),
   (797, 498948332280),
   (798, 99922214213928),
   (799, 149999938283),
   (803, 9959919585599),
   (805, 2829998095805),
   (806, 22991198589589),
   (807, 229911985895890),
   (809, 583095050833),
   (810, 39993891891),
   (811, 399938918910),
   (812, 599998823823),
   (813, 5999988238230),
   (814, 9238958393339115),
   (815, 5315919393283),
   (817, 98994949845888),
   (818, 9459859859),
   (819, 94598598590),
   (820, 499998585828),
   (821, 4999985858280),
   (822, 4991442558148891)]

set_option maxRecDepth 100000 in
private theorem block14_valid : block14.all rowOK = true := by decide +kernel

private def block15 : List (ℕ × ℕ) :=
  [(823, 94408425945989),
   (824, 93994438583333),
   (825, 939944385833330),
   (826, 5994984449891),
   (827, 4303485910845359),
   (828, 498593882333),
   (829, 499598838354830),
   (830, 4991584914224538),
   (831, 583388599898553),
   (835, 8989919999699),
   (837, 999609968886),
   (838, 299699682886),
   (839, 2996996828860),
   (841, 89999366886),
   (842, 99668911396),
   (843, 996689113960),
   (844, 2939382399236),
   (845, 29393823992360),
   (846, 83199831669883),
   (847, 301369689886),
   (849, 66984960886),
   (850, 6666998199864),
   (851, 66669981998640),
   (852, 94866689886),
   (853, 948666898860),
   (854, 99412684869261),
   (855, 9698804981491908),
   (856, 9484969498633),
   (857, 94849694986330),
   (858, 918394696466688),
   (859, 998408468318996),
   (860, 99824688499338)]

set_option maxRecDepth 100000 in
private theorem block15_valid : block15.all rowOK = true := by decide +kernel

private def block16 : List (ℕ × ℕ) :=
  [(861, 98303934298882),
   (862, 9393241983692128),
   (863, 999446181236609),
   (865, 809869680866),
   (866, 81615658159859),
   (867, 816156581598590),
   (868, 92859692869886),
   (869, 928596928698860),
   (870, 995922529682816),
   (871, 812218111089669),
   (872, 8366599898336),
   (873, 83665998983360),
   (874, 19896185535658869),
   (875, 3159380533538013),
   (876, 996639352358565),
   (877, 599983880285956),
   (878, 1816186385953336),
   (879, 930160693815083),
   (880, 6699895446684),
   (881, 66998954466840),
   (882, 699686965446591616),
   (883, 9480854099661059),
   (884, 94584684625469886),
   (885, 69920666400290098),
   (886, 946481198518484),
   (887, 9465991158469041),
   (888, 68553589985985383),
   (889, 9800859699469934),
   (890, 938943894468386),
   (891, 9688085411166358),
   (892, 99459958694686),
   (893, 8994392524605886)]

set_option maxRecDepth 100000 in
private theorem block16_valid : block16.all rowOK = true := by decide +kernel

private def block17 : List (ℕ × ℕ) :=
  [(894, 83485682394268),
   (895, 6392882913596953),
   (899, 9988987790917),
   (901, 2779800889827),
   (902, 297989811777),
   (903, 2979898117770),
   (905, 998887897083),
   (906, 999889187917),
   (907, 9998891879170),
   (908, 279997839277),
   (909, 2799978392770),
   (910, 889818992177),
   (911, 8883910789911),
   (913, 8998770997978),
   (914, 889887471417),
   (915, 8898874714170),
   (916, 99497978788),
   (917, 994979787880),
   (918, 172892419497788118),
   (919, 2981907900824207),
   (920, 9377837943788),
   (921, 93778379437880),
   (922, 91177398139499143),
   (923, 98989041809878),
   (924, 289792942327772),
   (925, 894300779827872),
   (926, 4997793297978),
   (927, 98893778832378),
   (930, 8919517917891),
   (931, 89195179178910),
   (932, 9797895588277),
   (933, 97978955882770)]

set_option maxRecDepth 100000 in
private theorem block17_valid : block17.all rowOK = true := by decide +kernel

private def block18 : List (ℕ × ℕ) :=
  [(934, 9998927888915),
   (935, 8819880892517717),
   (936, 599898977793583),
   (937, 5998989777935830),
   (938, 99885791781583),
   (939, 98883059001783000),
   (940, 299898937858777),
   (941, 908778728893327530),
   (942, 883831759959773),
   (943, 890729985550150195),
   (944, 9797887475857),
   (945, 97978874758570),
   (946, 954985757547978),
   (947, 7054855058715578),
   (948, 884574942528827),
   (949, 529894280859822552),
   (950, 99444898957777417),
   (951, 98982272195478527),
   (952, 97895799477739543),
   (953, 999448799855880),
   (954, 7738973991735583),
   (955, 1997743853898570),
   (956, 94487479527493477),
   (957, 937805329370578323),
   (958, 9724183843998917),
   (959, 99713988435785570),
   (960, 99889877798998667),
   (961, 998898777989986670),
   (962, 989887769796),
   (963, 9898877697960),
   (964, 982986769887),
   (965, 9829867698870)]

set_option maxRecDepth 100000 in
private theorem block18_valid : block18.all rowOK = true := by decide +kernel

private def block19 : List (ℕ × ℕ) :=
  [(966, 79291662978712767),
   (967, 9097807269818986),
   (968, 799799889833),
   (969, 7997998898330),
   (970, 368967979317839719),
   (971, 988773871869037),
   (972, 99983662283887),
   (973, 96607329029832767),
   (974, 99366339289721176),
   (975, 9291811970099739),
   (976, 998888877687),
   (977, 9988888776870),
   (978, 81846177491664),
   (979, 66869118889790809),
   (980, 4986769994688794426),
   (981, 697908788092897064),
   (982, 4268447994879286),
   (983, 40926296998969962),
   (984, 9938679488934633),
   (985, 9873939877009783),
   (986, 66968649379681713),
   (987, 177438346779913938),
   (988, 8323837389982738),
   (989, 7993662989379788),
   (990, 92186493931989917),
   (991, 216727678931367887),
   (992, 9877695869867),
   (993, 98776958698670),
   (994, 9888977999681166),
   (995, 7589867587057687),
   (996, 928577829785579626),
   (997, 899789029650655887)]

set_option maxRecDepth 100000 in
private theorem block19_valid : block19.all rowOK = true := by decide +kernel

private def block20 : List (ℕ × ℕ) :=
  [(998, 992767788165889666),
   (999, 76980897998978796),
   (1000, 5989979687597937),
   (1001, 983807687965985753),
   (1002, 9796317618633987),
   (1003, 776889175365180133),
   (1004, 93799396882696827),
   (1005, 8958798608573937),
   (1006, 98686159978169613),
   (1007, 876978150399560387),
   (1008, 6778477688948969874),
   (1009, 9896947966856997),
   (1010, 6969911898988478),
   (1011, 98889174781497598),
   (1012, 9988792854477286),
   (1013, 988058488079929888),
   (1014, 861157856749794618),
   (1015, 144186561779484158),
   (1016, 74764548878435386),
   (1017, 597983743064859367),
   (1018, 785459985544567117),
   (1019, 978079069894563678),
   (1020, 92678986698563277),
   (1021, 94756724979629068),
   (1022, 543587937566958157),
   (1023, 9897358187087565788)]

set_option maxRecDepth 100000 in
private theorem block20_valid : block20.all rowOK = true := by decide +kernel

def certifiedRows : List (ℕ × ℕ) :=
  block00 ++ block01 ++ block02 ++ block03 ++ block04 ++ block05 ++ block06 ++ block07 ++ block08 ++ block09 ++ block10 ++ block11 ++ block12 ++ block13 ++ block14 ++ block15 ++ block16 ++ block17 ++ block18 ++ block19 ++ block20

private theorem validAppend {a b : List (ℕ × ℕ)}
    (ha : a.all rowOK = true) (hb : b.all rowOK = true) :
    (a ++ b).all rowOK = true := by simp only [List.all_append, ha, hb, Bool.true_and]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem certifiedRows_valid : certifiedRows.all rowOK = true :=
  validAppend (a := block00) (b := block01 ++ block02 ++ block03 ++ block04 ++ block05 ++ block06 ++ block07 ++ block08 ++ block09 ++ block10 ++ block11 ++ block12 ++ block13 ++ block14 ++ block15 ++ block16 ++ block17 ++ block18 ++ block19 ++ block20) block00_valid (validAppend (a := block01) (b := block02 ++ block03 ++ block04 ++ block05 ++ block06 ++ block07 ++ block08 ++ block09 ++ block10 ++ block11 ++ block12 ++ block13 ++ block14 ++ block15 ++ block16 ++ block17 ++ block18 ++ block19 ++ block20) block01_valid (validAppend (a := block02) (b := block03 ++ block04 ++ block05 ++ block06 ++ block07 ++ block08 ++ block09 ++ block10 ++ block11 ++ block12 ++ block13 ++ block14 ++ block15 ++ block16 ++ block17 ++ block18 ++ block19 ++ block20) block02_valid (validAppend (a := block03) (b := block04 ++ block05 ++ block06 ++ block07 ++ block08 ++ block09 ++ block10 ++ block11 ++ block12 ++ block13 ++ block14 ++ block15 ++ block16 ++ block17 ++ block18 ++ block19 ++ block20) block03_valid (validAppend (a := block04) (b := block05 ++ block06 ++ block07 ++ block08 ++ block09 ++ block10 ++ block11 ++ block12 ++ block13 ++ block14 ++ block15 ++ block16 ++ block17 ++ block18 ++ block19 ++ block20) block04_valid (validAppend (a := block05) (b := block06 ++ block07 ++ block08 ++ block09 ++ block10 ++ block11 ++ block12 ++ block13 ++ block14 ++ block15 ++ block16 ++ block17 ++ block18 ++ block19 ++ block20) block05_valid (validAppend (a := block06) (b := block07 ++ block08 ++ block09 ++ block10 ++ block11 ++ block12 ++ block13 ++ block14 ++ block15 ++ block16 ++ block17 ++ block18 ++ block19 ++ block20) block06_valid (validAppend (a := block07) (b := block08 ++ block09 ++ block10 ++ block11 ++ block12 ++ block13 ++ block14 ++ block15 ++ block16 ++ block17 ++ block18 ++ block19 ++ block20) block07_valid (validAppend (a := block08) (b := block09 ++ block10 ++ block11 ++ block12 ++ block13 ++ block14 ++ block15 ++ block16 ++ block17 ++ block18 ++ block19 ++ block20) block08_valid (validAppend (a := block09) (b := block10 ++ block11 ++ block12 ++ block13 ++ block14 ++ block15 ++ block16 ++ block17 ++ block18 ++ block19 ++ block20) block09_valid (validAppend (a := block10) (b := block11 ++ block12 ++ block13 ++ block14 ++ block15 ++ block16 ++ block17 ++ block18 ++ block19 ++ block20) block10_valid (validAppend (a := block11) (b := block12 ++ block13 ++ block14 ++ block15 ++ block16 ++ block17 ++ block18 ++ block19 ++ block20) block11_valid (validAppend (a := block12) (b := block13 ++ block14 ++ block15 ++ block16 ++ block17 ++ block18 ++ block19 ++ block20) block12_valid (validAppend (a := block13) (b := block14 ++ block15 ++ block16 ++ block17 ++ block18 ++ block19 ++ block20) block13_valid (validAppend (a := block14) (b := block15 ++ block16 ++ block17 ++ block18 ++ block19 ++ block20) block14_valid (validAppend (a := block15) (b := block16 ++ block17 ++ block18 ++ block19 ++ block20) block15_valid (validAppend (a := block16) (b := block17 ++ block18 ++ block19 ++ block20) block16_valid (validAppend (a := block17) (b := block18 ++ block19 ++ block20) block17_valid (validAppend (a := block18) (b := block19 ++ block20) block18_valid (validAppend (a := block19) (b := block20) block19_valid (block20_valid))))))))))))))))))))

set_option maxRecDepth 100000 in
private theorem masks_increase : (certifiedRows.map Prod.fst).IsChain (· < ·) := by
  decide +kernel

theorem certifiedRows_distinct : (certifiedRows.map Prod.fst).Nodup :=
  (List.isChain_iff_pairwise.mp masks_increase).imp (fun h => Nat.ne_of_lt h)

set_option maxRecDepth 100000 in
theorem certifiedRows_length : certifiedRows.length = 666 := by decide +kernel

end DigitSupports
namespace DigitSupports
open OMA.S_oeis_a397780
def furtherRow : ℕ × ℕ := (625, 999544945995646564)

private def extended := furtherRow :: certifiedRows

private theorem extended_valid : extended.all rowOK = true := by
  have hf : rowOK furtherRow = true := by decide +kernel
  simp only [extended, List.all_cons, hf, certifiedRows_valid, Bool.true_and]

set_option maxRecDepth 100000 in
private theorem further_mask_new : furtherRow.1 ∉ certifiedRows.map Prod.fst := by decide +kernel

private theorem extended_distinct : (extended.map Prod.fst).Nodup :=
  List.nodup_cons.mpr ⟨further_mask_new, certifiedRows_distinct⟩

theorem at_least_667 : 667 ≤ {n | isTerm n}.ncard := by
  simpa only [extended, List.length_cons, certifiedRows_length] using
    term_count_ge extended extended_valid extended_distinct

end DigitSupports
namespace DigitSupports
end DigitSupports
namespace DigitSupports
open OMA.S_oeis_a397780
end DigitSupports
namespace DigitSupports
open OMA.S_oeis_a397780
theorem total_ne_665 : {n | isTerm n}.ncard ≠ 665 := by
  have := at_least_667
  omega

theorem disproof :
    ¬ ({n : ℕ | isTerm n}.ncard=665 ∧
      (List.range 10).map (fun j => {n : ℕ | isTerm n ∧ (support n).card=j+1}.ncard) =
      [2,1,2,31,243,210,120,45,10,1]) :=
  fun h => total_ne_665 h.1

end DigitSupports

namespace SupportBounds

open DigitSupports OMA.S_oeis_a397780

/-- Further eligible witnesses with decimal supports {0,1,2,6} and {0,1,2,9}. -/
def row0126 : ℕ × ℕ := (71, 101001020100101)
def row0129 : ℕ × ℕ := (519, 101090009991101)

end SupportBounds
namespace SupportBounds
open OMA.S_oeis_a397780
end SupportBounds
namespace SupportBounds
end SupportBounds
namespace SupportBounds
open OMA.S_oeis_a397780
end SupportBounds
namespace SupportBounds
def digit (n k : ℕ) : ℕ := n / 10^k % 10

end SupportBounds
namespace SupportBounds
open OMA.S_oeis_a397780
end SupportBounds
namespace SupportBounds
open OMA.S_oeis_a397780
end SupportBounds
namespace SupportBounds.Symmetric
open DigitSupports OMA.S_oeis_a397780
def validFor (P : Finset ℕ → Prop) (r : ℕ × ℕ) : Prop :=
  mask (support r.2)=r.1 ∧ eligible r.2 ∧ P (support r.2)

private noncomputable def representative (s : Finset ℕ) : ℕ :=
  sInf {n | eligible n ∧ support n=s}

private theorem repr_spec {n : ℕ} (h : eligible n) :
    isTerm (representative (support n)) ∧ support (representative (support n))=support n := by
  let A := {m | eligible m ∧ support m=support n}
  have hf : representative (support n)∈A := Nat.sInf_mem (⟨n,h,rfl⟩ : A.Nonempty)
  refine ⟨⟨hf.1, ?_⟩,hf.2⟩
  intro m hm he hs
  exact (Nat.not_le_of_gt hm) (Nat.sInf_le (show m∈A from ⟨he,hs.trans hf.2⟩))

theorem semantic_bound (rows : List (ℕ×ℕ)) (P : Finset ℕ → Prop)
    (hv : ∀ r∈rows, validFor P r) (hn : (rows.map Prod.fst).Nodup) :
    rows.length ≤ {n | isTerm n ∧ P (support n)}.ncard := by
  let w (i : Fin rows.length) := representative (support rows[i.val].2)
  have hj (i : Fin rows.length) := hv _ (List.getElem_mem (n:=i.val) i.isLt)
  have hs (i : Fin rows.length) := repr_spec (hj i).2.1
  have hinj : Function.Injective w := by
    intro i j he
    have hm : rows[i.val].1 = rows[j.val].1 := by
      rw [←(hj i).1,←(hj j).1,←(hs i).2,←(hs j).2]
      exact congrArg (fun m => mask (support m)) he
    let i' : Fin (rows.map Prod.fst).length := ⟨i.val,by simp⟩
    let j' : Fin (rows.map Prod.fst).length := ⟨j.val,by simp⟩
    have h := (List.nodup_iff_injective_getElem.mp hn) (a₁:=i') (a₂:=j')
      (by simpa [i',j'] using hm)
    exact Fin.ext (congrArg (fun f : Fin (rows.map Prod.fst).length => f.val) h)
  have hfin : {n | isTerm n ∧ P (support n)}.Finite := finite_terms.subset (fun _ h => h.1)
  have hb := Set.ncard_le_ncard_of_injOn (s:=Set.univ) (t:={n | isTerm n ∧ P (support n)}) w
    (fun i _ => ⟨(hs i).1,(hs i).2.symm ▸ (hj i).2.2⟩) hinj.injOn hfin
  simpa using hb

end SupportBounds.Symmetric

namespace SupportBounds.Symmetric

open OMA.S_oeis_a397780

/-- Each leaf skips decimal zeros and then places a nonzero digit.
The left child contains the less significant positions. -/
inductive Word where
  | digit (gap index : ℕ)
  | join (low high : Word)

namespace Word

def digits : Word → List ℕ
  | .digit g i => List.replicate g 0 ++ [i % 9 + 1]
  | .join x y => x.digits ++ y.digits

def len : Word → ℕ
  | .digit g _ => g+1
  | .join x y => x.len+y.len

def value : Word → ℕ
  | .digit g i => 10^g*(i%9+1)
  | .join x y => x.value + 10^x.len*y.value

def freq (d : ℕ) : Word → ℕ
  | .digit g i => (if 0==d then g else 0) + (if i%9+1==d then 1 else 0)
  | .join x y => x.freq d+y.freq d

theorem lengths (w : Word) : w.digits.length=w.len := by
  induction w <;> simp [digits,len, *]

theorem numeric (w : Word) : Nat.ofDigits 10 w.digits=w.value := by
  induction w <;> simp [digits,value,Nat.ofDigits_append,Nat.ofDigits_cons, * ,lengths]

theorem frequencies (w : Word) (d : ℕ) : w.digits.count d=w.freq d := by
  induction w <;> simp [digits,freq,List.count_replicate, *,List.count_cons]

theorem nonempty (w : Word) : w.digits ≠ [] := by
  induction w <;> simp [digits, *]

theorem bounded (w : Word) : ∀ d∈w.digits, d<10 := by
  induction w with
  | digit g i =>
    intro d hd
    simp [digits] at hd
    rcases hd with h|h <;> omega
  | join x y hx hy =>
    intro d hd
    exact (List.mem_append.mp hd).elim (hx d) (hy d)

theorem high (w : Word) : w.digits.getLast w.nonempty≠0 := by
  induction w with
  | digit g i => simp [digits]
  | join x y hx hy =>
    simpa only [digits,List.getLast_append_of_right_ne_nil _ _ y.nonempty] using hy

theorem decimal (w : Word) : decimalDigits w.value=w.digits := by
  have e := Nat.digits_ofDigits 10 (by decide) w.digits w.bounded (fun _ => w.high)
  rw [w.numeric] at e
  have hn : w.value≠0 := fun he => w.nonempty (by simpa [he] using e.symm)
  simpa [decimalDigits,hn] using e

end Word

def certOK (r s : Word) (key : Finset ℕ) : Prop :=
  r.value*r.value=s.value ∧
  (∀ d : Fin 10, (d.val∈key ↔ 0<r.freq d+s.freq d) ∧
    (d.val∈key → d.val≤r.freq d+s.freq d))

theorem cert_sound {r s : Word} {key : Finset ℕ} (hk : ∀ d∈key, d<10)
    (h : certOK r s key) : support r.value=key ∧ eligible r.value := by
  have hword : combined r.value=r.digits++s.digits := by
    simp [combined,h.1,Word.decimal]
  have hc (d : ℕ) : (combined r.value).count d=r.freq d+s.freq d := by
    simp [hword,Word.frequencies]
  have hm (d : ℕ) : d∈support r.value ↔ 0<r.freq d+s.freq d := by
    rw [←hc,List.count_pos_iff]
    simp [support]
  have hr (d : ℕ) (hd : d∈support r.value) : d<10 := by
    have := List.mem_toFinset.mp hd
    rw [hword] at this
    exact (List.mem_append.mp this).elim (r.bounded d) (s.bounded d)
  have he : support r.value=key := by
    ext d
    constructor
    · intro hd
      exact (h.2 ⟨d,hr d hd⟩).1.mpr ((hm d).mp hd)
    · intro hd
      exact (hm d).mpr ((h.2 ⟨d,hk d hd⟩).1.mp hd)
  refine ⟨he,fun d hd => ?_⟩
  rw [hc]
  exact (h.2 ⟨d,hr d hd⟩).2 (he ▸ hd)

end SupportBounds.Symmetric

namespace SupportBounds.Symmetric

open OMA.S_oeis_a397780

/-- Decode a packed run-length word: 15-bit fields (12-bit gap, 3-bit digit index). -/
private def unpackWord : ℕ → ℕ → Word
  | _, 0 => .digit 0 0
  | p, 1 => .digit (p &&& 4095) ((p &&& 32767) >>> 12)
  | p, n + 2 => .join (.digit (p &&& 4095) ((p &&& 32767) >>> 12)) (unpackWord (p >>> 15) (n + 1))

private def root7Part0 : Word := unpackWord 0x14101802380f200de036019e80e9024604500778086001205cc01f807003080ea402201b9098200c4008801501460088005808e015a04980240000 32

private def root7Part1 : Word := unpackWord 0x27038e00dc0380279001010ac0c6011f02580b000d48137000002d400380ae 17

def root7 : Word :=
  (.join root7Part0 root7Part1)

private def square7Part0 : Word := unpackWord 0x2016402480c100b20fc403c0091005200a40ac8089004202040808089007201a4168811100b202a000c811100b208a4120832104821ba01208240000 32

private def square7Part1 : Word := unpackWord 0x202a402400890110006404480a80492044402c80110112020401080310052016402480590342062403400190152010402c80b000b2016003c8189011 32

private def square7Part2 : Word := unpackWord 0x20284070808901520bc408880590152044402c8249042200240bc808901520204110826902220164190814901a2006411082491262090439c0189011 32

private def square7Part3 : Word := unpackWord 0x2010407480b1009203040948049001200240088061015203241c080080162044402c816903f2010405c8139027209040508931018205e40048089000 32

private def square7Part4 : Word := unpackWord 0x205e40c480590012006400c808900a2018404480a9001202840c4800900620104000803900c20244008805901020444004804901e2044403080a9002 32

private def square7Part5 : Word := unpackWord 0x2000402880310152014400880f1009203e401c80490072000402080590092024408880100082076404080510062004406080280032002401c8009016 32

private def square7Part6 : Word := unpackWord 0x2000405480890362010409480a9015203c400c80110082050404480a90012076419480b100b201640608001011202a40388021038201e40e08069022 32

private def square7Part7 : Word := unpackWord 0x20004014804902a2018400080e108b2042409080090032044407080210262028400c802901d200e40a48089008200a4018820904d20264074802100b 32

private def square7Part8 : Word := unpackWord 0x2018408080610042028400080d100320284088805900020004064812100820064044801900b200a406080b10052088403480d100e201240270059027 32

private def square7Part9 : Word := unpackWord 0x201440588001005201240108149005200240448019011203e4044807000620b64004807101120164034805100d2028400c80090052012405480a9003 32

private def square7Part10 : Word := unpackWord 0x2058401c800100a200a4018801101f202a40248059000208a4004800100720104024801904d200e40c08079007203e0030811900e200a4028817000e 32

private def square7Part11 : Word := unpackWord 0x200440188006003200440088001008000240108039003200e40308051054201e40008001000200c4004800900320264028800100620064034818100e 32

private def square7Part12 : Word := unpackWord 0x203240ab00390062000405c80890052002401880110022000400c801100a200e401c800100a2000400c801900920044070806900a201c405c8051006 32

private def square7Part13 : Word := unpackWord 0x14401880c10092004401080a900e201240408029035200440cc8031004203a402c8021005200040c0800100820044010800100020124024800100e 32

private def square7Part14 : Word := unpackWord 0x200840d88229005201000188051008200040148211013200840248111011202a403480910202066407880490042034401c8059055201040508041006 32

private def square7Part15 : Word := unpackWord 0x200580708079004200e40248059009200040448001020200a402880b90252004400080d9001200a40688011008201e40188009008207a40288039016 32

private def square7Part16 : Word := unpackWord 0x2002401c80410072010400080590012000407480190042016400080790002008401481d900b201840248031007200e403480290132018401c8069008 32

private def square7Part17 : Word := unpackWord 0x20244008812900a20264008819900720124054809900e2008401880110532010401081490022012401c803900d200640588018012201240e0806901e 32

private def square7Part18 : Word := unpackWord 0x200a401480090052004404c810100a200840b480810212014402c8001004208640208009025202e40208001002202c401c8041022200440788091011 32

private def square7Part19 : Word := unpackWord 0x200a400c80010042000400c8001009201040088041017200440008069002205e405c8041007200a40008009002200e40dc8031000201e400c8229008 32

private def square7Part20 : Word := unpackWord 0x6401c8069016201e40208079007202040208041005200440108009005200240188009000200e4028800100a2008406c8081009205a40388009000 32

private def square7Part21 : Word := unpackWord 0x2012401480010072002400c80a100c2000402c80990092002401c80210052010404480510002068400c800102b2016402880410002000401c8001020 32

private def square7Part22 : Word := unpackWord 0x2006402c80490052002400880910042014400c8011016200c404c8001004200e400c8049006200840748059002000a40208001011200c402c80c1009 32

private def square7Part23 : Word := unpackWord 0x2026400080310062036401080310042014402c8019007203e401080510042044401c8031000200c402480a900b200c40888001006200a402c8058009 32

private def square7Part24 : Word := unpackWord 0x200e406880410332010401c80e90092054406c81f9029201600d480210062000401080a9009202240208019008c01e400480a1000207c40048039016 32

private def square7Part25 : Word := unpackWord 0x2034405c8179004200e4004804900d2000405c805900a2056400c8101008201440088039016200c40008241000201040cc80f9007201440288041018 32

private def square7Part26 : Word := unpackWord 0x200a40208059043200e407c8029003201440008049000200c4004809100020184040800100f202a402c805101420384000804900a202240448061007 32

private def square7Part27 : Word := unpackWord 0x2014000082f1011208640208109005201c4020825100b2000403c804100f20044068806101c204e401481c90392006407c8001001203640a0800100e 32

private def square7Part28 : Word := unpackWord 0x204e402480d1015200a400481be000200c400880010030012406880410182032411480210022004400880010032008408c81e1010201640800049000 32

private def square7Part29 : Word := unpackWord 0x202e40448019006200440908081007202c402080410092044403480a000020000044808101020144064814902d200640008019000200240008021005 32

private def square7Part30 : Word := unpackWord 0x2000400480110192000402482360082028406480610022008416c82010052004400c8021008200240608039004201440008009009204440108049009 32

private def square7Part31 : Word := unpackWord 0x20ae401c826001520104004800100e203a40488031003201241808009005207440dc80810272004402880790192004411c81790142044401082f1006 32

private def square7Part32 : Word := unpackWord 0x20904098817900a200e409080990522010400080c10062006404c8001004201041748139021200e40e480410122014400081a90112008400c8031005 32

private def square7Part33 : Word := unpackWord 0x2000401c80a1061202640688041001201040948139047204e40708070028201e40dc8011010201640208091034209240dc8179007205840008049000 32

private def square7Part34 : Word := unpackWord 0x201040f481010002018401c8179005000241a08039005201440b08051003206a402081010012014440080010072000401c006104d204e407c8009007 32

private def square7Part35 : Word := unpackWord 0x203243f0804107b204e407481b9029201040f4809803420004098800108d2000401880f90072010419c804100c20144070805104e200040d88001007 32

private def square7Part36 : Word := unpackWord 0x205c402083390082324409c85a800820100270813903a206e41c08099027214e40dc8121027204641d881b903d201040a4841903720e0409c8021008 32

private def square7Part37 : Word := unpackWord 0x4e409c0cf9027201e409c8241027223c00dc81b8038206e41448041015001040208df1008 20

def square7 : Word :=
  (.join (.join (.join (.join (.join square7Part0 square7Part1) (.join square7Part2 square7Part3)) (.join (.join square7Part4 square7Part5) (.join square7Part6 (.join square7Part7 square7Part8)))) (.join (.join (.join square7Part9 square7Part10) (.join square7Part11 (.join square7Part12 square7Part13))) (.join (.join square7Part14 square7Part15) (.join square7Part16 (.join square7Part17 square7Part18))))) (.join (.join (.join (.join square7Part19 square7Part20) (.join square7Part21 square7Part22)) (.join (.join square7Part23 square7Part24) (.join square7Part25 (.join square7Part26 square7Part27)))) (.join (.join (.join square7Part28 square7Part29) (.join square7Part30 (.join square7Part31 square7Part32))) (.join (.join square7Part33 square7Part34) (.join square7Part35 (.join square7Part36 square7Part37))))))

def key7 : Finset ℕ := {0,1,2,7}

set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem certified7 : certOK root7 square7 key7 := by
  unfold certOK
  constructor <;> decide +kernel

theorem checked7 : support root7.value=key7 ∧ eligible root7.value :=
  cert_sound (by intro d hd; simp [key7] at hd; omega) certified7

end SupportBounds.Symmetric

namespace SupportBounds.Symmetric

open OMA.S_oeis_a397780

private def root8Part0 : Word := unpackWord 0x6ce00481ad848c03660c68237813c01b8173400183aa01900424096810901640dc42aa803d054c205423301870d0806c006280a6047804d412f8000 32

private def root8Part1 : Word := unpackWord 0x34608280f887dd118c054834482160078096c00f004419f00788080027603a0043012d80380074045802a8231064c089805a80190a4806302168249 32

def root8 : Word :=
  (.join root8Part0 root8Part1)

private def square8Part0 : Word := unpackWord 0x2252002c86b90cc217440288531043018a429880f006c2072429802a107a218a41bc81b1077202c429887910130162420c8111112025244d492f8000 32

private def square8Part1 : Word := unpackWord 0x2188400081e1069211a40f484280ea2138404c81e904621dc025486d10d5218a42988a410f3212640a083c104c214c4068862908a203642d089a9051 32

private def square8Part2 : Word := unpackWord 0x200a423083a102b204e409880210322104402880e10892000428880d00ee21124010811901421f841d481e9087207a40bc804102f207a40f886d101f 32

private def square8Part3 : Word := unpackWord 0x203840848219062201e404c81f1067201640c8828100320284070800103d20084188802104a20244038837902720084018804901a2102414c8159001 32

private def square8Part4 : Word := unpackWord 0x20704064801902620684188822902b20f6400c819105d2060400c85110032000422c81110a5209040f482d10002006400081090a32004419c801901a 32

private def square8Part5 : Word := unpackWord 0x207440b48031002200a013083b102f201e416c8149016202a41c48039025201e400481e9040204a4088800907d215e4014803104c20da4084801001c 32

private def square8Part6 : Word := unpackWord 0x205640308271003202e4008800903520a040ec81e90aa202041f481b10a620ae407080c90742050400c806101321d440288231025200440008230002 32

private def square8Part7 : Word := unpackWord 0x2006404881e1054207a421c820000a203640f481390262024403080e103f207a4000801104f2034401481e900b200e4108831902d2000405c8489033 32

private def square8Part8 : Word := unpackWord 0x2016406c8089000200442008091083201e40288009005201a40bc854108020064080804100320a840e8803900a2034405c822101d204e40648119022 32

private def square8Part9 : Word := unpackWord 0x204841448139007202e40d8811800e20b4409082e101d204a4004845100c201840e0801800c20184014821904e205e402083c801d205640348011003 32

private def square8Part10 : Word := unpackWord 0x201c4114801904d2060002c80910212036408480d904320544190815101a2044406880c10070008407881f1001202c409081c9003206a400880af013 32

private def square8Part11 : Word := unpackWord 0x205a400c81510082058402c8189018206240648009003201a4030811904b20d44038812100320b6408480f900b002a404881910032006400c80c9037 32

private def square8Part12 : Word := unpackWord 0x2004001481e90382000403c8049041205840b480710062024416f81490062018403083d901520a640648091029205e40d080190432028401c80d9019 32

private def square8Part13 : Word := unpackWord 0x205440cc8021005201c401480e9013200c40d880190082072402081d101d2018400480b9026200a4074813902420104050807101b200240b40019000 32

private def square8Part14 : Word := unpackWord 0x20aa416c80c1003201e402c8029029201440a881f1012207a4018801900e203c401880d901a2006400c813900820024030806905620464124814902b 32

private def square8Part15 : Word := unpackWord 0x2010404080b1020201440148041013203c40248099017200440088019003200840848047012200c402882510102042401880d90132004409c801900d 32

private def square8Part16 : Word := unpackWord 0x203c40200071036202640688029008201c4014803902c202440b4806100820e840408011002202a40748129023201640208039017203240008289007 32

private def square8Part17 : Word := unpackWord 0x203e4044802903d209e402882190012026400080010052024403080a10002006401c0071002202440d88099036206a40588049003203e40788139028 32

private def square8Part18 : Word := unpackWord 0x206c401880110332002404080710042024400880810052028400c826101f201240208137005207240248259010200801708019028201240dc80d101d 32

private def square8Part19 : Word := unpackWord 0x2008403c8131012203e404082f10252024415c80c9002200840a48281001202440b4802100b20624018809100c2004405c81090452024407080e1020 32

private def square8Part20 : Word := unpackWord 0x205e40a88000015200e40208041023203240708089040203640e08109018203a40208089007201640f082610022078403082110032002407c8001003 32

private def square8Part21 : Word := unpackWord 0x2004409080110082026406c8109035202240d8805102d201e4048803101e20d2407080d9019203c40448191066204840088161003201840048001002 32

private def square8Part22 : Word := unpackWord 0x202e40b4807100b200240280039008200640a88039012205440788281004200c400c80310022036407480d10012012421080990052064400c8099003 32

private def square8Part23 : Word := unpackWord 0x20ee4078800900e2014408480310132024403c80310102004403c80f1003200e407c804900e20464070800901e205040048081008203c40ac8071003 32

private def square8Part24 : Word := unpackWord 0x204e4050804907e203e40008001014200a400c8079001200640b88021019200240948081004200040608050002201a4008808900f200440208061003 32

private def square8Part25 : Word := unpackWord 0x20904030802900520184018804901f201c40f080790022002403480210102032405480c9006200440408111008204440488019018204a40348059016 32

private def square8Part26 : Word := unpackWord 0x2006400c801101320024108812100c201e405480c90112074404880210492034404480d9006200c40388101019202a405881d904e200840148091040 32

private def square8Part27 : Word := unpackWord 0x2010401c0021007200a4010807100020084034803900220384064806903b2036400c80d100220004000801100c200a40008091012206a40788019011 32

private def square8Part28 : Word := unpackWord 0x2034407c80610082008408880a100f2084400c802100a205a40288119016200840408019004203e40288129025200e403880b1006200640e88061031 32

private def square8Part29 : Word := unpackWord 0x203640e0800900a203a400c80590012010403c80510052002400880410052028404880b100e2074405c8051012202e408c80c900420084034806901c 32

private def square8Part30 : Word := unpackWord 0x20a440e880410182006401480110112006404000210012016404800d10002004402481490022024406481b1035208e409c80310052026409080c900c 32

private def square8Part31 : Word := unpackWord 0x2006400880010242060402080610052052401883b100b201040d4809900a206040b080010262038400c802102f20064020800902b200640588149002 32

private def square8Part32 : Word := unpackWord 0x2014403c8189006204e41788041027201e4008808900420044030801101b2052406880510032056402081c1005202a410880110342006400c80b1011 32

private def square8Part33 : Word := unpackWord 0x2028404c802900f20504044806101e2018400080810012000400c8109002202c4004804100a202e408081c10132048400480b9007200640140079001 32

private def square8Part34 : Word := unpackWord 0x20004078804000920ae402c80f1006202c4000800100f205640a0801902520704024802100620164008820900620344050800900120404044802904e 32

private def square8Part35 : Word := unpackWord 0x202240b881390042066402c80b9006201c400081a10062014403080610152018402c8011021200e401080c9038200240dc8019019206440bc805101b 32

private def square8Part36 : Word := unpackWord 0x2016403080410162016406080710052010400c80290062024404880b900720564014803900220244154809900920aa404880f9029202440348269004 32

private def square8Part37 : Word := unpackWord 0x201a401c8051006202a405c807104f20024060801900c204e403c80d100f20304070806100a200240a880f1044202240008089004201a40088099005 32

private def square8Part38 : Word := unpackWord 0x20044124806900b200840688149003200e4094807101a20104078808101f202640248031028201440f080b100820064054804102f200000048089014 32

private def square8Part39 : Word := unpackWord 0x200840dc80510122014400c80e9014202040f080f901d209a408080d9021207040188111010200a00a4802900020164014807101b201a40408041013 32

private def square8Part40 : Word := unpackWord 0x20364094817103620ea4020802900c203640008031001202240008021022201040148019011202241348021014203a400c80d1003206640088049003 32

private def square8Part41 : Word := unpackWord 0x20aa4008815902220064044800100e2004409881d1004200040f4804900c20784030802903c205c404480390232004405080f1003201a40648081003 32

private def square8Part42 : Word := unpackWord 0x205840508091019203c400800c9019000c401883c100c2010404481010162000401880b10172008400c809101020d2403880a900820764020802900b 32

private def square8Part43 : Word := unpackWord 0x2006408880090062062406880c90052026401c8011031200e418080790022092404081810042018000480b90102048400c8071043201c4050802100a 32

private def square8Part44 : Word := unpackWord 0x201e403c80990052114409080c1000202a40640091021206a40b482410052014400c811900c201a4040807100c203e402081690062016415c800901e 32

private def square8Part45 : Word := unpackWord 0x200040148099011201c40208061003204e407b81590182020402882a1006202440c08051001202e403c80a902620424078812901e2028402081b9004 32

private def square8Part46 : Word := unpackWord 0x203240f0814900a2070402c81290082018405480190500014400881e103d201840208061048202c40b881b900020744048813100720084020805901d 32

private def square8Part47 : Word := unpackWord 0x201a408c809902620340038809102e2026407080390152048400881b101b20004060804103c206840ac82a90032048408880690102038408c801f009 32

private def square8Part48 : Word := unpackWord 0x2010403002f10002038403c804900b2004400480f90062018407080e9000203240dc80110102014403480010502024402c809100b200c006c8011004 32

private def square8Part49 : Word := unpackWord 0x20284024801900520184154806902b203040088011000201240208181003204440008050037200040348019026000240008049008204240088009022 32

private def square8Part50 : Word := unpackWord 0x200240008011035200c40cc806801821de404081a100d200240a380190362002404480f1044202a402881c103a20104000808900b2066400c807901a 32

private def square8Part51 : Word := unpackWord 0x201c401880f1003201e404880b9005209c40dc80d1004203040e880a90172004406c80810032010000081290282068409882a900a201840f48191009 32

private def square8Part52 : Word := unpackWord 0x204e40008189005207a424481a10142022422480d1001201240108081062201a404800b903a202640c480f1012200040f0822101b201640a880f1001 32

private def square8Part53 : Word := unpackWord 0x7240f081a1006202e40908081008200a407080c904d208c4064805804d209840d480f10442022407080890102032401080c900b2016404880c9010 32

private def square8Part54 : Word := unpackWord 0x20124030814900d2020401881e9044207a000083d105620ee402080a9023204040a48049005201240888381017200e4044800100a20364008859102e 32

private def square8Part55 : Word := unpackWord 0x201c400f80f1017200240a8807900e216a405080210162040406080d1021206e40b8809901e20324078805900f203c402481d102720f24040802100f 32

private def square8Part56 : Word := unpackWord 0x204a406884f901220ac400c813101120e2406080f1025203c4074803900e205240148079012202240ec84b101e203a401880f9007205a40d48111006 32

private def square8Part57 : Word := unpackWord 0x201a400880b10142016400081d1019202c40788159018203a4014811101520484154853101e203040ac8161007201040488149009202e40688019044 32

private def square8Part58 : Word := unpackWord 0x2012415c80c901521f4405880890852198409c82a90272110416c8229061204c40f480c902b206640cc81e10632056403080210302008409483d102c 32

private def square8Part59 : Word := unpackWord 0x201441dc8291061200040648578007202c401080c8003204240788220007201240648829028201641b880a1023201a406480910a120a24068803904b 32

private def square8Part60 : Word := unpackWord 0x207e404880b1025202440a880790a920d84154808100d000e405880590112050404c003901e208842588069047207e4208801101e203a40788039031 32

private def square8Part61 : Word := unpackWord 0x20d640b082b901e20784160825904a203040788009042211e417880f1039201440b48061020201843788168009203040e08019036203e42c48221015 32

private def square8Part62 : Word := unpackWord 0x218440f0834901e2088463480f1044259243a40961025202c44ec07e9021203c411088e903e220042888139089209c43488181005201c42b881e1005 32

private def square8Part63 : Word := unpackWord 0x23e208f08d1920a23e24c948a9105022a442dc8840049213c454887411a320e440f08ad100b207842dc80f104421184000811903c20a04078822103c 32

private def square8Part64 : Word := unpackWord 0x346468c03311a3209a468c80c01f1 8

def square8 : Word :=
  (.join (.join (.join (.join (.join (.join square8Part0 square8Part1) (.join square8Part2 square8Part3)) (.join (.join square8Part4 square8Part5) (.join square8Part6 square8Part7))) (.join (.join (.join square8Part8 square8Part9) (.join square8Part10 square8Part11)) (.join (.join square8Part12 square8Part13) (.join square8Part14 square8Part15)))) (.join (.join (.join (.join square8Part16 square8Part17) (.join square8Part18 square8Part19)) (.join (.join square8Part20 square8Part21) (.join square8Part22 square8Part23))) (.join (.join (.join square8Part24 square8Part25) (.join square8Part26 square8Part27)) (.join (.join square8Part28 square8Part29) (.join square8Part30 square8Part31))))) (.join (.join (.join (.join (.join square8Part32 square8Part33) (.join square8Part34 square8Part35)) (.join (.join square8Part36 square8Part37) (.join square8Part38 square8Part39))) (.join (.join (.join square8Part40 square8Part41) (.join square8Part42 square8Part43)) (.join (.join square8Part44 square8Part45) (.join square8Part46 square8Part47)))) (.join (.join (.join (.join square8Part48 square8Part49) (.join square8Part50 square8Part51)) (.join (.join square8Part52 square8Part53) (.join square8Part54 square8Part55))) (.join (.join (.join square8Part56 square8Part57) (.join square8Part58 square8Part59)) (.join (.join square8Part60 square8Part61) (.join square8Part62 (.join square8Part63 square8Part64)))))))

def key8 : Finset ℕ := {0,1,2,8}

set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem certified8 : certOK root8 square8 key8 := by
  unfold certOK
  constructor <;> decide +kernel

theorem checked8 : support root8.value=key8 ∧ eligible root8.value :=
  cert_sound (by intro d hd; simp [key8] at hd; omega) certified8

end SupportBounds.Symmetric

namespace SupportBounds.Symmetric
open DigitSupports OMA.S_oeis_a397780

private def seven : ℕ × ℕ := (135,root7.value)
private def eight : ℕ × ℕ := (263,root8.value)
private def added := [seven,eight,row0126,row0129]
private def every := added ++ furtherRow :: certifiedRows
private theorem knownOK : rowOK row0126=true ∧ rowOK row0129=true ∧ rowOK furtherRow=true ∧
    rowHasSize 4 row0126=true ∧ rowHasSize 4 row0129=true := by decide +kernel

private theorem smaller {r : ℕ × ℕ} (h : rowOK r=true) (h4 : rowHasSize 4 r=true) :
    validFor (fun s => s.card = 4) r :=
  ⟨(row_sound h).1,(row_sound h).2,size_sound h4⟩

private theorem added_good (r : ℕ × ℕ) (hr : r∈added) : validFor (fun s => s.card=4) r := by
  have h7 : mask key7=135 ∧ key7.card=4 := by decide +kernel
  have h8 : mask key8=263 ∧ key8.card=4 := by decide +kernel
  simp only [added,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl
  · exact ⟨(congrArg mask checked7.1).trans h7.1,checked7.2,(congrArg Finset.card checked7.1).trans h7.2⟩
  · exact ⟨(congrArg mask checked8.1).trans h8.1,checked8.2,(congrArg Finset.card checked8.1).trans h8.2⟩
  · exact smaller knownOK.1 knownOK.2.2.2.1
  · exact smaller knownOK.2.1 knownOK.2.2.2.2

set_option maxRecDepth 100000 in
private theorem disjoint_all :
    seven.1 ∉ (eight :: row0126 :: row0129 :: furtherRow :: certifiedRows).map Prod.fst ∧
    eight.1 ∉ (row0126 :: row0129 :: furtherRow :: certifiedRows).map Prod.fst ∧
    row0126.1 ∉ (row0129 :: furtherRow :: certifiedRows).map Prod.fst ∧
    row0129.1 ∉ (furtherRow :: certifiedRows).map Prod.fst ∧
    furtherRow.1 ∉ certifiedRows.map Prod.fst := by
  decide +kernel

private theorem every_distinct : (every.map Prod.fst).Nodup :=
  List.nodup_cons.mpr ⟨disjoint_all.1,List.nodup_cons.mpr ⟨disjoint_all.2.1,
    List.nodup_cons.mpr ⟨disjoint_all.2.2.1,List.nodup_cons.mpr ⟨disjoint_all.2.2.2.1,
      List.nodup_cons.mpr ⟨disjoint_all.2.2.2.2,certifiedRows_distinct⟩⟩⟩⟩⟩

theorem at_least_671 : 671 ≤ {n | isTerm n}.ncard := by
  have hv (r) (hr : r∈every) : validFor (fun _ => True) r := by
    rcases List.mem_append.mp hr with h|h
    · exact ⟨(added_good r h).1,(added_good r h).2.1,trivial⟩
    · have hh : (furtherRow :: certifiedRows).all rowOK=true := by
        simp [knownOK.2.2.1,certifiedRows_valid]
      have good := row_sound (List.all_eq_true.mp hh r h)
      exact ⟨good.1,good.2,trivial⟩
  have hl : every.length=671 := by simp [every,added,certifiedRows_length]
  simpa [hl] using semantic_bound every _ hv every_distinct

end SupportBounds.Symmetric
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a397780.main) := by
  intro h
  have lower := SupportBounds.Symmetric.at_least_671
  have proposed := h.1
  omega
