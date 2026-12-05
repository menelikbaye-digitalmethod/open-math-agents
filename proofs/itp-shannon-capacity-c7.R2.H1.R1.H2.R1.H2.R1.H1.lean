import OMAReductions.R_itp_shannon_capacity_c7_R2_H1_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @Acelogic

-- Credit: @Acelogic
-- Rational Gram certificates for the two typed Fourier tilts and the
-- mixed-endpoint channel. Tensoring gives a bound uniform in block length.
namespace TypedChannelPacking
open Finset
open scoped BigOperators

-- Integer circulants and their positive Gram decompositions. The mixed
-- block vanishes at both forbidden distances. All entries are scaled by 100000.
private def letter (x : Fin 14) : Fin 7 := ⟨x.val % 7, Nat.mod_lt _ (by decide)⟩
private def tag (x : Fin 14) : Bool := decide (7 ≤ x.val)
private def label (t : Bool) (a : Fin 7) : Fin 14 :=
  ⟨if t then 7+a.val else a.val, by cases t <;> simp <;> omega⟩

private def entry (k : Fin 3) (x y : Fin 14) : ℤ :=
  let d := letter x - letter y
  if k = 0 then ![100000, 56373, 1270, 0, 0, 1270, 56373] d
  else if k = 1 then ![100000, 54783, 0, 2859, 2859, 0, 54783] d
  else if tag x ≠ tag y then ![98300, 54552, 0, 0, 0, 0, 54552] d
  else if tag x then ![100000, 54852, 0, 2582, 2582, 0, 54852] d
  else ![100000, 56288, 1146, 0, 0, 1146, 56288] d

private def peak (k : Fin 3) : ℤ := if k=2 then 30160 else 30750
private def tail (k : Fin 3) : ℚ := if k=2 then 2582/100000 else 2859/100000

private def denom : Fin 3 → ℤ :=
  fun k => if k=0 then 33370427655127794541359265892228394002023645052842714847360070437390778476187873582670914226407373567585500
    else if k=1 then 111596250411945087637401583192057505042728519151233609540661962946097354929129907410112511365411351847254400000
    else 84296665936598393049177517408297095096566294270607981814962571992612629066448602317833984992672405175115084114493956975955853712714407150464764248156339497290489379551285161659757857396823755450151696554869124299674160202612202803844530306284849522816528443030884116943327459812188447035591311561787965440

private def wt : Fin 3 → Fin 14 → ℤ :=
  fun k => if k=0 then ![481883431843000643196523695194633848404673574770291911153214013536328931064084817078280349839817668846, 116424400691937999510881279417002458718954369445120600173729688226648262725120546790392491226, 56669816130280260720639409079279578778444753370447160233193709910008986691624197425, 48613582305657291902944267593624097592331571955144269558781276138807730175, 44473509897302176177563465411962946748980094895414301556866467551150, 43510925800132137491681797529682981499791252874184912751424258650, 134910907259250930668591008816708160935642419644152027789217625, 0, 0, 0, 0, 0, 0, 0]
    else if k=1 then ![1611498200894513900901105894470144477151314355974492556543855060593463609084908410254332294085362481548800, 382054725255737957033147775307074653546861860132065215686347131220675854180127663622125617420800, 175103115849216658607317932369091838790400205719357479149562149099331594058567031766832, 139229074555870520607744969731429832338928193263685260554101204022500731943093, 52574741132693011368149944411224535322743391785610922298794557544643750, 12099149564398052991607599396858742493705038765294642386933204100000, 5855014614112677847479758031078442297589937690440931932276800000, 0, 0, 0, 0, 0, 0, 0]
    else ![1206996934945566910784328714322696092447970994710881755655248739871314849175953641435194515931735469288589405992181514546905121888808807996345421651723074130734384014193659244841893719885792603810877671175102008872768616875890647248633022713127856855906764648208535465969751715523889562365282238857216, 287725958502219184411597670204552787186070728925831661922221718496351128120889546872885677476822537533774823864968108036918121827466122567681436963067927127684654496560101623989575792181085578955566991280386667576310967105643794442887303635933530481572542202150875063768470812791989326053376, 136800239448116724565661878030860286655882288222748756007693189774112451884307471716875638158972104660959231038345509139335756064887013130037550533291346458409448498517474946956627770800797448235885545148052343627093427615090362313550140557403800883373230637018862479012688994631680, 113509550643977760103096282226190133842227253329078148947579617866884770138912561189948075490944262956052824627607539022532979091986991230615832396573405918292466068955451226084362224620262597924997258642968316338151122093310445453221267698737359226271769073248326983352320, 1884135679499596298924024459099758777343360760323681990878811028923664965996958050350050645938379870766973899182375344225391476133025155491244129917086959449829870871409911882573742681298262460850603055189787798754475553718648904388911093571788319189077276140503040, 37098829641082241391351927602616321938858740465738913953670157439330387410669027281756823173944537543551712540877197665192600602821293495306465781538024066668582814475480654777706384005012512513317460491983593997293443209796954566064437354664671659172522885120, 233137768285781756991272513215495227334586032728375111229687800237287713415268059629634155821380270055107741901866477239713006407637575812377216115194135471181084654621758654368262809971487354749616453164544333131874410965504560352468918411584668963244605440, 33942947586017356987971275059523024706012350623569298377489077667166100026415029092060034595004160788585344164357787841718722004236549041912079858938496925364781274166796962622880378067930073673540065506606232077807066038732324000683704737755895556014080, 21774781863260416285289611228614447855226650240661278387592256831852073169244374572580133643894849159082128479103906993010530906623254315652583105289114370074025888389672650436106588131558672648552996277638787229624458254353405404044314167886073856, 36545080420809669687635367325380260494330669354606423863218906521724428423011775742030787148871930260905468798834777529694068238598888551549093545206068984691752477702481743979920812068290416190049124750386793425490414435775983630792767640744, 226399666312694826514296787297399102567306860313455571313140136928226753158604963179479811377522098695057775231069272130567332677949439192612260891820786903062574364899427722241882572838814193584019908556103098956289175168268981286760070, 8708806077677745577252520492371953057965240572974166111282094335535727564754725652179174639336900626549047031756765144521215129487185475750279430871583923414205871690562445386659960369847210287123953926719029294044399409908823863744, 1535240490647816293999488240800265441430059915378753135596877642957326085228289247205216464497621317838198358460899950981043511079841815002581318011219587825250124020604324204182922655132997497936633629273565056958970746509766336, 613586761087262001050035198256285376514154561261720544307454513840842153411711201519750229676985332392823181995406266416516421287127479103848541344404532477391357272058744987955595944692138183609495813356673232568903599685415]

private def vec : Fin 3 → Fin 14 → Fin 14 → ℤ :=
  fun k => if k=0 then ![
      ![69250, 25623, -29480, -30750, -30750, -29480, 25623, 69250, 25623, -29480, -30750, -30750, -29480, 25623],
      ![0, 4139024371, 2529758790, -1253582750, -1341530250, -1374071460, -2698028129, 0, 4139024371, 2529758790, -1253582750, -1341530250, -1374071460, -2698028129],
      ![0, 0, 142269558972660, 97667145620583, -127192720631330, -129022785858670, 16433864470317, 0, 0, 142269558972660, 97667145620583, -127192720631330, -129022785858670, 16433864470317],
      ![0, 0, 0, 4824942720504322941, 3869367095819649270, -3866946145189996890, -4822649418477731841, 0, 0, 0, 4824942720504322941, 3869367095819649270, -3866946145189996890, -4822649418477731841],
      ![0, 0, 0, 0, 155513538973601876970, 144437247835100017413, 19732406110241553813, 0, 0, 0, 0, 155513538973601876970, 144437247835100017413, 19732406110241553813],
      ![0, 0, 0, 0, 0, 4931684028511602792391, 4064681028309887743901, 0, 0, 0, 0, 0, 4931684028511602792391, 4064681028309887743901],
      ![0, 0, 0, 0, 0, 0, 50155604114302348820964, 0, 0, 0, 0, 0, 0, 50155604114302348820964],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
    else if k=1 then ![
      ![69250, 24033, -30750, -27891, -27891, -30750, 24033, 69250, 24033, -30750, -27891, -27891, -30750, 24033],
      ![0, 4217977411, 2403300000, -1459133097, -1261147347, -1192437000, -2707022589, 0, 4217977411, 2403300000, -1459133097, -1261147347, -1192437000, -2707022589],
      ![0, 0, 151095482200000, 99770559088764, -138173932118049, -133854112281951, 21315740911236, 0, 0, 151095482200000, 99770559088764, -138173932118049, -133854112281951, 21315740911236],
      ![0, 0, 0, 5304789891075018064, 4250397421624776276, -4251368704907376276, -5299088366265218064, 0, 0, 0, 5304789891075018064, 4250397421624776276, -4251368704907376276, -5299088366265218064],
      ![0, 0, 0, 0, 400132909892683377952, 126322972267731118572, -194487615790608019596, 0, 0, 0, 0, 400132909892683377952, 126322972267731118572, -194487615790608019596],
      ![0, 0, 0, 0, 0, 23051037909908780842267, 14159699765317601583429, 0, 0, 0, 0, 0, 23051037909908780842267, 14159699765317601583429],
      ![0, 0, 0, 0, 0, 0, 826858384052569139851474, 0, 0, 0, 0, 0, 0, 826858384052569139851474],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
    else ![
      ![69840, 26128, -29014, -30160, -30160, -29014, 26128, 68140, 24392, -30160, -30160, -30160, -30160, 24392],
      ![0, 4194953216, 2582857312, -1238317280, -1318353920, -1348296608, -2709010144, -76824640, 4121583424, 2491557760, -1318353920, -1318353920, -1318353920, -2743688576],
      ![0, 0, 146891416439488, 102841013734976, -125517142022144, -127220032782656, 19200250098240, -4928893336704, -7594422962560, 141139310640896, 98518529431552, -130324558407680, -130324558407680, 17457362967808],
      ![0, 0, 0, 5055703252868915984, 4183388400042827008, -3820645770135720832, -4925467087495288048, -34702005448732096, -137831645242032672, -243368521332931520, 4862263407968468608, 4046240702844158336, -3966979846762791040, -5014391890121979520],
      ![0, 0, 0, 0, 8849457528415358997504, 15872304895973923288672, 8775806386321621580192, -9546909120762272377792, -9354846709862446450048, -9365565141923092190208, -9539853618566526478976, -790116219453997683776, 6245181873172964788608, -859461420289186376064],
      ![0, 0, 0, 0, 0, 256763649307795632660928, 231226661213774692152896, -132891575698940369447296, -151325828113675752427264, -117675470653156051113984, -155042219525107195937024, -126728836947222099973760, 108860640522823277074176, 90979385960060655270144],
      ![0, 0, 0, 0, 0, 0, 1408199622380516011278592, -204677325020408440630016, -544512482990009966130432, -339577548497039362799872, -339577548497039362799872, -544512482990009966130432, -204677325020408440630016, 781358139704884189624576],
      ![0, 0, 0, 0, 0, 0, 0, 1763585912061219393297019904, -138043590814513076432267264, -1364217123985116157634909184, 665337777900068295191060992, 665337777900068295191060992, -1364217123985116157634909184, -138043590814513076432267264],
      ![0, 0, 0, 0, 0, 0, 0, 0, 2195128579164294629335861186560, -306613604771796092179353911296, -1643281568968959246642397855744, 898470591615219825433420576768, 699516521497082535226153650176, -1722035779074031899591532957696],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1050803503236658515433747443613696, 301395122200192953506109223542784, -1168083628000184176149170864201728, -486242931404450354316047360270336, 571295735170835827748975367233536],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 354334225690855628127051989778481152, 270824938856684724147179081247440896, -255158253003035541605346550703505408, -311203421130891648495156208272621568],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 27317356750286955353423497021389946880, 15755965499005049802571736147175948288, -5833302313721634208486933297824432128],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2009996529549356120205766318382892433408, 1474090287110749188404324767766530506752],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 68350092994505818391629609356563806420992]]

private theorem certificate (k : Fin 3) (x y : Fin 14) :
    denom k*(entry k x y-peak k) = ∑ j, wt k j * vec k j x * vec k j y := by
  revert k x y
  decide +kernel

private theorem positive_data : (∀ k, 0 < denom k) ∧ (∀ k j, 0 ≤ wt k j) := by
  decide +kernel

private theorem entries : ∀ k x y, 0 ≤ entry k x y ∧ entry k x y ≤ 100000 := by
  decide +kernel

private def permitted (t : Bool) (a b : Fin 7) : Prop :=
  let f : Fin 7 := if t then 2 else 3
  a-b ≠ f ∧ a-b ≠ -f
private instance (t : Bool) (a b : Fin 7) : Decidable (permitted t a b) := by
  unfold permitted; infer_instance

private def modeOK (k : Fin 3) (s : Bool) : Prop :=
  k=2 ∨ (if s then k=1 else k=0)
private instance (k : Fin 3) (s : Bool) : Decidable (modeOK k s) := by
  unfold modeOK; infer_instance

private theorem supports : ∀ k s t (a b : Fin 7), modeOK k s → modeOK k t →
    (¬(permitted s a b ∧ permitted t b a) → entry k (label s a) (label t b)=0) ∧
    (a≠b → ¬(SimpleGraph.cycleGraph 7).Adj a b →
      entry k (label s a) (label t b) ≤ if k=2 then 2582 else 2859) := by
  decide +kernel
private def mu (k : Fin 3) : ℚ := (peak k : ℚ)/100000
private def coeff (k : Fin 3) : Fin 15 → ℚ :=
  Fin.cases (mu k) (fun j => (wt k j : ℚ)/((denom k : ℚ)*100000))
private def feature (k : Fin 3) (j : Fin 15) (x : Fin 14) : ℚ :=
  Fin.cases 1 (fun i => (vec k i x : ℚ)) j

private theorem gram (k : Fin 3) (x y : Fin 14) :
    (entry k x y : ℚ)/100000 = ∑ j, coeff k j * feature k j x * feature k j y := by
  have identity : (denom k : ℚ)*((entry k x y : ℚ)-(peak k : ℚ)) =
      ∑ j, (wt k j : ℚ) * (vec k j x : ℚ) * (vec k j y : ℚ) := by
    exact_mod_cast certificate k x y
  have dp : (0:ℚ)<denom k := by exact_mod_cast positive_data.1 k
  rw [Fin.sum_univ_succ]
  simp only [coeff, feature, Fin.cases_zero, Fin.cases_succ, mul_one, mu]
  simp_rw [div_mul_eq_mul_div, ←sum_div]
  field_simp
  linarith only [identity]

private theorem coeff_nonneg (k : Fin 3) (j : Fin 15) : 0 ≤ coeff k j := by
  refine Fin.cases ?_ (fun i => ?_) j
  · simp only [coeff,Fin.cases_zero,mu,peak]; split_ifs <;> norm_num
  · have h : (0:ℚ)≤wt k i := by exact_mod_cast positive_data.2 k i
    have dp : (0:ℚ)<denom k := by exact_mod_cast positive_data.1 k
    simp only [coeff,Fin.cases_succ]; positivity

/-- Tensor the Gram decompositions and retain the all-constant feature.
Each remaining contribution is a nonnegative weight times a square. -/
private theorem energy {W : Type*} {n : ℕ} (C : Finset W) (k : Fin n → Fin 3)
    (u : W → Fin n → Fin 14) :
    (C.card:ℚ)^2 * (∏ i, mu (k i)) ≤
      ∑ x∈C, ∑ y∈C, ∏ i, ((entry (k i) (u x i) (u y i):ℚ)/100000) := by
  classical
  let a (j : Fin n → Fin 15) := ∏ i, coeff (k i) (j i)
  let v (j : Fin n → Fin 15) (x : W) := ∏ i, feature (k i) (j i) (u x i)
  have pairs (x y : W) :
      (∏ i, ((entry (k i) (u x i) (u y i):ℚ)/100000)) =
      ∑ j, a j * v j x * v j y := by
    simp_rw [gram]
    rw [Fintype.prod_sum]
    simp [a,v,prod_mul_distrib]
  have total (j : Fin n → Fin 15) :
      (∑ x∈C, ∑ y∈C, a j * v j x * v j y) = a j * (∑ x∈C, v j x)^2 := by
    simp only [←mul_sum, ←sum_mul]; ring
  rw [show (∑ x∈C, ∑ y∈C, ∏ i, ((entry (k i) (u x i) (u y i):ℚ)/100000)) =
      ∑ j, a j * (∑ x∈C, v j x)^2 from by
        simp_rw [pairs, ←total]
        calc
          _ = ∑ x∈C, ∑ j, ∑ y∈C, a j * v j x * v j y := sum_congr rfl fun _ _ => sum_comm
          _ = _ := sum_comm]
  have z := single_le_sum (s:=univ) (f:=fun j => a j * (∑ x∈C,v j x)^2)
    (fun j _ => mul_nonneg (prod_nonneg fun i _ => coeff_nonneg _ _) (sq_nonneg _))
    (mem_univ (fun _ : Fin n => (0:Fin 15)))
  simpa [a,v,coeff,feature,mul_comm] using z

/-- When the tensor support contains no distinct close pair, the total
off-diagonal mass is at most card(C)^2 times the one-letter tail to power m. -/
private theorem packing {m : ℕ} (late : 137 ≤ m) (C : Finset (Fin (3*m) → Fin 7))
    (t : (Fin (3*m) → Fin 7) → Fin (3*m) → Bool) (k : Fin (3*m) → Fin 3)
    (ok : ∀ x∈C, ∀ i, modeOK (k i) (t x i))
    (sep : ∀ x∈C, ∀ y∈C, x≠y → ¬(
      (∀ i, permitted (t x i) (x i) (y i)) ∧
      (∀ i, permitted (t y i) (y i) (x i)) ∧
      (univ.filter (fun i => x i ≠ y i ∧ ¬(SimpleGraph.cycleGraph 7).Adj (x i) (y i))).card ≤ m))
    (p h : ℚ) (hp : 0<p) (hh : 0≤h) (hu : h≤1)
    (peaks : ∀ i, mu (k i)=p) (tails : ∀ i, tail (k i)≤h)
    (ratio : h ≤ (99/100)*p^3) :
    (C.card:ℚ) ≤ 2*(1/p)^(3*m) := by
  classical
  let u := fun (x : Fin (3*m) → Fin 7) i => label (t x i) (x i)
  let g := fun (x y : Fin (3*m) → Fin 7) i => (entry (k i) (u x i) (u y i):ℚ)/100000
  have bounds (x y i) : 0 ≤ g x y i ∧ g x y i ≤ 1 := by
    obtain ⟨lo,hi⟩ := entries (k i) (u x i) (u y i)
    dsimp [g]
    constructor
    · exact div_nonneg (by exact_mod_cast lo) (by norm_num)
    · rw [div_le_iff₀ (by norm_num)]; simpa using (show (entry _ _ _ : ℚ) ≤ 100000 by exact_mod_cast hi)
  have pair (x) (hx : x∈C) (y) (hy : y∈C) :
      (∏ i, g x y i) ≤ (if x=y then 1 else 0)+h^m := by
    by_cases e : x=y
    · rw [if_pos e]
      exact (prod_le_one (fun i _ => (bounds x y i).1) (fun i _ => (bounds x y i).2)).trans
        (le_add_of_nonneg_right (pow_nonneg hh _))
    rw [if_neg e,zero_add]
    let far := fun i => x i ≠ y i ∧ ¬(SimpleGraph.cycleGraph 7).Adj (x i) (y i)
    by_cases compat : ∀ i, permitted (t x i) (x i) (y i) ∧ permitted (t y i) (y i) (x i)
    · have cut : m ≤ (univ.filter far).card := by
        exact (lt_of_not_ge (fun low => sep _ hx _ hy e
          ⟨fun i => (compat i).1,fun i => (compat i).2,low⟩)).le
      have up : (∏ i, g x y i) ≤ ∏ i, (if far i then h else 1) := by
        apply prod_le_prod (fun i _ => (bounds x y i).1)
        intro i _
        split_ifs with f
        · have b := (supports (k i) _ _ _ _ (ok x hx i) (ok y hy i)).2 f.1 f.2
          apply le_trans ?_ (tails i)
          change (entry _ _ _:ℚ)/100000 ≤ tail (k i)
          by_cases a : k i = 2
          · simp only [tail,if_pos a] at *
            exact div_le_div_of_nonneg_right (by exact_mod_cast b) (by norm_num)
          · simp only [tail,if_neg a] at *
            exact div_le_div_of_nonneg_right (by exact_mod_cast b) (by norm_num)
        · exact (bounds x y i).2
      have eq : (∏ i, if far i then h else 1) = h^(univ.filter far).card := by
        rw [prod_ite]; simp
      exact up.trans (eq.le.trans (pow_le_pow_of_le_one hh hu cut))
    · obtain ⟨i,bad⟩ := Classical.not_forall.mp compat
      have zero := (supports (k i) _ _ _ _ (ok x hx i) (ok y hy i)).1 bad
      have v : g x y i=0 := by simp [g,u,zero]
      rw [prod_eq_zero (mem_univ i) v]; exact pow_nonneg hh _
  have en := energy C k u
  simp_rw [peaks] at en
  simp only [prod_const,card_univ,Fintype.card_fin] at en
  have total := sum_le_sum (s:=C) (fun x hx => sum_le_sum (s:=C) (fun y hy => pair x hx y hy))
  simp only [sum_add_distrib,Finset.sum_ite_eq, sum_const,nsmul_eq_mul] at total
  have diagonal : (∑ x∈C, if x∈C then (1:ℚ) else 0) = C.card := by simp
  rw [diagonal] at total
  have error : h^m ≤ p^(3*m)/2 := by
    have h1 := pow_le_pow_left₀ hh ratio m
    rw [mul_pow,←pow_mul] at h1
    have tiny : (99/100:ℚ)^m ≤ 1/2 :=
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) late).trans (by norm_num)
    exact h1.trans (by nlinarith only [mul_le_mul_of_nonneg_right tiny (pow_nonneg hp.le (3*m))])
  by_cases empty : C.card=0
  · rw [empty,Nat.cast_zero]; positivity
  have cp : 0<(C.card:ℚ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero empty)
  have mass : (C.card:ℚ)*p^(3*m) ≤ 2 := by
    apply le_of_mul_le_mul_left (a:=(C.card:ℚ)) _ cp
    have combine := en.trans total
    nlinarith only [combine,mul_le_mul_of_nonneg_left error (sq_nonneg (C.card:ℚ))]
  rw [div_pow,one_pow,←div_eq_mul_one_div,le_div_iff₀ (pow_pos hp _)]
  exact mass
end TypedChannelPacking

theorem MatrixWave.typedPacking : OMA.R_itp_shannon_capacity_c7_R2_H1_R1_H2_R1.H1 := by
  classical
  open TypedChannelPacking in
    intro m late C t sep
    split_ifs with common
    · obtain rfl | ⟨x,hx⟩ := C.eq_empty_or_nonempty
      · simp; positivity
      let k := fun i => if t x i then (1:Fin 3) else 0
      have ok (y) (hy : y∈C) (i) : modeOK (k i) (t y i) := by
        rw [common y hy x hx]; cases e : t x i <;> simp [modeOK,k,e]
      have p := packing late C t k ok sep (123/400) (2859/100000)
        (by norm_num) (by norm_num) (by norm_num)
        (fun i => by dsimp [k]; split <;> decide +kernel)
        (fun i => by dsimp [k]; split <;> decide +kernel) (by norm_num)
      norm_num only [show (1/(123/400):ℚ)=400/123 by norm_num] at p
      have realP : ((C.card : ℚ):ℝ) ≤ ((2 * _ ^ (3*m) : ℚ):ℝ) := Rat.cast_le.mpr p
      push_cast at realP
      exact realP
    · have p := packing late C t (fun _ => 2) (fun _ _ _ => Or.inl rfl) sep
        (377/1250) (2582/100000) (by norm_num) (by norm_num) (by norm_num)
        (fun _ => by norm_num [mu,peak]) (fun _ => by norm_num [tail]) (by norm_num)
      norm_num only [show (1/(377/1250):ℚ)=1250/377 by norm_num] at p
      have realP : ((C.card : ℚ):ℝ) ≤ ((2 * _ ^ (3*m) : ℚ):ℝ) := Rat.cast_le.mpr p
      push_cast at realP
      exact realP

-- Credit: @Acelogic
-- The spectral weights use the odd-cycle representation of Lovász.

/-!
Lovasz's 1979 theorem: the Shannon capacity of an odd cycle is at most the Lovasz number of that
cycle. The witnessing matrix is the cycle circulant. Its Fourier weights are nonnegative, so the
matrix is a sum of squares, and the strong-power bound keeps only the constant mode.
-/

noncomputable section

namespace ShannonOddCycle

open Finset SimpleGraph OMA.S_itp_shannon_capacity_c7 Classical
open scoped BigOperators

private abbrev len (k : ℕ) : ℕ := 2 * k + 1

private noncomputable abbrev ccos (k : ℕ) : ℝ :=
  Real.cos (Real.pi / (len k : ℝ))

private noncomputable abbrev theta (k : ℕ) : ℝ :=
  lovaszThetaOddCycle (len k)

private noncomputable def weight (k : ℕ) (r : Fin (len k)) : ℝ :=
  theta k / (len k : ℝ) *
    (1 + Real.cos (2 * Real.pi * (r.val : ℝ) / (len k : ℝ)) / ccos k)

private noncomputable def entry (k : ℕ) (i j : Fin (len k)) : ℝ :=
  if i = j then theta k
  else if (cycleGraph (len k)).Adj i j then theta k / (2 * ccos k)
  else 0

private noncomputable def phi (k : ℕ) (t : Fin (len k) × Bool) (i : Fin (len k)) : ℝ :=
  Real.sqrt (weight k t.1) *
    if t.2 then Real.sin (2 * Real.pi * (t.1.val : ℝ) * (i.val : ℝ) / (len k : ℝ))
    else Real.cos (2 * Real.pi * (t.1.val : ℝ) * (i.val : ℝ) / (len k : ℝ))

private lemma len_ge_three {k : ℕ} (hk : 1 ≤ k) : 3 ≤ len k := by
  have : 3 ≤ 2 * k + 1 := by omega
  simpa [len] using this


private lemma len_pos_real {k : ℕ} (hk : 1 ≤ k) : (0 : ℝ) < len k := by
  exact_mod_cast (show 0 < len k from by have := len_ge_three hk; omega)

private lemma ccos_pos {k : ℕ} (hk : 1 ≤ k) : 0 < ccos k := by
  unfold ccos
  refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
  · exact lt_trans (neg_lt_zero.mpr (div_pos Real.pi_pos (by norm_num : (0 : ℝ) < 2)))
      (div_pos Real.pi_pos (len_pos_real hk))
  · rw [div_lt_div_iff₀ (len_pos_real hk) (by positivity : (0 : ℝ) < 2)]
    have h2 : (2 : ℝ) < len k := by
      have : (2 : ℕ) < len k := by have := len_ge_three hk; omega
      exact_mod_cast this
    nlinarith [Real.pi_pos]

private lemma theta_pos {k : ℕ} (hk : 1 ≤ k) : 0 < theta k := by
  unfold theta lovaszThetaOddCycle
  have hc : 0 < Real.cos (Real.pi / (len k : ℝ)) := by simpa [ccos] using ccos_pos hk
  exact div_pos (mul_pos (len_pos_real hk) hc) (by linarith)
































end ShannonOddCycle

namespace SevenCycleFourier
open Finset SimpleGraph OMA.S_itp_shannon_capacity_c7 ShannonOddCycle
open scoped BigOperators
noncomputable section
abbrev Mode := Fin 7 × Bool
abbrev Word (n : ℕ) := Fin n → Fin 7
def feature (t : Mode) (a : Fin 7) := phi 3 t a
def theta := lovaszThetaOddCycle 7
theorem theta_pos : 0<theta := ShannonOddCycle.theta_pos (k:=3) (by decide)



def row {n : ℕ} (x : Word n) (s : Fin n→Mode) := ∏ i,feature (s i) (x i)

end
end SevenCycleFourier


namespace SevenCycleDual
open Finset ComplexConjugate
open scoped BigOperators
noncomputable section

abbrev Letter := ZMod 7
abbrev Block (n : ℕ) := Fin n → Letter
abbrev ch : AddChar Letter ℂ := ZMod.stdAddChar
def c : ℝ := Real.cos (Real.pi / 7)
def w (r : Letter) : ℝ := (c + (ch r).re) / (1+c)

theorem c_pos : 0 < c := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩

theorem ch_neg (r : Letter) : ch (-r) = conj (ch r) := by
  change ((ZMod.toCircle (-r) : Circle) : ℂ) = _
  rw [AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]
  rfl

theorem ch_re (r : Letter) : (ch r).re = Real.cos (2*Real.pi*r.val/7) := by
  rw [ZMod.stdAddChar_apply,ZMod.toCircle_eq_circleExp,Circle.coe_exp,Complex.exp_ofReal_mul_I_re]
  congr 1
  ring

theorem w_neg (r : Letter) : w (-r)=w r := by simp [w,ch_neg]
theorem w_zero : w 0=1 := by
  have h := c_pos
  simp [w,add_comm c,show 1+c≠0 by linarith]
theorem w_nonneg (r : Letter) : 0 ≤ w r := by
  have short (a : Letter) (ha : a.val ≤ 3) : 0 ≤ w a := by
    have bound : (a.val:ℝ) ≤ 3 := by exact_mod_cast ha
    have le := Real.cos_le_cos_of_nonneg_of_le_pi (x:=2*Real.pi*a.val/7)
      (y:=Real.pi-Real.pi/7) (by positivity) (by linarith [Real.pi_pos])
      (by nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr bound)])
    rw [Real.cos_pi_sub] at le
    unfold w
    rw [ch_re]
    apply div_nonneg _ (by linarith [c_pos])
    unfold c
    linarith
  have halves : ∀ a : Letter, a.val≤3 ∨ (-a).val≤3 := by decide +kernel
  rcases halves r with h|h
  · exact short r h
  · rw [←w_neg]; exact short (-r) h


private theorem charSum (t : Letter) :
    ∑ r : Letter,ch (t*r)=if t=0 then (7:ℂ) else 0 := by
  split_ifs with h
  · simp [h,ZMod.card]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar 7 h)

def kernel (x : Letter) : ℂ := ∑ r : Letter,(w r:ℂ)*ch (r*x)

theorem kernel_eval (x : Letter) :
    (2*(1+c):ℂ) * kernel x =
    2*(c:ℂ)*(if x=0 then 7 else 0) + (if x+1=0 then 7 else 0) + (if x-1=0 then 7 else 0) := by
  unfold kernel
  rw [mul_sum]
  have term (r : Letter) :
      (2*(1+c):ℂ)*((w r:ℂ)*ch (r*x)) =
       2*(c:ℂ)*ch (x*r) + ch ((x+1)*r) + ch ((x-1)*r) := by
    have h : (1+(c:ℂ)) ≠ 0 := by exact_mod_cast show (1:ℝ)+c≠0 by linarith [c_pos]
    have hpair := Complex.add_conj (ch r)
    rw [← ch_neg] at hpair
    push_cast at hpair
    rw [add_mul,sub_mul,sub_eq_add_neg,one_mul,AddChar.map_add_eq_mul,AddChar.map_add_eq_mul,mul_comm r x]
    unfold w
    push_cast
    field_simp
    linear_combination -(ch (x*r))*hpair
  simp_rw [term]
  rw [sum_add_distrib,sum_add_distrib,←mul_sum,charSum,charSum,charSum]

theorem kernel_zero : kernel 0=(SevenCycleFourier.theta:ℂ) := by
  have h := kernel_eval 0
  simp [show (1:Letter)≠0 by decide, show (-1:Letter)≠0 by decide] at h
  change kernel 0 = ((7*c/(1+c):ℝ):ℂ)
  push_cast
  have nz : (1+(c:ℂ))≠0 := by exact_mod_cast show (1:ℝ)+c≠0 by linarith [c_pos]
  field_simp
  linear_combination h/2

theorem kernel_far (x : Letter) (a : x≠0) (b : x≠1) (d : x≠ -1) : kernel x=0 := by
  have h := kernel_eval x
  have p : x+1≠0 := by simpa only [ne_eq,add_eq_zero_iff_eq_neg] using d
  have m : x-1≠0 := sub_ne_zero.mpr b
  simp [a,p,m] at h
  exact h.resolve_left (by exact_mod_cast show 1+c≠0 by linarith [c_pos])

end
end SevenCycleDual



namespace SevenCycleDual
open Finset ComplexConjugate SimpleGraph OMA.S_itp_shannon_capacity_c7
open scoped BigOperators
noncomputable section

def mass {n : ℕ} (s : Block n) : ℝ := ∏ i,w (s i)
def tone {n : ℕ} (s x : Block n) : ℂ := ∏ i,ch (s i*x i)
def amplitude {n : ℕ} (C : Finset (Block n)) (s : Block n) : ℂ := ∑ x∈C,tone s x

theorem mass_nonneg {n : ℕ} (s : Block n) : 0 ≤ mass s :=
  prod_nonneg fun i _ => w_nonneg (s i)

private theorem difference {n : ℕ} (x y s : Block n) :
    ∏ i,ch (s i*(x i-y i)) = tone s x * conj (tone s y) := by
  unfold tone
  rw [map_prod,←prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  rw [mul_sub,sub_eq_add_neg,AddChar.map_add_eq_mul,ch_neg]

theorem expand {n : ℕ} (x y : Block n) :
    ∏ i,kernel (x i-y i) = ∑ s : Block n,(mass s:ℂ)*(tone s x*conj (tone s y)) := by
  simp only [kernel,Fintype.prod_sum]
  apply sum_congr rfl
  intro s _
  rw [prod_mul_distrib,difference]
  simp [mass]

private theorem almost_delta {n : ℕ} {C : Finset (Block n)}
    (ind : (strongPow (cycleGraph 7) n).IsIndepSet (↑C : Set (Block n)))
    {x y : Block n} (hx : x∈C) (hy : y∈C) :
    ∏ i,kernel (x i-y i)=if x=y then (SevenCycleFourier.theta:ℂ)^n else 0 := by
  split_ifs with eq
  · subst y
    simp [kernel_zero]
  · have existsFar : ∃ i, x i-y i≠0 ∧ x i-y i≠1 ∧ x i-y i≠ -1 := by
      by_contra! hall
      apply ind hx hy eq
      refine ⟨eq,?_⟩
      have bridge : ∀ a b : Fin 7,(a-b=0 ∨ a-b=1 ∨ a-b= -1) →
          a=b ∨ (cycleGraph 7).Adj a b := by decide +kernel
      intro i
      apply bridge
      by_cases z : x i-y i=0
      · exact Or.inl z
      by_cases o : x i-y i=1
      · exact Or.inr (Or.inl o)
      exact Or.inr (Or.inr (hall i z o))
    obtain ⟨i,z,o,m⟩ := existsFar
    exact prod_eq_zero (mem_univ i) (kernel_far _ z o m)

/-- The complete Fourier energy identity for any zero-error seven-cycle code. -/
theorem energy {n : ℕ} (C : Finset (Block n))
    (ind : (strongPow (cycleGraph 7) n).IsIndepSet (↑C : Set (Block n))) :
    (C.card:ℝ)*SevenCycleFourier.theta^n =
      ∑ s : Block n,mass s * Complex.normSq (amplitude C s) := by
  classical
  have diagonal : (∑ x∈C,∑ y∈C,∏ i,kernel (x i-y i)) =
      (C.card:ℂ)*(SevenCycleFourier.theta:ℂ)^n := by
    calc
      _ = ∑ x∈C,∑ y∈C,if x=y then (SevenCycleFourier.theta:ℂ)^n else 0 := by
        apply sum_congr rfl; intro x hx
        apply sum_congr rfl; intro y hy
        exact almost_delta ind hx hy
      _ = _ := by simp
  have rearrange : (∑ x∈C,∑ y∈C,∏ i,kernel (x i-y i)) =
      ∑ s : Block n,(mass s:ℂ)*(amplitude C s*conj (amplitude C s)) := by
    simp_rw [expand]
    calc
      _ = ∑ x∈C,∑ s : Block n,∑ y∈C,(mass s:ℂ)*(tone s x*conj (tone s y)) := by
        apply sum_congr rfl; intro x _; exact sum_comm
      _ = ∑ s : Block n,∑ x∈C,∑ y∈C,(mass s:ℂ)*(tone s x*conj (tone s y)) := sum_comm
      _ = _ := by
        apply sum_congr rfl; intro s _
        simp only [amplitude,map_sum,sum_mul]
        simp only [mul_sum]
  have h := diagonal.symm.trans rearrange
  simp_rw [Complex.mul_conj] at h
  exact_mod_cast h

end
end SevenCycleDual



namespace SevenCycleParity
open Finset SevenCycleDual ComplexConjugate
open scoped BigOperators
noncomputable section

theorem tone_difference {m : ℕ} (s x y : Block m) :
    tone s (x-y)=tone s x*conj (tone s y) := by
  unfold tone
  rw [map_prod,←prod_mul_distrib]
  apply prod_congr rfl; intro i _
  rw [Pi.sub_apply,mul_sub,sub_eq_add_neg,AddChar.map_add_eq_mul,ch_neg]

end
end SevenCycleParity


open Polynomial OMA.S_itp_shannon_capacity_c7

namespace SevenCycleQuantitative
noncomputable section

def cubic (R : Type*) [CommRing R] : R[X] :=
  X^3 + C 7 * X^2 - C 49 * X + C 49

theorem theta_cubic : (cubic ℝ).eval (lovaszThetaOddCycle 7) = 0 := by
  let x := Real.pi / 7
  let c := Real.cos x
  have hc : 0 < c := Real.cos_pos_of_mem_Ioo ⟨by dsimp [x]; linarith [Real.pi_pos],
    by dsimp [x]; linarith [Real.pi_pos]⟩
  have h : Real.cos (3*x) = -Real.cos (2*(2*x)) := by
    rw [show 3*x=Real.pi-2*(2*x) by dsimp [x]; ring, Real.cos_pi_sub]
  rw [Real.cos_three_mul,Real.cos_two_mul,Real.cos_two_mul] at h
  have product : (c+1)*(8*c^3-4*c^2-4*c+1)=0 := by
    dsimp [c]
    linear_combination h
  have root := (mul_eq_zero.mp product).resolve_left (by linarith)
  simp only [cubic,eval_add,eval_sub,eval_mul,eval_pow,eval_X,eval_C]
  change (7*c/(1+c))^3+7*(7*c/(1+c))^2-49*(7*c/(1+c))+49=0
  field_simp
  linear_combination 49*root






end
end SevenCycleQuantitative



namespace SevenCycleDual
open Finset SimpleGraph Polynomial OMA.S_itp_shannon_capacity_c7
open scoped BigOperators
noncomputable section
open SevenCycleFourier (theta)

theorem theta_interval : 331/100 < theta ∧ theta < 83/25 := by
  have cubic := SevenCycleQuantitative.theta_cubic
  simp only [SevenCycleQuantitative.cubic,eval_add,eval_sub,eval_mul,eval_pow,eval_X,eval_C] at cubic
  change theta^3+7*theta^2-49*theta+49=0 at cubic
  have cosLower := Real.cos_le_cos_of_nonneg_of_le_pi
    (x:=Real.pi/7) (y:=Real.pi/6) (by positivity) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  rw [Real.cos_pi_div_six] at cosLower
  have low : 3 ≤ theta := by
    change 3 ≤ 7*c/(1+c)
    rw [le_div_iff₀ (by linarith [c_pos])]
    change Real.sqrt 3 / 2 ≤ c at cosLower
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤3),Real.sqrt_nonneg 3]
  constructor
  · by_contra! h
    have b : 0 ≤ theta^2+(331/100)*theta+(331/100)^2+7*(theta+331/100)-49 := by
      nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ)≤3) low 2]
    nlinarith only [cubic,mul_nonneg (sub_nonneg.mpr h) b]
  · by_contra! h
    have b : 0 ≤ theta^2+(83/25)*theta+(83/25)^2+7*(theta+83/25)-49 := by
      nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ)≤3) low 2]
    nlinarith only [cubic,mul_nonneg (sub_nonneg.mpr h) b]


def dot {n : ℕ} (s x : Block n) : Letter := ∑ i,s i*x i

theorem tone_dot {n : ℕ} (s x : Block n) : tone s x=ch (dot s x) := by
  have eq (T : Finset (Fin n)) : ∏ i∈T,ch (s i*x i)=ch (∑ i∈T,s i*x i) := by
    induction T using Finset.induction_on with
    | empty => simp
    | insert a T h ih => rw [prod_insert h,sum_insert h,AddChar.map_add_eq_mul,ih]
  exact eq univ

theorem constant_amplitude {n : ℕ} (C : Finset (Block n)) (s : Block n) (b : Letter)
    (h : ∀ x∈C,dot s x=b) :
    Complex.normSq (amplitude C s)=(C.card:ℝ)^2 := by
  have equal : amplitude C s=(C.card:ℂ)*ch b := by
    unfold amplitude
    calc _ = ∑ _x∈C,ch b := sum_congr rfl fun x hx => by rw [tone_dot,h x hx]
         _ = _ := by simp
  rw [equal,map_mul,ZMod.stdAddChar_apply,Circle.normSq_coe,mul_one]
  simp [Complex.normSq_apply,pow_two]



end
end SevenCycleDual



namespace SevenCycleRobust
open Finset SimpleGraph OMA.S_itp_shannon_capacity_c7
open scoped BigOperators Topology
noncomputable section
open Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

def separating {d : ℕ} (G : SimpleGraph V) (x y : Fin d→V) : Finset (Fin d) :=
  univ.filter fun i=>x i≠y i ∧ ¬G.Adj (x i) (y i)

def robust {d : ℕ} (G : SimpleGraph V) (r : ℕ) (C : Finset (Fin d→V)) : Prop :=
  ∀ x∈C,∀ y∈C,x ≠ y → r < (separating G x y).card


end
end SevenCycleRobust


namespace SevenCycleRobust
open Finset SevenCycleDual SevenCycleFourier SevenCycleParity SimpleGraph ComplexConjugate OMA.S_itp_shannon_capacity_c7
open scoped BigOperators
noncomputable section
open Classical

private theorem sep_at {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {x y : Fin n→V} {i : Fin n} (h : i∈separating G x y) : x i≠y i ∧ ¬G.Adj (x i) (y i) :=
  (mem_filter.mp h).2

theorem sum_weight : (∑ a : Letter,w a)=theta := by
  have h:=kernel_zero
  simp [kernel] at h
  exact_mod_cast h

/-- Replace the Lovász weights in any erased set of coordinates. The entire
product-weighted Fourier second moment still factors exactly. -/
theorem spectral_marginal {n r : ℕ} (C : Finset (Block n)) (safe : robust (cycleGraph 7) r C)
    (T : Finset (Fin n)) (small : T.card≤r) (f : Fin n→Letter→ℝ)
    (base : ∀ i,i∉T → f i=w) :
    (∑ s : Block n,(∏ i,f i (s i))*Complex.normSq (amplitude C s)) =
      (C.card:ℝ)*∏ i,∑ a : Letter,f i a := by
  let k (i : Fin n) (z : Letter) := ∑ a : Letter,(f i a:ℂ)*ch (a*z)
  have expand' (x y : Block n) : (∏ i,k i (x i-y i)) =
      ∑ s : Block n,((∏ i,f i (s i):ℝ):ℂ)*(tone s x*conj (tone s y)) := by
    simp only [k,Fintype.prod_sum]
    apply sum_congr rfl; intro s _
    rw [prod_mul_distrib,←tone_difference]
    simp [tone,Pi.sub_apply]
  have far : ∀ a b : Fin 7,a≠b → ¬(cycleGraph 7).Adj a b → a-b≠0 ∧ a-b≠1 ∧ a-b≠ -1 := by decide +kernel
  have diagonal (x y : Block n) (hx : x∈C) (hy : y∈C) :
      (∏ i,k i (x i-y i)) = if x=y then ((∏ i,∑ a : Letter,f i a : ℝ):ℂ) else 0 := by
    by_cases eq : x=y
    · subst y; simp [k]
    · rw [if_neg eq]
      obtain ⟨i,inside,out⟩ : ∃ i,i∈separating (cycleGraph 7) x y ∧ i∉T := by
        by_contra! subset; exact (not_le.mpr (safe x hx y hy eq)) ((card_le_card subset).trans small)
      obtain ⟨ne,noedge⟩ := sep_at (V:=Fin 7) inside
      obtain ⟨zero,plus,minus⟩ := far _ _ ne noedge
      apply prod_eq_zero (mem_univ i)
      change (∑ a,(f i a:ℂ)*ch (a*(x i-y i)))=0
      rw [base i out]; exact kernel_far _ zero plus minus
  have all : (∑ x∈C,∑ y∈C,∏ i,k i (x i-y i))=(C.card:ℂ)*((∏ i,∑ a:Letter,f i a:ℝ):ℂ) := by
    calc _ = ∑ x∈C,∑ y∈C,if x=y then ((∏ i,∑ a : Letter,f i a : ℝ):ℂ) else 0 :=
           sum_congr rfl (fun x hx=>sum_congr rfl (fun y hy=>diagonal x y hx hy))
         _ = _ := by simp
  have regroup : (∑ x∈C,∑ y∈C,∏ i,k i (x i-y i)) =
      ∑ s : Block n,((∏ i,f i (s i):ℝ):ℂ)*(amplitude C s*conj (amplitude C s)) := by
    simp_rw [expand']
    calc _ = ∑ x∈C,∑ s : Block n,∑ y∈C,((∏ i,f i (s i):ℝ):ℂ)*(tone s x*conj (tone s y)) :=
           sum_congr rfl (fun x _=>sum_comm)
         _ = ∑ s : Block n,∑ x∈C,∑ y∈C,((∏ i,f i (s i):ℝ):ℂ)*(tone s x*conj (tone s y)) := sum_comm
         _ = _ := by
           apply sum_congr rfl; intro s _; simp only [amplitude,map_sum,sum_mul,mul_sum]; exact sum_comm
  have val := regroup.symm.trans all
  simp_rw [Complex.mul_conj] at val
  exact_mod_cast val

end
end SevenCycleRobust



namespace SevenCycleRobust
open Finset SevenCycleDual SevenCycleFourier SimpleGraph OMA.S_itp_shannon_capacity_c7
open scoped BigOperators
noncomputable section
open Classical

def zeroFeature (a : Letter) : ℝ := (if a=0 then theta else 0)-1
def erasureFeature (S : Finset (Fin n)) (s : Block n) : ℝ := ∏ i∈S,zeroFeature (s i)
def spectralPower (C : Finset (Block n)) (s : Block n) := mass s*Complex.normSq (amplitude C s)

theorem feature_mean : (∑ a : Letter,w a*zeroFeature a)=0 := by
  simp [zeroFeature,mul_sub,mul_ite,sum_sub_distrib,w_zero,sum_weight]

theorem feature_variance : (∑ a : Letter,w a*(zeroFeature a)^2)=theta*(theta-1) := by
  have e (a : Letter) : w a*(zeroFeature a)^2 =
      (theta-2)*(w a*zeroFeature a)+(theta-1)*w a := by
    by_cases z : a=0 <;> simp [zeroFeature,z] <;> ring
  simp_rw [e]; rw [sum_add_distrib,←mul_sum,←mul_sum,feature_mean,sum_weight]; ring

theorem erasure_orthogonal {n r : ℕ} (C : Finset (Block n)) (safe : robust (cycleGraph 7) r C)
    (S T : Finset (Fin n)) (small : (S∪T).card≤r) :
    (∑ s : Block n,spectralPower C s*(erasureFeature S s*erasureFeature T s)) =
      if S=T then (C.card:ℝ)*theta^n*(theta-1)^S.card else 0 := by
  let factor (S : Finset (Fin n)) (i : Fin n) (a : Letter) := if i∈S then zeroFeature a else 1
  let f (i : Fin n) (a : Letter) := w a*(factor S i a*factor T i a)
  have same (Q : Finset (Fin n)) (s : Block n) : (∏ i,factor Q i (s i))=erasureFeature Q s := by
    simp [factor,erasureFeature,prod_ite,filter_mem_eq_inter]
  have val (s : Block n) : spectralPower C s*(erasureFeature S s*erasureFeature T s)=
      (∏ i,f i (s i))*Complex.normSq (amplitude C s) := by
    simp only [spectralPower,f,prod_mul_distrib,same,mass]; ring
  simp_rw [val]
  rw [spectral_marginal C safe (S∪T) small f (by
    intro i hi; funext a
    obtain ⟨s,t⟩ := not_or.mp (fun h=>hi (mem_union.mpr h)); simp [f,factor,s,t])]
  by_cases eq : S=T
  · subst T; rw [if_pos rfl]
    have one (i : Fin n) : (∑ a : Letter,f i a)=theta*(if i∈S then theta-1 else 1) := by
      by_cases h : i∈S
      · simpa [f,factor,h,pow_two] using feature_variance
      · simp [f,factor,h,sum_weight]
    simp_rw [one]; rw [prod_mul_distrib]
    have onSet : (∏ i : Fin n,if i∈S then theta-1 else 1)=(theta-1)^S.card := by
      simp [prod_ite,filter_mem_eq_inter]
    rw [onSet]; simp [mul_assoc]
  · rw [if_neg eq]
    obtain ⟨i,diff⟩ : ∃ i,¬(i∈S ↔ i∈T) := by
      by_contra! every; exact eq (ext every)
    have zero : (∑ a : Letter,f i a)=0 := by
      by_cases s : i∈S <;> by_cases t : i∈T <;> simp_all [f,factor,feature_mean]
    rw [prod_eq_zero (mem_univ i) zero,mul_zero]

end
end SevenCycleRobust



namespace SevenCycleRobust
open Finset SevenCycleDual SevenCycleFourier SimpleGraph OMA.S_itp_shannon_capacity_c7
open scoped BigOperators
noncomputable section
open Classical

theorem weighted_support_bound {n r : ℕ} (C : Finset (Block n)) (safe : robust (cycleGraph 7) r C)
    (B : Finset (Finset (Fin n))) (empty : ∅∈B) (fits : ∀ S∈B,∀ T∈B,(S∪T).card≤r) :
    (C.card:ℝ)*(∑ S∈B,(theta-1)^S.card) ≤ theta^n := by
  let D := ∑ S∈B,(theta-1)^S.card
  let F (s : Block n) := ∑ S∈B,erasureFeature S s
  have positive : 0<theta-1 := by linarith [theta_interval.1]
  have dp : 0<D := by
    have h:=single_le_sum (f:=fun S : Finset (Fin n)=>(theta-1)^S.card)
      (fun S _=>pow_nonneg positive.le S.card) empty
    simpa [D] using (lt_of_lt_of_le (by simp : (0:ℝ)<(theta-1)^(∅:Finset (Fin n)).card) h)
  have atZero : F 0=D := by simp [F,D,erasureFeature,zeroFeature]
  have powerZero : spectralPower C 0=(C.card:ℝ)^2 := by
    simp [spectralPower,mass,w_zero,constant_amplitude C 0 0 (by simp [dot])]
  have nonneg (s : Block n) : 0 ≤ spectralPower C s :=
    mul_nonneg (mass_nonneg s) (Complex.normSq_nonneg _)
  have value : (∑ s : Block n,spectralPower C s*(F s)^2)=(C.card:ℝ)*theta^n*D := by
    calc _ = ∑ s : Block n,∑ S∈B,∑ T∈B,spectralPower C s*(erasureFeature S s*erasureFeature T s) := by
           simp only [F,pow_two,sum_mul,mul_sum]
           apply sum_congr rfl; intro s _; apply sum_congr rfl; intro S _
           apply sum_congr rfl; intro T _; ring
         _ = ∑ S∈B,∑ T∈B,∑ s : Block n,spectralPower C s*(erasureFeature S s*erasureFeature T s) := by
           rw [sum_comm]; exact sum_congr rfl (fun _ _=>sum_comm)
         _ = ∑ S∈B,∑ T∈B,if S=T then (C.card:ℝ)*theta^n*(theta-1)^S.card else 0 := by
           apply sum_congr rfl; intro S hS; apply sum_congr rfl; intro T hT
           exact erasure_orthogonal C safe S T (fits S hS T hT)
         _ = _ := by simp [D,mul_sum]
  have hpeak := single_le_sum (f:=fun s : Block n=>spectralPower C s*(F s)^2)
    (fun s _=>mul_nonneg (nonneg s) (sq_nonneg _)) (mem_univ (0:Block n))
  rw [atZero,powerZero,value] at hpeak
  by_cases emptyC : C.card=0
  · simp [emptyC,theta_pos.le]
  · have cpos : (0:ℝ)<C.card := by exact_mod_cast Nat.pos_of_ne_zero emptyC
    have product : ((C.card:ℝ)*D)*((C.card:ℝ)*D) ≤ ((C.card:ℝ)*D)*theta^n := by nlinarith only [hpeak]
    exact le_of_mul_le_mul_left product (mul_pos cpos dp)

/-- Exact binomial upper bound for a seven-cycle code surviving 2t erasures.
The weight per chosen coordinate is theta(C₇)−1. -/
theorem weighted_erasure_bound {n t : ℕ} (C : Finset (Block n)) (safe : robust (cycleGraph 7) (2*t) C) :
    (C.card:ℝ)*(∑ j∈range (t+1),(n.choose j:ℝ)*(theta-1)^j) ≤ theta^n := by
  let B := (univ : Finset (Finset (Fin n))).filter fun S=>S.card≤t
  have bound:= weighted_support_bound C safe B (by simp [B]) (by
    intro S hs T ht
    have a := (mem_filter.mp hs).2; have b := (mem_filter.mp ht).2
    exact (card_union_le S T).trans (by omega))
  have maps (S) (hs : S∈B) : S.card∈range (t+1) := mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hs).2)
  have eq : (∑ S∈B,(theta-1)^S.card)=∑ j∈range (t+1),(n.choose j:ℝ)*(theta-1)^j := by
    rw [←sum_fiberwise_of_maps_to maps]
    apply sum_congr rfl; intro j hj
    have fiber : B.filter (fun S=>S.card=j)=(univ:Finset (Fin n)).powersetCard j := by
      ext S; have small : j≤t := Nat.le_of_lt_succ (mem_range.mp hj)
      simp [B,mem_powersetCard]; omega
    calc _ = ∑ _S∈B.filter (fun S=>S.card=j),(theta-1)^j := by
           apply sum_congr rfl; intro S hs; rw [(mem_filter.mp hs).2]
         _ = _ := by simp [fiber]
  rwa [←eq]

end
end SevenCycleRobust



namespace SevenCycleRobust
open Finset Polynomial SevenCycleDual SevenCycleFourier SimpleGraph OMA.S_itp_shannon_capacity_c7
noncomputable section

theorem theta_decimal_window : 331766/100000 < theta ∧ theta < 331767/100000 := by
  have cubic := SevenCycleQuantitative.theta_cubic
  simp only [SevenCycleQuantitative.cubic,eval_add,eval_sub,eval_mul,eval_pow,eval_X,eval_C] at cubic
  change theta^3+7*theta^2-49*theta+49=0 at cubic
  have t : 3≤theta := by linarith [theta_interval.1]
  have coeff (q : ℝ) (lo : 3≤q) : 0≤theta^2+theta*q+q^2+7*(theta+q)-49 := by
    nlinarith only [sq_nonneg (theta-3),sq_nonneg (q-3),mul_nonneg (sub_nonneg.mpr t) (sub_nonneg.mpr lo),lo,t]
  constructor
  · by_contra! bad
    have k:=coeff (331766/100000) (by norm_num)
    nlinarith only [mul_nonneg (sub_nonneg.mpr bad) k,cubic]
  · by_contra! bad
    have k:=coeff (331767/100000) (by norm_num)
    nlinarith only [mul_nonneg (sub_nonneg.mpr bad) k,cubic]


end
end SevenCycleRobust



namespace SevenCycleRobust
open Finset SevenCycleFourier SevenCycleDual SimpleGraph OMA.S_itp_shannon_capacity_c7
open scoped BigOperators
noncomputable section

private theorem block_choose (m h k : ℕ) : (m.choose h)^k ≤ (m*k).choose (h*k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,Nat.mul_succ,Nat.mul_succ,Nat.add_choose_eq]
    apply (Nat.mul_le_mul_right _ ih).trans
    exact single_le_sum (f:=fun ij : ℕ×ℕ=>(m*k).choose ij.1*m.choose ij.2)
      (fun _ _=>Nat.zero_le _) (show (h*k,h)∈antidiagonal (h*k+h) by simp)

private theorem decimal_block :
    (331767/100000:ℝ)^2000 < (3257/1000:ℝ)^2000*(Nat.choose 2000 5:ℝ)*(231766/100000:ℝ)^5 := by
  have exactInt : (331767:ℕ)^2000 * 1000^2000 * 100000^5 <
      3257^2000 * (2000:ℕ).choose 5 * 231766^5 * 100000^2000 := by decide +kernel
  have h : (331767:ℝ)^2000 * 1000^2000 * 100000^5 <
      3257^2000 * (Nat.choose 2000 5:ℝ) * 231766^5 * 100000^2000 := by exact_mod_cast exactInt
  have divide (a b c d u v w : ℝ) (hu : 0<u) (hv : 0<v) (hw : 0<w)
      (h : a*v*w<b*c*d*u) : a/u<b/v*c*(d/w) := by
    have eq : b/v*c*(d/w)=(b*c*d)/(v*w) := by field_simp
    rw [eq,div_lt_div_iff₀ hu (mul_pos hv hw)]; nlinarith only [h]
  simp only [div_pow]
  exact divide _ _ _ _ _ _ _ (by positivity) (by positivity) (by positivity) h

private theorem block_rate {n k : ℕ} (positive : 0<k) (fits : 2000*k≤n) (C : Finset (Block n))
    (safe : robust (cycleGraph 7) (10*k) C) : (C.card:ℝ)<theta^(n-2000*k)*(3257/1000:ℝ)^(2000*k) := by
  let z:=theta-1
  have zp : 0<z := by dsimp [z]; linarith [theta_interval.1]
  let V : ℝ := (Nat.choose 2000 5:ℝ)*z^5
  have vp : 0<V := mul_pos (by exact_mod_cast Nat.choose_pos (by decide : 5≤2000)) (pow_pos zp _)
  have bound := weighted_erasure_bound (t:=5*k) C (by convert safe using 1 <;> ring_nf)
  have choose : ((Nat.choose 2000 5:ℕ):ℝ)^k ≤ (Nat.choose n (5*k):ℝ) := by
    exact_mod_cast (block_choose 2000 5 k).trans (Nat.choose_le_choose (5*k) fits)
  have vol : V^k ≤ ∑ j∈range (5*k+1),(Nat.choose n j:ℝ)*z^j := by
    rw [show V=(Nat.choose 2000 5:ℝ)*z^5 from rfl,mul_pow,←pow_mul]
    apply (mul_le_mul_of_nonneg_right choose (pow_nonneg zp.le _)).trans
    exact single_le_sum (f:=fun j=>(Nat.choose n j:ℝ)*z^j)
      (fun j _=>mul_nonneg (by positivity) (pow_nonneg zp.le _)) (by simp)
  have zlo : 231766/100000≤z := by dsimp [z]; linarith [theta_decimal_window.1]
  have numerical : theta^2000 < (3257/1000:ℝ)^2000*V := by
    apply (pow_le_pow_left₀ theta_pos.le theta_decimal_window.2.le _).trans_lt
    apply decimal_block.trans_le; dsimp [V]; rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) zlo _) (Nat.cast_nonneg _)) (pow_nonneg (by norm_num) 2000)
  have last := pow_lt_pow_left₀ numerical (pow_nonneg theta_pos.le _) positive.ne'
  rw [mul_pow,←pow_mul,←pow_mul] at last
  have cap : (C.card:ℝ)*V^k ≤ theta^n :=
    (mul_le_mul_of_nonneg_left vol (by positivity : (0:ℝ)≤C.card)).trans bound
  have split : theta^n=theta^(n-2000*k)*theta^(2000*k) := by rw [←pow_add,Nat.sub_add_cancel fits]
  rw [split] at cap
  have result := cap.trans_lt (mul_lt_mul_of_pos_left last (pow_pos theta_pos _))
  rw [←mul_assoc] at result; exact lt_of_mul_lt_mul_right result (pow_nonneg vp.le _)

/-- At any multiple of 2000 coordinates, tolerance of one erased input in
every 200 puts the code rate below 3.257. -/
theorem half_percent_ceiling (k : ℕ) (positive : 0<k) (C : Finset (Block (2000*k)))
    (safe : robust (cycleGraph 7) (10*k) C) : (C.card:ℝ)<(3257/1000:ℝ)^(2000*k) := by
  simpa using block_rate positive le_rfl C safe



end
end SevenCycleRobust

namespace SevenCycleSubmission
open Finset SimpleGraph SevenCycleFourier SevenCycleDual OMA.S_itp_shannon_capacity_c7 SevenCycleRobust

theorem separation_reserve : 3*(3257/1000:ℝ)^2000 ≤ (32588/10000:ℝ)^2000 := by
  have i : 3*(32570:ℕ)^2000 ≤ 32588^2000 := by decide +kernel
  have h : 3*(32570:ℝ)^2000 ≤ 32588^2000 := by exact_mod_cast i
  rw [show (3257/1000:ℝ)=32570/10000 by norm_num, div_pow,div_pow,←mul_div_assoc]
  exact (div_le_div_iff_of_pos_right (by positivity)).mpr h

theorem reserve {n : ℕ} (divides : 2000∣n) (large : 2000≤n) (B : Finset (Fin n → Fin 7))
    (sep : robust (cycleGraph 7) (n/200) B) :
    (3:ℝ)^(n/2000)*B.card≤(32588/10000:ℝ)^n := by
  obtain ⟨k,rfl⟩:=divides
  have hk : 0<k := by omega
  have div200 : 2000*k/200=10*k := by omega
  have div2000 : 2000*k/2000=k := by omega
  rw [div200] at sep
  rw [div2000]
  have upper:=half_percent_ceiling k hk B sep
  have ratio:=pow_le_pow_left₀ (by positivity : (0:ℝ)≤3*(3257/1000:ℝ)^2000) separation_reserve k
  rw [mul_pow,←pow_mul,←pow_mul] at ratio
  exact (mul_le_mul_of_nonneg_left upper.le (by positivity)).trans ratio
end SevenCycleSubmission

end
namespace MatrixWave
open Finset SimpleGraph OMA.S_itp_shannon_capacity_c7 Classical
open scoped BigOperators
private lemma reserve {n : ℕ} (divides : 20000 ∣ n) (large : 20000 ≤ n) :
    2*(4:ℝ)^(n/20000)*(1250/377:ℝ)^n ≤ (3317/1000:ℝ)^n := by
  obtain ⟨k,rfl⟩ := divides
  rw [Nat.mul_div_cancel_left _ (by decide : 0<20000)]
  have kp : 1≤k := by omega
  let r : ℝ := (3317/1000)/(1250/377)
  have block : 8 ≤ r^20000 :=
    (by norm_num [r] : (8:ℝ) ≤ 1+20000*(r-1)).trans
      (one_add_mul_sub_le_pow (by norm_num [r] : -1 ≤ r) 20000)
  have base : 2*(4:ℝ)^k ≤ 8^k := by
    rw [show (8:ℝ)=2*4 by norm_num, mul_pow]
    exact mul_le_mul_of_nonneg_right (by simpa using
      (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) kp)) (by positivity)
  have ratio := base.trans (pow_le_pow_left₀ (by norm_num) block k)
  rw [←pow_mul] at ratio
  dsimp [r] at ratio
  rw [div_pow, le_div_iff₀ (by positivity)] at ratio
  exact ratio

private lemma adaptive_packing (packing : OMA.R_itp_shannon_capacity_c7_R2_H1_R1_H2_R1.H1) {n : ℕ} (dv : 3∣n) (large : 411≤n)
    (B : Finset (Fin n → Fin 7)) (t : (Fin n → Fin 7) → Fin n → Bool)
    (sep : ∀ x∈B, ∀ y∈B, x≠y → ¬(
       (∀ i, let f : Fin 7 := if t x i then 2 else 3
             x i-y i ≠ f ∧ x i-y i ≠ -f) ∧
       (∀ i, let f : Fin 7 := if t y i then 2 else 3
             y i-x i ≠ f ∧ y i-x i ≠ -f) ∧
       (univ.filter (fun i => x i≠y i ∧ ¬(cycleGraph 7).Adj (x i) (y i))).card ≤ n/3)) :
    (B.card:ℝ) ≤ 2*(1250/377:ℝ)^n := by
  obtain ⟨m,rfl⟩ := dv
  rw [Nat.mul_div_cancel_left _ (by decide : 0<3)] at sep
  apply (packing m (by omega) B t sep).trans
  split_ifs
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by norm_num)
  · exact le_rfl
end MatrixWave
namespace MatrixWave
open Finset SimpleGraph OMA.S_itp_shannon_capacity_c7
open scoped BigOperators Topology
open Classical

/-- Delete an entire deficient row. The pivot witnesses a mutual packing,
even when every pivot chooses its own directed relation and price. -/
theorem prune {V L : Type*} [DecidableEq V] [Nonempty L]
    (R : L → V → V → Prop) (refl : ∀ l x, R l x x) (price : L → ℕ) (C : Finset V) :
    ∃ D ⊆ C, (∀ x ∈ D, ∀ l, price l < (D.filter (R l x)).card) ∧
    ∃ B ⊆ C, ∃ label : V → L,
      (∀ x ∈ B, ∀ y ∈ B, x ≠ y → ¬(R (label x) x y ∧ R (label y) y x)) ∧
      C.card ≤ D.card + ∑ x ∈ B, price (label x) := by
  classical
  induction C using Finset.strongInductionOn with
  | _ C ih =>
    by_cases good : ∀ x ∈ C, ∀ l, price l < (C.filter (R l x)).card
    · exact ⟨C,Subset.rfl,good,∅,empty_subset _,fun _ => Classical.ofNonempty,
        fun _ h => False.elim (notMem_empty _ h),by simp⟩
    push Not at good
    obtain ⟨x,hx,l,low⟩ := good
    let row := C.filter (R l x)
    have sub : row ⊆ C := filter_subset _ _
    have here : x ∈ row := mem_filter.mpr ⟨hx,refl l x⟩
    let F := C \ row
    have cut : F ⊂ C := sdiff_ssubset sub ⟨x,here⟩
    obtain ⟨D,dF,ok,B,bF,label,sep,mass⟩ := ih F cut
    have far (y) (hy : y ∈ B) : ¬ R l x y := by
      obtain ⟨inside,outside⟩ := mem_sdiff.mp (bF hy)
      exact fun h => outside (mem_filter.mpr ⟨inside,h⟩)
    have fresh : x ∉ B := fun hxB => far x hxB (refl l x)
    let assign := fun z => if z = x then l else label z
    have same {z} (hz : z ∈ B) : assign z = label z := by
      have ne : z ≠ x := fun eq => fresh (eq ▸ hz)
      simp [assign, ne]
    have atx : assign x = l := by simp [assign]
    refine ⟨D,dF.trans sdiff_subset,ok,insert x B,
      insert_subset hx (bF.trans sdiff_subset),assign,?_,?_⟩
    · intro u hu v hv ne h
      rcases mem_insert.mp hu with eu | huB
      · subst u
        have hvB := (mem_insert.mp hv).resolve_left (Ne.symm ne)
        exact far _ hvB (atx ▸ h.1)
      · rcases mem_insert.mp hv with ev | hvB
        · subst v; exact far _ huB (atx ▸ h.2)
        · exact sep _ huB _ hvB ne ⟨same huB ▸ h.1,same hvB ▸ h.2⟩
    · rw [sum_insert fresh,atx,show (∑ z ∈ B,price (assign z))=∑ z ∈ B,price (label z)
          from sum_congr rfl (fun z hz => congrArg price (same hz))]
      have split := card_sdiff_add_card_eq_card sub
      change F.card + row.card = C.card at split
      change row.card ≤ price l at low
      omega

abbrev W (n : ℕ) := Fin n → Fin 7
abbrev L (n : ℕ) := Fin n × Fin n × Option (Fin n → Bool)
def dist {n} (x y : W n) : ℕ :=
  (univ.filter (fun i => x i ≠ y i ∧ ¬(cycleGraph 7).Adj (x i) (y i))).card
def ok {n} (t : Fin n → Bool) (x y : W n) : Prop :=
  ∀ i, let f : Fin 7 := if t i then 2 else 3
       x i-y i ≠ f ∧ x i-y i ≠ -f
def R {n} (l : L n) (x y : W n) : Prop :=
  x l.1=y l.1 ∧ x l.2.1=y l.2.1 ∧
  match l.2.2 with
  | none => dist x y ≤ n/200
  | some t => ok t x y ∧ dist x y ≤ n/3
def price {n} (l : L n) : ℕ :=
  if l.2.2.isSome then 2^(n/20000) else 2^(n/2000)
def internal {n} (C : Finset (W n)) : Prop :=
  ∀ x ∈ C, ∀ l : L n, price l < (C.filter (R l x)).card

private theorem dist_sym {n} (x y : W n) : dist x y = dist y x := by
  unfold dist
  congr 1
  ext i
  simp only [mem_filter, mem_univ,true_and]
  rw [ne_comm,adj_comm]

abbrev Color (n : ℕ) := Bool × Fin n × Fin n × Fin 7 × Fin 7
private def color {n} (label : W n → L n) (x : W n) : Color n :=
  ((label x).2.2.isSome,(label x).1,(label x).2.1,x (label x).1,x (label x).2.1)

set_option maxHeartbeats 800000 in
open OMA.R_itp_shannon_capacity_c7_R2_H1_R1_H2_R1 in
private theorem bucket_bound {n} (div2 : 2000 ∣ n) (div20 : 20000 ∣ n) (div3 : 3 ∣ n)
    (large : 20000 ≤ n) (B : Finset (W n)) (label : W n → L n)
    (sep : ∀ x ∈ B, ∀ y ∈ B, x≠y → ¬(R (label x) x y ∧ R (label y) y x))
    (c : Color n) :
    ((∑ x ∈ B.filter (fun x => color label x = c), price (label x) : ℕ) : ℝ)
       ≤ (3317/1000:ℝ)^n := by
  classical
  obtain ⟨kind,i,j,a,b⟩ := c
  let S := B.filter (fun x => color label x = (kind,i,j,a,b))
  have info {x} (hx : x ∈ S) :
      (label x).2.2.isSome=kind ∧ (label x).1=i ∧ (label x).2.1=j ∧
      x i=a ∧ x j=b := by
    have h := (mem_filter.mp hx).2
    simp only [color,Prod.mk.injEq] at h
    exact ⟨h.1,h.2.1,h.2.2.1,h.2.1 ▸ h.2.2.2.1,h.2.2.1 ▸ h.2.2.2.2⟩
  have frozen {x y} (hx : x∈S) (hy : y∈S) :
      x (label x).1=y (label x).1 ∧ x (label x).2.1=y (label x).2.1 := by
    obtain ⟨_,e,f,u,v⟩ := info hx
    obtain ⟨_,_,_,s,t⟩ := info hy
    rw [e,f]; exact ⟨u.trans s.symm,v.trans t.symm⟩
  have sum_eq : (∑ x ∈ S, price (label x)) =
      S.card * (if kind then 2^(n/20000) else 2^(n/2000)) := by
    calc
      _ = ∑ _x ∈ S, (if kind then 2^(n/20000) else 2^(n/2000)) :=
        sum_congr rfl (fun x hx => by rw [price,(info hx).1])
      _ = _ := by simp
  change ((∑ x ∈ S, price (label x) : ℕ) : ℝ) ≤ _
  rw [sum_eq]
  by_cases hk : kind = false
  ·
    have no {x} (hx : x ∈ S) : (label x).2.2=none := by
      have e := (info hx).1
      cases h : (label x).2.2 with
      | none => rfl
      | some z => simp [h,hk] at e
    have separate (x) (hx : x∈S) (y) (hy : y∈S) (ne : x≠y) : n/200 < dist x y := by
      by_contra! near
      apply sep _ (mem_filter.mp hx).1 _ (mem_filter.mp hy).1 ne
      exact ⟨⟨(frozen hx hy).1,(frozen hx hy).2,by simpa [no hx] using near⟩,
             ⟨(frozen hy hx).1,(frozen hy hx).2,by simpa [no hy,dist_sym y x] using near⟩⟩
    have h := SevenCycleSubmission.reserve div2 (by omega) S (by
      intro x hx y hy ne
      simpa [dist,SevenCycleRobust.separating] using separate x hx y hy ne)
    simp only [hk,Bool.false_eq_true,↓reduceIte,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    calc
      _ ≤ (3:ℝ)^(n/2000)*S.card := by rw [mul_comm]; gcongr; norm_num
      _ ≤ (32588/10000:ℝ)^n := h
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  · have hK : kind=true := Bool.eq_true_of_not_eq_false hk
    let t := fun x => (label x).2.2.getD (fun _ => false)
    have yes {x} (hx : x ∈ S) : (label x).2.2=some (t x) := by
      have e := (info hx).1
      cases h : (label x).2.2 with
      | none => simp [h,hK] at e
      | some z => simp [t,h]
    have cap := adaptive_packing typedPacking div3 (by omega) S t (by
      intro x hx y hy ne common
      apply sep _ (mem_filter.mp hx).1 _ (mem_filter.mp hy).1 ne
      exact ⟨⟨(frozen hx hy).1,(frozen hx hy).2,by
                simpa [yes hx] using (show ok (t x) x y ∧ dist x y ≤ n/3 from ⟨common.1,common.2.2⟩)⟩,
             ⟨(frozen hy hx).1,(frozen hy hx).2,by
                simpa [yes hy,dist_sym y x] using
                  (show ok (t y) y x ∧ dist x y ≤ n/3 from ⟨common.2.1,common.2.2⟩)⟩⟩)
    simp only [hK,↓reduceIte,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    calc
      _ ≤ (2*(1250/377:ℝ)^n)*4^(n/20000) := by gcongr; norm_num
      _ = 2*(4:ℝ)^(n/20000)*(1250/377:ℝ)^n := by ring
      _ ≤ _ := reserve div20 large

/-- Quantitative extraction from ANY set of words, without exceptions. -/
theorem frozen_core {n} (div2 : 2000 ∣ n) (div20 : 20000 ∣ n) (div3 : 3 ∣ n)
    (large : 20000≤n) (C : Finset (W n)) :
    ∃ D ⊆ C, internal D ∧ (C.card:ℝ) ≤ D.card + 98*(n:ℝ)^2*(3317/1000:ℝ)^n := by
  classical
  let : NeZero n := ⟨by omega⟩
  have refl (l : L n) (x : W n) : R l x x := by
    refine ⟨rfl,rfl,?_⟩
    cases l.2.2 with
    | none => simp [dist]
    | some t =>
      refine ⟨?_,by simp [dist]⟩
      intro i; cases t i <;> simp
  obtain ⟨D,sub,good,B,_,label,sep,size⟩ := prune R refl price C
  refine ⟨D,sub,good,?_⟩
  have split : (∑ c : Color n, ∑ x ∈ B.filter (fun x => color label x=c),price (label x))
      = ∑ x ∈ B,price (label x) := by
    simp_rw [sum_filter]
    rw [sum_comm]
    simp
  have control := Finset.sum_le_sum (s:=univ) (fun c _ => bucket_bound div2 div20 div3 large B label sep c)
  have realSplit := congrArg (Nat.cast : ℕ → ℝ) split
  push_cast at realSplit control
  rw [realSplit] at control
  have colors : Fintype.card (Color n) = 98*n^2 := by simp [Color]; ring
  have bound : (∑ x ∈ B,(price (label x):ℝ)) ≤ 98*(n:ℝ)^2*(3317/1000:ℝ)^n := by
    simpa [sum_const,colors,nsmul_eq_mul] using control
  have sz : (C.card:ℝ) ≤ D.card + ∑ x ∈ B,(price (label x):ℝ) := by exact_mod_cast size
  exact sz.trans (add_le_add le_rfl bound)
end MatrixWave

namespace SiteProgress
open MatrixWave
def Separated (k : ℕ) {n} (C : Finset (W n)) : Prop :=
  ∀ x∈C, ∀ y∈C, x≠y → k ≤ dist x y
end SiteProgress
namespace Growing
open Finset SimpleGraph Classical MatrixWave SiteProgress OMA.S_itp_shannon_capacity_c7
open scoped BigOperators Topology
def ham {A : Type*} [DecidableEq A] {h : ℕ} (x y : Fin h → A) : ℕ :=
  (univ.filter fun i => x i ≠ y i).card

/-- A greedy packing of block labels. The tilted bound works for every positive t≤1. -/
theorem outer_packing {A : Type*} [Fintype A] [DecidableEq A] (h k : ℕ)
    {t : ℝ} (ht : 0<t) (ht1 : t≤1) :
    ∃ B : Finset (Fin h → A), (∀ x∈B, ∀ y∈B, x≠y → k ≤ ham x y) ∧
      (Fintype.card A:ℝ)^h ≤ (t⁻¹)^k*(1+(Fintype.card A:ℝ)*t)^h*B.card := by
  classical
  let near (x y : Fin h → A) := ham x y ≤ k
  let cap := (t⁻¹)^k*(1+(Fintype.card A:ℝ)*t)^h
  have degree (x : Fin h → A) : (((univ.filter (near x)).card:ℕ):ℝ) ≤ cap := by
    let weight (i : Fin h) (a : A) := if x i ≠ a then t else 1
    have wt (y : Fin h → A) : (∏ i,weight i (y i)) = t^(ham x y) := by
      simp [weight,prod_ite,ham]
    have row (i : Fin h) : ∑ a,weight i a ≤ 1+(Fintype.card A:ℝ)*t := calc
      _ ≤ ∑ a : A, ((if a=x i then (1:ℝ) else 0)+t) := by
        apply sum_le_sum; intro a _
        by_cases eq : a=x i
        · subst a; simp [weight,ht.le]
        · simp [weight,eq,Ne.symm eq]
      _ = _ := by simp [sum_add_distrib]
    have summed : ((univ.filter (near x)).card:ℝ)*t^k ≤ (1+(Fintype.card A:ℝ)*t)^h := calc
      _ = ∑ y ∈ univ.filter (near x), t^k := by simp
      _ ≤ ∑ y ∈ univ.filter (near x), ∏ i,weight i (y i) := by
        apply sum_le_sum; intro y hy; rw [wt]
        exact pow_le_pow_of_le_one ht.le ht1 (mem_filter.mp hy).2
      _ ≤ ∑ y : Fin h → A, ∏ i,weight i (y i) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun y _ _ => by rw [wt]; positivity)
      _ = ∏ i,∑ a,weight i a := (Fintype.prod_sum weight).symm
      _ ≤ ∏ _ : Fin h, (1+(Fintype.card A:ℝ)*t) := by
        apply prod_le_prod _ (fun i _ => row i)
        intro i _; apply sum_nonneg; intro a _; dsimp [weight]; split <;> positivity
      _ = _ := by simp
    dsimp [cap]
    rw [inv_pow,←div_eq_inv_mul]
    exact (le_div_iff₀ (pow_pos ht _)).mpr summed
  obtain ⟨B,_,separated,mass⟩ := OMA.R_itp_shannon_capacity_c7_R2_H1_R1.greedy_packing
    univ near (fun x => by simp [near,ham]) (fun {x y} => by simpa [near,ham,ne_comm])
    ⌊cap⌋₊ univ (subset_refl _) (fun x _ => Nat.le_floor (degree x))
  refine ⟨B,fun x hx y hy ne => Nat.le_of_lt (Nat.lt_of_not_ge (separated x hx y hy ne)),?_⟩
  have mr : ((Fintype.card A:ℝ)^h) ≤ (⌊cap⌋₊:ℝ)*B.card := by
    have nat : (Fintype.card A)^h ≤ ⌊cap⌋₊*B.card := by simpa using mass
    exact_mod_cast nat
  exact mr.trans (mul_le_mul_of_nonneg_right (Nat.floor_le (by dsimp [cap]; positivity)) (Nat.cast_nonneg _))

set_option maxRecDepth 2500 in
/-- A changing seed label contributes at least one far coordinate; balanced blocks retain
exact multiplicities under an arbitrary packing of messages. -/
theorem concatenate {m l h n k : ℕ} (len : n=h*m) (C : Finset (W m))
    (ind : (strongPow (cycleGraph 7) m).IsIndepSet (C:Set _))
    (bal : ∀ x∈C, ∀ s, (univ.filter fun i => x i=s).card=l)
    {t : ℝ} (ht : 0<t) (ht1 : t≤1) :
    ∃ P : Finset (W n), (strongPow (cycleGraph 7) n).IsIndepSet (P:Set _) ∧
      Separated k P ∧ (∀ x∈P, ∀ s, (univ.filter (fun i => x i=s)).card=h*l) ∧
      (C.card:ℝ)^h ≤ (t⁻¹)^k*(1+(C.card:ℝ)*t)^h*P.card := by
  classical
  obtain ⟨B,hB,count⟩ := outer_packing (A:=C) h k ht ht1
  let e : Fin n ≃ Fin h × Fin m := Fintype.equivOfCardEq (by simp [len])
  let g (z : Fin h → C) (i : Fin n) := (z (e i).1).val (e i).2
  have inject : Function.Injective g := by
    intro z z' eq; funext p; apply Subtype.ext; funext j
    simpa [g] using congrFun eq (e.symm (p,j))
  have far (x y : C) (ne : x ≠ y) : 1 ≤ MatrixWave.dist x.val y.val := by
    have xy : x.val≠y.val := fun eq => ne (Subtype.ext eq)
    by_contra! bad
    have empty := card_eq_zero.mp (by change MatrixWave.dist x.val y.val = 0; omega)
    apply ind x.property y.property xy
    refine ⟨xy,fun i => ?_⟩
    by_cases same : x.val i=y.val i
    · exact Or.inl same
    · apply Or.inr; by_contra na
      have hi : i∈(univ.filter fun j => x.val j≠y.val j ∧ ¬(cycleGraph 7).Adj (x.val j) (y.val j)) :=
        mem_filter.mpr ⟨mem_univ _,same,na⟩
      rw [empty] at hi; exact notMem_empty _ hi
  have bound (x y : Fin h → C) : ham x y ≤ MatrixWave.dist (g x) (g y) := by
    let cnt (p : Fin h × Fin m) : ℕ := if (x p.1).val p.2 ≠ (y p.1).val p.2 ∧
      ¬(cycleGraph 7).Adj ((x p.1).val p.2) ((y p.1).val p.2) then 1 else 0
    have eq : MatrixWave.dist (g x) (g y) = ∑ b, MatrixWave.dist (x b).val (y b).val := by
      unfold MatrixWave.dist; simp only [card_eq_sum_ones,sum_filter]
      change (∑ i,cnt (e i)) = _
      rw [Equiv.sum_comp,Fintype.sum_prod_type]
    rw [eq,ham,card_eq_sum_ones,sum_filter]
    apply sum_le_sum; intro b _; split_ifs with ne
    · exact far _ _ ne
    · exact Nat.zero_le _
  refine ⟨B.image g,?_,?_,?_,?_⟩
  · rintro _ hx _ hy xy adj
    obtain ⟨x,_,rfl⟩ := mem_image.mp hx
    obtain ⟨y,_,rfl⟩ := mem_image.mp hy
    obtain ⟨p,hp⟩ : ∃ p, x p ≠ y p := by
      by_contra! same; exact xy (congrArg g (funext same))
    have pos := far (x p) (y p) hp
    have empty : (univ.filter fun j => (x p).val j≠(y p).val j ∧
      ¬(cycleGraph 7).Adj ((x p).val j) ((y p).val j))=∅ := by
      apply filter_eq_empty_iff.mpr; intro j _ hf
      have close := adj.2 (e.symm (p,j))
      simp [g] at close
      exact close.elim hf.1 hf.2
    simp [MatrixWave.dist,empty] at pos
  · intro _ hx _ hy xy
    obtain ⟨x,mx,rfl⟩ := mem_image.mp hx
    obtain ⟨y,my,rfl⟩ := mem_image.mp hy
    exact (hB _ mx _ my (fun eq => xy (congrArg g eq))).trans (bound x y)
  · intro _ hx s
    obtain ⟨x,_,rfl⟩ := mem_image.mp hx
    let f (p : Fin h × Fin m) : ℕ := if (x p.1).val p.2=s then 1 else 0
    have row (b : Fin h) : ∑ j : Fin m,f (b,j)=l := by
      have rowb := bal _ (x b).property s
      rw [card_eq_sum_ones,sum_filter] at rowb
      exact rowb
    rw [card_eq_sum_ones,sum_filter]
    change (∑ i,f (e i)) = _
    rw [Equiv.sum_comp,Fintype.sum_prod_type]; simp [row]
  · simpa [card_image_of_injective B inject] using count
end Growing

open Finset SimpleGraph Classical MatrixWave SiteProgress OMA.S_itp_shannon_capacity_c7 in
theorem OMA.solution : OMA.R_itp_shannon_capacity_c7_R2_H1_R1_H2_R1_H2_R1.H1 := by
  intro m l n h k len dv20 dv3 big t ht ht1 C ind bal
  obtain ⟨P,pi,psep,pbal,size⟩ := Growing.concatenate (k:=k) len C ind bal ht ht1
  obtain ⟨D,sub,good,loss⟩ := frozen_core (dvd_trans (by decide : 2000∣20000) dv20) dv20 dv3 big P
  refine ⟨D,fun x hx y hy ne => pi (sub hx) (sub hy) ne,fun x hx => pbal x (sub hx),
    fun x hx y hy ne => psep x (sub hx) y (sub hy) ne,?_,?_⟩
  · intro x hx i j t
    cases t with
    | none =>
      refine lt_of_lt_of_le (good x hx (i,j,none)) (card_le_card ?_)
      intro y hy
      simpa only [Finset.mem_filter, MatrixWave.R, MatrixWave.ok, MatrixWave.dist] using hy
    | some p =>
      refine lt_of_lt_of_le (good x hx (i,j,some p)) (card_le_card ?_)
      intro y hy
      simpa only [Finset.mem_filter, MatrixWave.R, MatrixWave.ok, MatrixWave.dist] using hy
  · exact size.trans (mul_le_mul_of_nonneg_left loss (by positivity))
