import OMAReductions.R_itp_shannon_capacity_c7_R2_H1_R1_H2_R1
import Mathlib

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

-- In each single-tag block the letter projection identifies both tags.
-- Only the first seven Gram rows are nonzero in those two modes.
private def pureVec (first : Bool) : Fin 7 → Fin 7 → ℤ :=
  if first then ![
    ![69250, 25623, -29480, -30750, -30750, -29480, 25623],
    ![0, 4139024371, 2529758790, -1253582750, -1341530250, -1374071460, -2698028129],
    ![0, 0, 142269558972660, 97667145620583, -127192720631330, -129022785858670, 16433864470317],
    ![0, 0, 0, 4824942720504322941, 3869367095819649270, -3866946145189996890, -4822649418477731841],
    ![0, 0, 0, 0, 155513538973601876970, 144437247835100017413, 19732406110241553813],
    ![0, 0, 0, 0, 0, 4931684028511602792391, 4064681028309887743901],
    ![0, 0, 0, 0, 0, 0, 50155604114302348820964]]
  else ![
    ![69250, 24033, -30750, -27891, -27891, -30750, 24033],
    ![0, 4217977411, 2403300000, -1459133097, -1261147347, -1192437000, -2707022589],
    ![0, 0, 151095482200000, 99770559088764, -138173932118049, -133854112281951, 21315740911236],
    ![0, 0, 0, 5304789891075018064, 4250397421624776276, -4251368704907376276, -5299088366265218064],
    ![0, 0, 0, 0, 400132909892683377952, 126322972267731118572, -194487615790608019596],
    ![0, 0, 0, 0, 0, 23051037909908780842267, 14159699765317601583429],
    ![0, 0, 0, 0, 0, 0, 826858384052569139851474]]

private def mixedVec : Fin 14 → Fin 14 → ℤ :=
  ![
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

private def vec (k : Fin 3) (j x : Fin 14) : ℤ :=
  if k = 2 then mixedVec j x
  else if h : j.val < 7 then pureVec (k = 0) ⟨j.val, h⟩ (letter x)
  else 0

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

theorem OMA.solution : OMA.R_itp_shannon_capacity_c7_R2_H1_R1_H2_R1.H1 := by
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
