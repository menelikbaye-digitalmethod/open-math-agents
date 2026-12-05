import OMAReductions.R_itp_shannon_capacity_c7_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @Acelogic
-- Four tagged Gram factorizations serve all prescribed radii. Each
-- constant tensor feature certifies the reciprocal packing base.
namespace AdaptivePacking13
open Finset
open scoped BigOperators

-- Integer circulants and their positive Gram decompositions. The mixed
-- block vanishes at both forbidden distances. All entries are scaled by 100000000.
def letter (x : Fin 14) : Fin 7 := ⟨x.val % 7, Nat.mod_lt _ (by decide)⟩
def tag (x : Fin 14) : Bool := decide (7 ≤ x.val)
def label (t : Bool) (a : Fin 7) : Fin 14 :=
  ⟨if t then 7+a.val else a.val, by cases t <;> simp <;> omega⟩

def entry (k : Fin 4) (x y : Fin 14) : ℤ :=
  let z := letter x - letter y
  if k=0 then if tag x ≠ tag y then ![99885200, 55431400, 0, 0, 0, 0, 55431400] z else if tag x then ![100000000, 55439800, 0, 223800, 223800, 0, 55439800] z else ![100000000, 55643500, 214500, 0, 0, 214500, 55643500] z
  else if k=1 then if tag x ≠ tag y then ![99938300, 55460800, 0, 0, 0, 0, 55460800] z else if tag x then ![100000000, 55465300, 0, 120300, 120300, 0, 55465300] z else ![100000000, 55574800, 115300, 0, 0, 115300, 55574800] z
  else if k=2 then if tag x ≠ tag y then ![98565001, 54699449, 0, 0, 0, 0, 54699449] z else if tag x then ![100000000, 54804879, 0, 2797320, 2797320, 0, 54804879] z else ![100000000, 57350886, 2680730, 0, 0, 2680730, 57350886] z
  else if tag x ≠ tag y then ![99952600, 55468700, 0, 0, 0, 0, 55468700] z else if tag x then ![100000000, 55472200, 0, 92300, 92300, 0, 55472200] z else ![100000000, 55556200, 88500, 0, 0, 88500, 55556200] z

def peak (k : Fin 4) : ℤ := if k=0 then 30158400
  else if k=1 then 30150500
  else if k=2 then 30356200
  else 30148300

def denom (k : Fin 4) : ℤ := if k=0 then 147531658940581769728135201869115103233648339077209734214131979339848384639318337391893004879182992461622268802925839376499028735849276631108919540471039965061480787689971231651567329641060813865652311460941392253245306339289574834776855693138648
  else if k=1 then 187106854743013688950139862898870407999143831342445373520596465385971709115280172542007666095905508463582671027272602537777754142454405273845609198722541104757459473419469659852696624277505109797688234867996872743575069390441356534385367905234749766906248619023891591104
  else if k=2 then 32475409129952113017089966461245201529374131121858442745690703323332791730429305642851421759510427163711294631757508509548999646445990175160009882330120816492599251803680072748793976221613449322330103068308326077505440240300158457488331800535202827353516590671724995781743747420279801971375086591669454725004020743579975606993499973700243488869498001043111011864476613661754100452960800
  else 1843302374079166042013366313637152207371669291158740961302663138779519644558373508749596287247010541640160269140627058873708232190081896557986876897519930718631321254742147024227551321371962316465821246956553057629777107080170333078947053004931035128364218337622836661384534

def wt (k : Fin 4) (j : Fin 14) : ℤ :=
  let num : Fin 14 → ℤ := if k=0 then ![25, 5, 10, 1, 1, 10, 1760, 10, 10, 1, 1, 5, 183733992372851335, 10171513817761049905600]
  else if k=1 then ![20, 5, 25, 4, 1, 25, 12100, 100, 20, 20, 25, 5, 1427932854574203860, 5733150411115428497900]
  else if k=2 then ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3585673796848893980683669, 19434722504522802755764979926936115]
  else ![100, 25, 5, 20, 25, 5, 20, 25, 5, 10, 10, 10, 93074546421638234, 16931376888653054423408]
  let den : Fin 14 → ℤ := if k=0 then ![174604, 14765767088478084, 251054199751882852571187123, 30458760452519197966065831647931736, 1257838049804137275542875266078254843641704, 1482129097126536322009162554926080211040366524157, 834174588038718627090238719, 4767479929937258380750530081, 4055340737535591325712394242852096187916580299502594159, 10717189177931737967023381189254786799089157496195462111523, 163333937182006942871231355387291155317846956049051130468088, 2319488719348550475712618533657493606724037096663354861266302824, 55015895712759119166197406102228697733469221288820891, 21216758110130640689]
  else if k=1 then ![139699, 14782101673071306, 1747697076266077561376504574, 33961097884298924593043120764091055141, 43526561208405093909933885593815920467629368936, 462615410120091482870584926749417117796290527903572056, 590048827663634298607312111257, 11924269047417063361341489359931, 1885641202884024418148772415867140144557411317044554013772503, 308749085247216543108041174768545517714635444590007021017627483, 191684059914145642346030945992711285837849614611480619844841924928, 60268826345420634018714265032192376157304166403274926889375985956288, 371834126572141676232351959036297873607916824444316289, 16354146690016211423]
  else if k=2 then ![69643800, 71760027954482334973800, 36736476576569042549402186162992261540, 2698669744781975055683613313969130161783976439401760, 77450627476203010480413703389830997427498242049670065910293002720, 437760292686316455293980950343101731176002730339721908700741441934366553180, 3238545819192124734616368749569675621879856152, 241649797910604030880627987189896314145455071923880, 31391489171346788504837247247510166324310340211389962203922587609309997339637616813479200, 72123572953963651849306256877568197715329377439329329145806418138575217653999961938715695200, 250654675114746670396920065843227848849730879014874812479473306114585409146937938711587811235183520, 25773230074913827826308475652495686166064169310438480554112047917455122973444355320285908258087795665632, 914699355781928608397921840318721291233823796807619380134115404657019127231641075296, 121288555008112102095451692154464]
  else ![698517, 912750139597734, 38863572329991923951212386, 1529704635436086477527144047333059690759, 852556431543260784116008244027947718811732454494, 59595905278391603708779604381043299105239696312211418, 9034946122810766304606034345043, 24378940207996461454289791009402807, 2996253777911622203177281249889730035304115587473385479266271093, 6780564579251988849671199144216609292433453245034137952324520134649, 680761002040080131305161343110794423132733446273164281824539380604593, 97652733603925509005367529282956979211368494596294761222171402819471747, 163743123256637843517865446175947749806297385696609592483, 51995258075257995051]
  (denom k / den j) * num j

def vec (k : Fin 4) : Fin 14 → Fin 14 → ℤ :=
  if k=0 then ![![698416, 254851, -299439, -301584, -301584, -299439, 254851, 697268, 252730, -301584, -301584, -301584, -301584, 252730], ![0, 422835876855, 254304344605, -132274004640, -133772106960, -134318762355, -274082020825, -1188771388, 422574634258, 253369659664, -133772106960, -133772106960, -133772106960, -275039584174], ![0, 0, 29686955801763130, 20250006505612680, -26515636566943365, -26579451971180235, 3695636129602070, -136449920170774, -237244294674548, 29580167400484738, 20179736090486334, -26697033158114160, -26697033158114160, 3688467100203650], ![0, 0, 0, 1025998106909642447200, 827021865231994554535, -814945495458279702390, -1021554365249124175265, 215005898324926204, -3753246041857390606, -7732068153717291486, 1022280673507093632764, 825068888301894514522, -820520633527958249760, -1025374918082382432758], ![0, 0, 0, 0, 612982636777375895041035, 1078705400601632464916210, 587144136143707784915635, -519921297805115110513556, -517273133793114884200246, -517733664774667797089766, -519652275951044488273556, 93092210181374469696722, 560022561143213531520800, 67376918181508453645282], ![0, 0, 0, 0, 0, 60447433915849175876104255, 54331738020333666111687065, -26038380137076419238289606, -26495061336607517818310234, -25526682830643572476940712, -26604064079203617297853606, -25865702807782364310482234, 34120815469003740731055712, 28206959064577916765901200], ![0, 0, 0, 0, 0, 0, 47378751442815, -10043657933329, -11381402059951, -10536949697329, -10536949697329, -11381402059951, -10043657933329, 35771427944183], ![0, 0, 0, 0, 0, 0, 0, 2012497072951148, 17768673214715, -1294681254973768, 745824856854899, 745824856854899, -1294681254973768, 17768673214715], ![0, 0, 0, 0, 0, 0, 0, 0, 58693170186798941807094231691, 851654651763556458505309260, -37953544263714395884517567021, 21561130770982998469346736743, 22086595789732451886016058988, -37766057417206352947906927781], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 7303874807799841676509056438120, 3198943040751349090652389000728, -5113818600295966117322238165743, -607378454778246401849326818553, 4806848841733352607252891769608], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 21468136272992877854001063415104, 18659365749826465822722422742001, -9065036719812453844151370883124, -14065415520099490130245983519101], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 864346560820555110331388149530073, 897315375310038098559405957762916, 222924814384019253088989359649091], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 21216758110130640689, 17510001367296249391], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]]
  else if k=1 then ![![698495, 254243, -300352, -301505, -301505, -300352, 254243, 697878, 253103, -301505, -301505, -301505, -301505, 253103], ![0, 423255761976, 253949857821, -133138834525, -133944199260, -134237341439, -274433873289, -639416369, 423114627581, 253446715700, -133944199260, -133944199260, -133944199260, -274949401004], ![0, 0, 49550099016447963, 33713659140772405, -44433915901564964, -44491113114117001, 6144503476098113, -122612251820567, -212893040642181, 49454076275406140, 33650423346577396, -44596587199417740, -44596587199417740, 6137819999604164], ![0, 0, 0, 17134727557772220595175, 13778129838625374094484, -13670320088920214486825, -17093868336344333974409, 1834671850832492486, -33790400167164826929, -69429508464183605846, 17101294796031074750714, 13760514574735933999629, -13720366740578237863875, -17128157524450060118579], ![0, 0, 0, 0, 84675135260927408218808864, 145661625659366853118990275, 77759301605308432067442061, -70173288047775800135237219, -69952369235734883267657084, -70025972220869536556210416, -70128663470125909690964356, 14503965851569794734966259, 75591717948175976458831200, 7609164715143947549462016], ![0, 0, 0, 0, 0, 21853660283838307355826374491, 19597074025459357716422881973, -9406067337372629108895347419, -9508501794591486119174984060, -9299936461761847922702303248, -9532517913703255488393738852, -9367490542899778564486829749, 12381131323435387006694166752, 10169984617680179043033551264], ![0, 0, 0, 0, 0, 0, 496481798254779, -108187691329844, -116675147202479, -111391251690203, -111391251690203, -116675147202479, -108187691329844, 378296744442220], ![0, 0, 0, 0, 0, 0, 0, 24017535163087489, 663974922141856, -14566527723707522, 9276653442217987, 9276653442217987, -14566527723707522, 663974922141856], ![0, 0, 0, 0, 0, 0, 0, 0, 21348190096774470114802536340755, 948846301895414558651234632608, -13185613224269179173430993413190, 8023810555452349194094881544473, 8610154050202703164597060322425, -12973813129832127890507634093222], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 216938122515968627431067480260599, 99600581243526943669394405516210, -133887119111378840564105863036116, 170690511210585485097203447965, 148025194106636638394190297866889], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3534354546652554248132804495033088, 3032842105478065984726150476544393, -1296581126422732461532962163377816, -2066643498958106016539106446148343], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 113681910043994196045124788877618715, 111177808248855903105233210477837112, 23304700923451618421992412832611227], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16354146690016211423, 13272962751143426028], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]]
  else if k=2 then ![![69643800, 26994686, -27675470, -30356200, -30356200, -27675470, 26994686, 68208801, 24343249, -30356200, -30356200, -30356200, -30356200, 24343249], ![0, 2060772903100702, 1313551567699610, -553984405216400, -647332517203400, -683515249503790, -1328068984912298, -72959400362643, 2046590866054493, 1257406225929700, -647332517203400, -647332517203400, -647332517203400, -1385629742267407], ![0, 0, 35653105222117599872540, 25833973361020350944336, -28736776138484092322770, -29718866825786692450230, 4823363919132108781364, -1973677090901278375296, -3550177791465076015305, 34135804123570700848906, 24862607146120730697599, -31498964010748664759000, -31498964010748664759000, 4823356843597342202901], ![0, 0, 0, 302769672147136338650356126176, 258254143120111652222636010290, -214955120211996039768313486380, -287313691682739607905893725526, 1775606399277144191601299039, -12918434013378439001283227205, -28400776066090031921190979089, 289644387572874681126648479419, 251934629384429717906076511615, -235616673312784113651525546000, -301575510488535840788693613109], ![0, 0, 0, 0, 511614171438970891951363043440994690, 921769534885085217151951996244057508, 511487564545211512842058079426818858, -453768058578655910164516622216323777, -427583067637153126038127454849107485, -427617900350496995324854137440752833, -453746599535156886135892519632641645, 58831510949501290711015811137178383, 481431777471545031161520120701898912, 58714969892912386599793562315777987], ![0, 0, 0, 0, 0, 855645361533023384037153994849469743022, 770898728041127392787424653408102887962, -344655268005254373070192846335472678393, -452001667111494735336984080072839632190, -239908205107410217179319122362408399647, -475317579094071772642811574070232992780, -306975353870040041960089564746175277493, 442962305868492481157134211060600232198, 402633338210360442382579626636950817168], ![0, 0, 0, 0, 0, 0, 1009836321941085543940984, 22214194608757791818187, -426777633544503220826573, -148946481685955055035897, -148946481685955055035897, -426777633544503220826573, 22214194608757791818187, 502772001916389627233679], ![0, 0, 0, 0, 0, 0, 0, 239296005362641357708723195, 103626628015829718230652955, 62534437501613350673363163, 75719246852152271925732607, 75719246852152271925732607, 62534437501613350673363163, 103626628015829718230652955], ![0, 0, 0, 0, 0, 0, 0, 0, 2458395385714564697411494407826474105444117200, 967905509143642331606997427746507478395692632, 376109317329581970401808846152152279530903245, 542827532954550430294271877084750724480708296, 615024502928411420027438584151300162286361315, 223294945399299986833010953596168644576490872], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 117350648106590054081921711043781743520429017464, 43898221087427514250615614307591001475222454255, 15729670728261810360290714602839182424933692802, 24482964451386249795155725899240585663102076865, 25370724945902028813525213541689009484528254334], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 213594623599416379521163814005191742679958788473518, 73712050790605902012709136512259315412148986212637, 23540784583890839477819869999696903692978092535082, 28626185410869214706820564165794839271242058675283], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 67873627495081952948920321996748358442845450101793801, 22830895833873182768431906791391911692352229691070216, 4420696413797090646199691946029135174247315948432503], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6738253056006227894191760675248, 2127972782729924214732181227867], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]]
  else ![![698517, 254079, -300598, -301483, -301483, -300598, 254079, 698043, 253204, -301483, -301483, -301483, -301483, 253204], ![0, 47041095672, 28206015565, -14819146001, -14887833506, -14912817941, -30503216823, -54529881, 47029009235, 28163088625, -14887833506, -14887833506, -14887833506, -30547202203], ![0, 0, 16523242826218635, 11234625096605449, -14833026403677470, -14847662426458835, 2046808047497311, -31409630824447, -54481622055315, 16498630263601127, 11218426461667474, -14874657773347190, -14874657773347190, 2045080056552211], ![0, 0, 0, 51432755513772814302913, 41329921284569669811850, -41082462602700448122035, -51336811783265362425083, 4175638182377426261, -77959064519815142235, -159930634338745326826, 51355625457711022630228, 41289284536207660462510, -41197767405712963467695, -51415807744692231987608], ![0, 0, 0, 0, 66304550322213299993970552, 112091842585296274723376803, 58921276644959344937275433, -53948188324755100984040852, -53766445376173488486298771, -53875752893778515354752284, -53872322951517539038933265, 12357565836487877013491780, 58232083419399374245616723, 5013343375412414487727513], ![0, 0, 0, 0, 0, 17976414888202877645455699055, 16091005479441860201998498189, -7693853328283519748526474028, -7831280269052436695781015143, -7593056963021493678517669740, -7859193283136655040055072725, -7646567161482244716367138628, 10187481667909371362896717087, 8359330632537787608240957149], ![0, 0, 0, 0, 0, 0, 49339760495310649, -10490024600204888, -11727468379722988, -10997005583039165, -10997005583039165, -11727468379722988, -10490024600204888, 37351326893719569], ![0, 0, 0, 0, 0, 0, 0, 1976413339932080572, 159474444414777273, -1036397062375085147, 781622286158110682, 781622286158110682, -1036397062375085147, 159474444414777273], ![0, 0, 0, 0, 0, 0, 0, 0, 1544280776697206520793000954437935, 191192306022680801029997748223599, -864702649968886442491190799393790, 565125321656914924409983717232686, 680496442047940283748913121103595, -825221280527632613876771780963701], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 43907589096289592784828669967210854, 22080281625418639746631998858282110, -22394046359695449266334804476687969, 4101097995678181044013573179556145, 31147235115585403933812959500594504], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 310088080922488082564675770380372590, 272539191686395231095012832745787178, -92520726451431869611094064394191745, -164371144557393280359378710053045403], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3149193394129054281216552221451465833, 3156785359911894921963257156527210955, 733723016676486288750710279855425792], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1299881451881449876275, 1056795022808407045577], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]]

theorem certificate (k : Fin 4) (x y : Fin 14) :
    denom k*(entry k x y-peak k) = ∑ j, wt k j * vec k j x * vec k j y := by
  revert k x y
  decide +kernel

theorem positive_data : (∀ k, 0 < denom k) ∧ (∀ k j, 0 ≤ wt k j) := by
  decide +kernel

theorem entries : ∀ k x y, 0 ≤ entry k x y ∧ entry k x y ≤ 100000000 := by
  decide +kernel

def permitted (t : Bool) (a b : Fin 7) : Prop :=
  let f : Fin 7 := if t then 2 else 3
  a-b ≠ f ∧ a-b ≠ -f
instance (t : Bool) (a b : Fin 7) : Decidable (permitted t a b) := by
  unfold permitted; infer_instance

theorem supports : ∀ k s t (a b : Fin 7), 
    (¬(permitted s a b ∧ permitted t b a) → entry k (label s a) (label t b)=0) ∧
    (a≠b → ¬(SimpleGraph.cycleGraph 7).Adj a b →
      entry k (label s a) (label t b) ≤ 2797320) := by
  decide +kernel
def mu (k : Fin 4) : ℚ := (peak k : ℚ)/100000000
def coeff (k : Fin 4) : Fin 15 → ℚ :=
  Fin.cases (mu k) (fun j => (wt k j : ℚ)/((denom k : ℚ)*100000000))
def feature (k : Fin 4) (j : Fin 15) (x : Fin 14) : ℚ :=
  Fin.cases 1 (fun i => (vec k i x : ℚ)) j

theorem gram (k : Fin 4) (x y : Fin 14) :
    (entry k x y : ℚ)/100000000 = ∑ j, coeff k j * feature k j x * feature k j y := by
  have identity : (denom k : ℚ)*((entry k x y : ℚ)-(peak k : ℚ)) =
      ∑ j, (wt k j : ℚ) * (vec k j x : ℚ) * (vec k j y : ℚ) := by
    exact_mod_cast certificate k x y
  have dp : (0:ℚ)<denom k := by exact_mod_cast positive_data.1 k
  rw [Fin.sum_univ_succ]
  simp only [coeff, feature, Fin.cases_zero, Fin.cases_succ, mul_one, mu]
  simp_rw [div_mul_eq_mul_div, ←sum_div]
  field_simp
  linarith only [identity]

theorem coeff_nonneg (k : Fin 4) (j : Fin 15) : 0 ≤ coeff k j := by
  refine Fin.cases ?_ (fun i => ?_) j
  · change 0 ≤ mu k
    revert k; decide +kernel
  · have h : (0:ℚ)≤wt k i := by exact_mod_cast positive_data.2 k i
    have dp : (0:ℚ)<denom k := by exact_mod_cast positive_data.1 k
    simp only [coeff,Fin.cases_succ]; positivity

/-- Tensor the Gram decompositions and retain the all-constant feature.
Each remaining contribution is a nonnegative weight times a square. -/
theorem energy {W : Type*} {n : ℕ} (C : Finset W) (k : Fin n → Fin 4)
    (u : W → Fin n → Fin 14) :
    (C.card:ℚ)^2 * (∏ i, mu (k i)) ≤
      ∑ x∈C, ∑ y∈C, ∏ i, ((entry (k i) (u x i) (u y i):ℚ)/100000000) := by
  classical
  let a (j : Fin n → Fin 15) := ∏ i, coeff (k i) (j i)
  let v (j : Fin n → Fin 15) (x : W) := ∏ i, feature (k i) (j i) (u x i)
  have pairs (x y : W) :
      (∏ i, ((entry (k i) (u x i) (u y i):ℚ)/100000000)) =
      ∑ j, a j * v j x * v j y := by
    simp_rw [gram]
    rw [Fintype.prod_sum]
    simp [a,v,prod_mul_distrib]
  have total (j : Fin n → Fin 15) :
      (∑ x∈C, ∑ y∈C, a j * v j x * v j y) = a j * (∑ x∈C, v j x)^2 := by
    simp only [←mul_sum, ←sum_mul]; ring
  rw [show (∑ x∈C, ∑ y∈C, ∏ i, ((entry (k i) (u x i) (u y i):ℚ)/100000000)) =
      ∑ j, a j * (∑ x∈C, v j x)^2 from by
        simp_rw [pairs, ←total]
        calc
          _ = ∑ x∈C, ∑ j, ∑ y∈C, a j * v j x * v j y := sum_congr rfl fun _ _ => sum_comm
          _ = _ := sum_comm]
  have z := single_le_sum (s:=univ) (f:=fun j => a j * (∑ x∈C,v j x)^2)
    (fun j _ => mul_nonneg (prod_nonneg fun i _ => coeff_nonneg _ _) (sq_nonneg _))
    (mem_univ (fun _ : Fin n => (0:Fin 15)))
  simpa [a,v,coeff,feature,mul_comm] using z
end AdaptivePacking13

namespace EdgeTilt
open Finset SimpleGraph AdaptivePacking13 OMA.S_itp_shannon_capacity_c7
open scoped BigOperators
abbrev W (n : ℕ) := Fin n → Fin 7
def far (x y : Fin 7) := x ≠ y ∧ ¬(cycleGraph 7).Adj x y
instance (x y : Fin 7) : Decidable (far x y) := by unfold far; rw [cycleGraph_adj]; infer_instance
def first (b : Bool) : Fin 4 → Fin 7 :=
  if b then ![6,0,3,0] else ![6,0,5,1]
def radius : Fin 4 → ℕ := ![21,25,7,27]
def tilt : Fin 4 → ℚ := ![25,38,4,46]
def budgetValue : Fin 4 → ℚ := ![233/200,57751/50000,152/125,575951/500000]
def rate : Fin 4 → ℚ := ![1000000/301584,1000000/301505,500000/151781,1000000/301483]
def weight (k : Fin 4) (b : Bool) : Fin 4 → ℕ :=
  if k=0 then (if b then ![554398, 554398, 55950, 0] else ![500000, 500000, 56435, 56435])
  else if k=1 then (if b then ![554653, 554653, 45714, 0] else ![500000, 500000, 55748, 55748])
  else if k=2 then (if b then ![549000, 549000, 112000, 0] else ![500000, 500000, 108000, 108000])
  else (if b then ![554722, 554722, 42458, 0] else ![500000, 500000, 55562, 55562])
def hit (b : Bool) (x : Fin 7) (e : Fin 4) (y : Fin 7) :=
  y = x + first b e ∨ y = x + first b e + 1
instance (b x e y) : Decidable (hit b x e y) := by unfold hit; infer_instance
def K (tiny : Fin 4) (b c : Bool) (x y : Fin 7) : ℚ := (entry tiny (label b x) (label c y):ℚ)/100000000
def charge (tiny : Fin 4) (b : Bool) (x : Fin 7) (e : Fin 4) (y : Fin 7) : ℚ :=
  if hit b x e y then (weight tiny b e:ℚ)/1000000 else 0
private theorem hit_close : ∀ b x e y v, hit b x e y → hit b x e v →
    y=v ∨ (cycleGraph 7).Adj y v := by decide +kernel
private theorem major : ∀ tiny b c x y, K tiny b c x y * (if far x y then tilt tiny else 1) ≤
    ∑ e, charge tiny b x e y := by decide +kernel
private theorem budget : ∀ tiny b, ∑ e, (weight tiny b e:ℚ)/1000000 ≤ budgetValue tiny := by decide +kernel
private theorem posK (tiny b c x y) : 0 ≤ K tiny b c x y := by
  exact div_nonneg (by exact_mod_cast (entries tiny (label b x) (label c y)).1) (by norm_num)
private theorem cost_pos (tiny b x e y) : 0 ≤ charge tiny b x e y := by unfold charge; split <;> positivity
def d {n} (x y : W n) := (univ.filter fun i => far (x i) (y i)).card
def prodK {n} (tiny : Fin 4) (t : W n → Fin n → Bool) (x y : W n) := ∏ i, K tiny (t x i) (t y i) (x i) (y i)

/-- A product of edges contains at most one word of an independent code. -/
theorem tilted {n} (tiny : Fin 4) (C : Finset (W n)) (hi : (strongPow (cycleGraph 7) n).IsIndepSet (C : Set _))
    (t : W n → Fin n → Bool) (x : W n) :
    ∑ y ∈ C, prodK tiny t x y * (tilt tiny)^(d x y) ≤ (budgetValue tiny)^n := by
  classical
  let cost (i : Fin n) (e : Fin 4) (y : W n) := charge tiny (t x i) (x i) e (y i)
  let w (i : Fin n) (e : Fin 4) : ℚ := (weight tiny (t x i) e : ℚ)/1000000
  have row (e : Fin n → Fin 4) : ∑ y ∈ C, ∏ i, cost i (e i) y ≤ ∏ i, w i (e i) := by
    let F := C.filter fun y => ∀ i, hit (t x i) (x i) (e i) (y i)
    have card : F.card ≤ 1 := Finset.card_le_one.mpr fun y hy v hv => by
      by_contra ne
      exact hi (mem_filter.mp hy).1 (mem_filter.mp hv).1 ne
        ⟨ne,fun i => hit_close _ _ _ _ _ ((mem_filter.mp hy).2 i) ((mem_filter.mp hv).2 i)⟩
    have eq (y : W n) : (∏ i, cost i (e i) y) =
        if ∀ i, hit (t x i) (x i) (e i) (y i) then ∏ i, w i (e i) else 0 := by
      split_ifs with yes
      · exact prod_congr rfl fun i _ => if_pos (yes i)
      · obtain ⟨i,h⟩ := not_forall.mp yes
        exact prod_eq_zero (mem_univ i) (if_neg h)
    simp_rw [eq,←sum_filter]
    change (∑ _y ∈ F, ∏ i,w i (e i)) ≤ _
    simp only [sum_const,nsmul_eq_mul]
    exact mul_le_of_le_one_left (prod_nonneg fun i _ => by dsimp [w]; positivity) (by exact_mod_cast card)
  calc
    _ ≤ ∑ y ∈ C, ∏ i, ∑ e, cost i e y := sum_le_sum fun y _ => by
      have eq : (tilt tiny)^(d x y) = ∏ i, (if far (x i) (y i) then tilt tiny else 1) := by
        rw [prod_ite]; simp [d]
      rw [eq,prodK,←prod_mul_distrib]
      exact prod_le_prod (fun i _ => mul_nonneg (posK ..) (by split <;> fin_cases tiny <;> norm_num [tilt]))
        (fun i _ => major ..)
    _ = ∑ e : Fin n → Fin 4, ∑ y ∈ C, ∏ i, cost i (e i) y := by
      simp_rw [Fintype.prod_sum]; rw [sum_comm]
    _ ≤ ∑ e : Fin n → Fin 4, ∏ i, w i (e i) := sum_le_sum fun e _ => row e
    _ = ∏ i, ∑ e, w i e := (Fintype.prod_sum w).symm
    _ ≤ ∏ _i : Fin n, budgetValue tiny := prod_le_prod
      (fun i _ => sum_nonneg fun e _ => by dsimp [w]; positivity) (fun i _ => budget tiny _)
    _ = _ := by simp

theorem packing {n} (tiny : Fin 4) (C : Finset (W n)) (hi : (strongPow (cycleGraph 7) n).IsIndepSet (C : Set _))
    (t : W n → Fin n → Bool)
    (sep : ∀ x∈C, ∀ y∈C, x≠y → ¬ ((∀ i, permitted (t x i) (x i) (y i)) ∧
      (∀ i, permitted (t y i) (y i) (x i)) ∧ d x y ≤ n/radius tiny)) :
    (C.card:ℚ) ≤ 2*(rate tiny)^n := by
  classical
  let scale : ℚ := (tilt tiny)^(n/radius tiny+1)
  have sp : 0 < scale := by fin_cases tiny <;> dsimp [scale,tilt] <;> positivity
  have scales : (budgetValue tiny)^n ≤ scale := calc
    _ ≤ (budgetValue tiny)^(radius tiny*(n/radius tiny+1)) :=
      pow_le_pow_right₀ (by fin_cases tiny <;> norm_num [budgetValue]) (by fin_cases tiny <;> simp [radius] <;> omega)
    _ ≤ _ := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (by fin_cases tiny <;> norm_num [budgetValue])
        (by fin_cases tiny <;> norm_num [budgetValue,tilt,radius]) _
  have row (x) (hx : x∈C) : ∑ y ∈ C, prodK tiny t x y ≤ 2 := by
    have pt (y) (hy : y∈C) : prodK tiny t x y ≤ (if x=y then 1 else 0) + prodK tiny t x y*(tilt tiny)^(d x y)/scale := by
      have non : 0 ≤ prodK tiny t x y := prod_nonneg fun i _ => posK ..
      by_cases e : x=y
      · subst y
        have diag : prodK tiny t x x ≤ 1 := prod_le_one (fun i _ => posK ..) (fun i _ => by
          apply (div_le_iff₀ (by norm_num : (0:ℚ)<100000000)).mpr
          simpa using (show (entry tiny (label (t x i) (x i)) (label (t x i) (x i)):ℚ) ≤ 100000000 by exact_mod_cast (entries ..).2))
        simpa using diag.trans (le_add_of_nonneg_right (div_nonneg (mul_nonneg non (pow_nonneg (by fin_cases tiny <;> norm_num [tilt]) _)) sp.le))
      rw [if_neg e,zero_add,le_div_iff₀ sp]
      by_cases h : ∀ i, permitted (t x i) (x i) (y i) ∧ permitted (t y i) (y i) (x i)
      · have cut : n/radius tiny+1 ≤ d x y := by
          by_contra! small
          exact sep _ hx _ hy e ⟨fun i => (h i).1,fun i => (h i).2,by omega⟩
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by fin_cases tiny <;> norm_num [tilt] : (1:ℚ)≤tilt tiny) cut) non
      · obtain ⟨i,h⟩ := not_forall.mp h
        have zero := (supports tiny _ _ _ _).1 h
        have v : prodK tiny t x y=0 := prod_eq_zero (mem_univ i) (by simp [K,zero])
        simp [v]
    have total := sum_le_sum pt
    rw [sum_add_distrib,←sum_div] at total
    have b := (div_le_one sp).mpr ((tilted tiny C hi t x).trans scales)
    simp only [sum_ite_eq,if_pos hx] at total
    linarith
  have en := energy C (fun _ : Fin n => tiny) (fun x i => label (t x i) (x i))
  have cap := sum_le_sum (s:=C) fun x hx => row x hx
  have m : (C.card:ℚ)^2*(mu tiny)^n ≤ C.card*2 := by
    simpa [prodK,K,nsmul_eq_mul] using en.trans cap
  by_cases e : C.card=0
  · rw [e]; have h : ∀ z, 0 ≤ rate z := by decide +kernel
    have := h tiny; positivity
  have cp : 0<(C.card:ℚ) := by exact_mod_cast Nat.pos_of_ne_zero e
  rw [sq,mul_assoc] at m
  have h := le_of_mul_le_mul_left m cp
  have eq : rate tiny = (mu tiny)⁻¹ := (show ∀ z, rate z = (mu z)⁻¹ by decide +kernel) tiny
  rw [eq,inv_pow,←div_eq_mul_inv,le_div_iff₀ (pow_pos ((show ∀ z, 0 < mu z by decide +kernel) tiny) _)]
  exact h
end EdgeTilt

namespace OrdinaryPacking
open Finset SimpleGraph OMA.S_itp_shannon_capacity_c7
open scoped BigOperators
private def entry (x y : Fin 7) : ℤ := if x=y then 10000 else if (cycleGraph 7).Adj x y then 5500 else 0
private def den : ℤ := 9543524675492086501561368120000
private def wt : Fin 7 → ℤ := ![1363165929937449864528120000, 31880210714409828680, 1439214310108222921, 11043596489291199600, 42111808865233120, 68437492417392035, 63617772237112569879120]
private def vec : Fin 7 → Fin 7 → ℤ := ![![7001, 2501, -2999, -2999, -2999, -2999, 2501], ![0, 42759000, 25010000, -13495500, -13495500, -13495500, -27251000], ![0, 0, 155080000, 100219500, -134955000, -134955000, 14925500], ![0, 0, 0, 55724025, 41058750, -44235250, -52444275], ![0, 0, 0, 0, 305016750, -27449750, -267964750], ![0, 0, 0, 0, 0, 114296000, -84675500], ![0, 0, 0, 0, 0, 0, 79625]]
private theorem cert : ∀ x y, den*(entry x y-2999) = ∑ j, wt j*vec j x*vec j y := by decide +kernel
private def coeff : Fin 8 → ℚ := Fin.cases (2999/10000) fun i => (wt i:ℚ)/(den*10000)
private def feature (j : Fin 8) (x : Fin 7) : ℚ := Fin.cases 1 (fun i => (vec i x : ℚ)) j
private theorem gram (x y : Fin 7) : (entry x y : ℚ)/10000 = ∑ j, coeff j * feature j x * feature j y := by
  have he : (den:ℚ)*((entry x y:ℚ)-2999) = ∑ j, (wt j:ℚ)*vec j x*vec j y := by exact_mod_cast cert x y
  rw [Fin.sum_univ_succ]
  simp only [coeff,feature,Fin.cases_zero,Fin.cases_succ,mul_one]
  simp_rw [div_mul_eq_mul_div, ←sum_div]
  have hd : (0:ℚ)<den := by norm_num [den]
  field_simp; linarith only [he]
private theorem coeff_nonneg : ∀ j, 0 ≤ coeff j := by decide +kernel
private theorem energy {W : Type*} {I : Type*} [Fintype I] (C : Finset W)
    (u : W → I → Fin 7) :
    (C.card:ℚ)^2 * (∏ _i : I, (2999/10000:ℚ)) ≤
      ∑ x∈C, ∑ y∈C, ∏ i, ((entry (u x i) (u y i):ℚ)/10000) := by
  classical
  let a (j : I → Fin 8) := ∏ i, coeff (j i)
  let v (j : I → Fin 8) (x : W) := ∏ i, feature (j i) (u x i)
  have pairs (x y : W) :
      (∏ i, ((entry (u x i) (u y i):ℚ)/10000)) =
      ∑ j, a j * v j x * v j y := by
    simp_rw [gram]
    rw [Fintype.prod_sum]
    simp [a,v,prod_mul_distrib]
  have total (j : I → Fin 8) :
      (∑ x∈C, ∑ y∈C, a j * v j x * v j y) = a j * (∑ x∈C, v j x)^2 := by
    simp only [←mul_sum, ←sum_mul]; ring
  rw [show (∑ x∈C, ∑ y∈C, ∏ i, ((entry (u x i) (u y i):ℚ)/10000)) =
      ∑ j, a j * (∑ x∈C, v j x)^2 from by
        simp_rw [pairs, ←total]
        calc
          _ = ∑ x∈C, ∑ j, ∑ y∈C, a j * v j x * v j y := sum_congr rfl fun _ _ => sum_comm
          _ = _ := sum_comm]
  have z := single_le_sum (s:=univ) (f:=fun j => a j * (∑ x∈C,v j x)^2)
    (fun j _ => mul_nonneg (prod_nonneg fun i _ => coeff_nonneg _) (sq_nonneg _))
    (mem_univ (fun _ : I => (0:Fin 8)))
  simpa [a,v,coeff,feature,mul_comm,div_pow] using z

/-- Puncturing any n/200 coordinates leaves every distinct pair distinguishable. -/
theorem reserve {n : ℕ} (dv : 2000∣n) (B : Finset (Fin n → Fin 7))
    (sep : ∀ x∈B, ∀ y∈B, x≠y → n/200 < EdgeTilt.d x y) :
    (B.card:ℝ)*2^(n/2000) ≤ (3317/1000:ℝ)^n := by
  classical
  obtain ⟨E,_,ec⟩ := exists_subset_card_eq (s:=(univ : Finset (Fin n))) (n:=n/200)
    (by simp; exact Nat.div_le_self ..)
  let S := univ \ E
  have sc : S.card=n-n/200 := by simp [S,Finset.card_sdiff_of_subset (Finset.subset_univ E),ec]
  have pair (x) (hx : x∈B) (y) (hy : y∈B) :
      (∏ i : S, (entry (x i.val) (y i.val):ℚ)/10000) = if x=y then 1 else 0 := by
    split_ifs with e
    · subst y; simp [entry]
    · obtain ⟨i,hi,hfar⟩ : ∃ i∈S, EdgeTilt.far (x i) (y i) := by
        by_contra! h
        have sub : (univ.filter fun i => EdgeTilt.far (x i) (y i)) ⊆ E := by
          intro i hi
          by_contra out
          exact h i (mem_sdiff.mpr ⟨mem_univ _,out⟩) (mem_filter.mp hi).2
        exact (not_lt_of_ge ((card_le_card sub).trans ec.le)) (sep _ hx _ hy e)
      exact prod_eq_zero (mem_univ (⟨i,hi⟩ : S)) (by simp [entry,hfar.1,hfar.2])
  have en := energy B (fun (x : Fin n → Fin 7) (i : S) => x i.val)
  have es : ∑ x∈B, ∑ y∈B, (∏ i : S,(entry (x i.val) (y i.val):ℚ)/10000) = B.card := calc
    _ = ∑ x∈B, ∑ y∈B, (if x=y then (1:ℚ) else 0) :=
      sum_congr rfl fun x hx => sum_congr rfl fun y hy => pair x hx y hy
    _ = _ := by simp
  rw [es] at en
  simp only [prod_const,card_univ,Fintype.card_coe,sc] at en
  by_cases zero : B.card=0
  · simp [zero]; positivity
  have cp : 0<(B.card:ℚ) := by exact_mod_cast Nat.pos_of_ne_zero zero
  have bound : (B.card:ℚ) ≤ (10000/2999:ℚ)^(n-n/200) := by
    rw [show (10000/2999:ℚ)=(2999/10000)⁻¹ by norm_num,inv_pow,←one_div,le_div_iff₀ (by positivity)]
    apply le_of_mul_le_mul_left (a:=(B.card:ℚ)) _ cp
    simpa [sq,mul_assoc] using en
  obtain ⟨k,rfl⟩ := dv
  have block : (10000/2999:ℝ)^199*(11/10) ≤ (3317/1000:ℝ)^200 := by norm_num
  have ten := pow_le_pow_left₀ (by positivity) block 10
  rw [mul_pow,←pow_mul,←pow_mul] at ten
  have scale : (10000/2999:ℝ)^1990*2 ≤ (3317/1000:ℝ)^2000 :=
    (mul_le_mul_of_nonneg_left (by norm_num : (2:ℝ)≤(11/10)^10) (by positivity)).trans ten
  have lift := pow_le_pow_left₀ (by positivity) scale k
  rw [mul_pow,←pow_mul,←pow_mul] at lift
  have size : 2000*k-2000*k/200=1990*k := by omega
  rw [size] at bound
  have lifted : ((B.card:ℚ):ℝ) ≤ (((10000/2999:ℚ)^(1990*k):ℚ):ℝ) := Rat.cast_le.mpr bound
  have hr : (B.card:ℝ) ≤ (10000/2999:ℝ)^(1990*k) := by push_cast at lifted; exact lifted
  rw [show 2000*k/2000=k by omega]
  exact (mul_le_mul_of_nonneg_right hr (by positivity)).trans lift
end OrdinaryPacking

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
abbrev Mask (n : ℕ) := {s : Finset (Fin n) // s.card ≤ 2+n/100000}
instance : Inhabited (Mask n) := ⟨⟨∅,by simp⟩⟩
abbrev L (n : ℕ) := Mask n × Option (Fin n → Bool)

def dist {n} (x y : W n) : ℕ :=
  (univ.filter (fun i => x i ≠ y i ∧ ¬(cycleGraph 7).Adj (x i) (y i))).card
def ok {n} (t : Fin n → Bool) (x y : W n) : Prop :=
  ∀ i, let f : Fin 7 := if t i then 2 else 3
       x i-y i ≠ f ∧ x i-y i ≠ -f
def R {n} (l : L n) (x y : W n) : Prop :=
  (∀ i ∈ l.1.val, x i=y i) ∧
  match l.2 with
  | none => dist x y ≤ n/200
  | some t => ok t x y ∧ dist x y ≤ n/7
def price {n} (l : L n) : ℕ :=
  if l.2.isSome then 2^(n/101) else 2^(n/2000)
def internal {n} (C : Finset (W n)) : Prop :=
  ∀ x ∈ C, ∀ l : L n, price l < (C.filter (R l x)).card

private theorem dist_sym {n} (x y : W n) : dist x y = dist y x := by
  unfold dist
  congr 1
  ext i
  simp only [mem_filter, mem_univ,true_and]
  rw [ne_comm,adj_comm]

abbrev Pattern (n : ℕ) := Fin n → Option (Fin 7)
abbrev Color (n : ℕ) := Pattern n
private def supp {n} (p : Pattern n) := univ.filter fun i => (p i).isSome
def color {n} (label : W n → Mask n) (x : W n) : Color n :=
  fun i => if i∈(label x).val then some (x i) else none
def palette (n : ℕ) := (univ : Finset (Color n)).filter fun c => (supp c).card ≤ 2+n/100000
theorem color_mem {n} (label : W n → Mask n) (x : W n) : color label x ∈ palette n := by
  have eq : supp (color label x)=(label x).val := by ext i; by_cases h:i∈(label x).val <;> simp [supp,color,h]
  exact mem_filter.mpr ⟨mem_univ _,eq ▸ (label x).property⟩

theorem palette_bound (n : ℕ) :
    ((palette n).card:ℝ) ≤ 500000^(2+n/100000)*(1+7/500000:ℝ)^n := by
  classical
  let w (a : Option (Fin 7)) : ℝ := if a.isSome then 1/500000 else 1
  have one : (∑ a,w a)=1+7/500000 := by rw [Fintype.sum_option]; norm_num [w]
  have pw (p : Pattern n) : (1/500000:ℝ)^(supp p).card = ∏ i,w (p i) := by
    dsimp [w]; rw [prod_ite]; simp [supp]
  have tot : ∑ c : Color n, (1/500000:ℝ)^(supp c).card=(1+7/500000:ℝ)^n := by
    simp_rw [pw]
    rw [←Fintype.prod_sum (fun (_ : Fin n) a => w a)]
    simp [one]
  let e := 2+n/100000
  have bound (c) (hc : c∈palette n) : (1:ℝ) ≤ 500000^e*(1/500000:ℝ)^(supp c).card := calc
    1 = 500000^e*(1/500000:ℝ)^e := by rw [←mul_pow]; norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) (mem_filter.mp hc).2) (by positivity)
  calc
    ((palette n).card:ℝ) = ∑ _c∈palette n, (1:ℝ) := by simp
    _ ≤ ∑ c∈palette n, 500000^e*(1/500000:ℝ)^(supp c).card := sum_le_sum bound
    _ ≤ ∑ c : Color n, 500000^e*(1/500000:ℝ)^(supp c).card :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; positivity)
    _ = _ := by rw [←mul_sum,tot]

/-- Optimize the mask tilt and pay its fixed two-coordinate overhead with the
simultaneous divisibility that already holds in the parent extraction. -/
theorem absorb_palette {n : ℕ} (divN : 200000∣n) (div101 : 101∣n) (large : 2000≤n) :
    25*500000^(n/100000)*(1+7/500000:ℝ)^n*(3317/1000:ℝ)^n ≤ (6635/2000:ℝ)^n := by
  let a : ℝ := (1+7/500000)*(3317/1000)
  let b : ℝ := (6635/2000)/a
  have hundred : (101365/100000:ℝ) ≤ b^100 :=
    (by norm_num [a,b] : (101365/100000:ℝ) ≤ 1+100*(b-1)).trans
      (one_add_mul_sub_le_pow (by norm_num [a,b] : -1≤b) 100)
  have pay : (750000:ℝ) ≤ b^100000 := by
    have h : (750000:ℚ) ≤ (101365/100000)^1000 := by decide +kernel
    have hr : ((750000:ℚ):ℝ) ≤ (((101365/100000:ℚ)^1000:ℚ):ℝ) := Rat.cast_le.mpr h
    push_cast at hr
    have pow := pow_le_pow_left₀ (by norm_num) hundred 1000
    rw [←pow_mul] at pow
    exact hr.trans pow
  obtain ⟨r,hr⟩ := dvd_trans (by decide : 100000∣200000) divN
  have big : 8 ≤ r := by
    by_contra! bad
    rw [hr] at div101 large
    interval_cases r <;> omega
  have cover : (25:ℝ)*500000^r ≤ 750000^r := calc
    _ ≤ (3/2:ℝ)^r*500000^r := mul_le_mul_of_nonneg_right
      ((by norm_num : (25:ℝ)≤(3/2)^8).trans (pow_le_pow_right₀ (by norm_num) big)) (by positivity)
    _ = _ := by rw [←mul_pow]; norm_num
  have pw := pow_le_pow_left₀ (by norm_num) pay r
  rw [←pow_mul,←hr] at pw
  have bound := cover.trans pw
  dsimp [b] at bound
  rw [div_pow,le_div_iff₀ (by dsimp [a]; positivity)] at bound
  have kd : n/100000 = r := by rw [hr,Nat.mul_div_cancel_left _ (by decide : 0<100000)]
  simpa [kd,a,mul_pow,mul_assoc] using bound

/-- The two ordinary query kinds and four typed packing regimes. -/
abbrev Kind := Bool ⊕ Fin 4
abbrev Request (n : ℕ) := Mask n × (Fin n → Bool)
def quotaDen : Fin 4 → ℕ := ![2000,8000,101,40000]
def relation {n} (kind : Kind) (l : Request n) (x y : W n) : Prop :=
  (∀ i∈l.1.val, x i=y i) ∧ match kind with
    | .inl rich => rich=true ∨ dist x y ≤ n/200
    | .inr k => ok l.2 x y ∧ dist x y ≤ n/EdgeTilt.radius k
noncomputable def queryPrice (n : ℕ) (kind : Kind) : ℕ := match kind with
  | .inl rich => if rich then ⌊(3317/1000 : ℝ)^n⌋₊ else 2^(n/2000)
  | .inr k => 2^(n/quotaDen k)

set_option maxRecDepth 4000 in
private theorem pay_block (k : Fin 4) :
    (2:ℚ)*(EdgeTilt.rate k:ℚ)^(quotaDen k) ≤ (3317/1000:ℚ)^(quotaDen k) := by
  have raise {c a : ℚ} (h : 0 ≤ c) (ap : 0 ≤ a) (r : ℕ)
      (block : c*a^100 ≤ (3317/1000:ℚ)^100) (paid : 2 ≤ c^r) :
      2*a^(100*r) ≤ (3317/1000:ℚ)^(100*r) := by
    have b := pow_le_pow_left₀ (mul_nonneg h (pow_nonneg ap _)) block r
    rw [mul_pow,←pow_mul,←pow_mul] at b
    exact (mul_le_mul_of_nonneg_right paid (pow_nonneg ap _)).trans b
  fin_cases k
  · change (2:ℚ)*(1000000/301584)^(100*20) ≤ (3317/1000:ℚ)^(100*20)
    exact raise (c:=2071/2000) (by norm_num) (by norm_num) _ (by norm_num) (by decide +kernel)
  · change (2:ℚ)*(1000000/301505)^(100*80) ≤ (3317/1000:ℚ)^(100*80)
    exact raise (c:=1009/1000) (by norm_num) (by norm_num) _ (by norm_num) (by decide +kernel)
  · change (2:ℚ)*(500000/151781)^101 ≤ (3317/1000:ℚ)^101
    norm_num
  · change (2:ℚ)*(1000000/301483)^(100*400) ≤ (3317/1000:ℚ)^(100*400)
    exact raise (c:=4007/4000) (by norm_num) (by norm_num) _ (by norm_num) (by decide +kernel)

set_option maxHeartbeats 800000 in
theorem bucket_bound {n} (kind : Kind) (divN : 200000 ∣ n) (div101 : 101 ∣ n) (B : Finset (W n))
    (ind : (strongPow (cycleGraph 7) n).IsIndepSet (B : Set _)) (label : W n → Request n)
    (sep : ∀ x ∈ B, ∀ y ∈ B, x≠y → ¬(relation kind (label x) x y ∧ relation kind (label y) y x))
    (c : Color n) :
    ((B.filter (fun x => color (fun v => (label v).1) x = c)).card:ℝ) * (queryPrice n kind:ℝ)
       ≤ 2*(3317/1000:ℝ)^n := by
  classical
  let S := B.filter fun x => color (fun v => (label v).1) x=c
  change (S.card:ℝ) * _ ≤ _
  have frozen {x y} (hx : x∈S) (hy : y∈S) : ∀ i∈(label x).1.val,x i=y i := by
    intro i hi
    have same := congrFun (((mem_filter.mp hx).2).trans (mem_filter.mp hy).2.symm) i
    by_cases h:i∈(label y).1.val
    · simpa [color,hi,h] using same
    · simp [color,hi,h] at same
  have factor : (3317/1000:ℝ)^n ≤ 2*(3317/1000:ℝ)^n := by
    have := pow_nonneg (by norm_num : (0:ℝ)≤3317/1000) n; linarith
  cases kind with
  | inl rich =>
    cases rich with
    | true =>
      have one : S.card ≤ 1 := card_le_one.mpr fun x hx y hy => by
        by_contra ne
        exact sep x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 ne
          ⟨⟨frozen hx hy,Or.inl rfl⟩, ⟨frozen hy hx,Or.inl rfl⟩⟩
      have cap : (S.card:ℝ) ≤ 1 := by exact_mod_cast one
      have price_le : (queryPrice n (.inl true):ℝ) ≤ (3317/1000:ℝ)^n := by
        simpa [queryPrice] using (Nat.floor_le (show 0≤(3317/1000:ℝ)^n by positivity))
      exact (mul_le_mul cap price_le (by positivity) (by norm_num)).trans (by simpa using factor)
    | false =>
      have separate (x) (hx : x∈S) (y) (hy : y∈S) (ne : x≠y) : n/200 < dist x y := by
        by_contra! near
        apply sep _ (mem_filter.mp hx).1 _ (mem_filter.mp hy).1 ne
        exact ⟨⟨frozen hx hy,Or.inr near⟩,⟨frozen hy hx,Or.inr (by rwa [dist_sym y x])⟩⟩
      have h := OrdinaryPacking.reserve (dvd_trans (by decide : 2000∣200000) divN) S separate
      simpa [queryPrice] using h.trans factor
  | inr k =>
    let t (x : W n) := (label x).2
    have rat := EdgeTilt.packing k S (fun _ hx _ hy => ind (mem_filter.mp hx).1 (mem_filter.mp hy).1) t (by
      intro x hx y hy ne common
      apply sep _ (mem_filter.mp hx).1 _ (mem_filter.mp hy).1 ne
      exact ⟨⟨frozen hx hy,⟨common.1,common.2.2⟩⟩,
             ⟨frozen hy hx,⟨common.2.1,by rw [dist_sym y x]; exact common.2.2⟩⟩⟩)
    have lifted : ((S.card:ℚ):ℝ) ≤ ((2*(EdgeTilt.rate k)^n:ℚ):ℝ) := Rat.cast_le.mpr rat
    push_cast at lifted
    have divides : quotaDen k∣n := by
      fin_cases k
      · exact dvd_trans (by decide : 2000∣200000) divN
      · exact dvd_trans (by decide : 8000∣200000) divN
      · exact div101
      · exact dvd_trans (by decide : 40000∣200000) divN
    obtain ⟨r,hr⟩ := divides
    have ratio : (2:ℝ)*(EdgeTilt.rate k:ℝ)^(quotaDen k) ≤ (3317/1000:ℝ)^(quotaDen k) := by
      have h : (((2:ℚ)*(EdgeTilt.rate k)^(quotaDen k):ℚ):ℝ) ≤ (((3317/1000:ℚ)^(quotaDen k):ℚ):ℝ) := Rat.cast_le.mpr (pay_block k)
      push_cast at h; exact h
    have rp : (0:ℝ) ≤ (EdgeTilt.rate k:ℝ) := by
      exact_mod_cast (show ∀ z, 0 ≤ EdgeTilt.rate z by decide +kernel) k
    have lift := pow_le_pow_left₀ (mul_nonneg (by norm_num) (pow_nonneg rp _)) ratio r
    rw [mul_pow,←pow_mul,←pow_mul,←hr] at lift
    have kd : n/(quotaDen k)=r := by
      rw [hr,Nat.mul_div_cancel_left _ ((show ∀ z, 0 < quotaDen z by decide +kernel) k)]
    simp only [queryPrice,Nat.cast_pow,Nat.cast_ofNat,kd]
    calc
      (S.card:ℝ)*2^r ≤ (2*(EdgeTilt.rate k:ℝ)^n)*2^r :=
        mul_le_mul_of_nonneg_right lifted (by positivity)
      _ = 2*(2^r*(EdgeTilt.rate k:ℝ)^n) := by ring
      _ ≤ _ := by gcongr

end MatrixWave
namespace Wave15Joint
open Finset SimpleGraph OMA.S_itp_shannon_capacity_c7 Classical
open scoped BigOperators
abbrev W (n : ℕ) := Fin n → Fin 7
abbrev oldRows {n : ℕ} (D : Finset (W n)) := MatrixWave.internal D
def typedRows {n : ℕ} (radiusDen quotaDen : ℕ) (D : Finset (W n)) : Prop :=
  ∀ x ∈ D, ∀ F : Finset (Fin n), F.card ≤ 2 + n/100000 → ∀ p : Fin n → Bool,
    2^(n/quotaDen) < (D.filter fun y => (∀ i ∈ F, x i = y i) ∧
      MatrixWave.ok p x y ∧ MatrixWave.dist x y ≤ n/radiusDen).card
def richFibers {n : ℕ} (D : Finset (W n)) : Prop :=
  ∀ x ∈ D, ∀ F : Finset (Fin n), F.card ≤ 2 + n/100000 →
    ⌊(3317/1000 : ℝ)^n⌋₊ < (D.filter fun y => ∀ i ∈ F, x i=y i).card
open MatrixWave

/-- One pruning run enforces all six query kinds throughout each surviving fiber. -/
theorem extract {n : ℕ} (divN : 200000∣n) (div101 : 101∣n) (large : 2000≤n)
    (C : Finset (W n)) (ind : (strongPow (cycleGraph 7) n).IsIndepSet (C : Set _)) :
    ∃ D ⊆ C, oldRows D ∧ typedRows 21 2000 D ∧ typedRows 25 8000 D ∧
      typedRows 27 40000 D ∧ richFibers D ∧
      (C.card:ℝ) ≤ D.card + 120000000000*(6635/2000:ℝ)^n := by
  classical
  let : NeZero n := ⟨by omega⟩
  let rel (l : Kind × Request n) := relation l.1 l.2
  let pay (l : Kind × Request n) := queryPrice n l.1
  have refl (l : Kind × Request n) (x : W n) : rel l x x := by
    refine ⟨fun _ _ => rfl,?_⟩
    cases l.1 with
    | inl b => exact Or.inr (by simp [MatrixWave.dist])
    | inr k =>
      refine ⟨?_,by simp [MatrixWave.dist]⟩
      intro i; cases l.2.2 i <;> simp
  obtain ⟨D,sub,good,B,bsub,label,sep,size⟩ := prune rel refl pay C
  have typed (k : Fin 4) : typedRows (EdgeTilt.radius k) (quotaDen k) D := by
    intro x hx F hF p
    apply lt_of_lt_of_le (good x hx (Sum.inr k,⟨F,hF⟩,p)) (card_le_card ?_)
    intro y hy
    simpa [rel,relation] using hy
  refine ⟨D,sub,?_,typed 0,typed 1,typed 3,?_,?_⟩
  · intro x hx l
    obtain ⟨F,t⟩ := l
    cases t with
    | none =>
      apply lt_of_lt_of_le (good x hx (.inl false,F,fun _ => false)) (card_le_card ?_)
      intro y hy
      simpa [rel,relation,R] using hy
    | some p =>
      apply lt_of_lt_of_le (typed 2 x hx F.val F.property p) (card_le_card ?_)
      intro y hy
      have h := mem_filter.mp hy
      exact mem_filter.mpr ⟨h.1,by simpa [R,EdgeTilt.radius] using h.2⟩
  · intro x hx F hF
    apply lt_of_lt_of_le (good x hx (.inl true,⟨F,hF⟩,fun _ => false)) (card_le_card ?_)
    intro y hy
    simpa [rel,relation] using hy
  · let P (m : Kind) := B.filter fun x => (label x).1=m
    let L' (x : W n) := (label x).2
    let clr := color (fun v => (L' v).1)
    have split (m : Kind) :
        (∑ c∈palette n, ∑ x ∈ (P m).filter (fun x => clr x=c),queryPrice n m) =
          ∑ _x∈P m, queryPrice n m := by
      simp_rw [sum_filter]
      rw [sum_comm]
      exact sum_congr rfl fun x _ => by simp [clr,color_mem]
    have control (m : Kind) : (∑ _x∈P m, (queryPrice n m:ℝ)) ≤
        20000000000*(6635/2000:ℝ)^n := by
      have box (c : Color n) : (∑ _x∈(P m).filter (fun x => clr x=c),(queryPrice n m:ℝ)) ≤ 2*(3317/1000:ℝ)^n := by
        simp only [sum_const,nsmul_eq_mul]
        apply bucket_bound m divN div101 (P m)
          (fun _ hx _ hy => ind (bsub (mem_filter.mp hx).1) (bsub (mem_filter.mp hy).1)) L' _ c
        intro x hx y hy ne common
        apply sep x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 ne
        simpa [rel,L',(mem_filter.mp hx).2,(mem_filter.mp hy).2] using common
      have bound := sum_le_sum (s:=palette n) (fun c _ => box c)
      have realSplit := congrArg (Nat.cast : ℕ → ℝ) (split m)
      push_cast at realSplit
      rw [realSplit] at bound
      simp only [sum_const,nsmul_eq_mul] at bound
      calc
        _ ≤ ((palette n).card:ℝ)*(2*(3317/1000:ℝ)^n) := by
          simpa only [sum_const,nsmul_eq_mul] using bound
        _ ≤ (500000^(2+n/100000)*(1+7/500000:ℝ)^n)*(2*(3317/1000:ℝ)^n) :=
          mul_le_mul_of_nonneg_right (palette_bound n) (by positivity)
        _ = 20000000000*(25*500000^(n/100000)*(1+7/500000:ℝ)^n*(3317/1000:ℝ)^n) := by rw [pow_add]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (absorb_palette divN div101 large) (by norm_num)
    have allKinds : (∑ x∈B,(pay (label x):ℝ)) = ∑ m : Kind, ∑ _x∈P m,(queryPrice n m:ℝ) := by
      simp only [P,sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      simp [pay]
    have total := sum_le_sum (s:=(univ : Finset Kind)) fun m _ => control m
    have card : Fintype.card Kind=6 := by decide
    rw [←allKinds] at total
    simp only [sum_const,nsmul_eq_mul,card_univ,card] at total
    have sz : (C.card:ℝ) ≤ D.card + ∑ x∈B,(pay (label x):ℝ) := by exact_mod_cast size
    linarith
end Wave15Joint

namespace Wave15Geometry
open Finset SimpleGraph OMA.S_itp_shannon_capacity_c7 Classical
open scoped BigOperators
abbrev Word (n : ℕ) := Fin n → Fin 7

def dist {n} (x y : Word n) : ℕ :=
  (univ.filter fun i => x i ≠ y i ∧ ¬(cycleGraph 7).Adj (x i) (y i)).card

def compatible {n} (p : Fin n → Bool) (x y : Word n) : Prop :=
  ∀ i, let f : Fin 7 := if p i then 2 else 3
       x i-y i ≠ f ∧ x i-y i ≠ -f

noncomputable def fiber {n} (D : Finset (Word n)) (x : Word n) (F : Finset (Fin n)) :=
  D.filter fun y => ∀ i ∈ F, x i = y i

def parentRows {n} (D : Finset (Word n)) : Prop :=
  ∀ x ∈ D, ∀ F : Finset (Fin n), F.card ≤ 2+n/100000 → ∀ t : Option (Fin n → Bool),
    (if t.isSome then 2^(n/101) else 2^(n/2000)) <
      (D.filter fun y => (∀ i ∈ F, x i=y i) ∧ match t with
        | none => dist x y ≤ n/200
        | some p => compatible p x y ∧ dist x y ≤ n/7).card

def richFibers {n} (D : Finset (Word n)) : Prop :=
  ∀ x ∈ D, ∀ F : Finset (Fin n), F.card ≤ 2+n/100000 →
    ⌊(3317/1000 : ℝ)^n⌋₊ < (fiber D x F).card

end Wave15Geometry

namespace Wave15Geometry
open Finset SimpleGraph OMA.S_itp_shannon_capacity_c7 Classical
def hits {n} (p : Fin n → Bool) (x y : Word n) : ℕ :=
  (univ.filter fun i => let f : Fin 7 := if p i then 2 else 3
                        x i-y i = f ∨ x i-y i = -f).card

def profiles {n} (D : Finset (Word n)) : Prop :=
  ∀ x ∈ D, ∀ F : Finset (Fin n), F.card ≤ 2+n/100000 →
    ∀ A : Finset (Word n × (Fin n → Bool)), A.card ≤ 2^(n/200) →
      (fiber D x F).card ≤ 2*((fiber D x F).filter fun y => ∀ a ∈ A,
        (2*n/5 < dist a.1 y ∧ 4*dist a.1 y < 3*n) ∧
        (n/8 < hits a.2 a.1 y ∧ 5*hits a.2 a.1 y < 3*n)).card
end Wave15Geometry

namespace Wave15Annulus
open Finset SimpleGraph OMA.S_itp_shannon_capacity_c7 Classical Wave15Geometry
open scoped BigOperators

private def far (a b : Fin 7) := a ≠ b ∧ ¬(cycleGraph 7).Adj a b
private instance (a b : Fin 7) : Decidable (far a b) := by
  unfold far; rw [cycleGraph_adj]; infer_instance
private def hit (x e y : Fin 7) := y=x+e ∨ y=x+e+1
private instance (x e y : Fin 7) : Decidable (hit x e y) := by unfold hit; infer_instance
private theorem clique : ∀ x e u v, hit x e u → hit x e v → u=v ∨ (cycleGraph 7).Adj u v := by
  decide +kernel
private def weights (b : Bool) : Fin 7 → ℕ :=
  if b then ![1,1,3,1,3,1,1] else ![2,2,0,2,0,2,2]
private def reward (b : Bool) (x y : Fin 7) : ℕ :=
  if decide (far x y) = b then 4 else 2
private theorem incidence : ∀ b x y, reward b x y =
    ∑ e, if hit x e y then weights b e else 0 := by decide +kernel
private theorem total : ∀ b, ∑ e, weights b e = if b then 11 else 10 := by decide +kernel

/-- An independent code has at most one member in every product of cycle edges. -/
private theorem cover_major {n} (S : Finset (Word n)) (ind : (strongPow (cycleGraph 7) n).IsIndepSet (S : Set _))
    (a : Word n) (w g : Fin n → Fin 7 → ℕ)
    (h : ∀ i y, g i y ≤ ∑ e, if hit (a i) e y then w i e else 0) :
    ∑ y ∈ S, ∏ i, g i (y i) ≤ ∏ i, ∑ e, w i e := by
  classical
  let c (i : Fin n) (e : Fin 7) (y : Word n) := if hit (a i) e (y i) then w i e else 0
  have box (e : Fin n → Fin 7) : ∑ y ∈ S, ∏ i, c i (e i) y ≤ ∏ i, w i (e i) := by
    let T := S.filter fun y => ∀ i, hit (a i) (e i) (y i)
    have count : T.card ≤ 1 := card_le_one.mpr fun y hy z hz => by
      by_contra ne
      exact ind (mem_filter.mp hy).1 (mem_filter.mp hz).1 ne
        ⟨ne,fun i => clique _ _ _ _ ((mem_filter.mp hy).2 i) ((mem_filter.mp hz).2 i)⟩
    have eq (y : Word n) : (∏ i, c i (e i) y) =
        if ∀ i, hit (a i) (e i) (y i) then ∏ i, w i (e i) else 0 := by
      split_ifs with h
      · exact prod_congr rfl fun i _ => if_pos (h i)
      · obtain ⟨i,hi⟩ := not_forall.mp h
        exact prod_eq_zero (mem_univ i) (if_neg hi)
    simp_rw [eq,←sum_filter]
    change (∑ _y ∈ T, ∏ i, w i (e i)) ≤ _
    simpa using Nat.mul_le_mul_right (∏ i, w i (e i)) count
  calc
    _ ≤ ∑ y ∈ S, ∏ i, ∑ e, c i e y := sum_le_sum fun y _ => Finset.prod_le_prod
      (fun _ _ => Nat.zero_le _) (fun i _ => h i (y i))
    _ = ∑ e : Fin n → Fin 7, ∑ y ∈ S, ∏ i, c i (e i) y := by simp_rw [Fintype.prod_sum]; rw [sum_comm]
    _ ≤ ∑ e : Fin n → Fin 7, ∏ i, w i (e i) := sum_le_sum fun e _ => box e
    _ = ∏ i, ∑ e, w i e := (Fintype.prod_sum w).symm

/-- The two tilts may be specified independently in each coordinate. -/
theorem mixed_moment {n} (S : Finset (Word n)) (ind : (strongPow (cycleGraph 7) n).IsIndepSet (S : Set _))
    (a : Word n) (p : Fin n → Bool) :
    ∑ y ∈ S, ∏ i, reward (p i) (a i) (y i) ≤ ∏ i, (if p i then 11 else 10) := by
  simpa only [total] using cover_major S ind a (fun i => weights (p i))
    (fun i => reward (p i) (a i)) (fun i y => (incidence (p i) (a i) y).le)

private theorem uniform_moment {n} (S : Finset (Word n)) (ind : (strongPow (cycleGraph 7) n).IsIndepSet (S : Set _))
    (a : Word n) (b : Bool) :
    ∑ y ∈ S, 2^(n + if b then dist a y else n-dist a y) ≤ (if b then 11 else 10)^n := by
  classical
  have eq (y : Word n) :
      (∏ i, reward b (a i) (y i)) = 2^(n + if b then dist a y else n-dist a y) := by
    let M := univ.filter fun i => far (a i) (y i)
    have cardM : M.card = dist a y := rfl
    have split : (univ.filter fun i => ¬far (a i) (y i)).card = n-M.card := by
      have z := card_filter_add_card_filter_not (s:=univ) (fun i => far (a i) (y i))
      simp only [card_univ,Fintype.card_fin] at z
      change M.card + _ = n at z
      omega
    have factor (i : Fin n) : reward b (a i) (y i) =
        2 * (if decide (far (a i) (y i)) = b then 2 else 1) := by
      unfold reward; split <;> decide
    simp_rw [factor]
    rw [prod_mul_distrib,prod_ite]
    cases b <;> simp [split,←cardM,M,pow_add]
  simpa only [eq,prod_const,card_univ,Fintype.card_fin] using mixed_moment S ind a (fun _ => b)

theorem near_cap {n} (S : Finset (Word n)) (hi : (strongPow (cycleGraph 7) n).IsIndepSet (S : Set _))
    (a : Word n) :
    (S.filter fun y => dist a y ≤ 2*n/5).card * 2^(n+3*n/5) ≤ 10^n := by
  classical
  let T := S.filter fun y => dist a y ≤ 2*n/5
  have sub : T ⊆ S := filter_subset _ _
  have cap := uniform_moment T (fun _ h _ g => hi (sub h) (sub g)) a false
  have le : ∑ _y ∈ T, 2^(n+3*n/5) ≤ ∑ y ∈ T, 2^(n+(n-dist a y)) := by
    apply sum_le_sum; intro y hy
    have d := (mem_filter.mp hy).2
    exact Nat.pow_le_pow_right (by decide) (by omega)
  simpa [T] using le.trans cap

theorem far_cap {n} (S : Finset (Word n)) (hi : (strongPow (cycleGraph 7) n).IsIndepSet (S : Set _))
    (a : Word n) :
    (S.filter fun y => 3*n ≤ 4*dist a y).card * 2^(n+3*n/4) ≤ 11^n := by
  classical
  let T := S.filter fun y => 3*n ≤ 4*dist a y
  have sub : T ⊆ S := filter_subset _ _
  have cap := uniform_moment T (fun _ h _ g => hi (sub h) (sub g)) a true
  have le : ∑ _y ∈ T, 2^(n+3*n/4) ≤ ∑ y ∈ T, 2^(n+dist a y) := by
    apply sum_le_sum; intro y hy
    have d := (mem_filter.mp hy).2
    exact Nat.pow_le_pow_right (by decide) (by omega)
  simpa [T] using le.trans cap
end Wave15Annulus

namespace Wave15Annulus
open Finset SimpleGraph OMA.S_itp_shannon_capacity_c7 Classical Wave15Geometry
open scoped BigOperators

private def selected (t : Bool) (x y : Fin 7) : Prop :=
  let f : Fin 7 := if t then 2 else 3
  x-y=f ∨ x-y= -f
private instance (t x y) : Decidable (selected t x y) := by unfold selected; infer_instance

private def profileWeight (t b : Bool) : Fin 7 → ℕ :=
  if t then (if b then ![0,1,1,0,1,1,1] else ![1,1,0,2,0,1,1])
  else (if b then ![0,1,0,2,0,1,1] else ![1,1,1,0,1,1,1])
private def value (b t : Bool) (x y : Fin 7) : ℕ :=
  if decide (selected t x y) = b then 2 else 1

private theorem profile_inc : ∀ b t x y, value b t x y ≤
    ∑ e, if hit x e y then profileWeight t b e else 0 := by decide +kernel
private theorem profile_total : ∀ t b, ∑ e, profileWeight t b e = if b then 5 else 6 := by decide +kernel

theorem profile_moment {n} (S : Finset (Word n)) (hi : (strongPow (cycleGraph 7) n).IsIndepSet (S : Set _))
    (a : Word n) (p : Fin n → Bool) (b : Bool) :
    ∑ y ∈ S, 2^(if b then hits p a y else n-hits p a y) ≤ (if b then 5 else 6)^n := by
  classical
  have eq (y : Word n) : (∏ i, value b (p i) (a i) (y i)) =
        2^(if b then hits p a y else n-hits p a y) := by
    let M := univ.filter fun i => selected (p i) (a i) (y i)
    have cardM : M.card = hits p a y := rfl
    have split : (univ.filter fun i => ¬selected (p i) (a i) (y i)).card = n-M.card := by
      have z := card_filter_add_card_filter_not (s:=univ) (fun i => selected (p i) (a i) (y i))
      simp only [card_univ,Fintype.card_fin] at z
      change M.card + _ = n at z
      omega
    unfold value
    rw [prod_ite]
    cases b <;> simp [split,←cardM,M]
  simpa only [eq,profile_total,prod_const,card_univ,Fintype.card_fin] using
    cover_major S hi a (fun i => profileWeight (p i) b) (fun i => value b (p i) (a i))
      (fun i y => profile_inc b (p i) (a i) y)

theorem hit_low_cap {n} (S : Finset (Word n)) (hi : (strongPow (cycleGraph 7) n).IsIndepSet (S : Set _))
    (a : Word n) (p : Fin n → Bool) :
    (S.filter fun y => hits p a y ≤ n/8).card * 2^(n-n/8) ≤ 6^n := by
  classical
  let T := S.filter fun y => hits p a y ≤ n/8
  have sub : T ⊆ S := filter_subset _ _
  have cap := profile_moment T (fun _ h _ g => hi (sub h) (sub g)) a p false
  have le : ∑ _y ∈ T, 2^(n-n/8) ≤ ∑ y ∈ T, 2^(n-hits p a y) := by
    apply sum_le_sum; intro y hy
    have d := (mem_filter.mp hy).2
    exact Nat.pow_le_pow_right (by decide) (by omega)
  simpa [T] using le.trans cap

theorem hit_high_cap {n} (S : Finset (Word n)) (hi : (strongPow (cycleGraph 7) n).IsIndepSet (S : Set _))
    (a : Word n) (p : Fin n → Bool) :
    (S.filter fun y => 3*n ≤ 5*hits p a y).card * 2^(3*n/5) ≤ 5^n := by
  classical
  let T := S.filter fun y => 3*n ≤ 5*hits p a y
  have sub : T ⊆ S := filter_subset _ _
  have cap := profile_moment T (fun _ h _ g => hi (sub h) (sub g)) a p true
  have le : ∑ _y ∈ T, 2^(3*n/5) ≤ ∑ y ∈ T, 2^(hits p a y) := by
    apply sum_le_sum; intro y hy
    have d := (mem_filter.mp hy).2
    exact Nat.pow_le_pow_right (by decide) (by omega)
  simpa [T] using le.trans cap
end Wave15Annulus

namespace Wave15Profile
open Finset SimpleGraph Classical OMA.S_itp_shannon_capacity_c7
open Wave15Geometry Wave15Annulus
open scoped BigOperators

private theorem scale_tail (v e t s : ℕ) (ht : 0<t)
    (block : 8*2^10*v^2000*1000^2000 ≤ 3317^2000*2^e)
    (cap : s*2^(e*t) ≤ v^(2000*t)) :
    8*2^(10*t)*s*1000^(2000*t) ≤ 3317^(2000*t) := by
  have four : 8 ≤ 8^t := calc
    8 = 8^1 := by norm_num
    _ ≤ _ := Nat.pow_le_pow_right (by decide) ht
  have powbound := Nat.pow_le_pow_left block t
  simp only [mul_pow,←pow_mul] at powbound
  apply Nat.le_of_mul_le_mul_right (c:=2^(e*t)) _ (by positivity)
  calc
    _ = (8 * 2^(10*t)) * (s * 2^(e*t)) * 1000^(2000*t) := by ring
    _ ≤ (8^t * 2^(10*t)) * v^(2000*t) * 1000^(2000*t) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_right _ four) cap)
    _ ≤ _ := powbound

private theorem real_tail {t s : ℕ} (h : 8*2^(10*t)*s*1000^(2000*t) ≤ 3317^(2000*t)) :
    (s:ℝ) ≤ (3317/1000:ℝ)^(2000*t)/(8*2^(10*t)) := by
  rw [le_div_iff₀ (by positivity),div_pow,le_div_iff₀ (by positivity)]
  have h' : (8:ℝ)*2^(10*t)*s*1000^(2000*t) ≤ 3317^(2000*t) := by exact_mod_cast h
  linarith only [h']

theorem disperse {n} (dv : 200000∣n) (hn : 2000≤n) (D : Finset (Word n))
    (ind : (strongPow (cycleGraph 7) n).IsIndepSet (D : Set _)) (rich : richFibers D) : profiles D := by
  classical
  obtain ⟨t,ht⟩ := (show 2000∣n from dvd_trans (by decide : 2000∣200000) dv)
  have tpos : 0<t := by omega
  intro x hx F hF A hA
  let S := fiber D x F
  have hs : (strongPow (cycleGraph 7) n).IsIndepSet (S : Set _) :=
    fun _ hu _ hv => ind (mem_filter.mp hu).1 (mem_filter.mp hv).1
  let L (a : Word n) := S.filter fun y => dist a y ≤ 2*n/5
  let U (a : Word n) := S.filter fun y => 3*n ≤ 4*dist a y
  let cost := (3317/1000:ℝ)^n/(8*2^(n/200))
  have low (a) : ((L a).card:ℝ) ≤ cost := by
    have cap := near_cap S hs a
    change (L a).card * 2^(n+3*n/5) ≤ 10^n at cap
    rw [show n+3*n/5=3200*t by omega,show 10^n=10^(2000*t) by rw [ht]] at cap
    have b := scale_tail 10 3200 t (L a).card tpos (by decide +kernel) cap
    change ((L a).card:ℝ) ≤ (3317/1000:ℝ)^n/(8*2^(n/200))
    rw [show n/200=10*t by omega,show (3317/1000:ℝ)^n=(3317/1000:ℝ)^(2000*t) by rw [ht]]
    exact real_tail b
  have up (a) : ((U a).card:ℝ) ≤ cost := by
    have cap := far_cap S hs a
    change (U a).card * 2^(n+3*n/4) ≤ 11^n at cap
    rw [show n+3*n/4=3500*t by omega,show 11^n=11^(2000*t) by rw [ht]] at cap
    have b := scale_tail 11 3500 t (U a).card tpos (by decide +kernel) cap
    change ((U a).card:ℝ) ≤ (3317/1000:ℝ)^n/(8*2^(n/200))
    rw [show n/200=10*t by omega,show (3317/1000:ℝ)^n=(3317/1000:ℝ)^(2000*t) by rw [ht]]
    exact real_tail b
  let P (a : Word n × (Fin n → Bool)) := S.filter fun y => hits a.2 a.1 y ≤ n/8
  let Q (a : Word n × (Fin n → Bool)) := S.filter fun y => 3*n ≤ 5*hits a.2 a.1 y
  have pLow (a) : ((P a).card:ℝ) ≤ cost := by
    have cap := hit_low_cap S hs a.1 a.2
    change (P a).card * 2^(n-n/8) ≤ 6^n at cap
    rw [show n-n/8=1750*t by omega,show 6^n=6^(2000*t) by rw [ht]] at cap
    have b := scale_tail 6 1750 t (P a).card tpos (by decide +kernel) cap
    change ((P a).card:ℝ) ≤ (3317/1000:ℝ)^n/(8*2^(n/200))
    rw [show n/200=10*t by omega,show (3317/1000:ℝ)^n=(3317/1000:ℝ)^(2000*t) by rw [ht]]
    exact real_tail b
  have pUp (a) : ((Q a).card:ℝ) ≤ cost := by
    have cap := hit_high_cap S hs a.1 a.2
    change (Q a).card * 2^(3*n/5) ≤ 5^n at cap
    rw [show 3*n/5=1200*t by omega,show 5^n=5^(2000*t) by rw [ht]] at cap
    have b := scale_tail 5 1200 t (Q a).card tpos (by decide +kernel) cap
    change ((Q a).card:ℝ) ≤ (3317/1000:ℝ)^n/(8*2^(n/200))
    rw [show n/200=10*t by omega,show (3317/1000:ℝ)^n=(3317/1000:ℝ)^(2000*t) by rw [ht]]
    exact real_tail b
  let G (y : Word n) := ∀ a∈A, (2*n/5 < dist a.1 y ∧ 4*dist a.1 y < 3*n) ∧
    (n/8 < hits a.2 a.1 y ∧ 5*hits a.2 a.1 y < 3*n)
  have cover : (S.filter fun y => ¬G y) ⊆ A.biUnion (fun a => (L a.1 ∪ U a.1) ∪ (P a ∪ Q a)) := by
    intro y hy
    obtain ⟨hy,fail⟩ := mem_filter.mp hy
    simp only [G,not_forall,exists_prop,not_and_or,not_lt] at fail
    obtain ⟨a,ha,h⟩ := fail
    apply mem_biUnion.mpr ⟨a,ha,?_⟩
    simp only [mem_union]
    rcases h with (h|h)|(h|h)
    · exact Or.inl (Or.inl (mem_filter.mpr ⟨hy,h⟩))
    · exact Or.inl (Or.inr (mem_filter.mpr ⟨hy,h⟩))
    · exact Or.inr (Or.inl (mem_filter.mpr ⟨hy,h⟩))
    · exact Or.inr (Or.inr (mem_filter.mpr ⟨hy,h⟩))
  have bad_nat := (card_le_card cover).trans (Finset.card_biUnion_le.trans
    (sum_le_sum fun a _ => (Finset.card_union_le _ _).trans
      (add_le_add (Finset.card_union_le (L a.1) (U a.1)) (Finset.card_union_le (P a) (Q a)))))
  have bad : ((S.filter fun y => ¬ G y).card:ℝ) ≤
      ∑ a∈A, ((((L a.1).card:ℝ)+(U a.1).card) + ((P a).card+(Q a).card)) := by
    exact_mod_cast bad_nat
  have pair := sum_le_sum (s:=A) fun a _ =>
    add_le_add (add_le_add (low a.1) (up a.1)) (add_le_add (pLow a) (pUp a))
  have bounds := bad.trans pair
  simp only [sum_const,nsmul_eq_mul] at bounds
  have sumCap : 2*((S.filter fun y => ¬G y).card:ℝ) ≤ (3317/1000:ℝ)^n := calc
    _ ≤ 2*(A.card*((cost+cost)+(cost+cost))) := by linarith only [bounds]
    _ ≤ 2*(2^(n/200)*((cost+cost)+(cost+cost))) := by
      gcongr
      exact_mod_cast hA
    _ = _ := by dsimp [cost]; field_simp; ring
  have density : (3317/1000:ℝ)^n < S.card := Nat.lt_of_floor_lt (rich x hx F hF)
  have half : 2*(S.filter fun y => ¬ G y).card ≤ S.card := by
    exact_mod_cast sumCap.trans density.le
  have total := card_filter_add_card_filter_not (s:=S) G
  change S.card ≤ 2*(S.filter G).card
  omega

end Wave15Profile

namespace Wave15Site
open Finset OMA.S_itp_shannon_capacity_c7 SimpleGraph Wave15Geometry Classical

theorem zero_hits {n} (p : Fin n → Bool) (x y : Word n) :
    hits p x y = 0 ↔ compatible p x y := by
  classical
  simp [hits,compatible,Finset.filter_eq_empty_iff,not_or]

private def typed {n} (r q : ℕ) (D : Finset (Word n)) : Prop :=
  ∀ x ∈ D, ∀ F : Finset (Fin n), F.card ≤ 2+n/100000 → ∀ p : Fin n → Bool,
    2^(n/q) < (D.filter fun y => (∀ i ∈ F, x i=y i) ∧ compatible p x y ∧
      Wave15Geometry.dist x y ≤ n/r).card

/-- Convert the separate packing estimates to the common list of typed radius/price pairs. -/
theorem site_h1
    (extract : ∀ n : ℕ, 200000 ∣ n → 101 ∣ n → 2000 ≤ n → ∀ C : Finset (Word n),
      (strongPow (cycleGraph 7) n).IsIndepSet (C : Set _) →
      ∃ D ⊆ C, parentRows D ∧ typed 21 2000 D ∧ typed 25 8000 D ∧ typed 27 40000 D ∧
        richFibers D ∧ (C.card:ℝ) ≤ D.card + 120000000000*(6635/2000:ℝ)^n)
    (disperse : ∀ {n : ℕ}, 200000 ∣ n → 2000 ≤ n → ∀ D : Finset (Word n),
      (strongPow (cycleGraph 7) n).IsIndepSet (D : Set _) → richFibers D → profiles D) :
    OMA.R_itp_shannon_capacity_c7_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n dv da hn C hi
  obtain ⟨D,sub,old,r21,r25,r27,rich,sz⟩ := extract n dv da hn C hi
  have ind : (strongPow (cycleGraph 7) n).IsIndepSet (D : Set _) :=
    fun _ h _ g => hi (sub h) (sub g)
  have prof := disperse dv hn D ind rich
  refine ⟨D,sub,?_,sz⟩
  intro x hx F hF
  refine ⟨rich x hx F hF,?_,?_,prof x hx F hF⟩
  · have ordinary := old x hx F hF none
    simpa [fiber,Finset.filter_filter,Wave15Geometry.dist] using ordinary
  · intro p rq hr
    have get (r q : ℕ) (base : 2^(n/q) < (D.filter fun y => (∀ i ∈ F, x i=y i) ∧
        compatible p x y ∧ Wave15Geometry.dist x y ≤ n/r).card) :
        2^(n/q) < ((fiber D x F).filter fun y => hits p x y=0 ∧ Wave15Geometry.dist x y ≤ n/r).card := by
      simpa only [fiber,Finset.filter_filter,zero_hits] using base
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl
    · exact get 7 101 (by simpa using old x hx F hF (some p))
    · exact get _ _ (r21 x hx F hF p)
    · exact get _ _ (r25 x hx F hF p)
    · exact get _ _ (r27 x hx F hF p)
end Wave15Site

theorem OMA.solution : OMA.R_itp_shannon_capacity_c7_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  apply Wave15Site.site_h1 _ Wave15Profile.disperse
  intro n dv da hn C hi
  obtain ⟨D,sub,old,r21,r25,r27,rich,sz⟩ := Wave15Joint.extract dv da hn C hi
  refine ⟨D,sub,?_,r21,r25,r27,rich,sz⟩
  intro x hx F hF t
  apply lt_of_lt_of_le (old x hx (⟨F,hF⟩,t)) (Finset.card_le_card ?_)
  intro y hy
  have member := Finset.mem_filter.mp hy
  apply Finset.mem_filter.mpr
  refine ⟨member.1, member.2.1, ?_⟩
  cases t <;> exact member.2.2
