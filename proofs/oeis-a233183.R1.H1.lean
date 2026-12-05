import OMAReductions.R_oeis_a233183_R1

open OMA.S_oeis_a233183

private def periodMask (d : ℕ) := (2^(d*(32768/d+1))-1)/(2^d-1)
private def periods := (List.range 254).map (fun i => i+2)
private def checks (d : ℕ) := decide (0 < d ∧
  periodMask d % 2^d = 1 ∧
  (periodMask d >>> d) % 2^(32768-d) = periodMask d % 2^(32768-d))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1800000 in
private theorem allPeriods : periods.all checks = true := by decide +kernel

private theorem marks (d : ℕ) (hd : d ∈ periods) (n : ℕ) (hn : n < 32768) :
    (periodMask d).testBit n = true ↔ d ∣ n := by
  obtain ⟨hp, hlow, hshift⟩ : 0 < d ∧ periodMask d % 2^d = 1 ∧
      (periodMask d >>> d) % 2^(32768-d) = periodMask d % 2^(32768-d) :=
    of_decide_eq_true (List.all_eq_true.mp allPeriods d hd)
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases ht : n < d
    · have h := congrArg (fun w : ℕ => w.testBit n) hlow
      simp only [Nat.testBit_mod_two_pow, ht, decide_true, Bool.true_and] at h
      rw [h, Nat.testBit_one_eq_true_iff_self_eq_zero]
      constructor
      · rintro rfl
        exact dvd_zero _
      · intro hv
        by_contra hn'
        have := Nat.le_of_dvd (Nat.pos_of_ne_zero hn') hv
        omega
    · have hb : n-d < 32768-d := by omega
      have h := congrArg (fun w : ℕ => w.testBit (n-d)) hshift
      simp only [Nat.testBit_mod_two_pow, hb, decide_true, Bool.true_and, Nat.testBit_shiftRight,
        Nat.add_sub_of_le (show d ≤ n by omega)] at h
      rw [h, ih (n-d) (by omega) (by omega), Nat.dvd_sub_iff_left (by omega) (dvd_refl d)]

private def unionMask : List ℕ → ℕ
  | [] => 0
  | d :: ds => periodMask d ||| unionMask ds

private theorem union_spec (ds : List ℕ) (n : ℕ) :
    (unionMask ds).testBit n = true ↔ ∃ d ∈ ds, (periodMask d).testBit n = true := by
  induction ds with
  | nil => simp [unionMask]
  | cons d ds ih => simp [unionMask, ih]

private def bits : ℕ := 2699777665545821821380008993952308306372144542515865821943225261472669257528010863576418593567585874095822045697424220371363367044880260622361628032988257293730106765399063700035681805044638414846213653709610817482205063285143127207982977751371724980318096948033339549531791476477196518066101907182072015250518126437707111127636001339869723144778160661990463281980138855318894632898988299705309521572719934223008590101195353004869668480787439540851239750047505829942060786127547691504497216867294676956795600963117238100260205025053521094937177620846742900448338290014020247535749836558282774134745852967074804888829073740293205215537546621335403656479005235224828916178459345792703177331671838915634095475205818296921124427729354271044750902207386710229689000716275319790543632705736200981979977685129097450726918301536099130890216611781971271385157427206135867706250867955511975847637353311350224260224924151886001199280452454014349407123730547776545395113473650163341206201881683108819786903596533404685883042831502139056876653348875375322731555268745409745838555152901567020751601699164451606083986616555466835143961138040510544118471018182775806493095636896212611088968789682553602390652980313547747769955567536916626140245910320588918210729343118344345663123831142673984187065740052927413604944705004807880547798375489969811128510434957669062843656109316945944631327244525077332875766901759863795306906318322658680750267935802451596875362527496466729177645321684201519714821200290171651062364297343174449720947370033063603458002938173994688045780751814947879961202253933666662761792035005069655248821005075289728114224622916852829132774373236449843165896762001773027915323303731756743410355812509183645931184885485239848879421201132748850724321457865882093638290828689201463838058267498409082643829327595455064854990819502551963402562185067230231025718434653108619784231672464975264950286708114101482585700559011204632189505914803743019258459106650729810547442842548473015621567390559674861200728680710931514597256814427207534935361707457818936359059359473420081132301393482785655054003081205450522610018000675707541457993857209230579027950595978036493737512919329664459282217413037383915983834687892465602883934659674863488356882601436845966105256742785327235742161413302728550720785419725705269115441765868696422995797582277315854466772383305509636887891466118913514002322003498361844201231982243724326835477436255529691554803833510631369041592154873542700035760221762870664054487434760345834703308166828675190386742186738620038916904950127560926217101576607088269723790257483510571789594654782447148077123914279591241553208608959770040621029597820840504186316633329346253661974102309637008615370779867268140977994328073270694656518038152675849947705988275357942947267815443566530051192229953538717176992538917781462469446915338186633706536662974231705953841539556145149844670172712073313340893381623710235205260419839432021960438827224164962481315940608561551083248766408702345206012536310584674954644637746695568893763846317275416242798010243958293319118020690397686752958996838769067862019522089194055442523257646046098939981428114208550092239100504926754496535931616579978029169418797422380064383118476877670478352701766658282487137638646367876643169339898618800523335603725247874837090148687367645683165693471235416502024765263311982487670494390732135910102980621447144638984568913884231542272117499770517450052843299781131934590858538534282203859772940260358900150164685700896324488776333568034419305728542842761025214728509172351693700789172832886060348261821993505540394517916433568976545807716745510017277963147673294194911838699438685358991068195449717019358253163321388010895152799552906174694123114879504125417711607968433326671539590427792078756082741852376027402081698603442560329463794735319099318916600912706139396097901690283756529616650704370499824285336559039148522484284899904932835296515779355202970903651248101139577563526393211775756844531652442453665925841964770131717588039258506072852337426668017742514082382690212885853350854622967663224773729357396839570191639344005177690452883374054971924940458520351756971247808993269182889039586692699378385167999025821269090828448111270383423969747389585748436038319034755604017073883394600750767882224864069016656479953594932216587888174497404818723903522668632896775409068113446785155540366122213376999668905402388636497592223842552237507926649891779623028966981251256488686445636679351777608167546447648843715499427668280868446197850337503011534046023786157530998196391426483919923988995632258403923056271165388275789641883511446060126937199636152723706999370843392590709741130369087035808520441219184016156189046459949794621803393633498625015896717814662345964699252189958538873035287322746062126058306980092464146895862825813617555317932348130885787982010159532749829085647235640156918388426573201199083499965847326515489004422802767880838137147695844362932716061200664136100228294977671859136847337877405568575757743083224179293916951566176207006113324319464195891789374199868382939493337544846172327070770320658977764762391235165075950293281456128267062923061035707428392019929758720511863440630677233836469464227119210624079535555996732882707865628702861660023638815595468945228915595942724246737893674575670212103151627323327662083165702736135324510155093793888377390743692951461818812963177203154597459490200631640331107058679665838290705101235163335248307315112192136483563633159152313102420693365450489353314346019886912191397602117355765483508821903129474028391898821361042568345968654539086076967759086904785112207827182912291042651620505101371753764992430348115591884356314985609485011427688146510984055142533686780682827784843612421166903757502672961128946531889396024114879217731961315727567930552567007616720543521781664761584629679227538656388329095970232240682084992313167735015409729082145908847173013226946316775855897495626451011582795425189633651671446924133605513649137873361312309903222900425488492221539352084668149898034289730219230062579042743804884265339779028867939627917128672959840088384433113664890020565571588467902084472385462343152918176519137532162561056288403721444909820836291039041713176962053406026143365355615177039223531400649843777888784479951099042747703941991486509867610494221069423353020039726437686493970393004983426058969537705779083792435939336194945351732573275544250610048142536952262315356317584151459630928394685329476788283468361297162103101169631918088949862561753766619942887738069193080029719337890886952138836211872548137263378530873950525055735186188085723616876434157203189885029918122933429706411657334466622983771576541223443796045152205065604899642336543674456963654930452753425344126150536793546840919545349340909048753987113107277195077500218689959345580147401052901382152982022931181191048326986514065676356978428360269794096940263473918490132802325105819425804387523755147672128436111454063592798024012795743549902765467260898788197652883370988496257698592954153283928410991721250295361111507869643078875764336085187624293950374750141005792956598949630428816344045893841257371493321553242404122943142673315185207045156937074227674105319969213762951492050828445867150291830948715278872353694641057937188101161654067401664326613802483968337815286385954116151828608945755749445243546284501700511998493847991269762125240854675895835698533019515797542004541503159192237124120888194142530132064692723694518897941880101316792853127638761014592784664255906698123759811503959024531504636131649709547102948664418494120932207162864554459932011697238269948265126616863106172111949807702270685489354347908921031206640832375371821881501507819023244835391612258759444259252325091892794338908055579675450149883354804544129180852172730495673876919817439542683416590457862610388443662234892080482752189376006997821776120488802743679073903855566635965220970411334192395467912285372130244165682546531340334520119019272959603420437385304913207388002723779722864121326913811269169444579487239733106026178358109389729132997722877913419417993536623310320381418195066447756452017011235401192181809634817668040687326854060181431841025593270994125296761232354775325410223563834806936760115183524554373161685666019251836629972584340630449275595902915621101398076453218160785311802292182523376931027765479826279283440731881855615473170693416427562447441696215122576069818226733362693772945140139395476021670948653889297264786346530584035460476922490314249817126107014447744207875034210225095188667146175465767323295734478276645618583678310730368275902615425243489991719869076972631786502845943602902257033500586150584544706227048383744975303761023976540274423345804226904272783158517212564001061935543502798561809532091557169081217248403608753238837131305165249426959232354157936689635054987797316362770173470336898449613134905893021270446515022179322461716800871613499742544209729130371364250486982255962959431709940372758031983387525377292334222041263520038883224083979626255395186495797529867395138249868255983365469563571236569734631096927912486542110840992869304782292339595007924604874083422195391218670697361399998679989704517874987527490260791212443841445854390246026893975628831304461976039916735775569992106086452461278044225829802824376869965882519773989429334644743631992334824205709842348894484787925222455516353883387383396098844431727387788620819736912890854565531896486964780512030827130389521673527555014676160740787882555215768395689500698455919984150099234644930895068336363247831164538435419344513739259611588742355071260130726819087660245108785743529830521154823049706542025930096742144055491009276806882604553013202817123791792938516132401830443060813503710127185240394954449547546337298751624024610663164844702598016669993490966308537481992344606267816771142063735457022953647808288354682858946792225079597392899902941356

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1800000 in
private theorem sieve_eq : bits >>> 256 =
    (((2^32768-1) ^^^ (unionMask periods % 2^32768)) >>> 256) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1800000 in
private theorem bit_prime (n : ℕ) (hb : n < 32768) : bits.testBit n = true ↔ n.Prime := by
  by_cases h : n < 256
  · have ht : ∀ i : Fin 256, bits.testBit i.val = true ↔ i.val.Prime := by decide +kernel
    exact ht ⟨n,h⟩
  have he := congrArg (fun w : ℕ => w.testBit (n-256)) sieve_eq
  simp only [Nat.testBit_shiftRight, Nat.add_sub_of_le (show 256 ≤ n by omega),
    Nat.testBit_xor, Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one, hb, decide_true,
    Bool.true_and, Bool.true_xor] at he
  rw [he, Bool.not_eq_true']
  have hperiod (d : ℕ) : d ∈ periods ↔ 2 ≤ d ∧ d ≤ 255 := by
    simp only [periods, List.mem_map, List.mem_range]
    constructor
    · rintro ⟨x,hx,rfl⟩
      omega
    · rintro ⟨hx,hy⟩
      exact ⟨d-2, by omega, by omega⟩
  constructor
  · intro hv
    apply Nat.prime_def_le_sqrt.mpr
    refine ⟨by omega, ?_⟩
    intro d hd hle hdiv
    have hroot : n.sqrt < 256 := Nat.sqrt_lt.mpr (by omega)
    have hm := (hperiod d).mpr ⟨hd,by omega⟩
    have ht := (union_spec periods n).mpr ⟨d,hm,(marks d hm n hb).mpr hdiv⟩
    simp_all
  · intro hp
    cases hv : (unionMask periods).testBit n with
    | false => rfl
    | true =>
      obtain ⟨d,hd,hh⟩ := (union_spec periods n).mp hv
      have hl := (hperiod d).mp hd
      have h1 := Nat.prime_def_lt.mp hp |>.2 d (by omega) ((marks d hd n hb).mp hh)
      omega

-- Consecutive prime gaps certify the zero-indexed lookup table.
private def valueWord (j : ℕ) : ℕ :=
  (if j < 16 then (if j < 8 then (if j < 4 then (if j < 2 then (if j < 1 then 2706518166530124440671683594342531289929296561419454426544313631567253462705110500689552902796087302315795780276658150334466 else 6425411957502265628641870282577055965204768500952036135259149465130940318935610260773960931263525086597779170369473518592137) else (if j < 3 then 10392232003053543404083659371196705077742122427158697459479453759506545194252955077350591974524298172537272962018309015314745 else 14854889420002583983624603258433325440317778149811225498199076274510803993260854077659534001061073488030696072598367693251069)) else (if j < 6 then (if j < 5 then 19441540227752743493727975167390779247930921616160995435660521160753171364455434023119241951393844777109222908920237016195799 else 24028160772914498678748328080403034262475955348293220275270006904106595223570489605568685126163886493837618568278871396262835) else (if j < 7 then 29399886158155647748477410775218333361196211700772440207145277709074611995682372882586514255570558078481673829153465074689171 else 33449368464241230335281659580966555098909296092904221558643708804397314784601364159057109435608875000114718976677241620178323))) else (if j < 12 then (if j < 10 then (if j < 9 then 38779787942656470231614139173522241427678926169314523854746887780113217213276757977538830478149203015325875061710352804439637 else 43986208985582335021837848625057049970225564751543799940787430987397468935963442645366965659718849801616820916562213775091543) else (if j < 11 then 49110043425368277695332856387608637251552852508003718375314771928155420059257098180743801223874629155569038714045527558400083 else 54894979234291128851815432686700980104363992547159940553024266923706518300299991917340591422072296296247622402149394735032653)) else (if j < 14 then (if j < 13 then 59109740665407128047687698060167801348609041164471388088199922474260916159799208459130175625678172953354452393921552505956963 else 65431860103902535670811154228961238660761008707273295356589352844563964126842816407521905411001085265489815482012188843502399) else (if j < 15 then 70514343243904762433250629790204048913568912255504332270149167413608700024139314326938641671357529698347735970013320714234977 else 75844742545414097112167667386759090598064997753075214706390000161155528567550249824160377528516891573595442251438985143332201)))) else (if j < 24 then (if j < 20 then (if j < 18 then (if j < 17 then 81051214033375629624048102408296091876505716764048918228192514708633304913642755329794761705953132835321116949019923665628761 else 87001428959940344792468044647761541731445318491849569304065082520701731359204248620213937988918825506181851282694336773058393) else (if j < 19 then 92579749475650830764702382489865278181214484712303635343311892686528250330928285886113142984759434616171762216992423631876217 else 98158090162725112296602419295055047496485788437601455567093360421691523559158090414506306245760081124999400446384582809465219)) else (if j < 22 then (if j < 21 then 103529865990538627201192286433965332153075301014888676808387350591792406324407166596886014199082859764411228365680953833943703 else 109686691178558489555971270741546217407821867336848070217877639301642486823822279192247875989463177376237349601725432777143197) else (if j < 23 then 115141073782724194363932032255636657093917531589818765093075649449554927267916433095515140194896055141412302956143859709162699 else 120843372552091471398802305647901421199644168824583440836529463529595697102736772247968807306238943157846029951106516283749837))) else (if j < 28 then (if j < 26 then (if j < 25 then 126710970619701432774346661300850724233243885244539128390498911007765390879737884553560195008120075590050094624257002169972443 else 131793448713783489495739642810417877616895878723395110516972523416084506845755418810087257261550534172940244153957310521210879) else (if j < 27 then 138446126408498097706089846721025146443060353218529770566205001456198689810750398627132476491585894319829841492474459785771253 else 144024482225943059276107928340916991556859861088855916124699869620760318166048875329154558736803394780731141829203053831961135)) else (if j < 30 then (if j < 29 then 149850744121676156946790478889585050380142529369155003476066101533923461081684595310579507627369886730453285974480717414464321 else 156214194694749100582450902283450319261121145547575086936909055448358981590120861767848554634502319195587820568783018557193331) else (if j < 31 then 162247041623570212560261002669160192821143366768076455034000881952116022309746789498609875678362847580339161015928786280201621 else 1318256509590029727106420378760505736891)))))

private def value (i : ℕ) := (valueWord (i/32) >>> (13*(i%32))) % 8192

private def checkGap (i : ℕ) : Bool :=
  let q := value i
  let r := value (i+1)
  decide (q < r ∧ r ≤ 32768 ∧ (bits >>> q) % 2^(r-q) = 1)

private theorem gap_primes {q r : ℕ} (hqr : q < r) (hb : r ≤ 32768)
    (hword : (bits >>> q) % 2^(r-q) = 1) (t : ℕ) (ht : t < r-q) :
    (q+t).Prime ↔ t = 0 := by
  have he := congrArg (fun w : ℕ => w.testBit t) hword
  simp only [Nat.testBit_mod_two_pow, ht, decide_true, Bool.true_and, Nat.testBit_shiftRight] at he
  rw [← bit_prime (q+t) (by omega), he, Nat.testBit_one_eq_true_iff_self_eq_zero]

private theorem gap_count {q r : ℕ} (hqr : q < r) (hb : r ≤ 32768)
    (hw : (bits >>> q) % 2^(r-q) = 1) : Nat.count (fun d => (q+d).Prime) (r-q) = 1 := by
  rw [Nat.count_eq_card_filter_range]
  have he : ((Finset.range (r-q)).filter fun k => (q+k).Prime) = {0} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨hk,hp⟩
      exact (gap_primes hqr hb hw k hk).mp hp
    · rintro rfl
      exact ⟨by omega, (gap_primes hqr hb hw 0 (by omega)).mpr rfl⟩
  rw [he, Finset.card_singleton]

private def gapBlock (j : ℕ) := (List.range 50).all (fun i => checkGap (50*j+i))

private theorem gap_0 : gapBlock 0 = true := by decide +kernel
private theorem gap_1 : gapBlock 1 = true := by decide +kernel
private theorem gap_2 : gapBlock 2 = true := by decide +kernel
private theorem gap_3 : gapBlock 3 = true := by decide +kernel
private theorem gap_4 : gapBlock 4 = true := by decide +kernel
private theorem gap_5 : gapBlock 5 = true := by decide +kernel
private theorem gap_6 : gapBlock 6 = true := by decide +kernel
private theorem gap_7 : gapBlock 7 = true := by decide +kernel
private theorem gap_8 : gapBlock 8 = true := by decide +kernel
private theorem gap_9 : gapBlock 9 = true := by decide +kernel
private theorem gap_10 : gapBlock 10 = true := by decide +kernel
private theorem gap_11 : gapBlock 11 = true := by decide +kernel
private theorem gap_12 : gapBlock 12 = true := by decide +kernel
private theorem gap_13 : gapBlock 13 = true := by decide +kernel
private theorem gap_14 : gapBlock 14 = true := by decide +kernel
private theorem gap_15 : gapBlock 15 = true := by decide +kernel
private theorem gap_16 : gapBlock 16 = true := by decide +kernel
private theorem gap_17 : gapBlock 17 = true := by decide +kernel
private theorem gap_18 : gapBlock 18 = true := by decide +kernel
private theorem gap_19 : gapBlock 19 = true := by decide +kernel

private theorem gapBlocks (j : Fin 20) : gapBlock j.val = true := by
  fin_cases j
  · exact gap_0
  · exact gap_1
  · exact gap_2
  · exact gap_3
  · exact gap_4
  · exact gap_5
  · exact gap_6
  · exact gap_7
  · exact gap_8
  · exact gap_9
  · exact gap_10
  · exact gap_11
  · exact gap_12
  · exact gap_13
  · exact gap_14
  · exact gap_15
  · exact gap_16
  · exact gap_17
  · exact gap_18
  · exact gap_19

private theorem gapAt (i : ℕ) (hi : i < 1000) : checkGap i = true := by
  have h := List.all_eq_true.mp (gapBlocks ⟨i/50, by omega⟩) (i%50) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  change checkGap (50*(i/50)+i%50) = true at h
  rwa [show 50*(i/50)+i%50=i by omega] at h

private theorem indexedCount (i : ℕ) (hi : i ≤ 1000) : Nat.count Nat.Prime (value i) = i := by
  induction i with
  | zero => decide +kernel
  | succ i ih =>
    obtain ⟨hl,hb,hw⟩ : value i < value (i+1) ∧ value (i+1) ≤ 32768 ∧
        (bits >>> value i) % 2^(value (i+1)-value i) = 1 :=
      of_decide_eq_true (gapAt i (by omega))
    have h := Nat.count_add (p := Nat.Prime) (value i) (value (i+1)-value i)
    rwa [Nat.add_sub_of_le hl.le, gap_count hl hb hw, ih (by omega)] at h

private theorem indexed (k : ℕ) (hk : 0 < k) (hb : k ≤ 1000) : Nat.nth Nat.Prime (k-1) = value (k-1) := by
  let i := k-1
  obtain ⟨hl,ht,hw⟩ : value i < value (i+1) ∧ value (i+1) ≤ 32768 ∧
      (bits >>> value i) % 2^(value (i+1)-value i) = 1 :=
    of_decide_eq_true (gapAt i (by dsimp [i]; omega))
  have hp : (value i).Prime := by simpa using (gap_primes hl ht hw 0 (by omega)).mpr rfl
  exact (congrArg (Nat.nth Nat.Prime) (indexedCount (k-1) (by omega)).symm).trans (Nat.nth_count hp)


private def powMod (a m : ℕ) : ℕ → ℕ :=
  Nat.binaryRec (1 % m) fun b _ r =>
    let square := r * r % m
    if b then square * a % m else square

private theorem powMod_eq (a m e : ℕ) : powMod a m e = a ^ e % m := by
  induction e using Nat.binaryRec' with
  | zero => simp [powMod]
  | bit b n hb ih =>
    unfold powMod at ih ⊢
    rw [Nat.binaryRec_eq b n (Or.inr hb), ih]
    cases b
    · simp only [Nat.bit_false, Bool.false_eq_true, if_false]
      rw [Nat.mul_comm 2 n, pow_mul, pow_two]
      exact (Nat.mul_mod _ _ _).symm
    · simp only [Nat.bit_true, if_true]
      rw [Nat.mul_comm 2 n, pow_succ, pow_mul, pow_two]
      rw [← Nat.mul_mod (a ^ n) (a ^ n) m, Nat.mod_mul_mod]

private theorem powMod_eq_one_iff {a m e : ℕ} (hm : 1 < m) :
    powMod a m e = 1 ↔ (a : ZMod m) ^ e = 1 := by
  rw [powMod_eq, ← Nat.cast_pow]
  simpa only [Nat.cast_one, Nat.mod_eq_of_lt hm] using
    (ZMod.natCast_eq_natCast_iff' (a ^ e) 1 m).symm

private structure Certificate where
  prime : ℕ
  generator : ℕ
  factors : List ℕ

private def check (c : Certificate) (verified : List ℕ) : Bool :=
  decide (1 < c.prime) && decide (c.factors.prod = c.prime - 1) &&
    (c.factors.all (fun q => verified.contains q)) &&
    decide (powMod c.generator c.prime (c.prime - 1) = 1) &&
    c.factors.all (fun q => decide (powMod c.generator c.prime ((c.prime - 1) / q) ≠ 1))

private theorem check_sound {verified : List ℕ} (hv : ∀ p ∈ verified, Nat.Prime p)
    {c : Certificate} (h : check c verified = true) : c.prime.Prime := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.contains_eq_mem] at h
  obtain ⟨⟨⟨⟨hp, hprod⟩, hknown⟩, hg⟩, horder⟩ := h
  apply lucas_primality c.prime (c.generator : ZMod c.prime) ((powMod_eq_one_iff hp).mp hg)
  intro q hq hd
  rw [← hprod] at hd
  have hqmem := mem_list_primes_of_dvd_prod hq.prime
    (fun r hr => (hv r (hknown r hr)).prime) hd
  exact fun heq => horder q hqmem ((powMod_eq_one_iff hp).mpr heq)

private def checkAll : List Certificate → List ℕ → Bool
  | [], _ => true
  | c :: cs, verified => check c verified && checkAll cs (c.prime :: verified)

private theorem checkAll_sound (cs : List Certificate) (verified : List ℕ)
    (hv : ∀ p ∈ verified, Nat.Prime p) (h : checkAll cs verified = true) :
    ∀ p ∈ cs.map Certificate.prime, Nat.Prime p := by
  induction cs generalizing verified with
  | nil => simp
  | cons c cs ih =>
    change (check c verified && checkAll cs (c.prime :: verified)) = true at h
    rw [Bool.and_eq_true] at h
    obtain ⟨hc, hs⟩ := h
    have hp := check_sound hv hc
    intro p hmem
    rcases List.mem_cons.mp hmem with rfl | hmem
    · exact hp
    · refine ih (c.prime :: verified) (fun r hr => ?_) hs p hmem
      rcases List.mem_cons.mp hr with rfl | hr
      · exact hp
      · exact hv r hr

private def known_0 : List ℕ := []
private theorem known_0_sound : ∀ q ∈ known_0, Nat.Prime q := by simp [known_0]

private def group_1 : List Certificate := [
  ⟨2, 1, []⟩,
  ⟨3, 2, [2]⟩,
  ⟨5, 2, [2, 2]⟩,
  ⟨7, 3, [2, 3]⟩,
  ⟨11, 2, [2, 5]⟩,
  ⟨13, 2, [2, 2, 3]⟩,
  ⟨17, 3, [2, 2, 2, 2]⟩,
  ⟨19, 2, [2, 3, 3]⟩,
  ⟨23, 5, [2, 11]⟩,
  ⟨29, 2, [2, 2, 7]⟩]
private def known_1 := group_1.map Certificate.prime ++ known_0

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1600000 in
private theorem group_1_checked : checkAll group_1 known_0 = true := by decide +kernel

private theorem known_1_sound : ∀ q ∈ known_1, Nat.Prime q := by
  intro q hq
  rcases List.mem_append.mp hq with h | h
  · exact checkAll_sound _ _ known_0_sound group_1_checked q h
  · exact known_0_sound q h

private def group_2 : List Certificate := [
  ⟨31, 3, [2, 3, 5]⟩,
  ⟨37, 2, [2, 2, 3, 3]⟩,
  ⟨41, 6, [2, 2, 2, 5]⟩,
  ⟨43, 3, [2, 3, 7]⟩,
  ⟨47, 5, [2, 23]⟩,
  ⟨53, 2, [2, 2, 13]⟩,
  ⟨59, 2, [2, 29]⟩,
  ⟨61, 2, [2, 2, 3, 5]⟩,
  ⟨67, 2, [2, 3, 11]⟩,
  ⟨71, 7, [2, 5, 7]⟩]
private def known_2 := group_2.map Certificate.prime ++ known_1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1600000 in
private theorem group_2_checked : checkAll group_2 known_1 = true := by decide +kernel

private theorem known_2_sound : ∀ q ∈ known_2, Nat.Prime q := by
  intro q hq
  rcases List.mem_append.mp hq with h | h
  · exact checkAll_sound _ _ known_1_sound group_2_checked q h
  · exact known_1_sound q h

private def group_3 : List Certificate := [
  ⟨79, 3, [2, 3, 13]⟩,
  ⟨83, 2, [2, 41]⟩,
  ⟨89, 3, [2, 2, 2, 11]⟩,
  ⟨101, 2, [2, 2, 5, 5]⟩,
  ⟨103, 5, [2, 3, 17]⟩,
  ⟨107, 2, [2, 53]⟩,
  ⟨109, 6, [2, 2, 3, 3, 3]⟩,
  ⟨137, 3, [2, 2, 2, 17]⟩,
  ⟨139, 2, [2, 3, 23]⟩,
  ⟨149, 2, [2, 2, 37]⟩]
private def known_3 := group_3.map Certificate.prime ++ known_2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1600000 in
private theorem group_3_checked : checkAll group_3 known_2 = true := by decide +kernel

private theorem known_3_sound : ∀ q ∈ known_3, Nat.Prime q := by
  intro q hq
  rcases List.mem_append.mp hq with h | h
  · exact checkAll_sound _ _ known_2_sound group_3_checked q h
  · exact known_2_sound q h

private def group_4 : List Certificate := [
  ⟨163, 2, [2, 3, 3, 3, 3]⟩,
  ⟨173, 2, [2, 2, 43]⟩,
  ⟨179, 2, [2, 89]⟩,
  ⟨191, 19, [2, 5, 19]⟩,
  ⟨197, 2, [2, 2, 7, 7]⟩,
  ⟨211, 2, [2, 3, 5, 7]⟩,
  ⟨223, 3, [2, 3, 37]⟩,
  ⟨233, 3, [2, 2, 2, 29]⟩,
  ⟨257, 3, [2, 2, 2, 2, 2, 2, 2, 2]⟩,
  ⟨277, 5, [2, 2, 3, 23]⟩]
private def known_4 := group_4.map Certificate.prime ++ known_3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1600000 in
private theorem group_4_checked : checkAll group_4 known_3 = true := by decide +kernel

private theorem known_4_sound : ∀ q ∈ known_4, Nat.Prime q := by
  intro q hq
  rcases List.mem_append.mp hq with h | h
  · exact checkAll_sound _ _ known_3_sound group_4_checked q h
  · exact known_3_sound q h

private def group_5 : List Certificate := [
  ⟨283, 3, [2, 3, 47]⟩,
  ⟨337, 10, [2, 2, 2, 2, 3, 7]⟩,
  ⟨367, 6, [2, 3, 61]⟩,
  ⟨373, 2, [2, 2, 3, 31]⟩,
  ⟨383, 5, [2, 191]⟩,
  ⟨397, 5, [2, 2, 3, 3, 11]⟩,
  ⟨431, 7, [2, 5, 43]⟩,
  ⟨457, 13, [2, 2, 2, 3, 19]⟩,
  ⟨487, 3, [2, 3, 3, 3, 3, 3]⟩,
  ⟨571, 3, [2, 3, 5, 19]⟩]
private def known_5 := group_5.map Certificate.prime ++ known_4

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1600000 in
private theorem group_5_checked : checkAll group_5 known_4 = true := by decide +kernel

private theorem known_5_sound : ∀ q ∈ known_5, Nat.Prime q := by
  intro q hq
  rcases List.mem_append.mp hq with h | h
  · exact checkAll_sound _ _ known_4_sound group_5_checked q h
  · exact known_4_sound q h

private def group_6 : List Certificate := [
  ⟨601, 7, [2, 2, 2, 3, 5, 5]⟩,
  ⟨617, 3, [2, 2, 2, 7, 11]⟩,
  ⟨653, 2, [2, 2, 163]⟩,
  ⟨659, 2, [2, 7, 47]⟩,
  ⟨727, 5, [2, 3, 11, 11]⟩,
  ⟨739, 3, [2, 3, 3, 41]⟩,
  ⟨769, 11, [2, 2, 2, 2, 2, 2, 2, 2, 3]⟩,
  ⟨811, 3, [2, 3, 3, 3, 3, 5]⟩,
  ⟨821, 2, [2, 2, 5, 41]⟩,
  ⟨857, 3, [2, 2, 2, 107]⟩]
private def known_6 := group_6.map Certificate.prime ++ known_5

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1600000 in
private theorem group_6_checked : checkAll group_6 known_5 = true := by decide +kernel

private theorem known_6_sound : ∀ q ∈ known_6, Nat.Prime q := by
  intro q hq
  rcases List.mem_append.mp hq with h | h
  · exact checkAll_sound _ _ known_5_sound group_6_checked q h
  · exact known_5_sound q h

private def group_7 : List Certificate := [
  ⟨1069, 6, [2, 2, 3, 89]⟩,
  ⟨1093, 5, [2, 2, 3, 7, 13]⟩,
  ⟨1307, 2, [2, 653]⟩,
  ⟨1319, 13, [2, 659]⟩,
  ⟨1409, 3, [2, 2, 2, 2, 2, 2, 2, 11]⟩,
  ⟨1493, 2, [2, 2, 373]⟩,
  ⟨1559, 19, [2, 19, 41]⟩,
  ⟨1567, 3, [2, 3, 3, 3, 29]⟩,
  ⟨1783, 10, [2, 3, 3, 3, 3, 11]⟩,
  ⟨1877, 2, [2, 2, 7, 67]⟩]
private def known_7 := group_7.map Certificate.prime ++ known_6

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1600000 in
private theorem group_7_checked : checkAll group_7 known_6 = true := by decide +kernel

private theorem known_7_sound : ∀ q ∈ known_7, Nat.Prime q := by
  intro q hq
  rcases List.mem_append.mp hq with h | h
  · exact checkAll_sound _ _ known_6_sound group_7_checked q h
  · exact known_6_sound q h

private def group_8 : List Certificate := [
  ⟨2003, 5, [2, 7, 11, 13]⟩,
  ⟨2399, 11, [2, 11, 109]⟩,
  ⟨2593, 7, [2, 2, 2, 2, 2, 3, 3, 3, 3]⟩,
  ⟨2663, 5, [2, 11, 11, 11]⟩,
  ⟨2797, 2, [2, 2, 3, 233]⟩,
  ⟨2909, 2, [2, 2, 727]⟩,
  ⟨2957, 2, [2, 2, 739]⟩,
  ⟨3001, 14, [2, 2, 2, 3, 5, 5, 5]⟩,
  ⟨3119, 7, [2, 1559]⟩,
  ⟨4931, 6, [2, 5, 17, 29]⟩]
private def known_8 := group_8.map Certificate.prime ++ known_7

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1600000 in
private theorem group_8_checked : checkAll group_8 known_7 = true := by decide +kernel

private theorem known_8_sound : ∀ q ∈ known_8, Nat.Prime q := by
  intro q hq
  rcases List.mem_append.mp hq with h | h
  · exact checkAll_sound _ _ known_7_sound group_8_checked q h
  · exact known_7_sound q h

private def group_9 : List Certificate := [
  ⟨4937, 3, [2, 2, 2, 617]⟩,
  ⟨6269, 2, [2, 2, 1567]⟩,
  ⟨6569, 3, [2, 2, 2, 821]⟩,
  ⟨7213, 5, [2, 2, 3, 601]⟩,
  ⟨10457, 3, [2, 2, 2, 1307]⟩,
  ⟨12539, 2, [2, 6269]⟩,
  ⟨13099, 3, [2, 3, 37, 59]⟩,
  ⟨13553, 3, [2, 2, 2, 2, 7, 11, 11]⟩,
  ⟨16111, 7, [2, 3, 3, 5, 179]⟩,
  ⟨17489, 3, [2, 2, 2, 2, 1093]⟩]
private def known_9 := group_9.map Certificate.prime ++ known_8

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1600000 in
private theorem group_9_checked : checkAll group_9 known_8 = true := by decide +kernel

private theorem known_9_sound : ∀ q ∈ known_9, Nat.Prime q := by
  intro q hq
  rcases List.mem_append.mp hq with h | h
  · exact checkAll_sound _ _ known_8_sound group_9_checked q h
  · exact known_8_sound q h

private def group_10 : List Certificate := [
  ⟨23297, 3, [2, 2, 2, 2, 2, 2, 2, 2, 7, 13]⟩,
  ⟨26723, 2, [2, 31, 431]⟩,
  ⟨28789, 7, [2, 2, 3, 2399]⟩,
  ⟨31511, 7, [2, 5, 23, 137]⟩,
  ⟨35569, 11, [2, 2, 2, 2, 3, 3, 13, 19]⟩,
  ⟨59141, 3, [2, 2, 5, 2957]⟩,
  ⟨82723, 2, [2, 3, 17, 811]⟩,
  ⟨90031, 3, [2, 3, 5, 3001]⟩,
  ⟨95813, 2, [2, 2, 17, 1409]⟩,
  ⟨96667, 2, [2, 3, 16111]⟩]
private def known_10 := group_10.map Certificate.prime ++ known_9

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1600000 in
private theorem group_10_checked : checkAll group_10 known_9 = true := by decide +kernel

private theorem known_10_sound : ∀ q ∈ known_10, Nat.Prime q := by
  intro q hq
  rcases List.mem_append.mp hq with h | h
  · exact checkAll_sound _ _ known_9_sound group_10_checked q h
  · exact known_9_sound q h

private def group_11 : List Certificate := [
  ⟨99809, 3, [2, 2, 2, 2, 2, 3119]⟩,
  ⟨117833, 6, [2, 2, 2, 11, 13, 103]⟩,
  ⟨186377, 3, [2, 2, 2, 23297]⟩,
  ⟨188999, 13, [2, 53, 1783]⟩,
  ⟨189743, 5, [2, 7, 13553]⟩,
  ⟨191627, 2, [2, 95813]⟩,
  ⟨192377, 3, [2, 2, 2, 139, 173]⟩,
  ⟨193789, 2, [2, 2, 3, 3, 7, 769]⟩,
  ⟨453833, 3, [2, 2, 2, 17, 47, 71]⟩,
  ⟨496339, 7, [2, 3, 82723]⟩]
private def known_11 := group_11.map Certificate.prime ++ known_10

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1600000 in
private theorem group_11_checked : checkAll group_11 known_10 = true := by decide +kernel

private theorem known_11_sound : ∀ q ∈ known_11, Nat.Prime q := by
  intro q hq
  rcases List.mem_append.mp hq with h | h
  · exact checkAll_sound _ _ known_10_sound group_11_checked q h
  · exact known_10_sound q h

private def group_12 : List Certificate := [
  ⟨540187, 2, [2, 3, 90031]⟩,
  ⟨540577, 10, [2, 2, 2, 2, 2, 3, 3, 1877]⟩,
  ⟨677107, 2, [2, 3, 3, 3, 12539]⟩,
  ⟨706109, 2, [2, 2, 13, 37, 367]⟩,
  ⟨706999, 6, [2, 3, 117833]⟩,
  ⟨707683, 3, [2, 3, 79, 1493]⟩,
  ⟨708359, 7, [2, 7, 19, 2663]⟩,
  ⟨709201, 7, [2, 2, 2, 2, 3, 3, 5, 5, 197]⟩,
  ⟨709651, 3, [2, 3, 3, 5, 5, 19, 83]⟩,
  ⟨709693, 5, [2, 2, 3, 59141]⟩]
private def known_12 := group_12.map Certificate.prime ++ known_11

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1600000 in
private theorem group_12_checked : checkAll group_12 known_11 = true := by decide +kernel

private theorem known_12_sound : ∀ q ∈ known_12, Nat.Prime q := by
  intro q hq
  rcases List.mem_append.mp hq with h | h
  · exact checkAll_sound _ _ known_11_sound group_12_checked q h
  · exact known_11_sound q h

private def group_13 : List Certificate := [
  ⟨710483, 2, [2, 137, 2593]⟩,
  ⟨711023, 10, [2, 13, 23, 29, 41]⟩,
  ⟨1336151, 11, [2, 5, 5, 26723]⟩,
  ⟨2672303, 5, [2, 1336151]⟩,
  ⟨2706167, 5, [2, 47, 28789]⟩,
  ⟨2706677, 3, [2, 2, 7, 96667]⟩,
  ⟨2708429, 2, [2, 2, 677107]⟩,
  ⟨4411541, 2, [2, 2, 5, 7, 31511]⟩,
  ⟨6394513, 5, [2, 2, 2, 2, 3, 101, 1319]⟩,
  ⟨9730387, 3, [2, 3, 3, 540577]⟩]
private def known_13 := group_13.map Certificate.prime ++ known_12

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1600000 in
private theorem group_13_checked : checkAll group_13 known_12 = true := by decide +kernel

private theorem known_13_sound : ∀ q ∈ known_13, Nat.Prime q := by
  intro q hq
  rcases List.mem_append.mp hq with h | h
  · exact checkAll_sound _ _ known_12_sound group_13_checked q h
  · exact known_12_sound q h

private def group_14 : List Certificate := [
  ⟨10402321, 7, [2, 2, 2, 2, 3, 5, 89, 487]⟩,
  ⟨10404841, 13, [2, 2, 2, 3, 5, 31, 2797]⟩,
  ⟨13203691, 2, [2, 3, 5, 67, 6569]⟩,
  ⟨14890171, 2, [2, 3, 5, 496339]⟩,
  ⟨25853057, 3, [2, 2, 2, 2, 2, 2, 2, 17, 109, 109]⟩,
  ⟨29918117, 2, [2, 2, 571, 13099]⟩,
  ⟨38921549, 2, [2, 2, 9730387]⟩,
  ⟨40118731, 3, [2, 3, 5, 37, 47, 769]⟩,
  ⟨40119767, 5, [2, 31, 37, 17489]⟩,
  ⟨40121833, 7, [2, 2, 2, 3, 47, 35569]⟩]
private def known_14 := group_14.map Certificate.prime ++ known_13

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1600000 in
private theorem group_14_checked : checkAll group_14 known_13 = true := by decide +kernel

private theorem known_14_sound : ∀ q ∈ known_14, Nat.Prime q := by
  intro q hq
  rcases List.mem_append.mp hq with h | h
  · exact checkAll_sound _ _ known_13_sound group_14_checked q h
  · exact known_13_sound q h

private def group_15 : List Certificate := [
  ⟨40123219, 10, [2, 3, 67, 99809]⟩,
  ⟨40123847, 5, [2, 7, 7, 383, 1069]⟩,
  ⟨77843099, 2, [2, 38921549]⟩,
  ⟨79222147, 2, [2, 3, 13203691]⟩,
  ⟨155118343, 3, [2, 3, 25853057]⟩,
  ⟨155123167, 3, [2, 3, 11, 37, 139, 457]⟩,
  ⟨216074801, 6, [2, 2, 2, 2, 5, 5, 540187]⟩,
  ⟨416924789, 3, [2, 2, 7, 14890171]⟩,
  ⟨601080853, 2, [2, 2, 3, 67, 257, 2909]⟩,
  ⟨601084223, 5, [2, 47, 6394513]⟩]
private def known_15 := group_15.map Certificate.prime ++ known_14

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1600000 in
private theorem group_15_checked : checkAll group_15 known_14 = true := by decide +kernel

private theorem known_15_sound : ∀ q ∈ known_15, Nat.Prime q := by
  intro q hq
  rcases List.mem_append.mp hq with h | h
  · exact checkAll_sound _ _ known_14_sound group_15_checked q h
  · exact known_14_sound q h

private def group_16 : List Certificate := [
  ⟨601087231, 6, [2, 3, 3, 3, 3, 3, 5, 19, 47, 277]⟩,
  ⟨601088143, 12, [2, 3, 17, 19, 43, 7213]⟩,
  ⟨2333609287, 3, [2, 3, 857, 453833]⟩,
  ⟨2333613127, 5, [2, 3, 13, 29918117]⟩,
  ⟨9075138871, 3, [2, 3, 5, 7, 223, 193789]⟩,
  ⟨9075140989, 2, [2, 2, 3, 283, 2672303]⟩,
  ⟨9075141643, 3, [2, 3, 7, 216074801]⟩,
  ⟨13784653579, 2, [2, 3, 29, 79222147]⟩,
  ⟨35345266493, 2, [2, 2, 2003, 4411541]⟩,
  ⟨35345266507, 2, [2, 3, 3, 11, 43, 397, 10457]⟩]
private def known_16 := group_16.map Certificate.prime ++ known_15

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1600000 in
private theorem group_16_checked : checkAll group_16 known_15 = true := by decide +kernel

private theorem known_16_sound : ∀ q ∈ known_16, Nat.Prime q := by
  intro q hq
  rcases List.mem_append.mp hq with h | h
  · exact checkAll_sound _ _ known_15_sound group_16_checked q h
  · exact known_15_sound q h

private def group_17 : List Certificate := [
  ⟨51996063631, 6, [2, 3, 5, 7, 149, 337, 4931]⟩,
  ⟨137846535791, 23, [2, 5, 13784653579]⟩,
  ⟨2104098965971, 3, [2, 3, 5, 17, 53, 77843099]⟩,
  ⟨8233430733173, 2, [2, 2, 4937, 416924789]⟩,
  ⟨789924198682153, 5, [2, 2, 2, 3, 3, 211, 51996063631]⟩,
  ⟨3159696794728613, 2, [2, 2, 789924198682153]⟩,
  ⟨916312070471297771, 2, [2, 5, 29, 3159696794728613]⟩,
  ⟨1832624140942595543, 5, [2, 916312070471297771]⟩]
private def known_17 := group_17.map Certificate.prime ++ known_16

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1600000 in
private theorem group_17_checked : checkAll group_17 known_16 = true := by decide +kernel

private theorem known_17_sound : ∀ q ∈ known_17, Nat.Prime q := by
  intro q hq
  rcases List.mem_append.mp hq with h | h
  · exact checkAll_sound _ _ known_16_sound group_17_checked q h
  · exact known_16_sound q h

private def eligible (x : ℕ) : Bool :=
  if x ≤ 255 then decide x.Prime
  else if x ≤ 65535 then decide (x.gcd (Nat.factorial 255) = 1)
  else known_17.contains x

private theorem eligible_sound {x : ℕ} (h : eligible x = true) : x.Prime := by
  unfold eligible at h
  split at h
  · exact of_decide_eq_true h
  · rename_i hx
    split at h
    · rename_i ht
      have hg := of_decide_eq_true h
      refine Nat.prime_def_le_sqrt.mpr ⟨by omega, ?_⟩
      intro m hm hsmall hd
      have hs : x.sqrt < 256 := Nat.sqrt_lt.mpr (by omega)
      have hf : m ∣ Nat.factorial 255 := Nat.dvd_factorial (by omega) (by omega)
      have he := Nat.dvd_gcd hd hf
      rw [hg, Nat.dvd_one] at he
      omega
    · exact known_17_sound x (List.contains_iff_mem.mp h)


private def central (k : ℕ) :=
  (2*k).factorial / (k.factorial * (2*k-k).factorial)

private def valid (n k : ℕ) :=
  let m := n-k
  decide (0 < k ∧ k < m ∧ n = k+m ∧ m ≤ 1000) && eligible (central k + value (m-1))

private theorem represented (n k : ℕ) (h : valid n k = true) :
    ∃ k m : ℕ, 0 < k ∧ k < m ∧ n = k+m ∧
      ((2*k).choose k + Nat.nth Nat.Prime (m-1)).Prime := by
  let m := n-k
  obtain ⟨hb,hp⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hk,hm,he,hmax⟩ : 0 < k ∧ k < m ∧ n = k+m ∧ m ≤ 1000 := of_decide_eq_true hb
  refine ⟨k,m,hk,hm,he,?_⟩
  rw [indexed m (by omega) hmax, Nat.choose_eq_factorial_div_factorial (show k ≤ 2*k by omega)]
  exact eligible_sound hp

private def block (start data : ℕ) : Prop :=
  (List.range 50).all (fun i => decide (start+i+1 ≤ 2) ||
    valid (start+i+1) (data / 64 ^ i % 64)) = true

private theorem block_at {start data : ℕ} (h : block start data) (i : Fin 50)
    (hi : 2 < start+i.val+1) : valid (start+i.val+1) (data / 64 ^ i.val % 64) = true := by
  have hv := List.all_eq_true.mp h i.val (List.mem_range.mpr i.isLt)
  simpa only [show ¬ start+i.val+1 ≤ 2 by omega, decide_false, Bool.false_or] using hv

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_0 : block 0 35341641528307419676695141646153788898811314475549042819111784918574447545632027775864832 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_1 : block 50 159656795481944908304318741477998856498152078301324740595642737291761752967794299204014338 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_2 : block 100 64209951659749899085977893967903778311555045492143729971527743294707367456287692834750595 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_3 : block 150 160674505487001414658400687888126151009156846767157654558512247773949108436829292680712643 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_4 : block 200 192495425675722268944643356985720700058834112601071129315519262484168656974570249209282626 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_5 : block 250 65701189073877192469408312497862664251007997818934392578620522334198788470338532275409412 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_6 : block 300 223826681520705075881682002953035616859491194845091427097603881584388728546761741252956291 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_7 : block 350 159657030726528092921313367058218149586661660511693723837703229168992647240585792203268290 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_8 : block 400 159680352181019814902474061025424137154560545098242495104414255115276807779678305264615747 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_9 : block 450 191485596439934203600228043511035057005446923548761533631858220958289772767262195290501251 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_10 : block 500 130920708281579236560098759203040843125893178908823968580067074826363469018190942670721092 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_11 : block 550 69664370272297553261912639080031052362992931579497228042093560078709036272918763397718083 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_12 : block 600 225808192319036158370692179811091764599509076396337363765295193493237295293151104323047494 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_13 : block 650 129832692285619069184545613380780611478088736580070880683872638700306278217234218691883524 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_14 : block 700 69167756530152546281503987446883836748470836705896887894638187953005709749294992970088897 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_15 : block 750 33368017012837995904364210350021052426769807043348399381131764857137222177457104602296838 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_16 : block 800 33351870571169807182177452307695092276338538847466952082816003909287524631914302046752965 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_17 : block 850 96498195974731038880277604175215609717035572580114328349821159253874155340458221750476933 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_18 : block 900 127851298902796808647791807159038087312448651607139865414408572005192392052398485095866690 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_19 : block 950 71669185564842142083725364350753549941767441578240454926216627517114969289216411124122051 := by
  unfold block
  decide +kernel

private def packed : ℕ → ℕ
  | 0 => 35341641528307419676695141646153788898811314475549042819111784918574447545632027775864832
  | 1 => 159656795481944908304318741477998856498152078301324740595642737291761752967794299204014338
  | 2 => 64209951659749899085977893967903778311555045492143729971527743294707367456287692834750595
  | 3 => 160674505487001414658400687888126151009156846767157654558512247773949108436829292680712643
  | 4 => 192495425675722268944643356985720700058834112601071129315519262484168656974570249209282626
  | 5 => 65701189073877192469408312497862664251007997818934392578620522334198788470338532275409412
  | 6 => 223826681520705075881682002953035616859491194845091427097603881584388728546761741252956291
  | 7 => 159657030726528092921313367058218149586661660511693723837703229168992647240585792203268290
  | 8 => 159680352181019814902474061025424137154560545098242495104414255115276807779678305264615747
  | 9 => 191485596439934203600228043511035057005446923548761533631858220958289772767262195290501251
  | 10 => 130920708281579236560098759203040843125893178908823968580067074826363469018190942670721092
  | 11 => 69664370272297553261912639080031052362992931579497228042093560078709036272918763397718083
  | 12 => 225808192319036158370692179811091764599509076396337363765295193493237295293151104323047494
  | 13 => 129832692285619069184545613380780611478088736580070880683872638700306278217234218691883524
  | 14 => 69167756530152546281503987446883836748470836705896887894638187953005709749294992970088897
  | 15 => 33368017012837995904364210350021052426769807043348399381131764857137222177457104602296838
  | 16 => 33351870571169807182177452307695092276338538847466952082816003909287524631914302046752965
  | 17 => 96498195974731038880277604175215609717035572580114328349821159253874155340458221750476933
  | 18 => 127851298902796808647791807159038087312448651607139865414408572005192392052398485095866690
  | 19 => 71669185564842142083725364350753549941767441578240454926216627517114969289216411124122051
  | _ => 0

private theorem blocks (j : Fin 20) : block (50 * j.val) (packed j.val) := by
  fin_cases j
  · exact block_0
  · exact block_1
  · exact block_2
  · exact block_3
  · exact block_4
  · exact block_5
  · exact block_6
  · exact block_7
  · exact block_8
  · exact block_9
  · exact block_10
  · exact block_11
  · exact block_12
  · exact block_13
  · exact block_14
  · exact block_15
  · exact block_16
  · exact block_17
  · exact block_18
  · exact block_19

theorem OMA.solution : OMA.R_oeis_a233183_R1.H1 := by
  intro n hn ht
  let j : Fin 20 := ⟨(n - 1) / 50, by omega⟩
  let i : Fin 50 := ⟨(n - 1) % 50, Nat.mod_lt _ (by decide)⟩
  have e : 50 * j.val + i.val + 1 = n := by dsimp [i, j]; omega
  have h := block_at (blocks j) i
  rw [e] at h
  exact represented n _ (h hn)
