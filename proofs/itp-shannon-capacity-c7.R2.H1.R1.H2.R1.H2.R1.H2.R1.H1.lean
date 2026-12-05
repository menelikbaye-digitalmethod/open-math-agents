import OMAReductions.R_itp_shannon_capacity_c7_R2_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @Acelogic
-- Rational Gram certificates for the two typed Fourier tilts and the
-- mixed-endpoint channel. Tensoring gives a bound uniform in block length.
namespace AdaptivePacking13
open Finset
open scoped BigOperators

-- Integer circulants and their positive Gram decompositions. The mixed
-- block vanishes at both forbidden distances. All entries are scaled by 100000000.
def letter (x : Fin 14) : Fin 7 := ⟨x.val % 7, Nat.mod_lt _ (by decide)⟩
def tag (x : Fin 14) : Bool := decide (7 ≤ x.val)
def label (t : Bool) (a : Fin 7) : Fin 14 :=
  ⟨if t then 7+a.val else a.val, by cases t <;> simp <;> omega⟩

def entry (_k : Fin 3) (x y : Fin 14) : ℤ :=
  let d := letter x - letter y
  if tag x ≠ tag y then ![98565001, 54699449, 0, 0, 0, 0, 54699449] d
  else if tag x then ![100000000, 54804879, 0, 2797320, 2797320, 0, 54804879] d
  else ![100000000, 57350886, 2680730, 0, 0, 2680730, 57350886] d

def peak (_ : Fin 3) : ℤ := 30356200

def tail (_ : Fin 3) : ℚ := 2797320/100000000

def denom (_ : Fin 3) : ℤ := 35490753587695304836367414362176369328849462653367046525530908530516094488067959936904399491670439700035300657592116182150226027352401739460054370872732611815634276133875766499996375100208192750332695627879376435818963397562120950927934626156833800895495832390124094543538320859196721551888384447075176160741758447535180448141733305772940133462447651045762362830779249197304679212514058076936162948650755339477296472884784749285048667951202598394830696131637609463682128266940527887211417743947131067105280000

def wt (_ : Fin 3) : Fin 14 → ℤ := ![509603921493303134469506465215516231579113469589066744283495566446921254843474364364155883103311991879180927198000628658261410597244862277188412620688885612439790421169950038625066051826698037015968336418739018201461772585099046159571054798228037540965539393171023042159364090690007172955645505372699022177735253497586008347358031953640383400423981044195784302849345515283552580596033790185718799787644490097859342438017235551262979158966090282190671619464153441708840245175313924386828658745604505600, 123643881556899712920094775584924668285297058202277511112374148535386834866552327302872338421659723131487859125937480331587293369157294049364413874470159218816650578276601433350136935671908691052869312307220037050714857017638316427530837762684231269759151253386907267365749960905196274271249808584408639647568438509793219694167251561138253734842633504140057722940061709859480909523463123943273052822398627047362959565314642057618890622125337416505262579733737778359206842128847670886400, 60380643598404666909915209999051144329068759266819522309806756213526888392864756232005755357323762394095425706863337679673752193079048496857228392086092556546091040408859753063117044186694998263663388050562727176637425289788759654760517090683902315949700926203697317009226129259067377419306261809818162882815986400380532315284293207211888077871116433611857953528887536631025925850328646247156772243358931902603838241085765925318233135448362437064011914419628394161152000, 51371886637849840807662500082333642188698132140271221937415234536107573426382078444769501617792384390900102526624434968673818926058325032567533383624011144939272362756824312515264496389929468797371851887637253692332921282599022369362105461855059954598118380772553341812585998647843025494740326577335343491579504446733894385884804540807515340604292535639230268063561282585975275073242551383289210968067747700837568566239295682342590675502792754561007688000, 447497201505988861659607175384219448880651802671668207981320361652245993359165565102505539653910443933258402611694967593951722098581593322425053997529432948457350188135911706801113604074878446825407638720369882694470593510055327626208184776595809977943391088394584051507267200774301851831273310994964737671408484102311247932346474012765087365617773313636404925344246718675970857298332527588970768704395283042167055334388977223743889872126000, 79173327571121362914350004218138954825542992092606734728421092477337422671348196684079204730476881594132405290897867451046445388583331355450455256178127268803327557781879047110979913348714391214048606405188440255731567091964032717604370200401938987892054034846897281460094890574876349783419340842580960184331484266016696782027141168156823606151172090267795446749842711450182238183929916387480480313838561976689587079823841691504000, 150340411501237737304639109162603445143359421800887531135905286791882359801372655825677469104234585252379160750846741261558923684584910823579277577801877978678929563856896305566370226633413219207408203236442511626532758059831810578947079431439199349004052956968923417544271206554745151417756481789720904482657817782018831849579782811794587105276936325463054669008256449518155077172663506101355389334049745492323800068431110000, 2014834340159784315600067884466092098012750903213184993165558127187715681609939305274493708949990794604180959664133744865467829264360150141817127493642915223172021125915593783376645524960373184622099345441121838384157466024978555908877646029248737625450556564596809405408698420321629523134840289874482588019855086613429821238848576199052485362972245049271436011709707308038214464158549590581182670793170151468747336394000, 44163485027807267010314930519920146671017062352109025722541431169802163590809420074816525916152831259311785094148680048780564247529964261996478772275573033525763024724329147374759166662391227045149453123455171465228438736057562744414631775742393353676174428065600984249388069298649033300653052538599809800890184029569036250135080787875905990850062311468504256684404276723435710055868817552678206025861840551204589264, 1201373477178066150127387756266817292210523212200926497540738680192286671632905467007507562261743919904008907024310371193583805348886451857954248341428526758408739603415217290129393573669290973116992970710381840286335166224611215339343172498680406395081823345291287049854489756101223606202727966766435285513872717478959111956122761427030806048302305662986128841821519815767162124573652161760723118287743177414759, 34568414726971733288024251865883426148384214907682312600972982973199613812419510938270976546572591533015397737352304080668419741605040069022697489231169784766453607170637213409067998205924936548968417439981784258021207237438689468594414937985955604931769212688889449044578945772898725916758700853358056460254180145616876357580204431513176509201836750379644293926965656720737390109597358053686840308508146500, 1062530410493684996277700445051635077328967392314122390673348077988673986088332928774391948165542349757405170637617607025182069490320997598915296119094928686383258620271338821437325941337119062320935941433634838533805761983912753307138747411828365307960283634927727821896961305139071074747327769070894493240540695732661897449974252253551877664946996441041358870678832875841502494105367982546850874240000, 33398046115573350040088386589561863140619629585825324131603584724369029118474928287272607247107942757457091020316483410806182226034278523476933249164471297846694082048053503098884199625450474714489572204356770000130338076469051305197528488816615540048532505272840382640602438420109774832442375669026986733985016570189112704890055845354745490417984998876086293891107211463845917916150013116833280000, 1171050165782938602173184312964045856294563838155823713247217170916767615668069925643407316028895295664691159767936776456319569350133389909801937087823382241630176001480505981892706630209721460335397725094111974597089581860790989488129140278850468272557102333231388722121959767934283954393328980071616066833431056178221851846722272088717864738142230965511490992821291503912883172862393223168000]

def vec (_ : Fin 3) : Fin 14 → Fin 14 → ℤ := ![![69643800, 26994686, -27675470, -30356200, -30356200, -27675470, 26994686, 68208801, 24343249, -30356200, -30356200, -30356200, -30356200, 24343249], ![0, 4121545806201404, 2627103135399220, -1107968810432800, -1294665034406800, -1367030499007580, -2656137969824596, -145918800725286, 4093181732108986, 2514812451859400, -1294665034406800, -1294665034406800, -1294665034406800, -2771259484534814], ![0, 0, 142612420888470399490160, 103335893444081403777344, -114947104553936369291080, -118875467303146769800920, 19293455676528435125456, -7894708363605113501184, -14200711165860304061220, 136543216494282803395624, 99450428584482922790396, -125995856042994659036000, -125995856042994659036000, 19293427374389368811604], ![0, 0, 0, 4844314754354181418405698018816, 4132066289921786435562176164640, -3439281923391936636293015782080, -4597019066923833726494299608416, 28409702388434307065620784624, -206694944214055024020531635280, -454412417057440510739055665424, 4634310201165994898026375670704, 4030954070150875486497224185840, -3769866773004545818424408736000, -4825208167816573452619097809744], ![0, 0, 0, 0, 16371653486047068542443617390111830080, 29496625116322726948862463879809840256, 16367602065446768410945858541658203456, -14520577874516989125264531910922360864, -13682658164388900033220078555171439520, -13683772811215903850395332398104090656, -14519891185125020356348560628244532640, 1882608350384041302752505956389708256, 15405816879089440997168643862460765184, 1878879036573196371193393994104895584], ![0, 0, 0, 0, 0, 27380651569056748289188927835183031776704, 24668759297316076569197588909059292414784, -11028968576168139938246171082735125708576, -14464053347567831530783490562330868230080, -7677062563437126949738211915597068788704, -15210162531010296724569970370247455768960, -9823211323841281342722866071877608879776, 14174793787791759397028294753939207430336, 12884266822731534156242548052382426149376], ![0, 0, 0, 0, 0, 0, 8621755597103870363431568877085151497779712, 189659801833099262748071020765195842839616, -3643731534292874842755669592185385814896064, -1271671590972672457803137075526247825800896, -1271671590972672457803137075526247825800896, -3643731534292874842755669592185385814896064, 189659801833099262748071020765195842839616, 4292554374809508596079830916626105237489472], ![0, 0, 0, 0, 0, 0, 0, 2043055521744558925001267026818212624178333760, 884740864130459193396578049655693088926949440, 533904975318100905719196497704913698972037184, 646473914803512213841958024169254813176634176, 646473914803512213841958024169254813176634176, 533904975318100905719196497704913698972037184, 884740864130459193396578049655693088926949440], ![0, 0, 0, 0, 0, 0, 0, 0, 393343261714330351585839105252235856871058752000, 154864881462982773057119588439441196543310821120, 60177490772733115264289415384344364724944519200, 86852405272728068847083500333560115916913327360, 98403920468545827204390173464208025965817810400, 35727191263887997893281752575386983132238539520], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 75104414788217634612429895068020315853074571176960, 28094861495953609120393993156858240944142370723200, 10066989266087558630586057345817076751957563393280, 15669097248887199868899664575513974824385329193600, 16237263965377298440656136666680966070098082773760], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13670055910362648289354484096332271531517362462305152, 4717571250598777728813384736784596186377535117608768, 1506610213369013726580471679980601836350597922245248, 1832075866295629741236516106610869713359491755218112], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2443450589822950306161131591882940903942436203664576836, 821912250019434579663548644490108820924680268878527776, 159145070896695263263188910057048866272903374143570108], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 434901193550253256186344263089935668803577082650270248416, 137343892453961649986685042770838612978582722673622872414], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 69686575233496924276169923790521723913570535929756186805935]]

theorem certificate (k : Fin 3) (x y : Fin 14) :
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

def modeOK (k : Fin 3) (s : Bool) : Prop :=
  k=2 ∨ (if s then k=1 else k=0)
instance (k : Fin 3) (s : Bool) : Decidable (modeOK k s) := by
  unfold modeOK; infer_instance

theorem supports : ∀ k s t (a b : Fin 7), modeOK k s → modeOK k t →
    (¬(permitted s a b ∧ permitted t b a) → entry k (label s a) (label t b)=0) ∧
    (a≠b → ¬(SimpleGraph.cycleGraph 7).Adj a b →
      entry k (label s a) (label t b) ≤ 2797320) := by
  decide +kernel
def mu (k : Fin 3) : ℚ := (peak k : ℚ)/100000000
def coeff (k : Fin 3) : Fin 15 → ℚ :=
  Fin.cases (mu k) (fun j => (wt k j : ℚ)/((denom k : ℚ)*100000000))
def feature (k : Fin 3) (j : Fin 15) (x : Fin 14) : ℚ :=
  Fin.cases 1 (fun i => (vec k i x : ℚ)) j

theorem gram (k : Fin 3) (x y : Fin 14) :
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

theorem coeff_nonneg (k : Fin 3) (j : Fin 15) : 0 ≤ coeff k j := by
  refine Fin.cases ?_ (fun i => ?_) j
  · norm_num [coeff,mu,peak]
  · have h : (0:ℚ)≤wt k i := by exact_mod_cast positive_data.2 k i
    have dp : (0:ℚ)<denom k := by exact_mod_cast positive_data.1 k
    simp only [coeff,Fin.cases_succ]; positivity

/-- Tensor the Gram decompositions and retain the all-constant feature.
Each remaining contribution is a nonnegative weight times a square. -/
theorem energy {W : Type*} {n : ℕ} (C : Finset W) (k : Fin n → Fin 3)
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
def weight (b : Bool) : Fin 4 → ℕ :=
  if b then ![549,549,112,0] else ![500,500,108,108]
def hit (b : Bool) (x : Fin 7) (e : Fin 4) (y : Fin 7) :=
  y = x + first b e ∨ y = x + first b e + 1
instance (b x e y) : Decidable (hit b x e y) := by unfold hit; infer_instance
def K (b c : Bool) (x y : Fin 7) : ℚ := (entry 2 (label b x) (label c y):ℚ)/100000000
def charge (b : Bool) (x : Fin 7) (e : Fin 4) (y : Fin 7) : ℚ :=
  if hit b x e y then (weight b e:ℚ)/1000 else 0
private theorem hit_close : ∀ b x e y v, hit b x e y → hit b x e v →
    y=v ∨ (cycleGraph 7).Adj y v := by decide +kernel
private theorem major : ∀ b c x y, K b c x y * (if far x y then 4 else 1) ≤
    ∑ e, charge b x e y := by decide +kernel
private theorem budget : ∀ b, ∑ e, (weight b e:ℚ)/1000 ≤ 152/125 := by decide +kernel
private theorem posK (b c x y) : 0 ≤ K b c x y := by
  exact div_nonneg (by exact_mod_cast (entries 2 (label b x) (label c y)).1) (by norm_num)
private theorem cost_pos (b x e y) : 0 ≤ charge b x e y := by unfold charge; split <;> positivity
def d {n} (x y : W n) := (univ.filter fun i => far (x i) (y i)).card
def prodK {n} (t : W n → Fin n → Bool) (x y : W n) := ∏ i, K (t x i) (t y i) (x i) (y i)

/-- A product of edges contains at most one word of an independent code. -/
theorem tilted {n} (C : Finset (W n)) (hi : (strongPow (cycleGraph 7) n).IsIndepSet (C : Set _))
    (t : W n → Fin n → Bool) (x : W n) :
    ∑ y ∈ C, prodK t x y * 4^(d x y) ≤ (152/125:ℚ)^n := by
  classical
  let cost (i : Fin n) (e : Fin 4) (y : W n) := charge (t x i) (x i) e (y i)
  let w (i : Fin n) (e : Fin 4) : ℚ := (weight (t x i) e : ℚ)/1000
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
      have eq : (4:ℚ)^(d x y) = ∏ i, (if far (x i) (y i) then (4:ℚ) else 1) := by
        rw [prod_ite]; simp [d]
      rw [eq,prodK,←prod_mul_distrib]
      exact prod_le_prod (fun i _ => mul_nonneg (posK ..) (by split <;> norm_num))
        (fun i _ => major ..)
    _ = ∑ e : Fin n → Fin 4, ∑ y ∈ C, ∏ i, cost i (e i) y := by
      simp_rw [Fintype.prod_sum]; rw [sum_comm]
    _ ≤ ∑ e : Fin n → Fin 4, ∏ i, w i (e i) := sum_le_sum fun e _ => row e
    _ = ∏ i, ∑ e, w i e := (Fintype.prod_sum w).symm
    _ ≤ ∏ _i : Fin n, (152/125:ℚ) := prod_le_prod
      (fun i _ => sum_nonneg fun e _ => by dsimp [w]; positivity) (fun i _ => budget _)
    _ = _ := by simp [div_pow]

theorem packing {n} (C : Finset (W n)) (hi : (strongPow (cycleGraph 7) n).IsIndepSet (C : Set _))
    (t : W n → Fin n → Bool)
    (sep : ∀ x∈C, ∀ y∈C, x≠y → ¬ ((∀ i, permitted (t x i) (x i) (y i)) ∧
      (∀ i, permitted (t y i) (y i) (x i)) ∧ d x y ≤ n/7)) :
    (C.card:ℚ) ≤ 2*(500000/151781:ℚ)^n := by
  classical
  let scale : ℚ := 4^(n/7+1)
  have sp : 0 < scale := by dsimp [scale]; positivity
  have scales : (152/125:ℚ)^n ≤ scale := calc
    _ ≤ (152/125:ℚ)^(7*(n/7+1)) := pow_le_pow_right₀ (by norm_num) (by omega)
    _ ≤ _ := by rw [pow_mul]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have row (x) (hx : x∈C) : ∑ y ∈ C, prodK t x y ≤ 2 := by
    have pt (y) (hy : y∈C) : prodK t x y ≤ (if x=y then 1 else 0) + prodK t x y*4^(d x y)/scale := by
      have non : 0 ≤ prodK t x y := prod_nonneg fun i _ => posK ..
      by_cases e : x=y
      · subst y
        have diag : prodK t x x ≤ 1 := prod_le_one (fun i _ => posK ..) (fun i _ => by
          apply (div_le_iff₀ (by norm_num : (0:ℚ)<100000000)).mpr
          simpa using (show (entry 2 (label (t x i) (x i)) (label (t x i) (x i)):ℚ) ≤ 100000000 by exact_mod_cast (entries ..).2))
        simpa using diag.trans (le_add_of_nonneg_right (div_nonneg (mul_nonneg non (by positivity)) sp.le))
      rw [if_neg e,zero_add,le_div_iff₀ sp]
      by_cases h : ∀ i, permitted (t x i) (x i) (y i) ∧ permitted (t y i) (y i) (x i)
      · have cut : n/7+1 ≤ d x y := by
          by_contra! small
          exact sep _ hx _ hy e ⟨fun i => (h i).1,fun i => (h i).2,by omega⟩
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℚ)≤4) cut) non
      · obtain ⟨i,h⟩ := not_forall.mp h
        have zero := (supports 2 _ _ _ _ (Or.inl rfl) (Or.inl rfl)).1 h
        have v : prodK t x y=0 := prod_eq_zero (mem_univ i) (by simp [K,zero])
        simp [v]
    have total := sum_le_sum pt
    rw [sum_add_distrib,←sum_div] at total
    have b := (div_le_one sp).mpr ((tilted C hi t x).trans scales)
    simp only [sum_ite_eq,if_pos hx] at total
    linarith
  have en := energy C (fun _ : Fin n => 2) (fun x i => label (t x i) (x i))
  have cap := sum_le_sum (s:=C) fun x hx => row x hx
  have m : (C.card:ℚ)^2*(151781/500000)^n ≤ C.card*2 := by
    simpa [div_pow,prodK,K,mu,peak,nsmul_eq_mul,show (30356200:ℚ)/100000000=151781/500000 by norm_num] using en.trans cap
  by_cases e : C.card=0
  · rw [e]; positivity
  have cp : 0<(C.card:ℚ) := by exact_mod_cast Nat.pos_of_ne_zero e
  rw [sq,mul_assoc] at m
  have h := le_of_mul_le_mul_left m cp
  have eq : (500000/151781:ℚ)=(151781/500000)⁻¹ := by norm_num
  rw [eq,inv_pow,←div_eq_mul_inv,le_div_iff₀ (by positivity)]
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
abbrev Mask (n : ℕ) := {s : Finset (Fin n) // s.card ≤ 2+n/200000}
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
abbrev Color (n : ℕ) := Bool × Pattern n
private def supp {n} (p : Pattern n) := univ.filter fun i => (p i).isSome
private def color {n} (label : W n → L n) (x : W n) : Color n :=
  ((label x).2.isSome,fun i => if i∈(label x).1.val then some (x i) else none)
private def palette (n : ℕ) := (univ : Finset (Color n)).filter fun c => (supp c.2).card ≤ 2+n/200000
private theorem color_mem {n} (label : W n → L n) (x : W n) : color label x ∈ palette n := by
  have eq : supp (color label x).2=(label x).1.val := by ext i; by_cases h:i∈(label x).1.val <;> simp [supp,color,h]
  exact mem_filter.mpr ⟨mem_univ _,eq ▸ (label x).1.property⟩

private theorem palette_bound (n : ℕ) :
    ((palette n).card:ℝ) ≤ 2*100000^(2+n/200000)*(1+7/100000:ℝ)^n := by
  classical
  let w (a : Option (Fin 7)) : ℝ := if a.isSome then 1/100000 else 1
  have one : (∑ a,w a)=1+7/100000 := by rw [Fintype.sum_option]; norm_num [w]
  have pw (p : Pattern n) : (1/100000:ℝ)^(supp p).card = ∏ i,w (p i) := by
    dsimp [w]; rw [prod_ite]; simp [supp]
  have tot : ∑ c : Color n, (1/100000:ℝ)^(supp c.2).card=2*(1+7/100000:ℝ)^n := by
    rw [Fintype.sum_prod_type]; simp_rw [pw]
    rw [←Fintype.prod_sum (fun (_ : Fin n) a => w a)]
    simp [one]
  let e := 2+n/200000
  have bound (c) (hc : c∈palette n) : (1:ℝ) ≤ 100000^e*(1/100000:ℝ)^(supp c.2).card := calc
    1 = 100000^e*(1/100000:ℝ)^e := by rw [←mul_pow]; norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) (mem_filter.mp hc).2) (by positivity)
  calc
    ((palette n).card:ℝ) = ∑ _c∈palette n, (1:ℝ) := by simp
    _ ≤ ∑ c∈palette n, 100000^e*(1/100000:ℝ)^(supp c.2).card := sum_le_sum bound
    _ ≤ ∑ c : Color n, 100000^e*(1/100000:ℝ)^(supp c.2).card :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; positivity)
    _ = _ := by rw [←mul_sum,tot]; dsimp [e]; ring

private theorem absorb_palette {n : ℕ} (dn : 200000 ∣ n) :
    100000^(n/200000)*(1+7/100000:ℝ)^n*(3317/1000:ℝ)^n ≤ (6635/2000:ℝ)^n := by
  let a : ℝ := (1+7/100000)*(3317/1000)
  let b : ℝ := (6635/2000)/a
  have ab : 100000 ≤ b^200000 := by
    have step : (9/5:ℝ) ≤ b^10000 :=
      (by norm_num [a,b] : (9/5:ℝ) ≤ 1+10000*(b-1)).trans
        (one_add_mul_sub_le_pow (by norm_num [a,b] : -1≤b) 10000)
    rw [show 200000=10000*20 by decide,pow_mul]
    exact (by norm_num : (100000:ℝ)≤(9/5)^20).trans (pow_le_pow_left₀ (by norm_num) step _)
  obtain ⟨k,rfl⟩ := dn
  have lift := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤100000) ab k
  rw [←pow_mul] at lift
  dsimp [b] at lift
  rw [div_pow,le_div_iff₀ (by dsimp [a]; positivity)] at lift
  simpa [a,mul_pow,mul_assoc] using lift
set_option maxHeartbeats 800000 in
open OMA.R_itp_shannon_capacity_c7_R2_H1_R1_H2_R1 in
private theorem bucket_bound {n} (div2 : 2000 ∣ n) (div20 : 101 ∣ n)
    (_large : 2000 ≤ n) (B : Finset (W n)) (ind : (strongPow (cycleGraph 7) n).IsIndepSet (B : Set _)) (label : W n → L n)
    (sep : ∀ x ∈ B, ∀ y ∈ B, x≠y → ¬(R (label x) x y ∧ R (label y) y x))
    (c : Color n) :
    ((∑ x ∈ B.filter (fun x => color label x = c), price (label x) : ℕ) : ℝ)
       ≤ 2*(3317/1000:ℝ)^n := by
  classical
  obtain ⟨kind,p⟩ := c
  let S := B.filter (fun x => color label x=(kind,p))
  have info {x} (hx : x∈S) : (label x).2.isSome=kind :=
    congrArg Prod.fst ((mem_filter.mp hx).2)
  have frozen {x y} (hx : x∈S) (hy : y∈S) : ∀ i∈(label x).1.val,x i=y i := by
    intro i hi
    have same := congrFun (congrArg Prod.snd (((mem_filter.mp hx).2).trans (mem_filter.mp hy).2.symm)) i
    by_cases h:i∈(label y).1.val
    · simpa [color,hi,h] using same
    · simp [color,hi,h] at same
  have sum_eq : (∑ x ∈ S, price (label x)) =
      S.card * (if kind then 2^(n/101) else 2^(n/2000)) := by
    calc
      _ = ∑ _x ∈ S, (if kind then 2^(n/101) else 2^(n/2000)) :=
        sum_congr rfl (fun x hx => by rw [price,info hx])
      _ = _ := by simp
  change ((∑ x ∈ S, price (label x) : ℕ) : ℝ) ≤ _
  rw [sum_eq]
  by_cases hk : kind = false
  ·
    have no {x} (hx : x ∈ S) : (label x).2=none := by
      have e := info hx
      cases h : (label x).2 with
      | none => rfl
      | some z => simp [h,hk] at e
    have separate (x) (hx : x∈S) (y) (hy : y∈S) (ne : x≠y) : n/200 < dist x y := by
      by_contra! near
      apply sep _ (mem_filter.mp hx).1 _ (mem_filter.mp hy).1 ne
      exact ⟨⟨frozen hx hy,by simpa [no hx] using near⟩,
             ⟨frozen hy hx,by simpa [no hy,dist_sym y x] using near⟩⟩
    have h := OrdinaryPacking.reserve div2 S (fun x hx y hy ne => separate x hx y hy ne)
    simp only [hk,Bool.false_eq_true,↓reduceIte,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    exact h.trans (by have := pow_nonneg (by norm_num : (0:ℝ)≤3317/1000) n; linarith)
  · have hK : kind=true := Bool.eq_true_of_not_eq_false hk
    let t := fun x => (label x).2.getD (fun _ => false)
    have yes {x} (hx : x ∈ S) : (label x).2=some (t x) := by
      have e := info hx
      cases h : (label x).2 with
      | none => simp [h,hK] at e
      | some z => simp [t,h]
    have rat := EdgeTilt.packing S (fun _ hx _ hy => ind (mem_filter.mp hx).1 (mem_filter.mp hy).1) t (by
      intro x hx y hy ne common
      apply sep _ (mem_filter.mp hx).1 _ (mem_filter.mp hy).1 ne
      exact ⟨⟨frozen hx hy,by
                simpa [yes hx] using (show ok (t x) x y ∧ dist x y ≤ n/7 from ⟨common.1,common.2.2⟩)⟩,
             ⟨frozen hy hx,by
                simpa [yes hy,dist_sym y x] using
                  (show ok (t y) y x ∧ dist x y ≤ n/7 from ⟨common.2.1,common.2.2⟩)⟩⟩)
    have lifted : ((S.card:ℚ):ℝ) ≤ ((2*(500000/151781:ℚ)^n:ℚ):ℝ) := Rat.cast_le.mpr rat
    have cap : (S.card:ℝ) ≤ 2*(500000/151781:ℝ)^n := by push_cast at lifted; exact lifted
    simp only [hK,↓reduceIte,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    obtain ⟨k,hk⟩ := div20
    have ratio : (2:ℝ)*(500000/151781:ℝ)^101 ≤ (3317/1000:ℝ)^101 := by norm_num
    have power := pow_le_pow_left₀ (by positivity) ratio k
    rw [mul_pow,←pow_mul,←pow_mul,←hk] at power
    have div : n/101=k := by omega
    rw [div]
    calc
      (S.card:ℝ)*2^k ≤ (2*(500000/151781:ℝ)^n)*2^k := mul_le_mul_of_nonneg_right cap (by positivity)
      _ = 2*(2^k*(500000/151781:ℝ)^n) := by ring
      _ ≤ _ := by gcongr

/-- Simultaneous frozen-row extraction from an independent code. -/
theorem frozen_core {n} (divN : 200000 ∣ n) (div20 : 101 ∣ n)
    (large : 2000≤n) (C : Finset (W n)) (ind : (strongPow (cycleGraph 7) n).IsIndepSet (C : Set _)) :
    ∃ D ⊆ C, internal D ∧ (C.card:ℝ) ≤ D.card + 40000000000*(6635/2000:ℝ)^n := by
  classical
  let : NeZero n := ⟨by omega⟩
  have refl (l : L n) (x : W n) : R l x x := by
    refine ⟨fun _ _ => rfl,?_⟩
    cases l.2 with
    | none => simp [dist]
    | some t =>
      refine ⟨?_,by simp [dist]⟩
      intro i; cases t i <;> simp
  obtain ⟨D,sub,good,B,bsub,label,sep,size⟩ := prune R refl price C
  refine ⟨D,sub,good,?_⟩
  have split : (∑ c∈palette n, ∑ x ∈ B.filter (fun x => color label x=c),price (label x)) = ∑ x∈B,price (label x) := by
    simp_rw [sum_filter]
    rw [sum_comm]
    exact sum_congr rfl fun x _ => by simp [color_mem]
  have div2 : 2000∣n := dvd_trans (by decide : 2000∣200000) divN
  have control := sum_le_sum (s:=palette n) (fun c _ => bucket_bound div2 div20 large B
    (fun _ hx _ hy => ind (bsub hx) (bsub hy)) label sep c)
  have realSplit := congrArg (Nat.cast : ℕ → ℝ) split
  push_cast at realSplit control
  rw [realSplit] at control
  simp only [sum_const,nsmul_eq_mul] at control
  have bound : (∑ x∈B,(price (label x):ℝ)) ≤ 40000000000*(6635/2000:ℝ)^n := calc
    _ ≤ ((palette n).card:ℝ)*(2*(3317/1000:ℝ)^n) := control
    _ ≤ (2*100000^(2+n/200000)*(1+7/100000:ℝ)^n)*(2*(3317/1000:ℝ)^n) :=
      mul_le_mul_of_nonneg_right (palette_bound n) (by positivity)
    _ = 40000000000*(100000^(n/200000)*(1+7/100000:ℝ)^n*(3317/1000:ℝ)^n) := by rw [pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (absorb_palette divN) (by norm_num)
  have sz : (C.card:ℝ) ≤ D.card + ∑ x ∈ B,(price (label x):ℝ) := by exact_mod_cast size
  exact sz.trans (add_le_add le_rfl bound)
end MatrixWave


theorem OMA.solution : OMA.R_itp_shannon_capacity_c7_R2_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n dv da hn C hi
  obtain ⟨D,sub,rows,sz⟩ := MatrixWave.frozen_core dv da hn C hi
  refine ⟨D,sub,?_,sz⟩
  dsimp only
  intro x hx F hF t
  cases t with
  | none =>
    apply lt_of_lt_of_le (rows x hx (⟨F,hF⟩,none)) (Finset.card_le_card ?_)
    intro y hy
    simpa only [Finset.mem_filter,MatrixWave.R,MatrixWave.dist] using hy
  | some p =>
    apply lt_of_lt_of_le (rows x hx (⟨F,hF⟩,some p)) (Finset.card_le_card ?_)
    intro y hy
    simpa only [Finset.mem_filter,MatrixWave.R,MatrixWave.ok,MatrixWave.dist] using hy
