import OMAStatements.S_mo_437415
import Mathlib

/-!
# A symmetric matrix of ternary quadrics whose octic determinant does not split

Question by Puzzled: https://mathoverflow.net/questions/437415.
Lean statement by Sudharsan Rajendiran (upstream PR 84990).
Credit: @masmt555. Agent: codex. Model: gpt-6.2-astra.

Use algebraically independent complex coefficients for the nine independent nonzero
slots of a symmetric matrix with upper left entry zero. An identity F = A² + BC
would force the infinitesimal variations of F into A·S₄ + B·S₈₋ᵦ + C·Sᵦ.
Here Sₖ is the space of ternary forms of degree k, and b is the smaller factor
degree. Explicit Koszul relations bound the dimension of this space by 43.

Over F₁₀₁ a particular matrix has 42 independent cofactor directions. Three dual
forms annihilating their span give catalecticant matrices on the quartics. A
commutator and its products certify that at least two further dimensions are
required for every nonzero quartic A. All invertibility tests are expressed
polynomially, so the certificate applies at the complex generic point.

Earlier desk notes by @MattPrig and @jwiedeman identified the rank-42
cofactor phenomenon and investigated particular factor degrees.

The input data below encode matrix entries in base 128. Every use of these data
is justified by exact algebra in the kernel. Interpolation on 45 points identifies
the modular certificate with the actual matrix of polynomial cofactors.
-/
-- Credit: @masmt555
-- uses note #478172
-- uses note #481044

section
namespace Surface437415.Cert
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
def input : Array ℕ := #[
2242252730545,
1562644126142,
593815932362,
3110698468960,
334227949901,
1549559338327,
2412332160055,
2407131028541,
3460241491329]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
def torig : Array ℕ := #[
303542718548297673764635505085008336711636474861415350749646332047629539557068128566,
38853467974182102241873344650881067099089468782261164895954730502096581063304720456448,
4973243900695309086959788115312776588683452004129429106682205504268362376103004218425344,
636762758233201588840594350884055473865912873741003394692332821550129420458836910753710080,
81505633053849803371596076913159100654836847838848434520618601158416565818731124576474890240,
10826023044230860889247449208241978746464626009683029732380016902609728698437480864190602149888,
819563993330203638771118925964491115718915478065157537477914106828036160551733757994,
104904191146266065762703222523454862812021181192340164797173005673988628550621921023232,
13427736466722056417626012483002222439938711192619541094038144726270544454479605890973696,
1718897931683126254046328522123646359943541313631118617499402821130045404191092704620314624,
220018935255440160517930050831826734072773288144783183039923561104645811736459866191400271872,
28472097775252031771357894557573655573864880374464699044180232661422293062303136984760695390208,
774032821434763747510069184184068251167042348716107539622849245404719247665845116104,
99076201143649759681288855575560736149381420635661765071724703411804063701228174861312,
12681753746387169239204973513671774227120821841364705929180762036710920153757206382247936,
1623446838340817456029827639710162441438569541477598310399596748217945879485091349356609536,
207801195307624634371817937882900792504136901309132583731148383771897072574091692717646020608,
26980989671313906606572207282403738276516883407384873914195436803960262108446206583876486168576,
227656659618630573698618513396140466897145401822944659880101448925238758237528184155,
29140052431184713433423169714705979762834611433336916464652985462430561054403607571840,
3729926711191643319478165723482365409642830263467125307475582139191111814963661769195520,
477470253108752908582948316218056770618302608173576822462969009699496265544047791085453312,
61116192397920372298617384475911266639142733846217833275260033241535521989638117258938023936,
7905998303127198497623197460157645193439983079033489608174097912974188311775744679794521931776,
166948677613683136966412595780653805534667897851114742211461694758292942134203352406,
21369430734551441531700812259923687108437490924942687003067096929061496593178029107968,
2735287134022584516057703969270231949879998838392663936392588406919871563926787725819904,
350268482959627331646246884710391278231133828993325086984903747041969219962828007130791936,
44834365818832298450719601242930083613585130111145611134067679621372060155241984912741367808,
6057015341540794662993938028013115933587854290826082769106319227058290319791264968058817478656,
1032043261956550020428672025108309472568824199998783675386477405784628868739400288267,
132101537530438402614870019213863612488809497599844310449469107940432495198643236898176,
1472179488445310373585877156046081572830463295057355291674094109674971985464504835209,
188438974520999727818992275973898441322299301767341477334284046038396414139456618906752,
24120188738687965160831011324659000489254310626219709098788357892914741009850447220064256,
3087575537438734439167072626125586309871852941414154093114200251391190661962780034765684736,
395209668792158008213385296144075047663597176501011723918617632178072404731235844450007646208,
50988197201252772759849842760231591705534960901935198057569851774438737165381597919072252592128,
333896247004344755680149449095038102222633865352881107197679112515878575015377245512,
42738719616556128727059129484164877084497134765168781721302926402032457601968287425536,
940980673803654905515995101269651691800860737529555888237843487665789682637354139650,
120445526246867827906047372962515416550510174403783153694443966421221079377581329875200]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
def pivotInv : Array ℕ := #[
14522028551936829822201566028892465155552084974229363993311101195968445458634091730266332,
7555788360557045091833440889556987249870370576128994509684107250674459981985587359878791,
15178163959281632772819143606256070074370295119542246594577114566159761405900553343411541,
4232130435425367511073386812982249691740957875865878996227999852513483507192325999356561,
7564064163475910803259065177845954494762469317964283233668015509903066040890514317067619,
10036633141937339915281680434640252057027547774121796641977108943774769813096296401640743,
779982184216102341290989464949556341651854624370580871234324365216582218583293966913951,
10319694224544889150516676864200287724457258110242099760285261276314493594983784628195778,
20271996284074672062562646125928550008836562778709487836491799243800289156599100525932104,
5738848980983796822302074022727961913843765791242185147463635376484145622078707575658756,
503306707602155461362903664424473795568720824739888994207115441398538361189945467062144,
20525640635532894228174616640087200046644356556953097166198858290268936237882534522021191,
4828932224116919643747835334280018474099631227757964886680327406750127011966636826137029,
1656307904932816566021787381292236657012554579843524930618816367689452475959600744816063,
3011482227039847913640444506822088667596806631299773739666910501538918764323643825704645,
5553373190818944597902768722460929603343048698333626123411853096218892845703157695219263,
9502803952889496039447502084281792670489191691885359071247641123413204411431775456419277,
6830820731103202827015644348523123388360692204452891657856009563908348036954290555513824,
18441819177093933725316021460129851240227699894701491459355526734487340027612251397196941,
7114912332000487263627706553627586665852848762618098979922014015728858718125078881534817,
18716144880588402949606064055294513156025587031281600272790956281183045748037263258976647,
2375004556402817443924707868332610013864636151780865958020677191332441501200155481890470,
9088870245167236763386838560913237652252172598600277860775156541650571205046347896647895,
22214879876443461578883065236738933935022079277261480977283165111076761564696158069234740,
22193357390113434575908891147060521444319462975855009524689067392974728149797383063879884,
11028068925425498617788157653188782528762687397900347438236335650097870491918325068858369,
23695735485010895516277537976110939430785849164228656527942800075982296189566274784379437,
1910503805834993284694964048712017058510499131329638529324807457230058143316566097337364,
8020669293154451559520693453354658188741130744522481583032168638871019901034277800990165,
9345546113303336178631815309902596323887088464211172307752914234912078194661987323728076,
13367037137963543282359080104191048594208146848258588333431976474028932678075781733106114,
9261162569212521398252539321161982902451248897491470984628719890086367969370001228520732,
23205713068209281233315832736540868671370378194097526393275879589423033442117480593326263,
14794860551534323304598094660012557665512040531300863193146539471429552954813548202239805,
13867729232870733732021304475826135449474215059798574497422307513457486921136004431927748,
5557477896297597712994298090829317928709542377734793336183283167098241550413659137773206,
23691429388354869049354566812216534253932822884929947874898721864311482218676237762055393,
15546742655045404683622857232569054370963802796295306141596588508688188580157582662463169,
17519909663242381900396717823224350613594335259591325820264585895103554437311843716618796,
9063570157675670395210652614923163820380936793806515780851456137253392839954947025273692,
19720601508851663974913067715002463138728547655450739231065046346483385655948723385860249,
8338126337535375554875797821825978599614813186737111362803991684389487640572032177360445]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
def nulls : Array ℕ := #[
31920731115409984604975659805347662257547752471688606196608022314707275180682725741550019,
4076643354725652059246035528485256132491153504366592849890441130071536256005495663456524842,
521499693595966724509108410781785521413240565285857177500002597117172331456355567758792862267]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
def ginv : Array ℕ := #[
22603833037010014752515020556498,
23380342873675945020338551146385,
16351741059402659018567787892864,
16949217427731835691774910696587,
26467597390604897729506924981186,
18277696653043149036507643553176,
10645456764430353640302694221503,
10600988398624389208129361455514,
7821718268320815812617262031563,
19072082197050320404523552147146,
3811261208362811675171336728148,
24557077699242024004565231622499,
12608003936290264273997502697422,
9950029809944015159799806374313,
25430530307344984803930660463815]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
def us : Array ℕ := #[
4278621226418751331229795404875,
1925002852658965557290027626068,
25404348892015944586943373936808,
4578219117225435624726044710681,
5165538145073176949706238183761,
13554219792151215668518942200361,
12128681055888111053440222454444,
30241824861489246020215009334284,
133751046845129699550276325280,
16853404046335112469112242609801,
28842814645468796018936863310375,
24215057158699519830616867448346,
15730410504663720050184524287133,
10200901132708419631100069160672,
7523355484584013025855868755213]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
def vs : Array ℕ := #[
23819306103760075617219305948036,
24752928134572715268835681737110,
26000787584567848960208836935745,
24895781338961043078467791737517,
31475033771843027833638893235234,
2663478649657319301199284340961,
31251421107417266191094036729556,
17507590831353376931095525267764,
30146483136121464039562874465928,
30942703789870454597607699254710,
23208223351916261625230958886977,
30666863487767759898355356340367,
20719738073257873511889212099778,
14062276412220131035681934765114,
10369010709793474898752854058583]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
def uvs : Array ℕ := #[
17963161060031145277368610656477,
29507542932137794586520517301852,
22241495994486666674156687969286,
29403812699090730382676965120161,
19386858837670680399152089701727,
20177344385468722883673060613521,
28542609872253439962023204193373,
23137108271655629320245856421944,
28765732149159691266689917599826,
29297295361531129429493083726674,
2757187704168692548377632837839,
14751359477380881489276296288340,
10472364526697815103337617542492,
7930331402316807688994472552747,
11752442657417548038939591442993]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
def vus : Array ℕ := #[
20136346193251310219051101540880,
7780987863451851414606729237395,
5521846301754456707377932077841,
16983010833229652378359698528339,
13432511913949199246166183677131,
5729874345284582366874935797156,
18597292697143956390675366390020,
28233004587151387041679936981330,
5748272025138583163180688580992,
21972402997481777342056458261829,
14904165548901833641413281465937,
15068370122722488858014881901533,
21619578935842670822716390780747,
29937377394233786603774239658379,
14193110758095051521926596710820]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
def ks : Array ℕ := #[
29835007785238378345473457647949,
21978587844373398699833041339081,
16969728962603417784430491205978,
12422755610164224188214917497011,
6206379818641469414284265607316,
14447485422119644660947829517010,
10197350069097854402475801578969,
27164298972505770807839652180427,
23019429010834078426621916074322,
7326845988181127589410804436493,
19863168698781459566413371788003,
31693135898173050592858429644636,
21111027253793394037844100370577,
10253149295153045896716928817056,
29817588705716686619725678338829]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
def turn1 : Array ℕ := #[
12088217773323666831930242555399,
18576528253374490263508600640009,
728193348696156817195700473152,
3340816969323845980645763768003,
19258992437017310153446079399514,
12045206154478160173151755065118,
4532104094711897571440352335904,
13818550826308130005945462051298,
18274716368834622238089836522671,
30758461083320453675379399667083,
29932161334961457699691445292702,
7121853141259888613462450489885,
3994938766294019761554690659739,
13969192465417264463574001109303,
24283717659468269698125038889010]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
def other : Array ℕ := #[
28301129789635147764694312982482,
5605472681831968636194261216266,
28350059711223667469310952759446,
15019492553353927598214589130066,
23175228860887206811716123313733,
5520343450238815139444847707614,
21669261356307873740192098491713,
1196978815986102497417781406687,
8096517901364087066346938985645,
12590097375667275071126361097729,
16803923681379299907820391394705,
29834916204214339884375038004961,
27102248587412692683622004899879,
22066925159570615146108884084447,
30652074963348040726647729947689]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
def turn2 : Array ℕ := #[
17859616280150931803343123768264,
17250544870340263245012212400704,
5106758991270392843404200363544,
10064938117323084702881398480399,
17808256133468509634483618204969,
14898479264868102359666368635710,
5140074796752957549296908231485,
9115507614742299298437471082624,
15635739519172530969238462180439,
6767987518171563106414772803281,
2403335491128808047918713408991,
29159102333774978837343491271692,
7998284588726014997632451062558,
31481273033907510179472393871832,
14350725663232697287637631930816]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
def turn3 : Array ℕ := #[
25168447302635861357695851883174,
15916642806934097154689213830326,
873184026462993102464757713805,
28382822881438578166567686407891,
4296513411764040591197640295507,
20651520270837767664896907341135,
17877500508619585235640041999151,
9311196281224336058861716820293,
29518146370084340312878324306873,
11812893701609422662366080768000,
24895487190403604930842520786590,
13149710171831326257871450528924,
22652699617737210570684005716246,
24331519278203466152143911472037,
1308571034000207666350712573193]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
def turn4 : Array ℕ := #[
7134128076851496549328108089248,
6129534461529326447202625974489,
4317336909318559256014820512269,
7025406957803678200989668336482,
26014427148109512011210119988357,
8710638015358333717085403978038,
19376542374069347474788365369351,
4529262522393292099327449669590,
22526731660097073790482773594083,
2707109844686160219721402769612,
5737824790676844694961273301273,
20656486943025374225698993460158,
16928972420709583830979947433521,
12110602434921403779319058305093,
29655266598081184291454763100450]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
def stack : Array ℕ := #[
29835007785238378345473457647949,
21978587844373398699833041339081,
16969728962603417784430491205978,
12422755610164224188214917497011,
12088217773323666831930242555399,
18576528253374490263508600640009,
728193348696156817195700473152,
3340816969323845980645763768003,
28301129789635147764694312982482,
17859616280150931803343123768264,
17250544870340263245012212400704,
5106758991270392843404200363544,
25168447302635861357695851883174,
15916642806934097154689213830326,
7134128076851496549328108089248]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
def stackInv : Array ℕ := #[
12243929602977026094494756286948,
13788556570218884520779468606506,
29565161352751600743615615079172,
25572342295437216266522327478436,
1008540134720697793104740520859,
15255426662158918293975431875276,
19896554031466690592681410823219,
25524614732927541453860174876383,
1495497717715179141455040686240,
13990289612362545865907603231246,
29997784719146099005580873894668,
741082565403065612805669185433,
28356450247154041938018520831800,
25198475089470623036851678638156,
4817380261877061223831122352302]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
def chosenRows : Array ℕ := #[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,36,37,38,39,40,41,42,43,48,49]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
def wordChoice : Array ℕ := #[0,0,0,0,1,1,1,1,2,3,3,3,4,4,5]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
def rowChoice : Array ℕ := #[0,1,2,3,0,1,2,3,0,0,1,2,0,1,0]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
def x2 : Array ℕ := #[0,0,0,1,1,2]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
def y2 : Array ℕ := #[0,1,2,0,1,0]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
def x4 : Array ℕ := #[0,0,0,0,0,1,1,1,1,2,2,2,3,3,4]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
def y4 : Array ℕ := #[0,1,2,3,4,0,1,2,3,0,1,2,0,1,0]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
def x8 : Array ℕ := #[0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,3,3,3,3,3,3,4,4,4,4,4,5,5,5,5,6,6,6,7,7,8]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
def y8 : Array ℕ := #[0,1,2,3,4,5,6,7,8,0,1,2,3,4,5,6,7,0,1,2,3,4,5,6,0,1,2,3,4,5,0,1,2,3,4,0,1,2,3,0,1,2,0,1,0]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
def upperRow : Array ℕ := #[0,0,0,1,1,1,2,2,3]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
def upperCol : Array ℕ := #[1,2,3,1,2,3,2,3,3]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
def slot : Array ℕ := #[9,0,1,2,0,3,4,5,1,4,6,7,2,5,7,8]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
def perms : Array ℕ := #[32896,16640,32769,257,16386,130]
end Surface437415.Cert
end

section
namespace Surface437415.Cert
open Matrix
open scoped BigOperators
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
abbrev F := ZMod 101
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
instance : Fact (Nat.Prime 101) := ⟨by decide⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
def get (t : Array ℕ) (i : ℕ) := (t[i]?).getD 0
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
def digit (s j : ℕ) := (s/128^j)%128
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
def entry (t : Array ℕ) (i j : ℕ) := digit (get t i) j
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
def eye (i j : ℕ) := if i=j then 1 else 0
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
def addEntry (A B : ℕ→ℕ→ℕ) (i j : ℕ) := A i j + B i j
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
def asMatrix {n m : ℕ} (f : ℕ→ℕ→ℕ) : Matrix (Fin n) (Fin m) F := fun i j=> f i j
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
def arrayMatrix {n m : ℕ} (t : Array ℕ) : Matrix (Fin n) (Fin m) F := asMatrix (entry t)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
def total (f : ℕ→ℕ) : ℕ→ℕ
  | 0 => 0
  | n+1 => total f n+f n
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
theorem total_eq (f : ℕ→ℕ) (n : ℕ) : total f n = ∑ j ∈ Finset.range n, f j := by
  induction n with
  | zero => simp [total]
  | succ n ih => simp [total,ih,Finset.sum_range_succ]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
def each (n : ℕ) (f : ℕ→Bool) := (List.range n).all f
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
theorem each_at {n : ℕ} {f : ℕ→Bool} (h : each n f=true) (i : Fin n) : f i=true :=
  List.all_eq_true.mp h i (List.mem_range.mpr i.isLt)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
def vecCheck (m : ℕ) (L R : ℕ→ℕ) := each m (fun j=>L j%101==R j%101)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
def eqCheck (n m : ℕ) (L R : ℕ→ℕ→ℕ) := each n (fun i=>vecCheck m (L i) (R i))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
def product (k : ℕ) (a b : ℕ→ℕ→ℕ) (i j : ℕ) := total (fun l=>a i l*b l j) k
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
theorem checked_eq {n m : ℕ} (a b : ℕ→ℕ→ℕ) (h : eqCheck n m a b=true) :
    asMatrix (n:=n) (m:=m) a=asMatrix b := by
  ext i j
  exact (ZMod.natCast_eq_natCast_iff' _ _ _).mpr (beq_iff_eq.mp (each_at (each_at h i) j))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
theorem cast_product {n m : ℕ} (k : ℕ) (a b : ℕ→ℕ→ℕ) :
    asMatrix (n:=n) (m:=m) (product k a b) = asMatrix a * asMatrix (n:=k) b := by
  ext i j
  change ((total _ k : ℕ):F) = ∑ l : Fin k, (a i l:F)*(b l j:F)
  rw [total_eq,←Fin.sum_univ_eq_sum_range]
  push_cast
  rfl
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
theorem cast_eye (n : ℕ) : asMatrix (n:=n) (m:=n) eye=1 := by
  ext i j
  simp [asMatrix,eye,Matrix.one_apply,Fin.ext_iff,apply_ite]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
theorem cast_add {n m : ℕ} (a b : ℕ→ℕ→ℕ) :
    asMatrix (n:=n) (m:=m) (addEntry a b)=asMatrix a+asMatrix b := by
  ext i j
  exact Nat.cast_add _ _
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
theorem cast_zero (n m : ℕ) : asMatrix (n:=n) (m:=m) (fun _ _=>0)=0 := by ext; simp [asMatrix]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
def idx (d i j : ℕ) := i*(d+1) - i*(i-1)/2 + j
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
def pairIndex (i j : ℕ) := idx 8 (get x4 i+get x4 j) (get y4 i+get y4 j)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
def hankel (r i j : ℕ) := entry nulls r (pairIndex i j)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
def gEntry := addEntry (addEntry (hankel 0) (hankel 1)) (hankel 2)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
def hMat (r : ℕ) : Matrix (Fin 15) (Fin 15) F := asMatrix (hankel r)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
def gMat : Matrix (Fin 15) (Fin 15) F := asMatrix gEntry
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
abbrev m15 (t : Array ℕ) : Matrix (Fin 15) (Fin 15) F := arrayMatrix t
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
abbrev w42 (t : Array ℕ) : Matrix (Fin 42) (Fin 42) F := arrayMatrix t
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
theorem Gdef : gMat=hMat 0+hMat 1+hMat 2 := by rw [gMat,gEntry,cast_add,cast_add]; rfl
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
theorem checked_mul {n m : ℕ} (k : ℕ) (a b c : ℕ→ℕ→ℕ)
    (ok : eqCheck n m (product k a b) c=true) :
    asMatrix (n:=n) (m:=k) a * asMatrix (m:=m) b=asMatrix c := by
  rw [←cast_product]
  exact checked_eq _ _ ok
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
theorem pivot_right_inverse : w42 torig * w42 pivotInv=1 := by
  rw [←cast_eye 42]
  exact checked_mul _ _ _ _ (by decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
theorem nullity_relation :
    (arrayMatrix torig : Matrix (Fin 42) (Fin 45) F) *
    (arrayMatrix nulls : Matrix (Fin 3) (Fin 45) F)ᵀ=0 := by
  rw [←cast_zero 42 3]
  exact checked_mul 45 (entry torig) (fun i j=>entry nulls j i) _ (by decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
theorem null_identity :
    asMatrix (n:=3) (m:=3) (fun i j=>entry nulls i (42+j))=1 := by
  rw [←cast_eye 3]
  exact checked_eq _ _ (by decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
theorem g_left_inverse : m15 ginv * gMat=1 := by
  rw [←cast_eye 15]
  exact checked_mul _ _ _ _ (by decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
theorem g_u : gMat * m15 us=hMat 1 := checked_mul _ _ _ _ (by decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
theorem g_v : gMat * m15 vs=hMat 2 := checked_mul _ _ _ _ (by decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
theorem commutator : m15 ks=m15 us*m15 vs-m15 vs*m15 us := by
  have hUV : m15 us*m15 vs=m15 uvs := checked_mul _ _ _ _ (by decide +kernel)
  have hVU : m15 vs*m15 us=m15 vus := checked_mul _ _ _ _ (by decide +kernel)
  rw [hUV,hVU,eq_sub_iff_add_eq]
  change asMatrix (entry ks)+asMatrix (entry vus)=asMatrix (n:=15) (m:=15) (entry uvs)
  rw [←cast_add]
  exact checked_eq _ _ (by decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
theorem t1 : m15 ks*m15 us=m15 turn1 := checked_mul _ _ _ _ (by decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
theorem tv : m15 ks*m15 vs=m15 other := checked_mul _ _ _ _ (by decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
theorem t2 : m15 turn1*m15 us=m15 turn2 := checked_mul _ _ _ _ (by decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
theorem t3 : m15 turn2*m15 us=m15 turn3 := checked_mul _ _ _ _ (by decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
theorem t4 : m15 turn3*m15 us=m15 turn4 := checked_mul _ _ _ _ (by decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
theorem stack_inverse : m15 stackInv*m15 stack=1 := by
  rw [←cast_eye 15]
  exact checked_mul _ _ _ _ (by decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
def powerChoice (k : ℕ) := #[ks,turn1,other,turn2,turn3,turn4][k]?.getD #[]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
theorem stack_rows (i j : Fin 15) : m15 stack i j =
    (entry (powerChoice (get wordChoice i)) (get rowChoice i) j : F) := by
  have h : asMatrix (n:=15) (m:=15) (entry stack) =
     asMatrix (fun i j=>entry (powerChoice (get wordChoice i)) (get rowChoice i) j) :=
       checked_eq _ _ (by decide +kernel)
  exact congrFun (congrFun h i) j
end Surface437415.Cert
end

section
namespace Surface437415.Graded
open MvPolynomial
noncomputable section

abbrev S (K : Type*) [Field K] (d : ℕ) := homogeneousSubmodule (Fin 3) K d
abbrev P (K : Type*) [Field K] := MvPolynomial (Fin 3) K

instance homogeneousFinite (K : Type*) [Field K] (d : ℕ) : Module.Finite K (S K d) :=
  Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg _ _ d)

private def exps (d : ℕ) : ↥{e : Fin 3 →₀ ℕ | e.degree = d} ≃ Sym (Fin 3) d where
  toFun e := ⟨e.1.toMultiset, by rw [Finsupp.card_toMultiset]; exact e.2⟩
  invFun t := ⟨t.1.toFinsupp, by
    change t.1.toFinsupp.sum (fun _ => id) = d
    rw [← Finsupp.card_toMultiset,Multiset.toFinsupp_toMultiset]
    exact t.2⟩
  left_inv _ := Subtype.ext (Multiset.toFinsupp.apply_symm_apply _)
  right_inv _ := Subtype.ext (Multiset.toFinsupp_toMultiset _)

theorem finrank_S (K : Type*) [Field K] (d : ℕ) :
    Module.finrank K (S K d) = (d+2).choose 2 := by
  classical
  let _ : Fintype ↥{e : Fin 3 →₀ ℕ | e.degree = d} := Fintype.ofEquiv (Sym (Fin 3) d) (exps d).symm
  unfold S
  rw [homogeneousSubmodule_eq_finsupp_supported]
  change Module.finrank K (restrictSupport K {e : Fin 3 →₀ ℕ | e.degree = d}) = _
  rw [Module.finrank_eq_card_basis (basisRestrictSupport K {e : Fin 3 →₀ ℕ | e.degree = d})]
  rw [Fintype.card_congr (exps d),Sym.card_sym_eq_choose]
  simp only [Fintype.card_fin]
  rw [show 3+d-1=d+2 by omega, Nat.choose_symm_of_eq_add (n:=d+2) (a:=d) (b:=2) rfl]

def tangent {K : Type*} [Field K] (b : ℕ) (A B C : P K) :
    (S K 4 × S K (8-b) × S K b) →ₗ[K] P K where
  toFun x := A * x.1 + B * x.2.1 + C * x.2.2
  map_add' x y := by simp only [Prod.fst_add,Prod.snd_add,Submodule.coe_add,mul_add]; abel
  map_smul' k x := by simp [smul_add]

private def relations {K : Type*} [Field K] {b : ℕ} (hb : b ≤ 4) (A B C : P K)
    (hA : A.IsHomogeneous 4) (hB : B.IsHomogeneous b) (hC : C.IsHomogeneous (8-b)) :
    (S K (4-b) × K) →ₗ[K] (S K 4 × S K (8-b) × S K b) where
  toFun x :=
    (⟨B * x.1, by
       have hV : ((x.1 : S K (4-b)) : P K).IsHomogeneous (4-b) := x.1.2
       change (B * (x.1 : P K)).IsHomogeneous 4
       simpa only [show b+(4-b)=4 by omega] using hB.mul hV⟩,
     ⟨-(A * x.1) + x.2 • C, by
       have hV : ((x.1 : S K (4-b)) : P K).IsHomogeneous (4-b) := x.1.2
       have h := (hA.mul hV).neg
       rw [show 4+(4-b)=8-b by omega] at h
       exact h.add ((S K (8-b)).smul_mem x.2 hC)⟩,
     ⟨-(x.2 • B), (S K b).neg_mem ((S K b).smul_mem x.2 hB)⟩)
  map_add' x y := by
    apply Prod.ext
    · apply Subtype.ext; change B*(↑x.1+↑y.1)=_; simp [mul_add]
    · apply Prod.ext
      · apply Subtype.ext; change -(A*(↑x.1+↑y.1))+(x.2+y.2)•C=_
        simp [mul_add,add_smul]; abel
      · apply Subtype.ext; change -((x.2+y.2)•B)=_; simp only [add_smul,neg_add_rev]; exact add_comm _ _
  map_smul' k x := by
    apply Prod.ext
    · apply Subtype.ext; change B*(k • (x.1 : P K))=k • (B * (x.1 : P K))
      exact mul_smul_comm _ _ _
    · apply Prod.ext
      · apply Subtype.ext; change -(A*(k • (x.1 : P K)))+(k*x.2)•C=k • (-(A*(x.1:P K))+x.2•C)
        simp [smul_add,mul_smul]
      · apply Subtype.ext; change -((k*x.2)•B)=k • -(x.2•B); simp [mul_smul]

theorem finrank_tangent_le {K : Type*} [Field K] {b : ℕ} (h1 : 1 ≤ b) (h4 : b ≤ 4)
    (A B C : P K) (hA : A.IsHomogeneous 4) (hB : B.IsHomogeneous b)
    (hC : C.IsHomogeneous (8-b)) (nB : B ≠ 0) :
    Module.finrank K (LinearMap.range (tangent b A B C)) ≤ 43 := by
  let t := tangent b A B C
  let r := relations h4 A B C hA hB hC
  have hc (x : S K (4-b) × K) : r x ∈ LinearMap.ker t := by
    change A*(B*(x.1:P K))+B*(-(A*(x.1:P K))+x.2•C)+C*(-(x.2•B))=0
    simp only [Algebra.smul_def]; ring
  let k := r.codRestrict (LinearMap.ker t) hc
  have inj : Function.Injective k := by
    intro x y eqs
    have eqr : r x = r y := Subtype.ext_iff.mp eqs
    have eqv := congrArg (fun z : S K 4 × S K (8-b) × S K b => (z.1 : P K)) eqr
    have eqc := congrArg (fun z : S K 4 × S K (8-b) × S K b => (z.2.2 : P K)) eqr
    change B*(x.1:P K)=B*(y.1:P K) at eqv
    change -(x.2•B) = -(y.2•B) at eqc
    apply Prod.ext
    · exact Subtype.ext (mul_left_cancel₀ nB eqv)
    · exact (smul_left_injective K nB) (neg_injective eqc)
  have bound := k.finrank_le_finrank_of_injective inj
  have eq := t.finrank_range_add_finrank_ker
  simp only [Module.finrank_prod,Module.finrank_self,finrank_S] at bound eq
  change Module.finrank K t.range ≤ 43
  interval_cases b <;> norm_num [Nat.choose] at bound eq <;> omega

end
end Surface437415.Graded
end

section
open MvPolynomial
namespace Surface437415.Graded
noncomputable section

/-- Monomial order used by the numerical certificate: the first exponent increases
in the outer loop and the second exponent increases in the inner loop. -/
def grid (d : ℕ) : List (ℕ × ℕ) :=
  (List.range (d+1)).flatMap fun i => (List.range (d+1-i)).map fun j => (i,j)
def pairAt (d i : ℕ) : ℕ × ℕ := ((grid d)[i]?).getD (0,0)
def triple (x y z : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 x + Finsupp.single 1 y + Finsupp.single 2 z

structure Layout (d n : ℕ) where
  points : Fin n → ℕ × ℕ
  within (i : Fin n) : (points i).1+(points i).2 ≤ d
  distinct : Function.Injective points

def Layout.exp {d n} (L : Layout d n) (i : Fin n) : Fin 3 →₀ ℕ :=
  triple (L.points i).1 (L.points i).2 (d-((L.points i).1+(L.points i).2))

theorem Layout.degree_exp {d n} (L : Layout d n) (i : Fin n) : (L.exp i).degree = d := by
  simp only [Layout.exp,triple,map_add,Finsupp.degree_single]
  have := L.within i
  omega

theorem Layout.exp_injective {d n} (L : Layout d n) : Function.Injective L.exp := by
  intro i j h
  apply L.distinct
  apply Prod.ext
  · simpa [Layout.exp,triple,Finsupp.single_apply] using congrArg (fun f : Fin 3 →₀ ℕ => f 0) h
  · simpa [Layout.exp,triple,Finsupp.single_apply] using congrArg (fun f : Fin 3 →₀ ℕ => f 1) h

def Layout.poly {K : Type*} [Field K] {d n} (L : Layout d n) :
    (Fin n → K) →ₗ[K] S K d where
  toFun v := ⟨∑ i, monomial (L.exp i) (v i), (S K d).sum_mem fun i _ =>
    isHomogeneous_monomial (v i) (L.degree_exp i)⟩
  map_add' u v := by apply Subtype.ext; simp [Finset.sum_add_distrib]
  map_smul' a v := by apply Subtype.ext; simp [Finset.smul_sum,smul_monomial]

def Layout.coords {K : Type*} [Field K] {d n} (L : Layout d n) : P K →ₗ[K] (Fin n → K) :=
  LinearMap.pi fun i => lcoeff K (L.exp i)

@[simp] theorem Layout.coords_poly {K : Type*} [Field K] {d n} (L : Layout d n) (v : Fin n → K) :
    L.coords (L.poly v : P K) = v := by
  funext i
  change coeff (L.exp i) (∑ j, monomial (L.exp j) (v j)) = v i
  simp [coeff_sum,coeff_monomial,L.exp_injective.eq_iff]

def Layout.equiv {K : Type*} [Field K] {d n} (L : Layout d n) (hn : n=(d+2).choose 2) :
    (Fin n → K) ≃ₗ[K] S K d := by
  have hinj : Function.Injective (L.poly (K:=K)) := fun _ _ h =>
    by simpa using congrArg (fun z : S K d => L.coords (z:P K)) h
  exact LinearEquiv.ofBijective L.poly ⟨hinj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [Module.finrank_fin_fun,finrank_S,hn])).mp hinj⟩

theorem Layout.poly_coords {K : Type*} [Field K] {d n} (L : Layout d n) (hn : n=(d+2).choose 2)
    (f : S K d) : L.poly (L.coords (f : P K)) = f := by
  obtain ⟨v,hv⟩ := (L.equiv (K:=K) hn).surjective f
  change L.poly v=f at hv
  rw [← hv,L.coords_poly]

def standardLayout (d n : ℕ) (hb : ∀ i : Fin n, (pairAt d i).1+(pairAt d i).2 ≤ d)
    (hd : ∀ i j : Fin n, pairAt d i = pairAt d j → i=j) : Layout d n :=
  ⟨fun i => pairAt d i,hb,fun {_ _} h => hd _ _ h⟩


set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
def layout2 : Layout 2 6 := standardLayout _ _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
def layout4 : Layout 4 15 := standardLayout _ _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
def layout6 : Layout 6 28 := standardLayout _ _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
def layout8 : Layout 8 45 := standardLayout _ _ (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
def idx (d i j : ℕ) : ℕ := i*(d+1)-i*(i-1)/2+j
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
def index44Nat (i j : Fin 15) : ℕ :=
  idx 8 ((pairAt 4 i).1+(pairAt 4 j).1) ((pairAt 4 i).2+(pairAt 4 j).2)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
def index44 (i j : Fin 15) : Fin 45 :=
  ⟨index44Nat i j, (by decide +kernel : ∀ i j : Fin 15, index44Nat i j < 45) i j⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
theorem index44_exp (i j : Fin 15) : layout8.exp (index44 i j) = layout4.exp i + layout4.exp j := by
  have middle : ∀ i j : Fin 15, let p := pairAt 4 i; let q := pairAt 4 j
    let r := pairAt 8 (index44 i j)
    r.1 = p.1+q.1 ∧ r.2 = p.2+q.2 ∧ 8-(r.1+r.2) = (4-(p.1+p.2))+(4-(q.1+q.2)) := by decide +kernel
  obtain ⟨h₁,h₂,h₃⟩ := middle i j
  change triple _ _ _ = triple _ _ _ + triple _ _ _
  change triple (pairAt 8 _).1 (pairAt 8 _).2 (8-((pairAt 8 _).1+(pairAt 8 _).2)) = _
  rw [h₃,h₁,h₂]
  simp only [triple,Finsupp.single_add,layout4,standardLayout]
  ac_rfl

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
theorem weighted_monomial {K : Type*} [Field K] (r : Fin 45 → K)
    (m : Fin 45) (a : K) :
    ∑ k, r k * layout8.coords (monomial (layout8.exp m) a) k = r m*a := by
  change ∑ k, r k * coeff (layout8.exp k) (monomial (layout8.exp m) a) = _
  simp only [coeff_monomial,layout8.exp_injective.eq_iff,mul_ite,mul_zero]
  simp

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
/-- A contraction of the coefficients of a quartic times a monomial is the
appropriate row of its associated catalecticant applied to its quartic vector. -/
theorem contraction {K : Type*} [Field K] (r : Fin 45 → K) (f : S K 4) (j : Fin 15) :
    ∑ k, r k * layout8.coords ((f : P K)*monomial (layout4.exp j) 1) k =
    ∑ i, r (index44 i j) * layout4.coords (f : P K) i := by
  obtain ⟨v,h⟩ := (layout4.equiv (K:=K) (by decide)).surjective f
  change layout4.poly v = f at h
  rw [←h,layout4.coords_poly]
  change ∑ k, r k * (layout8.coords ((∑ i, monomial (layout4.exp i) (v i)) * _)) k = _
  simp only [Finset.sum_mul,map_sum,Finset.sum_apply,Finset.mul_sum,monomial_mul, mul_one]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [←index44_exp]
  exact weighted_monomial _ _ _

end
end Surface437415.Graded
end

section
open Matrix Submodule
open scoped Matrix
namespace Surface437415.Graded
noncomputable section

/-- The three catalecticants associated with annihilating octic linear forms
send the coefficients of a quartic to three vectors of length fifteen. -/
theorem two_contraction_rows {K : Type*} [Field K]
    (H : Fin 3 → Matrix (Fin 15) (Fin 15) K) (a : Fin 15 → K) (ha : a ≠ 0)
    (G : Matrix (Fin 15) (Fin 15) K) (hG : G=H 0+H 1+H 2) (hn : G.det ≠ 0)
    (obstruction : ∀ u v : K, (G.adjugate * H 1) *ᵥ a = u • a →
        (G.adjugate * H 2) *ᵥ a = v • a → a=0) :
    2 ≤ (Matrix.of (fun t : Fin 3 => (H t) *ᵥ a)).rank := by
  let M := Matrix.of (fun t : Fin 3 => (H t) *ᵥ a)
  let R := span K (Set.range M.row)
  have hz : G *ᵥ a ≠ 0 := fun h => ha (Matrix.eq_zero_of_mulVec_eq_zero hn h)
  have hr (t : Fin 3) : (H t) *ᵥ a ∈ R := Submodule.subset_span ⟨t,rfl⟩
  have hg : G *ᵥ a ∈ R := by rw [hG,Matrix.add_mulVec,Matrix.add_mulVec]; exact R.add_mem (R.add_mem (hr 0) (hr 1)) (hr 2)
  by_contra! hsmall
  have dim : Module.finrank K R ≤ 1 := by
    change M.rank < 2 at hsmall
    rw [Matrix.rank_eq_finrank_span_row] at hsmall
    exact Nat.le_of_lt_succ hsmall
  have eq : K ∙ (G *ᵥ a) = R := Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem _ _).mpr hg)
    (by rw [finrank_span_singleton hz]; exact dim)
  have proportional (t : Fin 3) : ∃ z : K, z • (G *ᵥ a) = (H t) *ᵥ a :=
    Submodule.mem_span_singleton.mp (eq.symm ▸ hr t)
  have eigen (t : Fin 3) : ∃ z : K, (G.adjugate * H t) *ᵥ a = z • a := by
    obtain ⟨c,hc⟩ := proportional t
    refine ⟨c*G.det, ?_⟩
    rw [←Matrix.mulVec_mulVec, ←hc,Matrix.mulVec_smul, Matrix.mulVec_mulVec,
        Matrix.adjugate_mul,Matrix.smul_mulVec,Matrix.one_mulVec,mul_smul]
  obtain ⟨u,hu⟩ := eigen 1
  obtain ⟨v,hv⟩ := eigen 2
  exact ha (obstruction u v hu hv)

/-- If D contains the determinant tangent rows and the quartic-multiple
rows, the map of D into the three-dimensional quotient has kernel dimension
at least the first rank and image dimension at least the second rank. -/
theorem rank_growth {K : Type*} [Field K] (D : Submodule K (Fin 45 → K))
    (W : Matrix (Fin 42) (Fin 45) K) (E : (Fin 45 → K) →ₗ[K] (Fin 3 → K))
    (u : Fin 15 → (Fin 45 → K)) (M : Matrix (Fin 3) (Fin 15) K)
    (hwD : ∀ i, W.row i ∈ D) (hkill : ∀ i, E (W.row i)=0)
    (huD : ∀ j, u j ∈ D) (hMu : ∀ j, M.col j=E (u j)) :
    W.rank + M.rank ≤ Module.finrank K D := by
  let B := Submodule.span K (Set.range W.row)
  have hBD : B ≤ D := Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact hwD i)
  have hBk : B ≤ E.ker := Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact hkill i)
  let e := E.domRestrict D
  let k : B →ₗ[K] e.ker := (Submodule.inclusion hBD).codRestrict e.ker (fun x => hBk x.2)
  have inj : Function.Injective k := fun _ _ h => Subtype.ext (congrArg (fun z : e.ker => (z.1 : Fin 45 → K)) h)
  have nker := k.finrank_le_finrank_of_injective inj
  have hcols : Submodule.span K (Set.range M.col) ≤ e.range := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact ⟨⟨u j,huD j⟩,(hMu j).symm⟩
  have nrange := Submodule.finrank_mono hcols
  change Module.finrank K (Submodule.span K (Set.range W.row)) ≤ _ at nker
  rw [←Matrix.rank_eq_finrank_span_row] at nker
  rw [←Matrix.rank_eq_finrank_span_cols] at nrange
  have allrank := e.finrank_range_add_finrank_ker
  omega

end
end Surface437415.Graded
end

section
namespace Surface437415.Alternative
open Matrix
variable {R : Type*} [CommRing R]
abbrev Mat (n : ℕ) (R : Type*) := Matrix (Fin n) (Fin n) R
def first42 (i : Fin 42) : Fin 45 := ⟨i.val,by omega⟩
def last3 (i : Fin 3) : Fin 45 := ⟨42+i.val,by omega⟩
def headBlock (W : Matrix (Fin 42) (Fin 45) R) := W.submatrix id first42
def tailBlock (W : Matrix (Fin 42) (Fin 45) R) := W.submatrix id last3
def unnormalizedNull (W : Matrix (Fin 42) (Fin 45) R) : Matrix (Fin 3) (Fin 45) R := fun i j=>
  if h : j.val<42 then -((headBlock W).adjugate * tailBlock W) ⟨j.val,h⟩ i
  else (headBlock W).det * (if j.val=42+i.val then 1 else 0)

theorem null_head (W : Matrix (Fin 42) (Fin 45) R) (i : Fin 3) (j : Fin 42) :
    unnormalizedNull W i (first42 j) = -((headBlock W).adjugate * tailBlock W) j i := by
  exact dif_pos j.isLt
theorem null_tail (W : Matrix (Fin 42) (Fin 45) R) (i j : Fin 3) :
    unnormalizedNull W i (last3 j) = (headBlock W).det * (if j=i then 1 else 0) := by
  simp [unnormalizedNull,last3,Fin.ext_iff]
theorem zeros_from_blocks (L : Mat 42 R) (T : Matrix (Fin 42) (Fin 3) R) :
    L*(-(L.adjugate*T)) + L.det • T=0 := by
  rw [Matrix.mul_neg,←Matrix.mul_assoc,Matrix.mul_adjugate, Matrix.smul_mul,Matrix.one_mul,neg_add_cancel]

variable {n : ℕ}
def comm (U V : Mat n R) := U*V-V*U
def wordMatrix (U V : Mat n R) (i : Fin 6) : Mat n R :=
  match i.val with
  | 0 => comm U V
  | 1 => comm U V*U
  | 2 => comm U V*V
  | 3 => comm U V*U^2
  | 4 => comm U V*U^3
  | _ => comm U V*U^4
def words (i : Fin 15) : Fin 6 := if i<4 then 0 else if i<8 then 1 else
  if i<9 then 2 else if i<12 then 3 else if i<14 then 4 else 5
def row (i : Fin 15) : Fin 15 := if i<4 then i else if i<8 then i-4 else
  if i<9 then 0 else if i<12 then i-9 else if i<14 then i-12 else 0
def obs (U V : Mat 15 R) : Mat 15 R := fun i j=>wordMatrix U V (words i) (row i) j
theorem no_joint_eigen (U V : Mat 15 R) [IsDomain R] (nonsing : (obs U V).det ≠ 0)
    (a b : R) (v : Fin 15→R) (hu : U *ᵥ v = a • v) (hv : V *ᵥ v = b • v) : v=0 := by
  have h0 : comm U V *ᵥ v = 0 := by
    rw [comm,Matrix.sub_mulVec,←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,hu,hv,
      Matrix.mulVec_smul,Matrix.mulVec_smul,hv,hu,smul_smul,smul_smul,mul_comm,sub_self]
  have hp (k : ℕ) : U^k *ᵥ v = a^k • v := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ,←Matrix.mulVec_mulVec,hu,Matrix.mulVec_smul,ih,smul_smul,pow_succ']
  have hw (i : Fin 6) : wordMatrix U V i *ᵥ v = 0 := by
    fin_cases i <;> simp only [wordMatrix]
    · exact h0
    · rw [←Matrix.mulVec_mulVec,hu,Matrix.mulVec_smul,h0,smul_zero]
    · rw [←Matrix.mulVec_mulVec,hv,Matrix.mulVec_smul,h0,smul_zero]
    all_goals rw [←Matrix.mulVec_mulVec,hp,Matrix.mulVec_smul,h0,smul_zero]
  apply Matrix.eq_zero_of_mulVec_eq_zero nonsing
  funext i
  exact congrFun (hw (words i)) (row i)
def cat (ix : Fin 15→Fin 15→Fin 45) (W : Matrix (Fin 42) (Fin 45) R) (r : Fin 3) : Mat 15 R :=
  fun i j=>unnormalizedNull W r (ix i j)
def gram (ix : Fin 15→Fin 15→Fin 45) (W : Matrix (Fin 42) (Fin 45) R) :=
  cat ix W 0 + cat ix W 1 + cat ix W 2
def uFamily (ix : Fin 15→Fin 15→Fin 45) (W : Matrix (Fin 42) (Fin 45) R) :=
  (gram ix W).adjugate * cat ix W 1
def vFamily (ix : Fin 15→Fin 15→Fin 45) (W : Matrix (Fin 42) (Fin 45) R) :=
  (gram ix W).adjugate * cat ix W 2
def Valid (ix : Fin 15→Fin 15→Fin 45) (W : Matrix (Fin 42) (Fin 45) R) :=
  (headBlock W).det ≠ 0 ∧ (gram ix W).det ≠ 0 ∧ (obs (uFamily ix W) (vFamily ix W)).det ≠ 0

theorem split_product (W : Matrix (Fin 42) (Fin 45) R) (E : Matrix (Fin 3) (Fin 45) R) :
    W * Eᵀ = headBlock W * (E.submatrix id first42)ᵀ +
      tailBlock W * (E.submatrix id last3)ᵀ := by
  ext i j
  change (∑ k : Fin (42+3), W i k * E j k) =
      (∑ k : Fin 42, W i (first42 k) * E j (first42 k)) +
      ∑ k : Fin 3, W i (last3 k) * E j (last3 k)
  exact Fin.sum_univ_add _

theorem annihilation (W : Matrix (Fin 42) (Fin 45) R) :
    W * (unnormalizedNull W : Matrix (Fin 3) (Fin 45) R)ᵀ = 0 := by
  rw [split_product W (unnormalizedNull W)]
  have l : ((unnormalizedNull W : Matrix (Fin 3) (Fin 45) R).submatrix id first42)ᵀ =
     -((headBlock W).adjugate * tailBlock W) := by ext i j; exact null_head W j i
  have r : ((unnormalizedNull W : Matrix (Fin 3) (Fin 45) R).submatrix id last3)ᵀ =
     (headBlock W).det • (1 : Mat 3 R) := by
    ext i j
    have hh := null_tail W j i
    simpa [Matrix.one_apply,Matrix.smul_apply,smul_eq_mul] using hh
  rw [l,r,Matrix.mul_smul,Matrix.mul_one]
  exact zeros_from_blocks _ _

theorem null_scale (W : Matrix (Fin 42) (Fin 45) R) (E : Matrix (Fin 3) (Fin 45) R)
    (ann : W * Eᵀ=0) (rn : E.submatrix id last3=1) :
    (unnormalizedNull W : Matrix (Fin 3) (Fin 45) R) = (headBlock W).det • E := by
  rw [split_product, rn, Matrix.transpose_one,Matrix.mul_one] at ann
  have eq := eq_neg_of_add_eq_zero_left ann
  have block := congrArg (fun X : Matrix (Fin 42) (Fin 3) R=>(headBlock W).adjugate * X) eq
  change (headBlock W).adjugate * (headBlock W * (E.submatrix id first42)ᵀ) = _ at block
  rw [← Matrix.mul_assoc,Matrix.adjugate_mul,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_neg] at block
  ext i j
  by_cases hj : j.val<42
  · let k : Fin 42 := ⟨j.val,hj⟩
    change unnormalizedNull W i (first42 k) = _
    rw [null_head]
    exact (congrFun (congrFun block k) i).symm
  · let k : Fin 3 := ⟨j.val-42, by omega⟩
    have same : j=last3 k := Fin.ext (by dsimp [k,last3]; omega)
    rw [same,null_tail]
    have ee := congrFun (congrFun rn i) k
    change E i (last3 k) = (1 : Mat 3 R) i k at ee
    simp [Matrix.smul_apply,smul_eq_mul,ee,Matrix.one_apply,eq_comm]

end Surface437415.Alternative
end

section
namespace Surface437415.Alternative
open Matrix
variable {R : Type*} [CommRing R]
def wordDegree (i : Fin 6) := #[2,3,3,4,5,6][i.val]?.getD 0
theorem comm_scale (c:R) (U V : Mat 15 R) :
    comm (c • U) (c • V)=c^2 • comm U V := by
  simp only [comm,smul_mul_smul_comm,pow_two,smul_sub]
theorem word_scale (c : R) (U V : Mat 15 R) (i : Fin 6) :
    wordMatrix (c • U) (c • V) i = c^(wordDegree i) • wordMatrix U V i := by
  fin_cases i <;> simp only [wordMatrix,comm_scale,smul_pow,smul_mul_smul_comm]
  all_goals first | rfl | (congr 1; norm_num [wordDegree]; ring)
theorem obs_scale (c : R) (U V : Mat 15 R) :
    obs (c • U) (c • V) = diagonal (fun i=>c^(wordDegree (words i))) * obs U V := by
  ext i j
  rw [diagonal_mul]
  exact congrFun (congrFun (word_scale c U V (words i)) (row i)) j
theorem obs_scale_ne_zero [IsDomain R] (c : R) (hc : c≠0) (U V : Mat 15 R) (h : (obs U V).det≠0) :
    (obs (c • U) (c • V)).det≠0 := by
  rw [obs_scale,Matrix.det_mul,Matrix.det_diagonal]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun i _=>pow_ne_zero _ hc)) h
end Surface437415.Alternative
end

section
namespace Surface437415.Alternative
open Matrix
variable {R S : Type*} [CommRing R] [CommRing S]
variable (f : R→+*S) (ix : Fin 15→Fin 15→Fin 45) (W : Matrix (Fin 42) (Fin 45) R)
theorem null_map : (unnormalizedNull W).map f=unnormalizedNull (W.map f) := by
  have hl : f.mapMatrix (headBlock W)=headBlock (W.map f) := rfl
  have hr : (tailBlock W).map f=tailBlock (W.map f) := rfl
  have hh : ((headBlock W).adjugate * tailBlock W).map f = (headBlock (W.map f)).adjugate * tailBlock (W.map f) := by
    rw [Matrix.map_mul]
    change f.mapMatrix (headBlock W).adjugate * (tailBlock W).map f = _
    rw [f.map_adjugate,hl,hr]
  ext i j
  simp only [Matrix.map_apply,unnormalizedNull]
  split_ifs with hj h
  · rw [map_neg]
    exact congrArg Neg.neg (congrFun (congrFun hh _) _)
  all_goals simp [f.map_det,hl]
theorem cat_map (i : Fin 3) : f.mapMatrix (cat ix W i)=cat ix (W.map f) i := by
  ext j k
  exact congrFun (congrFun (null_map f W) i) (ix j k)
theorem gram_map : f.mapMatrix (gram ix W)=gram ix (W.map f) := by
  simp only [gram,map_add,cat_map]
theorem uFamily_map : f.mapMatrix (uFamily ix W)=uFamily ix (W.map f) := by
  simp only [uFamily,map_mul,f.map_adjugate,gram_map,cat_map]
theorem vFamily_map : f.mapMatrix (vFamily ix W)=vFamily ix (W.map f) := by
  simp only [vFamily,map_mul,f.map_adjugate,gram_map,cat_map]
theorem word_map (U V : Mat 15 R) (i : Fin 6) :
    f.mapMatrix (wordMatrix U V i)=wordMatrix (f.mapMatrix U) (f.mapMatrix V) i := by
  fin_cases i <;> simp [wordMatrix,comm,map_mul,map_sub,map_pow]
theorem obs_map (U V : Mat 15 R) :
    f.mapMatrix (obs U V)=obs (f.mapMatrix U) (f.mapMatrix V) := by
  ext i j
  exact congrFun (congrFun (word_map f U V (words i)) (row i)) j
theorem valid_of_map (h : Valid ix (W.map f)) : Valid ix W := by
  have hl : f.mapMatrix (headBlock W)=headBlock (W.map f) := rfl
  rcases h with ⟨hl0,hg0,ho0⟩
  refine ⟨fun bad=>hl0 ?_,fun bad=>hg0 ?_,fun bad=>ho0 ?_⟩
  · rw [←hl,←f.map_det,bad,map_zero]
  · rw [←gram_map f ix W,←f.map_det,bad,map_zero]
  · rw [←uFamily_map f ix W,←vFamily_map f ix W,←obs_map,←f.map_det,bad,map_zero]
theorem valid_map (inj : Function.Injective f) (h : Valid ix W) : Valid ix (W.map f) := by
  have hl : f.mapMatrix (headBlock W)=headBlock (W.map f) := rfl
  rcases h with ⟨h1,h2,h3⟩
  refine ⟨?_,?_,?_⟩
  · rwa [←hl,←f.map_det,map_ne_zero_iff f inj]
  · rwa [←gram_map f ix W,←f.map_det,map_ne_zero_iff f inj]
  · rwa [←uFamily_map f ix W,←vFamily_map f ix W,←obs_map,←f.map_det,map_ne_zero_iff f inj]
end Surface437415.Alternative
end

section
namespace Surface437415.Cert
open Matrix Surface437415.Alternative
def W0 : Matrix (Fin 42) (Fin 45) F := arrayMatrix torig
def E0 : Matrix (Fin 3) (Fin 45) F := arrayMatrix nulls
theorem ix_lt (i j : Fin 15) : pairIndex i j<45 := by
  have h : each 15 (fun i=>each 15 (fun j=>decide (pairIndex i j<45)))=true := by decide +kernel
  exact of_decide_eq_true (each_at (each_at h i) j)
def certIndex (i j : Fin 15) : Fin 45 := ⟨pairIndex i j,ix_lt i j⟩
theorem concrete_head : headBlock W0 = w42 torig := rfl
theorem det_ne_of_right_inv {R : Type*} [CommRing R] [IsDomain R] {n : ℕ} {L M : Mat n R}
    (h : L*M=1) : L.det≠0 ∧ M.det≠0 := by
  have hh := congrArg Matrix.det h
  rw [Matrix.det_mul,Matrix.det_one] at hh
  exact (mul_ne_zero_iff.mp (hh ▸ one_ne_zero))
theorem rank_head : (headBlock W0).det≠0 := by
  rw [concrete_head]
  exact (det_ne_of_right_inv pivot_right_inverse).1
theorem concrete_null : unnormalizedNull W0=(headBlock W0).det • E0 :=
  null_scale W0 E0 nullity_relation null_identity
theorem concrete_cat (r : Fin 3) : cat certIndex W0 r = (headBlock W0).det • hMat r := by
  ext i j
  exact congrFun (congrFun concrete_null r) (certIndex i j)
theorem concrete_gram : gram certIndex W0=(headBlock W0).det • gMat := by
  rw [Alternative.gram,concrete_cat,concrete_cat,concrete_cat,Gdef,smul_add,smul_add]
  rfl
theorem rank_gram : (gram certIndex W0).det≠0 := by
  rw [concrete_gram,Matrix.det_smul]
  exact mul_ne_zero (pow_ne_zero _ rank_head) (det_ne_of_right_inv g_left_inverse).2
theorem concrete_u : uFamily certIndex W0=(gram certIndex W0).det • m15 us := by
  have eq : (gram certIndex W0)*m15 us = cat certIndex W0 1 := by
    rw [concrete_gram,Matrix.smul_mul,g_u,concrete_cat]
    rfl
  rw [uFamily,←eq,←Matrix.mul_assoc,Matrix.adjugate_mul,Matrix.smul_mul,Matrix.one_mul]
theorem concrete_v : vFamily certIndex W0=(gram certIndex W0).det • m15 vs := by
  have eq : (gram certIndex W0)*m15 vs = cat certIndex W0 2 := by
    rw [concrete_gram,Matrix.smul_mul,g_v,concrete_cat]
    rfl
  rw [vFamily,←eq,←Matrix.mul_assoc,Matrix.adjugate_mul,Matrix.smul_mul,Matrix.one_mul]
theorem word_concrete (k : Fin 6) :
    wordMatrix (m15 us) (m15 vs) k = m15 (powerChoice k) := by
  have C : comm (m15 us) (m15 vs)=m15 ks := commutator.symm
  fin_cases k
  · exact C
  · exact (congrArg (fun Z : Mat 15 F=>Z*m15 us) C).trans t1
  · exact (congrArg (fun Z : Mat 15 F=>Z*m15 vs) C).trans tv
  · change comm _ _ * m15 us^2 = m15 turn2
    rw [C,pow_two,←Matrix.mul_assoc,t1,t2]
  · change comm _ _ * m15 us^3 = m15 turn3
    rw [C,pow_succ,pow_two,←Matrix.mul_assoc,←Matrix.mul_assoc,t1,t2,t3]
  · change comm _ _ * m15 us^4 = m15 turn4
    rw [C,pow_succ,pow_succ,pow_two,←Matrix.mul_assoc,←Matrix.mul_assoc,←Matrix.mul_assoc,t1,t2,t3,t4]
theorem stack_concrete : obs (m15 us) (m15 vs)=m15 stack := by
  have w : ∀i : Fin 15,(words i).val=get wordChoice i := by decide +kernel
  have r : ∀i : Fin 15,(row i).val=get rowChoice i := by decide +kernel
  ext i j
  change wordMatrix _ _ (words i) (row i) j = _
  rw [word_concrete,stack_rows]
  change (entry (powerChoice (words i).val) (row i).val j:F)=_
  rw [w,r]
theorem finite_valid : Valid certIndex W0 := by
  refine ⟨rank_head,rank_gram,?_⟩
  rw [concrete_u,concrete_v]
  apply obs_scale_ne_zero _ rank_gram
  rw [stack_concrete]
  exact (det_ne_of_right_inv stack_inverse).2
end Surface437415.Cert
end

section
namespace Surface437415.Graded
open Matrix Surface437415.Alternative
open scoped Matrix
noncomputable section

theorem certIndex_eq (i j : Fin 15) : Cert.certIndex i j = index44 i j :=
  (by decide +kernel : ∀ i j : Fin 15, Cert.certIndex i j = index44 i j) i j

theorem certIndex_swap (i j : Fin 15) : Cert.certIndex i j=index44 j i :=
  (by decide +kernel : ∀ i j : Fin 15, Cert.certIndex i j = index44 j i) i j

/-- A valid forty-two-row determinant tangent family cannot fit inside the
forty-three-dimensional tangent space of a split octic. -/
theorem valid_excludes_split_tangent {K : Type*} [Field K] {b : ℕ}
    (h1 : 1 ≤ b) (h4 : b ≤ 4) (A B C : P K)
    (hA : A.IsHomogeneous 4) (hB : B.IsHomogeneous b) (hC : C.IsHomogeneous (8-b))
    (nA : A ≠ 0) (nB : B ≠ 0) (W : Matrix (Fin 42) (Fin 45) K) (ok : Valid Cert.certIndex W)
    (hwD : ∀ i, W.row i ∈ ((tangent b A B C).range.map layout8.coords)) : False := by
  let D := (tangent b A B C).range.map layout8.coords
  let R := unnormalizedNull W
  let E := R.mulVecLin
  let u (j : Fin 15) : Fin 45 → K := layout8.coords (A*MvPolynomial.monomial (layout4.exp j) 1)
  let a := layout4.coords A
  let H := cat Cert.certIndex W
  let M := Matrix.of (fun r : Fin 3 => H r *ᵥ a)
  have nd : Module.finrank K D ≤ 43 := (Submodule.finrank_map_le _ _).trans
    (finrank_tangent_le h1 h4 A B C hA hB hC nB)
  have nz : a ≠ 0 := by
    intro z
    have e := layout4.poly_coords (K:=K) (by decide) ⟨A,hA⟩
    change layout4.poly a = (⟨A,hA⟩ : S K 4) at e
    rw [z,map_zero] at e
    exact nA (congrArg Subtype.val e.symm)
  have m2 : 2 ≤ M.rank := two_contraction_rows H a nz (gram Cert.certIndex W) rfl ok.2.1
    (fun s t hs ht => no_joint_eigen _ _ ok.2.2 s t a hs ht)
  have w42 : 42 ≤ W.rank := by
    have l := W.rank_submatrix_le id first42
    change (headBlock W).rank ≤ _ at l
    simpa only [Matrix.rank_of_det_ne_zero ok.1,Fintype.card_fin] using l
  have ann (i : Fin 42) : E (W.row i)=0 := by
    funext r
    have h := congrFun (congrFun (annihilation W) i) r
    change ∑ j, R r j * W i j = 0
    change ∑ j, W i j * R r j = 0 at h
    simpa only [mul_comm] using h
  have hu (j : Fin 15) : u j ∈ D := by
    refine ⟨A*MvPolynomial.monomial (layout4.exp j) 1,?_,rfl⟩
    refine ⟨(⟨MvPolynomial.monomial (layout4.exp j) 1,
           MvPolynomial.isHomogeneous_monomial _ (layout4.degree_exp j)⟩, 0, 0),?_⟩
    change A*_+B*0+C*0=_
    simp
  have mm (j : Fin 15) : M.col j = E (u j) := by
    funext r
    change (∑ i, R r (Cert.certIndex j i) * layout4.coords A i) =
      ∑ k, R r k * layout8.coords (A*MvPolynomial.monomial (layout4.exp j) 1) k
    simp only [certIndex_swap]
    exact (contraction (R r) ⟨A,hA⟩ j).symm
  have giant := rank_growth D W E u M hwD ann hu mm
  omega

end
end Surface437415.Graded
end

section
open Polynomial
open scoped Polynomial
namespace Surface437415

theorem graph_of_factor {R : Type*} [CommRing R] (F A B : R) (h : B ∣ F - A^2) :
    let I := Ideal.span ({B} : Set R)
    let g : R[X] := X^2-C F
    ∃ φ : AdjoinRoot g →+* (R ⧸ I), Function.Surjective φ ∧
      φ.comp (AdjoinRoot.of g) = Ideal.Quotient.mk I ∧ φ (AdjoinRoot.root g) = Ideal.Quotient.mk I A := by
  let I := Ideal.span ({B} : Set R)
  let g : R[X] := X^2-C F
  let π := Ideal.Quotient.mk I
  have zero : π (F-A^2)=0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr h)
  have eq : π F = (π A)^2 := by simpa [map_sub,map_pow,sub_eq_zero] using zero
  have root : g.eval₂ π (π A)=0 := by simp [g,eq]
  refine ⟨AdjoinRoot.lift π (π A) root,?_,AdjoinRoot.lift_comp_of root,AdjoinRoot.lift_root root⟩
  intro z
  obtain ⟨r,hr⟩ := Ideal.Quotient.mk_surjective (I:=I) z
  exact ⟨AdjoinRoot.of g r,by rwa [AdjoinRoot.lift_of]⟩

theorem split_degrees {σ K : Type*} [Field K] {F A B C : MvPolynomial σ K} {b c : ℕ}
    (hf : F.IsHomogeneous 8) (ha : A.IsHomogeneous 4)
    (hb : B.IsHomogeneous b) (hc : C.IsHomogeneous c) (nb : B≠0) (nc : C≠0)
    (eq : F=A^2+B*C) : b+c=8 := by
  have h : (B*C).IsHomogeneous 8 := by
    have hh := hf.sub (show (A^2).IsHomogeneous 8 by simpa using ha.pow 2)
    simpa [eq] using hh
  change b+c=8
  exact ((hb.mul hc).totalDegree (mul_ne_zero nb nc)).symm.trans (h.totalDegree (mul_ne_zero nb nc))

end Surface437415
end

section
open MvPolynomial Matrix
namespace Surface437415.Family
noncomputable section
def slots : Fin 9 → Fin 4 × Fin 4 := ![(0,1),(0,2),(0,3),(1,1),(1,2),(1,3),(2,2),(2,3),(3,3)]
def matrixOf {R : Type*} [Zero R] (q : Fin 9 → R) : Matrix (Fin 4) (Fin 4) R :=
  !![0,q 0,q 1,q 2; q 0,q 3,q 4,q 5; q 1,q 4,q 6,q 7; q 2,q 5,q 7,q 8]
def form {R : Type*} [CommSemiring R] (t : Fin 9 → Fin 6 → R) (k : Fin 9) : MvPolynomial (Fin 3) R :=
  ∑ j, monomial (Graded.layout2.exp j) (t k j)
def cof {R : Type*} [CommRing R] (q : Fin 9 → R) (k : Fin 9) : R :=
  (matrixOf q).adjugate (slots k).2 (slots k).1
def row {R : Type*} [CommRing R] (t : Fin 9 → Fin 6 → R) (k : Fin 9) (j : Fin 6) :=
  cof (form t) k * monomial (Graded.layout2.exp j) 1
def rowCoords {R : Type*} [CommRing R] (t : Fin 9 → Fin 6 → R) (k : Fin 9) (j : Fin 6) (s : Fin 45) : R :=
  coeff (Graded.layout8.exp s) (row t k j)
theorem matrix_symm {R : Type*} [Zero R] (q : Fin 9 → R) : (matrixOf q).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl
theorem form_hom {R : Type*} [CommSemiring R] (t : Fin 9 → Fin 6 → R) (k : Fin 9) : (form t k).IsHomogeneous 2 :=
  IsHomogeneous.sum _ _ _ fun j _ => isHomogeneous_monomial _ (Graded.layout2.degree_exp j)
theorem matrix_hom {R : Type*} [CommSemiring R] (t : Fin 9 → Fin 6 → R) (i j : Fin 4) :
    ((matrixOf (form t)) i j).IsHomogeneous 2 := by
  fin_cases i <;> fin_cases j <;> first | exact form_hom _ _ | exact isHomogeneous_zero _ _ _
theorem map_matrixOf {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (q : Fin 9 → R) :
    (matrixOf q).map φ = matrixOf (fun k => φ (q k)) := by
  ext i j
  fin_cases i <;> fin_cases j <;> first | rfl | exact map_zero φ
theorem map_cof {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (q : Fin 9 → R) (k) :
    φ (cof q k) = cof (fun l => φ (q l)) k := by
  have h := φ.map_adjugate (matrixOf q)
  change ((matrixOf q).adjugate).map φ = ((matrixOf q).map φ).adjugate at h
  rw [map_matrixOf] at h
  exact congrFun (congrFun h (slots k).2) (slots k).1
theorem map_form {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (t : Fin 9 → Fin 6 → R) (k) :
    MvPolynomial.map φ (form t k) = form (fun l j => φ (t l j)) k := by
  simp only [form,map_sum,map_monomial]
theorem map_rowCoords {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (t : Fin 9 → Fin 6 → R) (k j s) :
    φ (rowCoords t k j s) = rowCoords (fun l a => φ (t l a)) k j s := by
  simp only [rowCoords,← coeff_map,row,map_mul,map_cof,map_form,map_monomial,map_one]
end
end Surface437415.Family
end

section
noncomputable section
open MvPolynomial TrivSqZeroExt
namespace Surface437415.Jets
abbrev P := MvPolynomial (Fin 3) ℂ
abbrev J (R : Type) := TrivSqZeroExt R R
def pair {R : Type} (a b : R) : J R := (a,b)
@[simp] theorem fst_pair {R : Type} (a b : R) : (pair a b).fst=a := rfl
@[simp] theorem snd_pair {R : Type} (a b : R) : (pair a b).snd=b := rfl
def constants : J ℂ →+* J P where
  toFun z := pair (C z.fst) (C z.snd)
  map_zero' := by apply TrivSqZeroExt.ext <;> simp
  map_one' := by apply TrivSqZeroExt.ext <;> simp
  map_add' x y := by apply TrivSqZeroExt.ext <;> simp
  map_mul' x y := by apply TrivSqZeroExt.ext <;> simp [snd_mul,smul_eq_mul]

def lift (σ : ℂ →+* J ℂ) : P →+* J P :=
  eval₂Hom (constants.comp σ) (fun i => (inlHom P P) (X i))

theorem lift_monomial (σ : ℂ →+* J ℂ) (m : Fin 3 →₀ ℕ) (a : ℂ) :
    lift σ (monomial m a) = pair (monomial m (σ a).fst) (monomial m (σ a).snd) := by
  rw [lift,eval₂Hom_monomial]
  have he : (m.prod fun i n => ((inlHom P P) (X i))^n) =
      (inlHom P P) (m.prod fun i n => (X i : P)^n) := by simp only [Finsupp.prod,map_prod,map_pow]
  rw [he]
  change pair (C (σ a).fst) (C (σ a).snd) * TrivSqZeroExt.inl (m.prod fun i n => (X i : P)^n) = _
  apply TrivSqZeroExt.ext <;> simp only [fst_mul,snd_mul,fst_pair,snd_pair,fst_inl,snd_inl,smul_zero,zero_add,monomial_eq]
  rfl

theorem fst_lift (σ : ℂ →+* J ℂ) (h : ∀ c, (σ c).fst=c) (f : P) :
    (lift σ f).fst=f := by
  conv_lhs => rw [f.as_sum]
  simp only [map_sum,TrivSqZeroExt.fst_sum,lift_monomial,fst_pair,h]
  exact f.as_sum.symm

theorem hom_lift (σ : ℂ →+* J ℂ) {f : P} {d : ℕ} (hf : f.IsHomogeneous d) :
    ((lift σ f).snd).IsHomogeneous d := by
  conv_lhs => rw [f.as_sum]
  simp only [map_sum,TrivSqZeroExt.snd_sum,lift_monomial,snd_pair]
  apply IsHomogeneous.sum
  intro m hm
  apply isHomogeneous_monomial
  rw [Finsupp.degree_eq_weight_one]
  exact hf (mem_support_iff.mp hm)

theorem tangent (σ : ℂ →+* J ℂ) (h : ∀ c, (σ c).fst=c) {f a b c : P}
    (eq : f=a^2+b*c) : (lift σ f).snd =
      a * ((lift σ a).snd + (lift σ a).snd) + b*(lift σ c).snd + c*(lift σ b).snd := by
  simp [eq,pow_two,map_add,map_mul,snd_mul,smul_eq_mul,fst_lift σ h]
  ring
theorem det_homogeneous (M : Matrix (Fin 4) (Fin 4) P) (h : ∀ i j, (M i j).IsHomogeneous 2) :
    M.det.IsHomogeneous 8 := by
  classical
  rw [Matrix.det_apply]
  apply IsHomogeneous.sum
  intro p _
  have hp := IsHomogeneous.prod Finset.univ (fun i => M (p i) i) (fun _ => 2) (fun i _ => h (p i) i)
  have hw : (∏ i, M (p i) i).IsHomogeneous 8 := by simpa using hp
  rcases Int.units_eq_one_or (Equiv.Perm.sign p) with hs | hs <;> simp [hs,hw,hw.neg]

end Surface437415.Jets
end
end

section
open MvPolynomial Matrix
namespace Surface437415.Finish
open Surface437415.Alternative
noncomputable section

abbrev Inputs := Fin 9 × Fin 6
def selected {R : Type*} [CommRing R] (pickK : Fin 42 → Fin 9) (pickJ : Fin 42 → Fin 6)
    (t : Fin 9 → Fin 6 → R) : Matrix (Fin 42) (Fin 45) R :=
  fun i s => Family.rowCoords t (pickK i) (pickJ i) s

theorem selected_eval {R : Type*} [CommRing R] (pickK : Fin 42 → Fin 9) (pickJ : Fin 42 → Fin 6)
    (t : Fin 9 → Fin 6 → R) :
    (selected pickK pickJ (fun k j => (X (k,j) : MvPolynomial Inputs ℤ))).map
      ((aeval (Function.uncurry t)).toRingHom) = selected pickK pickJ t := by
  ext i s
  let φ := (aeval (Function.uncurry t) : MvPolynomial Inputs ℤ →ₐ[ℤ] R).toRingHom
  have x (k : Fin 9) (j : Fin 6) : φ (X (k,j))=t k j := aeval_X _ _
  change φ (Family.rowCoords _ _ _ _) = Family.rowCoords t _ _ _
  rw [Family.map_rowCoords φ]
  simp only [x]

/-- A successful evaluation in the finite field proves non-vanishing of the
three integral parameter polynomials, hence at algebraically independent
complex coefficients as well. -/
theorem valid_generic (pickK : Fin 42 → Fin 9) (pickJ : Fin 42 → Fin 6)
    (p : Fin 9 → Fin 6 → ZMod 101) (v : Valid Cert.certIndex (selected pickK pickJ p))
    (t : Fin 9 → Fin 6 → ℂ) (ht : AlgebraicIndependent ℤ (Function.uncurry t)) :
    Valid Cert.certIndex (selected pickK pickJ t) := by
  let W := selected pickK pickJ (fun k j => (X (k,j) : MvPolynomial Inputs ℤ))
  let evalp := (aeval (Function.uncurry p) : MvPolynomial Inputs ℤ →ₐ[ℤ] ZMod 101).toRingHom
  let evalt := (aeval (Function.uncurry t) : MvPolynomial Inputs ℤ →ₐ[ℤ] ℂ).toRingHom
  have hp : W.map evalp = selected pickK pickJ p := selected_eval _ _ _
  have hc : W.map evalt = selected pickK pickJ t := selected_eval _ _ _
  have universal := valid_of_map evalp Cert.certIndex W (hp.symm ▸ v)
  rw [←hc]
  exact valid_map evalt Cert.certIndex W ht universal

/-- The degree-balanced version of the nonexistence result excludes the two
possible orderings of the nonzero complementary factors in the exact target. -/
theorem exclude_all_degrees
    {t : Fin 9 → Fin 6 → ℂ} {a b c : Graded.P ℂ} {d e : ℕ}
    (na : a ≠ 0) (ha : a.IsHomogeneous 4)
    (nb : b ≠ 0) (pd : 0 < d) (hb : b.IsHomogeneous d)
    (nc : c ≠ 0) (pe : 0 < e) (hc : c.IsHomogeneous e)
    (eq : (Family.matrixOf (Family.form t)).det = a^2+b*c)
    (forbid : ∀ (s : ℕ), 1 ≤ s → s ≤ 4 → ∀ A B C : Graded.P ℂ,
        A.IsHomogeneous 4 → B.IsHomogeneous s → C.IsHomogeneous (8-s) →
        A ≠ 0 → B ≠ 0 → (Family.matrixOf (Family.form t)).det=A^2+B*C → False) :
    False := by
  have sum := Surface437415.split_degrees
    (Jets.det_homogeneous _ (Family.matrix_hom t)) ha hb hc nb nc eq
  by_cases h : d ≤ 4
  · apply forbid d pd h a b c ha hb _ na nb eq
    rwa [show 8-d=e by omega]
  · apply forbid e pe (by omega) a c b ha hc _ na nc (by simpa [mul_comm] using eq)
    rwa [show 8-e=d by omega]

end
end Surface437415.Finish
end

section
noncomputable section
open Cardinal Algebra MvPolynomial
namespace Surface437415.Generic

abbrev Jet := TrivSqZeroExt ℂ ℂ
abbrev first : Jet →+* ℂ := (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem perturb_basis {ι : Type} (x : ι → ℂ) (hx : IsTranscendenceBasis ℚ x)
    (v : ι → ℂ) :
    ∃ σ : ℂ →+* Jet, (∀ c, (σ c).fst = c) ∧ (∀ i, (σ (x i)).snd = v i) := by
  classical
  let A := Algebra.adjoin ℚ (Set.range x)
  let K := IntermediateField.adjoin ℚ (Set.range x)
  let evalJ : MvPolynomial ι ℚ →ₐ[ℚ] Jet := MvPolynomial.aeval (S₁ := Jet) (R := ℚ) (fun i => (⟨x i,v i⟩ : Jet))
  have evalJX (i : ι) : evalJ (X i) = (⟨x i,v i⟩ : Jet) :=
    MvPolynomial.aeval_X (S₁ := Jet) _ i
  let j : A →+* Jet := (evalJ.comp hx.1.aevalEquiv.symm.toAlgHom).toRingHom
  have evfst : (TrivSqZeroExt.fstHom ℚ ℂ ℂ).comp evalJ = MvPolynomial.aeval x := by
    ext i
    change (evalJ (X i)).fst = _
    rw [evalJX]
    exact (MvPolynomial.aeval_X x i).symm
  have fj (a : A) : (j a).fst = (a : ℂ) := by
    have he := DFunLike.congr_fun evfst (hx.1.aevalEquiv.symm a)
    exact he.trans (congrArg Subtype.val (hx.1.aevalEquiv.apply_symm_apply a))
  let _ : Algebra A Jet := j.toAlgebra
  let π : Jet →ₐ[A] ℂ := { first with commutes' := fj }
  have : Algebra.IsAlgebraic K ℂ := hx.isAlgebraic_field
  have : Algebra.FormallyEtale K ℂ := Algebra.FormallyEtale.of_isSeparable _ _
  have : Algebra.FormallySmooth A ℂ := by
    have : Algebra.FormallySmooth A K := Algebra.FormallySmooth.of_isLocalization (nonZeroDivisors A)
    exact Algebra.FormallySmooth.comp A K ℂ
  have surj : Function.Surjective π := fun c => ⟨⟨c,0⟩,rfl⟩
  have nil : IsNilpotent (RingHom.ker π) := ⟨2,TrivSqZeroExt.kerIdeal_sq ℂ ℂ⟩
  let σ := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id A ℂ) π surj nil
  refine ⟨σ.toRingHom, (fun c => Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id A ℂ) π surj nil c),fun i => ?_⟩
  have hσ := σ.commutes (hx.1.aevalEquiv (MvPolynomial.X i))
  change σ ((hx.1.aevalEquiv (MvPolynomial.X i)).val) = j _ at hσ
  simpa only [j, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply, evalJX, TrivSqZeroExt.snd_mk, AlgebraicIndependent.aevalEquiv_apply_coe, MvPolynomial.aeval_X] using congrArg TrivSqZeroExt.snd hσ

theorem exists_coordinates (n : ℕ) :
    ∃ t : Fin n → ℂ, AlgebraicIndependent ℚ t ∧
      ∀ v : Fin n → ℂ, ∃ σ : ℂ →+* Jet,
        (∀ c, (σ c).fst=c) ∧ ∀ i, (σ (t i)).snd=v i := by
  classical
  obtain ⟨ι,x,hx⟩ := exists_isTranscendenceBasis' ℚ ℂ
  have : Infinite ι := by
    by_contra h
    have : Finite ι := not_infinite_iff_finite.mp h
    have : Countable (MvPolynomial ι ℚ) := by
      exact Countable.of_equiv ((ι →₀ ℕ) →₀ ℚ) AddMonoidAlgebra.coeffEquiv.symm
    have : Countable (Algebra.adjoin ℚ (Set.range x)) :=
      Countable.of_equiv _ hx.1.aevalEquiv.toEquiv
    have : Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range x)) ℂ := hx.isAlgebraic
    have hc := Algebra.IsAlgebraic.cardinalMk_le_max (Algebra.adjoin ℚ (Set.range x)) ℂ
    have hc' : #(Algebra.adjoin ℚ (Set.range x)) ≤ ℵ₀ := Cardinal.mk_le_aleph0
    rw [Cardinal.mk_complex] at hc
    exact Cardinal.aleph0_lt_continuum.not_ge (hc.trans (sup_le hc' le_rfl))
  let e := (Fin.valEmbedding (n:=n)).trans (Infinite.natEmbedding ι)
  refine ⟨x ∘ e,hx.1.comp e e.injective,fun v => ?_⟩
  obtain ⟨σ,hσ,hv⟩ := perturb_basis x hx (Function.extend e v 0)
  exact ⟨σ,hσ,fun i => (hv (e i)).trans (e.injective.extend_apply ..)⟩

end Surface437415.Generic
end
end

section
open MvPolynomial
noncomputable section
namespace Surface437415.Derivatives
def HasDirections (t : Fin 9 → Fin 6 → ℂ) : Prop :=
  ∀ k j, ∃ σ : ℂ →+* Generic.Jet, (∀ c, (σ c).fst=c) ∧
    ∀ l a, (σ (t l a)).snd = if (l,a) = (k,j) then 1 else 0

theorem parameters : ∃ t : Fin 9 → Fin 6 → ℂ,
    AlgebraicIndependent ℤ (Function.uncurry t) ∧ HasDirections t := by
  classical
  let e : (Fin 9 × Fin 6) ≃ Fin 54 := finProdFinEquiv
  obtain ⟨x,hx,hD⟩ := Generic.exists_coordinates 54
  let t : Fin 9 → Fin 6 → ℂ := fun k j => x (e (k,j))
  have hx' : AlgebraicIndependent ℚ (Function.uncurry t) := hx.comp e e.injective
  refine ⟨t,AlgebraicIndependent.restrictScalars (FaithfulSMul.algebraMap_injective ℤ ℚ) hx',?_⟩
  intro k j
  obtain ⟨σ,hσ,hv⟩ := hD (fun a => if a=e (k,j) then 1 else 0)
  exact ⟨σ,hσ,fun l a => by simpa [t] using hv (e (l,a))⟩
end Surface437415.Derivatives
end
end

section
namespace Surface437415.Finish

theorem disproof_of_inputs (pickK : Fin 42 → Fin 9) (pickJ : Fin 42 → Fin 6)
    (p : Fin 9 → Fin 6 → ZMod 101)
    (v : Alternative.Valid Cert.certIndex (selected pickK pickJ p))
    (rows : ∀ (t : Fin 9 → Fin 6 → ℂ), Derivatives.HasDirections t →
      ∀ (b : ℕ) (A B C : Jets.P), A.IsHomogeneous 4 → B.IsHomogeneous b →
      C.IsHomogeneous (8-b) → (Family.matrixOf (Family.form t)).det=A^2+B*C →
      ∀ k j, (fun s => Family.rowCoords t k j s) ∈
        (Graded.tangent b A B C).range.map Graded.layout8.coords) :
    ¬ (type_of% @OMA.S_mo_437415.main) := by
  intro claimed
  obtain ⟨t,ind,dirs⟩ := Derivatives.parameters
  let M := Family.matrixOf (Family.form t)
  have valid := valid_generic pickK pickJ p v t ind
  obtain ⟨a,b,c,na,ha,nb,⟨d,pd,hb⟩,nc,⟨e,pe,hc⟩,eq⟩ :=
    claimed M (Family.matrix_symm _) (Family.matrix_hom _) rfl
  apply exclude_all_degrees na ha nb pd hb nc pe hc eq
  intro s hlo hhi A B C hA hB hC nA nB h
  apply Graded.valid_excludes_split_tangent hlo hhi A B C hA hB hC nA nB _ valid
  intro i
  exact rows t dirs s A B C hA hB hC h (pickK i) (pickJ i)

end Surface437415.Finish
end

section
namespace Surface437415.Cert
def vals2 : Array ℕ := #[
525587361201011339172003372581090579380586742705869283943661812948380838036574938489902088321,
4074571218931847395255781237140180577516195146829521696655573903622837413520282612500824192,
4075068542881536456921104736724703658102585921900034579948623731005974846786134769789894784,
4200592487729004604988571290450789246816237341807264334287501499696611785117497449065377431552,
28521499265902483331946661426102618117482531201864514352673412099617067989478071612727099392,
33575995589918079505258675646227416727839319341360946128820586902789267354101316013324133990400]
def vals8 : Array ℕ := #[
525587361201011339172003372581090579380586742705869283943661812948380838036574938489902088321,
4074571218931847395255781237140180577516195146829521696655573903622837413520282612500824192,
4075068542881536456921104736724703658102585921900034579948623731005974846786134769789894784,
4076063191492341187147610067762187056406335846729112731228191926831775759967358092004425856,
4078052490848230389663501344329146234697306424834618598505452497942071070164469635367567488,
4082031072011486077256575296179059878568314758390442633239018881158993392766595697895538816,
4089988241570834568661780767884391420871783396035843875378286608722849908615934662472106112,
4080787766880107415176819954191518523690628478243853081860520009197139438404493655153229952,
4087501634272354736131224776141223664849561018723622483873374587074312475564587652916019328,
4200592487729004604988571290450789246816237341807264334287501499696611785117497449065377431552,
28521499265902483331946661426102618117482531201864514352673412099617067989478071612727099392,
28524483208887338421594133952487881338460737875159734302786001547997644490905914325814214656,
28530451086438500497892077880620355959294241213300227441762043914700600989105756299352604672,
28542386840236542548733063656099274307865292452443976648281793742458746019656785896851636224,
28541143532363207228589662983636493694470654963940791600768311449487317134307129322211639296,
28538656916853678734738018231771437204970553507144146849848612614414710745718627428074520576,
28533683686639608410336938275322109095448898741752604026153477039191461422295165968597385216,
33575995589918079505258675646227416727839319341360946128820586902789267354101316013324133990400,
199647499262309839142368128956581959973359478601150486580581940693455788123393201091085598720,
199640288069262516899609680308437287662866713330429716262072273815253849682888002354605457408,
199650980524298671529415433302916567760548425280276746226238888660184248242308168577494024192,
199647250592435195114660587690813723636752698777436319429601993057815471567074819069871915008,
199639790745071053946825983823668904943927747037575406334180523133151627427921870613446131712,
199649985874967176889799048861785102791230287870823412708214443636412897297028737426501140480,
3814608003858733890592133702131748556683014240782687968362021296644919554045872685296157458432,
162969867838014872104529863378474191918282213742754640475838948946449994254498488592365518848,
162976830356491949498067724478154454945175978511934221582240642789779837040897051372787073024,
162965640586988088416005640356865977531534769271030682681069207922505749517526897485494091776,
162968375862763370171013217212054736886562997457854532077983354033138994564098620504804425728,
162973846424273906088130656669158699219914271804537875543483699327578292659701095452922347520,
29523229058672793225530456301176307374485035479860113913770820405874260318218718479936579960832,
317794435827580395240864143146520531886939934211672351558522523898993177295218204074517200896,
317785981334138053973627350201688119082057349066356166616226750635789678051426197206309273600,
317794187160164248858727764362946227953077916710367284538691482195237450693828106860162449408,
317785484005377898375968177337336868413794255453023121701479521695032020356772649797242847232,
23113540225621191148228970262079612775642172269315823451724468657559718240257743313247475335168,
167061761836443898842112677002010755331085468257012865432063342473365618747139614734175698944,
167061264508927813422183205021003113351264930002349833928288658021486351218290346661316132864,
167060269861602764101436554088878696613775072675100190486235276841011991582788884412674080768,
25901604650380308970738090958182672030254338574644619025429206155529266270485167071881165012992,
346318431415770407351257554529898389085219198334903167312864470638885947897920042135816503296,
346315447478998492652279873142448276829944142186073200062927854931745615029371379549122592768,
46781375032658245961649988543132460472668246907227804099618262280470686930075992999058068209664,
366673813207137997946398035640207085311220946214871181713867729755024056195556736584151728128,
2705969468963639441247041837466237237581144455030035642465088665557852458869190781518020083712]
def inverse8 : Array ℕ := #[
40196585167968505919477561846442221794721928316837313290022390970432376511379042772982454265473,
370748347519580269923859669492152063880156561529922382958634443981585311322406665236007650304,
8831373778335895667633337799942148530420307615288586842553001596722314929948105189534592,
3683563492726249732309806425679912524602237396920909055411123366320126840919632640,
16622954017287484720833474223040566681120965853683402849484561209821302912,
408020650166063814981468892973359555568207984726226871111872000,
104163039527453673459910969373949838867987034607232,
472845276275435471948033983788109568,
5585807533434642304,
47582605565088806775332349935693381995847083349972044203980042348049425124594984206195885080576,
285189040532218289159526495271753227748472060433034539285473777530652321357518328777150562304,
23141079149740151228468990663034883802482971063802740973331728121461278221445965696466944,
5630028527425055971355309914118494502624296544006629942976718097071496948038500352,
24130921514385547972826659295645618246128026387133984879933999817454256128,
105014371635595471721299492770759590174847342923713569479458816,
91528278212513428051452541540963933682898003034112,
55706013387069513728754296383602688,
18285140274625442029625149004822759441123714952596099280346382289103741130879976709744966500352,
378903949322268611746555937680981003137990354964344653682437216355082933274642675709857759232,
5130598110900698694539730864460970764912330496117722616001316228691959485147943746404352,
904205960418485903436069629006867110808542368013700171105974746902801808611082240,
9117709474885046748918441338914153217386839588163872795405288828135538688,
1203615236904920671425044474534761837374305570062794341998395392,
104163039527453310991464605223071828618470842433536,
16388720169769943575781836530204104394479439076090738002199945363005106172978503457170218024960,
191503114421835847080798130565801280802107214515114725256679122165451086383552906134225420288,
1923244705823824759929035142903009224931423872238478963428128679031443696789433744359424,
11165766070767016463046757065169156149394719139242942522652770817875945164967510016,
24130921514303304907367710857136475164712240270592020766257888316593537024,
900608958374406810267906815250995482997991934464998065557209088,
19487182450621411167130450582843088845828925168576706588505845768594211710852277550611211223040,
220015164542281063423725486114455140926471246692237955530619335689914244415557140677199396864,
5130593329013078845621914984688697254446237891684167247342483216167380075535135594774528,
6439943518232964066028533711369665280465917085739330464377784365494499743006457856,
16622954016684475181884360035212198792965086231427723279432850430941462528,
16546389107790325257177638539294620366670253477490685787985890263667256828132558308452778115072,
32596558093550779797466102075280678399039813502201732505706547988822348339435894107531116544,
23141082918968045949540601961550589213257137077194198250885128897244150742809282477031424,
8386408514167219952274376260646529283901495918967544781526436085218611342897840128,
18538977718639781083127348281771804491496242548476669923905926575988698065034390897876296269824,
126304123596484976995933659021915733858576565439474918389696652146591490056715318665341304832,
8831372859236178294979155605945672770792543634611372373062133112009231762196057510903808,
47828331592450584286788477997989780006778776359995028707593048738309897661917602622188019515392,
40740900194896937539356566087163375680906092992358702803248123084566814020623055865551781888,
40156153859599662610845660610058525125618963515122287064218457469980007130688141837456575037440]
def quadEval : Array ℕ := #[
3708605597065902578586242365674412114894107775070090828161245806137388490364168802757883261233,
7630994636672846473787297678619286122514991671254577880843779620037002202066241254044189246910,
45076045239611693610526955585030383212751590507560056524501966075656035180472286295564372697162,
27303039386080484300298177765169976145917108630270891731309143834916943201002044890612352166752,
22304573318485471096442100215400844751625129910412012796009370684692789431369182680535843000525,
189399752027568084803354441496794256389796802479391009585376565644741204508050793626473720919,
16724454276843415702628878238192822416837190800734667064360334292117263851621503531655952524343,
30472723169724213870889175036134382955102796334309486385442766334844969394687906916412789647677,
22032778070798124592138266041020226954390669529433965149300922899801061809149066698673903501697]
def cofEval : Array ℕ := #[
15816103267754295362165688587401104989371005238512461357222239594365905483188961189761949640502,
32193783471599980455185340404903837018817188077884070879288241883622122880978480112647527712554,
19927158094417563527464100695524649421288490543030726934890694419490979486713974260705217499720,
1053573841112134006494248568399819175182775833520674626393254199512471182309597033358649515867,
32460685149591463127488872778354207683213644817591188332191700088340878592319707938518498191702,
41300987539495849930697787755450609528309040359775460677057720467015728642973144476218469388427,
41532942613535771182899798782592578521825211354233646132876543748645000929043188760326257563657,
36205059047247367076048690257826907268919797962482271300962780910593243235912844386891032792136,
4043660052680171655432765138386228766678937595739971464526833730208042437700458599118267658754]
def rowEval : Array ℕ := #[
15816103267754295362165688587401104989371005238512461357222239594365905483188961189761949640502,
171115437709946834943428411218776245199051162481420459129525357411764463473396504115873769216,
171119664956252080427011203938398114237179464624672450451737106796483793382199876245389158144,
20191686345601336952320890396527873575430705650375346148694788775746212711701741533646435647488,
374815017901681255031418256234529338979365988708723882449000852726387958384997253114287357952,
677092521282085878070978342469410102402347960638755267019288387931793933144252616263755366400,
32193783471599980455185340404903837018817188077884070879288241883622122880978480112647527712554,
382980084394694882364905828661641421177058037839212872595393353185932903495903072920054155008,
382972127226849256812768247935227039557475440285556980689515449994040282804325030295839655680,
44019394025862168880357509334932771190441478665831332432636352702436820963426017925306588856320,
211854422425679289088258685036369057177608462446248287005111641694028627793752520135140179968,
34668832184931494379933420788766300353631368669994958350388115914536344044430721488869946032128,
19927158094417563527464100695524649421288490543030726934890694419490979486713974260705217499720,
110000307953359901409711576448898533278491820630798796464153449057023206146728092371406328320,
110000556609964772016633574704505100285873102014175647518043013263999212193606892548706603520,
882801323120546342268198925481611164727805833249761833344217823538988745000968351454586732544,
358519934548227485839863250397073402051966059443641798052996133390674611826616525637422153728,
4212913238518112748542463177922071764257228502141463100702139935240297421512074033017300975616,
1053573841112134006494248568399819175182775833520674626393254199512471182309597033358649515867,
8173045039124576510755558240919506118865109575320280469449843454713651035292798800393428736,
8172796385345032913084369566736564740476164883381853233338960837109503473291589243651530496,
8401842924862284417432847769341255663663329200088196312230159923872725026591961001260333662208,
57060643797431322730084816703210641669506937820133864099733016630184262747007941910185639936,
14480418273887261730016344986549692670970603909946697823450268478867996098938381173974544416768,
32460685149591463127488872778354207683213644817591188332191700088340878592319707938518498191702,
126311297883069254724841029762514929109186869715577865401791937430668641750415496874484377856,
126301102753396378957485484693795873367914651678904673690208205841469957781679114385021872384,
48039152718278758616562886024712193705796039573285837184287886026468227046922031608780644417536,
61125354024792035114956661448256816667374973440457705678841537102244404809746568552235663360,
15141878753779777652037509612214554354898954139413713810578921988426377620213340936399736537088,
41300987539495849930697787755450609528309040359775460677057720467015728642973144476218469388427,
101865541261707269595310750483630707410779068659573553034402824701040571535616721677227315328,
41532942613535771182899798782592578521825211354233646132876543748645000929043188760326257563657,
334087926189237145606963633059089322457132148263946363637445200802885929887164704042118567936,
334076736418345632101177351768584684046139146167954571919917298403914469357977662062937020416,
13839702759076594238930736330762002189280512813389485380878905451523358032389144988891580727296,
281119188056382637831885304910955619520739206028064686812430155120231703524979820498134237184,
3451209268879713072148464727091392280647287628749233060307258347770731743151630814258525110272,
36205059047247367076048690257826907268919797962482271300962780910593243235912844386891032792136,
220020569048422920963690557597313092656651554622383289765791040927481342309528951242839231488,
4043660052680171655432765138386228766678937595739971464526833730208042437700458599118267658754,
391118279885680259961256013639885693258207968266222728258300091492478006004158716053665608192]
end Surface437415.Cert
end

section
namespace Surface437415.Cert
open Matrix MvPolynomial Surface437415.Graded
def pnt (k : Fin 45) : Fin 3→F := ![(get x8 k : F),(get y8 k : F),1]
theorem eval_mono {d n : ℕ} (L : Layout d n) (k : Fin 45) (i : Fin n) (c : F) :
    eval (pnt k) (monomial (L.exp i) c) =
      c * ((get x8 k : F)^(L.points i).1 * (get y8 k : F)^(L.points i).2) := by
  rw [eval_monomial]
  have es (j : Fin 3) (n : ℕ) : (Finsupp.single j n).prod (fun t l=>(pnt k t)^l) = (pnt k j)^n := by
    exact Finsupp.prod_single_index (pow_zero (pnt k j))
  simp only [Layout.exp,triple,Finsupp.prod_add_index' (fun _=>pow_zero _) (fun _ _ _=>pow_add _ _ _),es]
  change c*((_*_)*(1 : F)^_) = _
  rw [one_pow,mul_one]
  rfl
theorem mono2 (k : Fin 45) (i : Fin 6) (c : F) :
    eval (pnt k) (monomial (layout2.exp i) c)=c * (arrayMatrix vals2 : Matrix (Fin 6) (Fin 45) F) i k := by
  rw [eval_mono]
  congr 1
  have H : ∀ (i : Fin 6) (k : Fin 45),
      (get x8 k^(layout2.points i).1 * get y8 k^(layout2.points i).2)%101 = entry vals2 i k %101 := by decide +kernel
  have h := (ZMod.natCast_eq_natCast_iff' _ _ 101).2 (H i k)
  push_cast at h
  exact h
theorem mono8 (k i : Fin 45) (c : F) :
    eval (pnt k) (monomial (layout8.exp i) c)=c * (arrayMatrix vals8 : Matrix (Fin 45) (Fin 45) F) i k := by
  rw [eval_mono]
  congr 1
  have H : ∀ (i : Fin 45) (k : Fin 45),
      (get x8 k^(layout8.points i).1 * get y8 k^(layout8.points i).2)%101 = entry vals8 i k %101 := by decide +kernel
  have h := (ZMod.natCast_eq_natCast_iff' _ _ 101).2 (H i k)
  push_cast at h
  exact h

theorem interpolate (f : S F 8) (c : Fin 45→F)
    (values : ∀ k, eval (pnt k) (f : P F)=∑ i, c i * (arrayMatrix vals8 : Matrix (Fin 45) (Fin 45) F) i k) :
    layout8.coords (f:P F)=c := by
  have inverse : (arrayMatrix vals8 : Matrix (Fin 45) (Fin 45) F)*arrayMatrix inverse8=1 := by
    rw [←cast_eye 45]
    exact checked_mul _ _ _ _ (by decide +kernel)
  have eq : layout8.coords (f:P F) ᵥ* (arrayMatrix vals8 : Matrix (Fin 45) (Fin 45) F)=c ᵥ* arrayMatrix vals8 := by
    funext k
    have e := values k
    conv at e => lhs; rw [← layout8.poly_coords (by decide) f]
    change eval (pnt k) (∑ j, monomial _ _) = _ at e
    change (∑ j, layout8.coords (f:P F) j * (arrayMatrix vals8 : Matrix (Fin 45) (Fin 45) F) j k)=_
    simpa only [map_sum,mono8,Matrix.vecMul,dotProduct] using e
  have ee := congrArg (fun v : Fin 45→F=> v ᵥ* (arrayMatrix inverse8 : Matrix (Fin 45) (Fin 45) F)) eq
  simpa only [Matrix.vecMul_vecMul,inverse,Matrix.vecMul_one] using ee
end Surface437415.Cert
end

section
namespace Surface437415.Cert
open Matrix MvPolynomial Surface437415.Graded Surface437415.Family
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
def params : Matrix (Fin 9) (Fin 6) F := arrayMatrix input
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
def pickK (i : Fin 42) : Fin 9 := ⟨get chosenRows i/6,(by decide +kernel :
    ∀i : Fin 42, get chosenRows i/6<9) i⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
def pickJ (i : Fin 42) : Fin 6 := ⟨get chosenRows i%6,Nat.mod_lt _ (by decide)⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
abbrev tab9 (t : Array ℕ) : Matrix (Fin 9) (Fin 45) F := arrayMatrix t
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
abbrev tab42 (t : Array ℕ) : Matrix (Fin 42) (Fin 45) F := arrayMatrix t
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
def fastDet3 {K : Type*} [CommRing K] (A : Matrix (Fin 3) (Fin 3) K) :=
  A 0 0 * A 1 1 * A 2 2 - A 0 0 * A 1 2 * A 2 1
      - A 0 1 * A 1 0 * A 2 2 + A 0 1 * A 1 2 * A 2 0
      + A 0 2 * A 1 0 * A 2 1 - A 0 2 * A 1 1 * A 2 0
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
def fastCof {K : Type*} [CommRing K] (q : Fin 9→K) (k : Fin 9) := let i := (slots k).1; let j := (slots k).2
  (-1:K)^(i.val+j.val) * fastDet3 ((matrixOf q).submatrix i.succAbove j.succAbove)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
theorem fast_cof {K : Type*} [CommRing K] (q : Fin 9→K) (k : Fin 9) : cof q k = fastCof q k := by
  rw [cof,Matrix.adjugate_fin_succ_eq_det_submatrix,Matrix.det_fin_three]
  rfl
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
theorem matrixOf_map {K J : Type*} [CommRing K] [CommRing J] (h : K→+*J) (q : Fin 9→K) :
    h.mapMatrix (matrixOf q) = matrixOf (fun i=>h (q i)) := by
  ext i j
  fin_cases i <;> fin_cases j <;> first | rfl | exact h.map_zero
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
theorem map_cof {K J : Type*} [CommRing K] [CommRing J] (h : K→+*J) (q : Fin 9→K) (j : Fin 9) :
    h (cof q j) = cof (fun i=>h (q i)) j := by
  have hh := congrFun (congrFun (h.map_adjugate (matrixOf q)) (slots j).2) (slots j).1
  rw [matrixOf_map] at hh
  exact hh
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
theorem form_value (i : Fin 9) (s : Fin 45) :
    eval (pnt s) (form params i) = tab9 quadEval i s := by
  have eq : (params : Matrix (Fin 9) (Fin 6) F) * arrayMatrix vals2 = tab9 quadEval :=
    checked_mul (n:=9) (m:=45) 6 (entry input) (entry vals2) (entry quadEval) (by decide +kernel)
  have e := congrFun (congrFun eq i) s
  change (∑ k,params i k * (arrayMatrix vals2 : Matrix (Fin 6) (Fin 45) F) k s) = _ at e
  simpa only [form,map_sum,mono2] using e
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
theorem cof_value (i : Fin 9) (s : Fin 45) :
    eval (pnt s) (cof (form params) i) = tab9 cofEval i s := by
  rw [map_cof]
  simp only [form_value,fast_cof]
  apply (ZMod.val_injective 101)
  exact (by decide +kernel : ∀i : Fin 9, ∀s : Fin 45,
    (fastCof (fun k=>tab9 quadEval k s) i).val=(tab9 cofEval i s).val) i s
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
theorem row_value (i : Fin 42) (s : Fin 45) :
    eval (pnt s) (Family.row params (pickK i) (pickJ i)) = tab42 rowEval i s := by
  change (eval (pnt s)) (cof (form params) (pickK i) * monomial (layout2.exp (pickJ i)) (1 : F)) = _
  rw [map_mul,cof_value,mono2,one_mul]
  apply (ZMod.val_injective 101)
  exact (by decide +kernel : ∀i : Fin 42, ∀s : Fin 45,
    (tab9 cofEval (pickK i) s * (arrayMatrix vals2 : Matrix (Fin 6) (Fin 45) F) (pickJ i) s).val=(tab42 rowEval i s).val) i s
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
theorem all_values (i : Fin 42) (s : Fin 45) :
    eval (pnt s) (Family.row params (pickK i) (pickJ i)) =
      ∑ j, W0 i j * (arrayMatrix vals8 : Matrix (Fin 45) (Fin 45) F) j s := by
  have e : W0 * arrayMatrix vals8=tab42 rowEval := checked_mul (n:=42) (m:=45) 45 (entry torig) (entry vals8) (entry rowEval) (by decide +kernel)
  rw [row_value]
  exact (congrFun (congrFun e i) s).symm
end Surface437415.Cert
end

section
open MvPolynomial Matrix
namespace Surface437415.Family

theorem cof_hom {K : Type*} [CommRing K] (t : Fin 9 → Fin 6 → K) (k : Fin 9) :
    (cof (form t) k).IsHomogeneous 6 := by
  rw [cof,Matrix.adjugate_fin_succ_eq_det_submatrix]
  let M := (matrixOf (form t)).submatrix (slots k).1.succAbove (slots k).2.succAbove
  have hd : M.det.IsHomogeneous 6 := by
    rw [Matrix.det_apply]
    apply IsHomogeneous.sum
    intro p _
    have hp := IsHomogeneous.prod Finset.univ (fun i : Fin 3 => M (p i) i) (fun _ => 2)
      (fun i _ => matrix_hom t _ _)
    have hw : (∏ i, M (p i) i).IsHomogeneous 6 := by simpa using hp
    rcases Int.units_eq_one_or (Equiv.Perm.sign p) with hs | hs <;> simp [hs,hw,hw.neg]
  have hs : ((-1 : MvPolynomial (Fin 3) K)^((slots k).1.val+(slots k).2.val)).IsHomogeneous 0 := by
    simpa using (isHomogeneous_one (σ:=Fin 3) (R:=K)).neg.pow ((slots k).1.val+(slots k).2.val)
  simpa using hs.mul hd

theorem row_hom {K : Type*} [CommRing K] (t : Fin 9 → Fin 6 → K) (k : Fin 9) (j : Fin 6) :
    (row t k j).IsHomogeneous 8 :=
  (cof_hom t k).mul (isHomogeneous_monomial _ (Graded.layout2.degree_exp j))

end Surface437415.Family
end

section
open Matrix MvPolynomial
namespace Surface437415.Cert
theorem input_rows :
    (fun i j=>Family.rowCoords params (pickK i) (pickJ i) j : Matrix (Fin 42) (Fin 45) F)=W0 := by
  ext i j
  let z : Graded.S F 8 := ⟨Family.row params (pickK i) (pickJ i),Family.row_hom _ _ _⟩
  exact congrFun (interpolate z (W0 i) (all_values i)) j
theorem input_valid : Alternative.Valid certIndex
    (fun i j=>Family.rowCoords params (pickK i) (pickJ i) j) := by
  rw [input_rows]
  exact finite_valid
end Surface437415.Cert
end

section
open MvPolynomial TrivSqZeroExt
namespace Surface437415.Derivatives
noncomputable section
open Family Surface437415.Graded Jets

theorem lift_form (t : Fin 9 → Fin 6 → ℂ) (σ : ℂ →+* Generic.Jet) (hs : ∀ c, (σ c).fst=c)
    (k : Fin 9) (j : Fin 6)
    (hv : ∀ l a, (σ (t l a)).snd = if (l,a)=(k,j) then 1 else 0) (l : Fin 9) :
    Jets.lift σ (form t l) = pair (form t l) (if l=k then monomial (layout2.exp j) 1 else 0) := by
  apply TrivSqZeroExt.ext
  · exact Jets.fst_lift σ hs _
  · simp only [form,map_sum,snd_sum,Jets.lift_monomial,Jets.snd_pair,hv,Prod.mk.injEq]
    by_cases hl : l=k
    · simp [hl,apply_ite]
    · simp [hl]

theorem scaled_row_in_tangent (t : Fin 9 → Fin 6 → ℂ) (b : ℕ) (A B C : Jets.P)
    (ha : A.IsHomogeneous 4) (hb : B.IsHomogeneous b) (hc : C.IsHomogeneous (8-b))
    (eq : (matrixOf (form t)).det = A^2+B*C) (σ : ℂ →+* Generic.Jet)
    (hs : ∀ c,(σ c).fst=c) :
    (Jets.lift σ (matrixOf (form t)).det).snd ∈ (Graded.tangent b A B C).range := by
  let da : S ℂ 4 := ⟨(Jets.lift σ A).snd,Jets.hom_lift σ ha⟩
  let db : S ℂ b := ⟨(Jets.lift σ B).snd,Jets.hom_lift σ hb⟩
  let dc : S ℂ (8-b) := ⟨(Jets.lift σ C).snd,Jets.hom_lift σ hc⟩
  exact ⟨(da+da,dc,db),(Jets.tangent σ hs eq).symm⟩
end
end Surface437415.Derivatives
end

section
open MvPolynomial Matrix TrivSqZeroExt
namespace Surface437415.Family
noncomputable section
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 5000 in
private theorem det_exp {R : Type*} [CommRing R] (q : Fin 9 → R) :
    (matrixOf q).det = -q 0*q 0*q 6*q 8 + q 0*q 0*q 7*q 7 + 2*q 0*q 1*q 4*q 8 + (-2)*q 0*q 1*q 5*q 7 + (-2)*q 0*q 2*q 4*q 7 + 2*q 0*q 2*q 5*q 6 + -q 1*q 1*q 3*q 8 + q 1*q 1*q 5*q 5 + 2*q 1*q 2*q 3*q 7 + (-2)*q 1*q 2*q 4*q 5 + -q 2*q 2*q 3*q 6 + q 2*q 2*q 4*q 4 := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_four,Matrix.det_fin_three,Matrix.submatrix_apply,Fin.succAbove,matrixOf]
  ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 5000 in
private def cof_exp {R : Type*} [CommRing R] (q : Fin 9 → R) : Fin 9 → R :=
  ![-q 0*q 6*q 8 + q 0*q 7*q 7 + q 1*q 4*q 8 + -q 1*q 5*q 7 + -q 2*q 4*q 7 + q 2*q 5*q 6,
    q 0*q 4*q 8 + -q 0*q 5*q 7 + -q 1*q 3*q 8 + q 1*q 5*q 5 + q 2*q 3*q 7 + -q 2*q 4*q 5,
    -q 0*q 4*q 7 + q 0*q 5*q 6 + q 1*q 3*q 7 + -q 1*q 4*q 5 + -q 2*q 3*q 6 + q 2*q 4*q 4,
    -q 1*q 1*q 8 + 2*q 1*q 2*q 7 + -q 2*q 2*q 6,
    q 0*q 1*q 8 + -q 0*q 2*q 7 + -q 1*q 2*q 5 + q 2*q 2*q 4,
    -q 0*q 1*q 7 + q 0*q 2*q 6 + q 1*q 1*q 5 + -q 1*q 2*q 4,
    -q 0*q 0*q 8 + 2*q 0*q 2*q 5 + -q 2*q 2*q 3,
    q 0*q 0*q 7 + -q 0*q 1*q 5 + -q 0*q 2*q 4 + q 1*q 2*q 3,
    -q 0*q 0*q 6 + 2*q 0*q 1*q 4 + -q 1*q 1*q 3]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 5000 in
private theorem cof_entry {R : Type*} [CommRing R] (q : Fin 9 → R) (k : Fin 9) : cof q k = cof_exp q k := by
  fin_cases k <;>
    simp [cof,cof_exp,slots,Matrix.adjugate_fin_succ_eq_det_submatrix,Matrix.det_fin_three,
      Matrix.submatrix_apply,Fin.succAbove,matrixOf] <;> ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 5000 in
def mult (k : Fin 9) : ℕ := if (slots k).1=(slots k).2 then 1 else 2
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 5000 in
theorem det_direction {R : Type} [CommRing R] (q : Fin 9 → R) (u : R) (k : Fin 9) :
    ((matrixOf (fun l => Jets.pair (q l) (if l=k then u else 0))).det).snd =
      (mult k : R)*cof q k*u := by
  have h2 : (2 : Jets.J R) = Jets.pair (2:R) 0 := rfl
  rw [det_exp,cof_entry]
  fin_cases k <;>
    simp +decide [cof_exp,mult,h2,smul_eq_mul] <;> ring
end
end Surface437415.Family
end

section
open MvPolynomial
namespace Surface437415.Derivatives
noncomputable section
open Family Surface437415.Graded

theorem all_rows (t : Fin 9 → Fin 6 → ℂ) (ht : HasDirections t) (b : ℕ)
    (A B C : Jets.P) (ha : A.IsHomogeneous 4) (hb : B.IsHomogeneous b)
    (hc : C.IsHomogeneous (8-b)) (eq : (matrixOf (form t)).det = A^2+B*C)
    (k : Fin 9) (j : Fin 6) :
    (fun s => rowCoords t k j s) ∈ (Graded.tangent b A B C).range.map layout8.coords := by
  obtain ⟨σ,hs,hv⟩ := ht k j
  have dM := (Jets.lift σ).map_det (matrixOf (form t))
  change Jets.lift σ (matrixOf (form t)).det = ((matrixOf (form t)).map (Jets.lift σ)).det at dM
  rw [Family.map_matrixOf] at dM
  simp only [lift_form t σ hs k j hv] at dM
  have dx := scaled_row_in_tangent t b A B C ha hb hc eq σ hs
  rw [dM,det_direction] at dx
  have nonzero : (mult k : ℂ) ≠ 0 := by unfold mult; split <;> norm_num
  refine ⟨row t k j,((Graded.tangent b A B C).range.smul_mem_iff nonzero).mp ?_,rfl⟩
  simpa only [Algebra.smul_def,map_natCast,row,mul_assoc] using dx
end
end Surface437415.Derivatives
end

section
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_437415.main) :=
  Surface437415.Finish.disproof_of_inputs Surface437415.Cert.pickK Surface437415.Cert.pickJ
    Surface437415.Cert.params Surface437415.Cert.input_valid Surface437415.Derivatives.all_rows
end
