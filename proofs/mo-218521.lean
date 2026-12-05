import OMAStatements.S_mo_218521
import Mathlib

open scoped Quaternion

/-!
The counterexample is the group of norm-one quaternions congruent to one modulo \(t\)
over \((\mathbb Z/23^3\mathbb Z)[t]/(t^2-23)\). Since \(t^6=0\), the product of the
twenty-three conjugates of a quaternion with scalar part one has total degree at most five
in its three imaginary coordinates after factoring out \(t\).
-/

namespace OMA.GeneralizedExponentCounterexample

private abbrev R := QuadraticAlgebra (ZMod 12167) 23 0
private abbrev H := Quaternion R
private def t : R := ⟨0, 1⟩

private theorem t_six : t ^ 6 = 0 := by decide

private theorem t_pow_zero {n : ℕ} (h : 6 ≤ n) : t ^ n = 0 :=
  pow_eq_zero_of_le h t_six

private def quat (r a b c : ZMod 12167) : H := ⟨⟨r, 0⟩, ⟨0, a⟩, ⟨0, b⟩, ⟨0, c⟩⟩

private def half : List H :=
  [quat 10926 8270 3646 8137, quat 2554 11646 6707 2416, quat 9247 10647 639 1388,
   quat 921 7389 9387 4525, quat 10144 9278 7994 7352, quat 8189 2264 11092 1189,
   quat 6556 8534 11070 8534, quat 7844 0 8314 2673, quat 7545 4067 1716 10039,
   quat 10236 3954 5924 11515, quat 5981 6214 6214 0]

private def conjugators : List H := half ++ quat 10397 4928 0 5030 :: half.reverse

private def pure (x y z : R) : H := ⟨0, x, y, z⟩
private def ei : H := pure 1 0 0
private def ej : H := pure 0 1 0
private def ek : H := pure 0 0 1

private theorem pure_split (x y z : R) :
    pure x y z = x • ei + y • ej + z • ek := by
  apply Quaternion.ext
  · change 0 = x * 0 + y * 0 + z * 0
    simp
  · change x = x * 1 + y * 0 + z * 0
    simp
  · change y = x * 0 + y * 1 + z * 0
    simp
  · change z = x * 0 + y * 0 + z * 1
    simp

private theorem smul_mul_H (r : R) (a b : H) : (r • a) * b = r • (a * b) :=
  Algebra.smul_mul_assoc r a b

private theorem mul_smul_H (r : R) (a b : H) : a * (r • b) = r • (a * b) :=
  Algebra.mul_smul_comm r a b

private theorem zero_smul_H (q : H) : (0 : R) • q = 0 := zero_smul R q

private abbrev Powers := ℕ × ℕ × ℕ
private abbrev Terms := List (Powers × H)

private def degree (k : Powers) : ℕ := k.1 + k.2.1 + k.2.2

private def value (x y z : R) (k : Powers) : R :=
  t ^ degree k * (x ^ k.1 * y ^ k.2.1 * z ^ k.2.2)

private def eval (x y z : R) (P : Terms) : H :=
  (P.map fun (k, q) => value x y z k • q).sum

private def insert (k : Powers) (a : H) : Terms → Terms
  | [] => [(k, a)]
  | (j, b) :: ps =>
    if k = j then (j, a + b) :: ps else (j, b) :: insert k a ps

private theorem eval_insert (x y z : R) (k : Powers) (a : H) (P : Terms) :
    eval x y z (insert k a P) = value x y z k • a + eval x y z P := by
  induction P with
  | nil => simp [insert, eval]
  | cons b bs ih =>
    rcases b with ⟨j, b⟩
    by_cases h : k = j
    · subst j
      simp [insert, eval, smul_add, add_assoc]
    · rw [insert, if_neg h]
      change value x y z j • b + eval x y z (insert k a bs) = _
      rw [ih]
      exact add_left_comm _ _ _

private def raise (n : Powers) (a : H) : Terms → Terms → Terms
  | [], Q => Q
  | (k, b) :: ps, Q =>
    let j := (k.1 + n.1, k.2.1 + n.2.1, k.2.2 + n.2.2)
    raise n a ps (if degree j < 6 then insert j (a * b) Q else Q)

private theorem value_add (x y z : R) (n k : Powers) :
    value x y z (k.1 + n.1, k.2.1 + n.2.1, k.2.2 + n.2.2) =
      value x y z n * value x y z k := by
  simp only [value, degree]
  rw [show k.1 + n.1 + (k.2.1 + n.2.1) + (k.2.2 + n.2.2) = degree n + degree k by
    simp only [degree]; omega]
  simp only [degree, pow_add]
  ac_rfl

private theorem eval_raise (x y z : R) (n : Powers) (a : H) (P Q : Terms) :
    eval x y z (raise n a P Q) =
      (value x y z n • a) * eval x y z P + eval x y z Q := by
  induction P generalizing Q with
  | nil => simp [raise, eval]
  | cons kb ps ih =>
    rcases kb with ⟨k, b⟩
    let j : Powers := (k.1 + n.1, k.2.1 + n.2.1, k.2.2 + n.2.2)
    change eval x y z (raise n a ps (if degree j < 6 then insert j (a * b) Q else Q)) = _
    rw [ih]
    have hm : value x y z j • (a * b) = (value x y z n • a) * (value x y z k • b) := by
      rw [value_add, smul_mul_H, mul_smul_H, smul_smul]
    change _ = (value x y z n • a) * (value x y z k • b + eval x y z ps) + eval x y z Q
    rw [mul_add, ← hm]
    by_cases h : degree j < 6
    · rw [if_pos h, eval_insert]
      abel
    · have hz : value x y z j = 0 := by
        simp [value, t_pow_zero (Nat.le_of_not_gt h)]
      simp only [if_neg h, hz, zero_smul_H, zero_add]

private def adj (a q : H) : H := star a * q * a

private def step (a : H) (P : Terms) : Terms :=
  raise (1, 0, 0) (adj a ei) P
    (raise (0, 1, 0) (adj a ej) P (raise (0, 0, 1) (adj a ek) P P))

private theorem eval_step (x y z : R) (a : H) (P : Terms) :
    eval x y z (step a P) =
      (1 + adj a (t • pure x y z)) * eval x y z P := by
  have hadj (r : R) (q : H) : adj a (r • q) = r • adj a q := by
    unfold adj
    rw [mul_smul_H, smul_mul_H]
  have hadd (q w : H) : adj a (q + w) = adj a q + adj a w := by
    simp only [adj, mul_add, add_mul]
  have hi : value x y z (1, 0, 0) = t * x := by simp [value, degree]
  have hj : value x y z (0, 1, 0) = t * y := by simp [value, degree]
  have hk : value x y z (0, 0, 1) = t * z := by simp [value, degree]
  rw [step, eval_raise, eval_raise, eval_raise, hi, hj, hk]
  rw [pure_split, smul_add, smul_add, smul_smul, smul_smul, smul_smul, hadd, hadd,
    hadj, hadj, hadj, add_mul, add_mul, add_mul, one_mul]
  abel

/-- Expand the ordered product, retaining monomials of degree less than six. -/
private def expansion (L : List H) : Terms := L.foldr step [((0, 0, 0), 1)]

private theorem eval_expansion (x y z : R) (L : List H) :
    eval x y z (expansion L) = (L.map fun a => 1 + adj a (t • pure x y z)).prod := by
  induction L with
  | nil => simp [expansion, eval, value, degree]
  | cons a as ih =>
    change eval x y z (step a (expansion as)) =
      (1 + adj a (t • pure x y z)) * (as.map fun b => 1 + adj b (t • pure x y z)).prod
    rw [eval_step, ih]

private instance : DecidableEq H := fun q w =>
  decidable_of_iff (Quaternion.equivProd R q = Quaternion.equivProd R w)
    (Quaternion.equivProd R).injective.eq_iff

private def scalarTerms (P : Terms) : Bool :=
  P.all fun (k, q) => decide ((t ^ degree k • q).im = 0)

private theorem scalar_eval {P : Terms} (h : scalarTerms P = true) (x y z : R) :
    (eval x y z P).im = 0 := by
  induction P with
  | nil => rfl
  | cons kb ps ih =>
    rcases kb with ⟨k, b⟩
    simp only [scalarTerms, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    change (value x y z k • b + eval x y z ps).im = 0
    rw [Quaternion.im_add, ih h.2, add_zero]
    rw [value, mul_comm, ← smul_smul, Quaternion.im_smul, h.1, smul_zero]

/- The intermediate coefficients are recorded in base 12167, in the order of the
real and imaginary coordinates of the four quadratic-algebra entries. -/
private def coefficientKeys : List Powers := [
  (0, 0, 0), (0, 0, 1), (0, 1, 0), (1, 0, 0), (0, 0, 2), (0, 1, 1), (1, 0, 1),
  (0, 2, 0), (1, 1, 0), (2, 0, 0), (0, 0, 3), (0, 1, 2), (1, 0, 2), (0, 2, 1),
  (1, 1, 1), (2, 0, 1), (0, 3, 0), (1, 2, 0), (2, 1, 0), (3, 0, 0), (0, 0, 4),
  (0, 1, 3), (1, 0, 3), (0, 2, 2), (1, 1, 2), (2, 0, 2), (0, 3, 1), (1, 2, 1),
  (2, 1, 1), (3, 0, 1), (0, 4, 0), (1, 3, 0), (2, 2, 0), (3, 1, 0), (4, 0, 0),
  (0, 0, 5), (0, 1, 4), (1, 0, 4), (0, 2, 3), (1, 1, 3), (2, 0, 3), (0, 3, 2),
  (1, 2, 2), (2, 1, 2), (3, 0, 2), (0, 4, 1), (1, 3, 1), (2, 2, 1), (3, 1, 1),
  (4, 0, 1), (0, 5, 0), (1, 4, 0), (2, 3, 0), (3, 2, 0), (4, 1, 0), (5, 0, 0)]

private def decodeCoefficient (n : ℕ) : H :=
  let d (i : ℕ) : ZMod 12167 := (n / 12167 ^ i % 12167 : ℕ)
  ⟨⟨d 0, d 1⟩, ⟨d 2, d 3⟩, ⟨d 4, d 5⟩, ⟨d 6, d 7⟩⟩

private def coefficients (cs : List ℕ) : Terms := coefficientKeys.zip (cs.map decodeCoefficient)

private def block (L : List H) (P : Terms) : Terms := L.foldr step P

private def row1 : Terms := coefficients [
  1, 37772188527153295545586980805, 400411613180336607029197823811460,
  46516853450727397831928538935785, 410367705116811985965590757521060, 476262941798162272565294920554817,
  42435014825830390954750941681573, 43351962673744008761051833840047, 150703107909851670722544995164036,
  101479579150410162964970728203622, 132575918685851535694255364139897, 27086610229897765726998892458196,
  207104715827677893348240746012090, 300511465940817767106649164673612, 448508972125587064404436330813558,
  332277287292681493154729944595165, 90662125880347527463687814305008, 363249603343000149150709456331429,
  217753762395251548884753197673133, 221598101797455124306014449320731, 69022744690585092489527775859867,
  301654384445872784120953479403453, 417578096832384348706810071192552, 69773077258936667593127988648369,
  29061308587915878393068579298726, 173275407310552834045795754441199, 321630437562082528706994908261544,
  29943116461920891176822839391161, 240837252819211290896740490998256, 206988615897590042376112743391374,
  405661858807573340403785312118059, 398573687150763292731925477353842, 176726296847399663342568632363568,
  168878241861942314222853467366857, 146945470389998257208974655245829, 51778292481778539111350202093024,
  249205378054646742784943887948002, 478690556498779700250752689100016, 197039545974740023168287389962943,
  288728671095061676146311597738524, 91726820695289530587233283009271, 422109123144264610133078633240571,
  23202429053587057009691451057755, 36298414901767599754601053628257, 172078947814412984602211074033334,
  19975012759153959064250424609942, 121679776231038038155909727668323, 80802294791011128224521105879344,
  205196502301882776451735240788775, 60856456822410871262700942804415, 235570893824725762443815029918351,
  66547601412826447348918018723072, 231470323299894471528417131125600, 448969125992348513378373852963774,
  225584582551494269591321225321821, 194536786845263709076416086130148]

private def row2 : Terms := coefficients [
  1, 28008588103826551339553621294, 208910484736456239926097872247370,
  393386270473138681737565872057838, 384944050474337350698551894063551, 402123518327728274702691901040195,
  167564262002512858812728543312646, 428512173271464690143077659437729, 251500623044302744316608697910869,
  144381834587191267454754302940055, 325939971520425388227995255647895, 349148399398905139797986600558204,
  51444458159785989746802834681842, 174334764914202763843630535587840, 406732738065575123065928157765880,
  361336356896961278663728045686171, 439032133809870188749226020084100, 223925656996712637795072580351597,
  406325636859604745321919758617158, 96825437482434265602076690158255, 210657458575391295490933508215782,
  53155168878148784678476204942747, 426136640247545772165549300807181, 231989276754716562459760273596152,
  382221854078634878111008701483573, 85844878227650681619702587034021, 417213600179924611446279820795446,
  78457199917730088567716347231978, 115787991890096650859604262959384, 168308255169013544717916904134754,
  170268402627304756899456692600524, 170707366046321046714976035699772, 285130711618047304167762979743628,
  108036785042606295197798664670503, 281938662127676128518828827100348, 433074869358937622491258016005453,
  270497424826328176163969281651002, 209372504976958912465923103077366, 424880704767665656620274287035753,
  11832149933807103623982433951367, 377674255888405309977092388841625, 16217152156057751705519230571128,
  18363465128172045644209644933732, 378449596817951387208248008273601, 17481360362462927803116864323917,
  96249366391931443101610765542155, 74459826097049851771576151327919, 166171031940395546246658325187983,
  262406347557438960238337887591458, 257839015321632234668046437561750, 225991085901469354196231144330195,
  59578887162719598588211747393772, 417487441187741918092918558571200, 452340848377233107294113769157864,
  275018225310917307802360600760729, 392761961355946120440249462584452]

private def row3 : Terms := coefficients [
  1, 8693869025537092367360160938, 67417465678150147155773377013037,
  3137085930811641679309951336, 443051894074834525675667017330879, 391284873708221334167987060698622,
  344356218760748389403179819926107, 206128225288681983328981914127512, 292339982839762202085349666787251,
  103546949773686339912492980436015, 397637174028595783024035194487130, 63054998634248839540099574211746,
  96234409826208285067567276704799, 451237498361856927668505086354621, 241496481791859977175408570721242,
  431247265668916614906492991024234, 323593196953315451836780953236696, 108947170014507245216396741923761,
  258223103495641133466577551383531, 103520686575982014724736599562674, 239706528180048804891902361421020,
  387827566707941939323079482225878, 650872531438034994293621934875, 326148852747160286990899341069698,
  155259052060168767846145881739810, 120065175082911054025111737501690, 311559884377183927598370414368347,
  325647884071631406595470405056956, 133644294217394839571445028000818, 75111441459410508366118256029591,
  468666264706050667298739012606051, 406729082261250535824482094025760, 14921976583710963009739804394867,
  135301875413114227378070305691461, 465020329844376599569233774194502, 306881128711685060666096167815767,
  259853750690237497051816624591399, 449841304840552122836818660434247, 200661983502598921376747968191016,
  217907469695187083684521893343215, 385846314893563182294250521004929, 128424418995181370758841313232041,
  356774769860063611712501689879247, 313625092443905563486903705714226, 173393222561695565382019281116836,
  353188907908469346309610279096498, 447584037478383710734194199226772, 327762049333565018536479681933146,
  322316673612582943781271474749297, 99871397506812978912254168014151, 98254100006644602921356857179181,
  470731847161434891800882489385628, 360818108103841840653639241191860, 403076433341892874702827158468455,
  179081609092531022884673079870933, 370873888018347773319042327389306]

private def row4 : Terms := coefficients [
  1, 5344063682822707132066150164, 340054487207837368658236578622725,
  446194623229795491200077340701041, 410374048861196741376653983192743, 271881989691415773629715523164340,
  213607081864384218843285761798708, 317398470927317200541931220742873, 423976597827431442438738140586363,
  58674772577908531101499327539282, 307798978977530365524530125875039, 415386192310672466112564742881276,
  237921354271235688501473305829389, 355900365674236722164154259761923, 82624026705587453635740374112991,
  187951013091345124734228783849679, 133938054131670582281839895382176, 317790052072138510018830261303208,
  153912393809019183618328067879662, 412230107145431285268289563955709, 87166017498946293139515564842029,
  177107879602169268058650119714652, 47214432998613977955286383920195, 313026600997103735360747753980965,
  23614679978321476306384027996014, 48836647749032944583032441673374, 239720108216469996669231628073537,
  202454457066663486850197080314218, 476685191287402966626048878211808, 421245449663058753580631350834436,
  460114139306916998349891622360437, 146173947182624782729836261969757, 396335893654513792393991583287669,
  292352668510566781001005212612577, 207721041807559136673333762025070, 177968648703956911902450273223563,
  248484815390705891642312609504179, 137003183890506998940789667007952, 282379346361460883308346457774388,
  260556031165261434183176426415127, 201574896068614869060567946718338, 304522077938131762927524171672565,
  44247946782984643594063347889093, 19437704958986793231164833834606, 378357744192895936323108130635695,
  438506770524921842286421826515682, 323221461769709901540120099803764, 128030678641514546130789623748886,
  469377875260850271237527032039496, 336830431600640737096184865552806, 411008653113361673636885293031052,
  136991694757695658630306102378786, 140178296091707391330571811275192, 86035145925748743938026578962570,
  460025495121691293911840669309865, 199609071256992187371756976182470]

private def row5 : Terms := coefficients [
  1, 37438072931255915732558181658, 395667860000580859021073369391557,
  461431101954916127155432410714912, 444858783605615838120181932763555, 171755639539632748076067049535882,
  44808083447751132856644231829567, 534173898279970507648899540980, 257858609363115320019992490577411,
  400903852814666876214279320268069, 148905801191975820383532016629481, 2530586303103776853609127392383,
  464055849427334112813928017247319, 177053219670048110573318383040819, 365868232768950156575285773420754,
  244214679949552076195268933373815, 278544629903425445475877130836597, 143588296893746354402012798022089,
  145068893683363421190876260662267, 256169834929104573913457175487921, 133464097485126896807378270116884,
  79494802721873076752667029411146, 67853072661868799942656607194436, 30306269434423213800933312528315,
  410385093313702494323889158045420, 65694519857159664646718728487409, 99433101875394623293152800424124,
  321176552264580631518136251916750, 249232910247312240578717351134573, 320249826791143645362018350590012,
  460601081372658823071198371382792, 297788106135218398899941331480624, 351084297580365440244369195352914,
  214281682071007305912140310975575, 370730551253285987656070568632447, 228806629177183704062798005533457,
  445058303916325054899565493640993, 387204152870544812213664776232198, 394020581274293365766869223321999,
  199758376347812496372841854760523, 27243235036594249947155501492359, 141134568420991584639032188706143,
  243298519950667554628955656538984, 323589391883150164042320338588227, 223327613468199996491341336863322,
  311408122004260652377002965886862, 116214194181354788952286833907871, 130756084552639766259826576224330,
  345911356398947839830851083294348, 320498077195717843819571743045047, 197224659046622077172235965265907,
  211093213318417076835082744508275, 368073717103969652631333585538205, 68081695102752289457102070142923,
  170888531898129789880246129633229, 253756845365751737387662387291940]

private def row6 : Terms := coefficients [
  1, 31478305071052583594952590958, 434546922666781537332265654286299,
  343343315425465396940156986039323, 223354697154694636991996913461895, 155213536886981203257336990394123,
  387306451444642350957315072447411, 426047028232000974634339044295393, 202454904941104440194006215282883,
  10237541883077129801050612266573, 394913830033530375206898479162854, 152324352722740050204820427515103,
  63457849032465802682823781204258, 359538561638805800058598232879976, 297799300315648370498381126387717,
  87156648631859900514774461063032, 340277066181789463922201615684223, 205084428649022485982163262284032,
  394727258226702965973777643700461, 469243715710719711929886183245422, 374067429105488048284064590082849,
  23736675026855057024077808349601, 303387700981782418587445722552160, 300729523136758987339264786722667,
  22706457922083431652626322388936, 179058625667598160543258064219459, 442267611625259056033806468359079,
  61013296337528169082947820330357, 300640134139424654283757369428921, 159055561562361703532043929244054,
  166354149227236026750848620068398, 315963167846138701205729795231241, 139319246561220892171897477489056,
  211555681029286007495189519373256, 181778360479144465397156470114198, 230613149275190970435510947414701,
  175313453158407506343730581095659, 328340382496172663558024198593617, 435784285817983329273105182751352,
  266004380616403755658531775149276, 11804332473099667331414107945592, 433205262693555401252259131020626,
  240873218418256458043403138403614, 39223937139027900721160949852006, 257228180860157587320821545054509,
  476624087279972312138753912820550, 98964067800743687553018804685545, 404019732806314386700375485172275,
  391285470061809219793299100109113, 136203760375604859115291163604471, 424963013860929441632489480156476,
  225760450213218462022766908749090, 247093685397171304194129365475492, 133767781141254218247700326068727,
  198018566271347915353677166957245, 262975288054152007238434343381174]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem row1_eq : block ((conjugators.drop 18).take 5) [((0, 0, 0), 1)] = row1 := by rfl
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem row2_eq : block ((conjugators.drop 15).take 3) row1 = row2 := by rfl
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem row3_eq : block ((conjugators.drop 12).take 3) row2 = row3 := by rfl
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem row4_eq : block ((conjugators.drop 9).take 3) row3 = row4 := by rfl
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem row5_eq : block ((conjugators.drop 6).take 3) row4 = row5 := by rfl
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem row6_eq : block ((conjugators.drop 3).take 3) row5 = row6 := by rfl
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem row7_eq : scalarTerms (block ((conjugators.drop 0).take 3) row6) = true := by rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
/-- The coefficients of the imaginary part all vanish. -/
private theorem scalar_expansion : scalarTerms (expansion conjugators) = true := by
  change scalarTerms
    (block ((conjugators.drop 0).take 3)
    (block ((conjugators.drop 3).take 3)
    (block ((conjugators.drop 6).take 3)
    (block ((conjugators.drop 9).take 3)
    (block ((conjugators.drop 12).take 3)
    (block ((conjugators.drop 15).take 3)
    (block ((conjugators.drop 18).take 5)
     [((0, 0, 0), 1)]))))))) = true
  rw [row1_eq, row2_eq, row3_eq, row4_eq, row5_eq, row6_eq, row7_eq]

private def congruence : Subgroup (unitary H) where
  carrier := {q | ∃ y : H, (q : H) = 1 + t • y}
  one_mem' := ⟨0, by simp⟩
  mul_mem' := by
    intro q u hq hu
    obtain ⟨x, hx⟩ := hq
    obtain ⟨y, hy⟩ := hu
    refine ⟨x + y + t • (x * y), ?_⟩
    change (q : H) * (u : H) = _
    rw [hx, hy, add_mul, mul_add, mul_add]
    simp only [one_mul, mul_one, smul_add, smul_mul_H, mul_smul_H]
    ac_rfl
  inv_mem' := by
    intro q hq
    obtain ⟨x, hx⟩ := hq
    exact ⟨star x, by
      change star (q : H) = _
      rw [hx]
      exact (star_add (1 : H) (t • x)).trans (by rw [star_one, Quaternion.star_smul])⟩

private abbrev G := congruence

private def embed : G →* H := (unitary H).subtype.comp congruence.subtype

private theorem embed_inj : Function.Injective embed := fun _ _ h =>
  Subtype.ext (Subtype.ext h)

private theorem embed_inv (q : G) : embed q⁻¹ = star (embed q) := rfl

private theorem embed_mem (q : G) : embed q ∈ unitary H := q.val.property

private theorem embed_near (q : G) : ∃ y : H, embed q = 1 + t • y := q.property

private theorem smul_pow_H (r : R) (q : H) (k : ℕ) :
    (r • q) ^ k = r ^ k • q ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, pow_succ r, pow_succ q]
    rw [smul_mul_H, mul_smul_H, smul_smul]

private theorem binom_zero (i : Fin 5) : ((12167 : ℕ).choose (i.val + 1) : H) = 0 := by
  fin_cases i <;> rw [Nat.choose_eq_descFactorial_div_factorial] <;> decide

private theorem congruence_power (q : G) : q ^ (23 ^ 3 : ℕ) = 1 := by
  have ⟨y, hy⟩ := embed_near q
  apply embed_inj
  rw [map_pow, map_one, hy, add_comm]
  change (t • y + 1) ^ (12167 : ℕ) = 1
  rw [(Commute.one_right (t • y : H)).add_pow]
  simp only [one_pow, mul_one]
  have hsub : Finset.range 6 ⊆ Finset.range (12167 + 1) := Finset.range_mono (by decide)
  rw [← Finset.sum_subset hsub]
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
      Nat.choose_zero_right, Nat.cast_one, mul_one]
    have hz0 := binom_zero 0
    have hz1 := binom_zero 1
    have hz2 := binom_zero 2
    have hz3 := binom_zero 3
    have hz4 := binom_zero 4
    change ((12167 : ℕ).choose 1 : H) = 0 at hz0
    change ((12167 : ℕ).choose 2 : H) = 0 at hz1
    change ((12167 : ℕ).choose 3 : H) = 0 at hz2
    change ((12167 : ℕ).choose 4 : H) = 0 at hz3
    change ((12167 : ℕ).choose 5 : H) = 0 at hz4
    simp only [hz0, hz1, hz2, hz3, hz4, mul_zero, add_zero]
  · intro i _ hi
    have hg : 6 ≤ i := by
      simpa only [Finset.mem_range, not_lt] using hi
    rw [smul_pow_H, t_pow_zero hg, zero_smul_H, zero_mul]

private theorem nilpotent : Group.IsNilpotent G := by
  let : Finite R := Finite.of_equiv (ZMod 12167 × ZMod 12167)
    (QuadraticAlgebra.equivProd 23 0).symm
  let : Finite H := Finite.of_equiv (R × R × R × R) (Quaternion.equivProd R).symm
  let : Finite G := Finite.of_injective embed embed_inj
  let : Fact (Nat.Prime 23) := ⟨by decide⟩
  exact (show IsPGroup 23 G from fun q => ⟨3, congruence_power q⟩).isNilpotent

private def liftT (u : R) : R := ⟨u.im, (u.re.val / 23 : ℕ)⟩

private def nearWitness (q : H) : H :=
  ⟨liftT (q.re - 1), liftT q.imI, liftT q.imJ, liftT q.imK⟩

private def good (q : H) : Prop :=
  star q * q = 1 ∧ q * star q = 1 ∧ q = 1 + t • nearWitness q

private instance (q : H) : Decidable (good q) := by
  unfold good
  infer_instance

private theorem length_conjugators : conjugators.length = 23 := rfl

private theorem conjugators_good : conjugators.all (fun q => decide (good q)) = true := by
  rfl

private def asG (q : H) (h : good q) : G := ⟨⟨q, h.1, h.2.1⟩, nearWitness q, h.2.2⟩

private def a (i : Fin 23) : G :=
  let j : Fin conjugators.length := Fin.cast length_conjugators.symm i
  asG (conjugators.get j) (of_decide_eq_true ((List.all_eq_true.mp conjugators_good)
    _ (List.get_mem _ _)))

private theorem normalization (q : G) : ∃ r x y z : R, embed q = r • (1 + t • pure x y z) := by
  obtain ⟨u, hu⟩ := embed_near q
  let r : R := 1 + t * u.re
  have ht : IsNilpotent (t * u.re) := ⟨6, by rw [mul_pow, t_six, zero_mul]⟩
  obtain ⟨v, hv⟩ := ht.isUnit_one_add
  refine ⟨r, (v⁻¹ : Rˣ) * u.imI, (v⁻¹ : Rˣ) * u.imJ, (v⁻¹ : Rˣ) * u.imK, ?_⟩
  have hr : r * (v⁻¹ : Rˣ) = 1 := by
    change (1 + t * u.re) * (↑v⁻¹ : R) = 1
    rw [← hv, Units.mul_inv]
  rw [hu]
  apply Quaternion.ext
  · change 1 + t * u.re = r * (1 + t * 0)
    rw [mul_zero, add_zero, mul_one]
  · change 0 + t * u.imI = r * (0 + t * (↑v⁻¹ * u.imI))
    simp only [zero_add]
    rw [← mul_assoc, mul_comm r t, mul_assoc, ← mul_assoc r, hr, one_mul]
  · change 0 + t * u.imJ = r * (0 + t * (↑v⁻¹ * u.imJ))
    simp only [zero_add]
    rw [← mul_assoc, mul_comm r t, mul_assoc, ← mul_assoc r, hr, one_mul]
  · change 0 + t * u.imK = r * (0 + t * (↑v⁻¹ * u.imK))
    simp only [zero_add]
    rw [← mul_assoc, mul_comm r t, mul_assoc, ← mul_assoc r, hr, one_mul]

private theorem adj_normalized (u : H) (h : star u * u = 1) (r x y z : R) :
    adj u (r • (1 + t • pure x y z)) = r • (1 + adj u (t • pure x y z)) := by
  unfold adj
  rw [mul_smul_H, smul_mul_H, mul_add, mul_one, add_mul, h]

private theorem prod_smul (r : R) (L : List H) :
    (L.map (r • ·)).prod = r ^ L.length • L.prod := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ', ih]
    rw [smul_mul_H, mul_smul_H, smul_smul]

private theorem conjugates_scalar (q : G) :
    (embed ((List.ofFn fun i => (a i)⁻¹ * q * a i).prod)).im = 0 := by
  obtain ⟨r, x, y, z, hq⟩ := normalization q
  rw [map_list_prod, List.map_ofFn]
  have hlist :
      (List.ofFn fun i : Fin 23 => adj (embed (a i)) (embed q)) =
      conjugators.map (fun w => adj w (embed q)) := by
    rw [← List.ofFn_get conjugators, List.map_ofFn]
    apply List.ext_getElem
    · simp [length_conjugators]
    · intro i hi hj
      simp only [List.getElem_ofFn]
      rfl
  change ((List.ofFn fun i : Fin 23 => adj (embed (a i)) (embed q)).prod).im = 0
  rw [hlist]
  have hmap : conjugators.map (fun w => adj w (embed q)) =
      (conjugators.map (fun w => 1 + adj w (t • pure x y z))).map (r • ·) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro w hw
    have hg := of_decide_eq_true ((List.all_eq_true.mp conjugators_good) w hw)
    rw [hq, adj_normalized w hg.1]
    rfl
  rw [hmap, prod_smul, Quaternion.im_smul, ← eval_expansion,
    scalar_eval scalar_expansion, smul_zero]

private theorem generalized_identity (q : G) :
    (List.ofFn fun i => (a i)⁻¹ * q * a i).prod = 1 := by
  let g : G := (List.ofFn fun i => (a i)⁻¹ * q * a i).prod
  have hs : (embed g).im = 0 := conjugates_scalar q
  have hr : embed g = ↑(embed g).re := by simpa [hs] using (Quaternion.re_add_im (embed g)).symm
  have hu := (embed_mem g).1
  rw [hr, Quaternion.star_coe] at hu
  have hg : g ^ 2 = 1 := by
    apply embed_inj
    rw [map_pow, pow_two, map_one, hr]
    exact hu
  have hcop : Nat.gcd 12167 2 = 1 := by decide
  simpa only [hcop, pow_one] using
    (pow_gcd_eq_one (a := g) (m := 12167) (n := 2)).2 ⟨congruence_power g, hg⟩

private def witnessQuat : H := quat 6602 9431 0 0

private def witness : G := asG witnessQuat (by decide)

private def pow23 (q : H) : H :=
  let q₂ := q * q
  let q₄ := q₂ * q₂
  let q₈ := q₄ * q₄
  let q₁₆ := q₈ * q₈
  q₁₆ * q₄ * q₂ * q

private theorem pow23_eq (q : H) : q ^ (23 : ℕ) = pow23 q := by
  unfold pow23
  simp only [← pow_two, ← pow_mul, ← pow_add, ← pow_succ]
  rfl

private theorem witness_first_power : pow23 witnessQuat = quat 1 23 0 0 := by decide
private theorem witness_second_power : pow23 (quat 1 23 0 0) = quat 1 529 0 0 := by decide

private theorem witness_power : witness ^ (23 ^ 2 : ℕ) ≠ 1 := by
  intro h
  have he := congrArg embed h
  rw [map_pow, map_one] at he
  change witnessQuat ^ (23 * 23 : ℕ) = 1 at he
  rw [pow_mul, pow23_eq (witnessQuat ^ 23), pow23_eq witnessQuat, witness_first_power,
    witness_second_power] at he
  exact (by decide : quat 1 529 0 0 ≠ 1) he

end OMA.GeneralizedExponentCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_218521.main) := by
  intro h
  open OMA.GeneralizedExponentCounterexample in
  exact witness_power (@h G _ nilpotent 23 (by decide) a generalized_identity witness)
