import OMAStatements.S_oeis_a231883
import Mathlib

namespace OMA.R_oeis_a231883_R1

open OMA.S_oeis_a231883

/-- Off the diagonal, seek a dyadic window whose polynomial values have an
lcm that does not divide the square of the factorial below the window. -/
def H1 : Prop :=
  ∀ m n : ℕ, 86 < m → 0 < n → max 2 (n-1) ≤ m →
    Nat.gcd m (n+1) = 1 → n + 2 ≠ m →
    ∃ k : ℕ, let B := 2 ^ (k+1)
             let V := (Finset.Ico 1 m).image (fun y ↦ (m-y)^2 + n * y^2)
             let S := V.filter (fun z ↦ B ≤ z ∧ z < 2*B)
             ¬ S.lcm id ∣ (Nat.factorial (B-1))^2

/-- Lower half of the diagonal parameter interval. -/
def H2 : Prop :=
  ∀ m : ℕ, 86 < m →
    ∃ k : ℕ, let B := 2 ^ (k+1)
             let V := (Finset.Icc 1 (m/2)).image (fun y ↦ (m-y)^2 + (m-2) * y^2)
             let S := V.filter (fun z ↦ B ≤ z ∧ z < 2*B)
             ¬ S.lcm id ∣ (Nat.factorial (B-1))^2

/-- Upper half of the diagonal parameter interval. -/
def H3 : Prop :=
  ∀ m : ℕ, 86 < m →
    ∃ k : ℕ, let B := 2 ^ (k+1)
             let V := (Finset.Ioo (m/2) m).image (fun y ↦ (m-y)^2 + (m-2) * y^2)
             let S := V.filter (fun z ↦ B ≤ z ∧ z < 2*B)
             ¬ S.lcm id ∣ (Nat.factorial (B-1))^2

lemma finite_reps (n : ℕ) : {t : ℕ × ℕ | P n t.1 t.2}.Finite := by
  apply ((Set.finite_Iic n).prod (Set.finite_Iic n)).subset
  rintro ⟨x,y⟩ ⟨hx,hy,hxy,_⟩
  dsimp only at hxy
  exact ⟨by change x ≤ n; omega, by change y ≤ n; omega⟩

lemma positive_of_witness {n x y : ℕ} (hw : P n x y) : 0 < a n :=
  (Set.ncard_pos (finite_reps n)).mpr ⟨(x,y),hw⟩

lemma two_of_distinct_y {n x y v w : ℕ} (hxy : P n x y) (hvw : P n v w)
    (hne : y ≠ w) : 1 < a n :=
  (Set.one_lt_ncard (finite_reps n)).mpr
    ⟨(x,y), hxy, (v,w), hvw, fun e => hne (congrArg Prod.snd e)⟩

lemma zero_small {n : ℕ} (hn : n ≤ 2) : a n = 0 := by
  have h : {t : ℕ × ℕ | P n t.1 t.2} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro ⟨x,y⟩ ⟨hx,hy,hxy,hprime⟩
    dsimp only at hx hy hxy hprime
    have hx1 : x = 1 := by omega
    have hy1 : y = 1 := by omega
    have hn2 : n = 2 := by omega
    simp [hx1,hy1,hn2] at hprime
    exact Nat.not_prime_one hprime
  simp [a,h]

lemma diagonal_from_pair {n x y v w : ℕ}
    (h : P n x y) (h' : P n v w) (hne : y ≠ w) :
    (2 < n → 0 < a n) ∧ (a n = 1 → n ∈ ({8,12,16} : Finset ℕ)) := by
  have hcard := two_of_distinct_y h h' hne
  exact ⟨fun _ => by omega, fun he => False.elim (by omega)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem diagonal_small (n : ℕ) (hn : n ≤ 86) (hpos : 0 < n) :
    (2 < n → 0 < a n) ∧ (a n = 1 → n ∈ ({8,12,16} : Finset ℕ)) := by
  interval_cases n
  · simp [zero_small (n := 1) (by decide)]
  · simp [zero_small (n := 2) (by decide)]
  · exact diagonal_from_pair (x := 2) (y := 1) (v := 1) (w := 2) (by norm_num [P]) (by norm_num [P]) (by decide)
  · exact diagonal_from_pair (x := 3) (y := 1) (v := 1) (w := 3) (by norm_num [P]) (by norm_num [P]) (by decide)
  · exact diagonal_from_pair (x := 4) (y := 1) (v := 2) (w := 3) (by norm_num [P]) (by norm_num [P]) (by decide)
  · exact diagonal_from_pair (x := 5) (y := 1) (v := 1) (w := 5) (by norm_num [P]) (by norm_num [P]) (by decide)
  · exact diagonal_from_pair (x := 6) (y := 1) (v := 4) (w := 3) (by norm_num [P]) (by norm_num [P]) (by decide)
  · exact ⟨fun _ => positive_of_witness (n := 8) (x := 5) (y := 3) (by norm_num [P]), fun _ => by decide⟩
  · exact diagonal_from_pair (x := 8) (y := 1) (v := 5) (w := 4) (by norm_num [P]) (by norm_num [P]) (by decide)
  · exact diagonal_from_pair (x := 9) (y := 1) (v := 3) (w := 7) (by norm_num [P]) (by norm_num [P]) (by decide)
  · exact diagonal_from_pair (x := 10) (y := 1) (v := 7) (w := 4) (by norm_num [P]) (by norm_num [P]) (by decide)
  · exact ⟨fun _ => positive_of_witness (n := 12) (x := 11) (y := 1) (by norm_num [P]), fun _ => by decide⟩
  · exact diagonal_from_pair (x := 10) (y := 3) (v := 9) (w := 4) (by norm_num [P]) (by norm_num [P]) (by decide)
  · exact diagonal_from_pair (x := 13) (y := 1) (v := 11) (w := 3) (by norm_num [P]) (by norm_num [P]) (by decide)
  · exact diagonal_from_pair (x := 8) (y := 7) (v := 7) (w := 8) (by norm_num [P]) (by norm_num [P]) (by decide)
  · exact ⟨fun _ => positive_of_witness (n := 16) (x := 15) (y := 1) (by norm_num [P]), fun _ => by decide⟩
  · exact diagonal_from_pair (x := 16) (y := 1) (v := 14) (w := 3) (by norm_num [P]) (by norm_num [P]) (by decide)
  · exact diagonal_from_pair (x := 13) (y := 5) (v := 5) (w := 13) (by norm_num [P]) (by norm_num [P]) (by decide)
  · exact diagonal_from_pair (x := 16) (y := 3) (v := 12) (w := 7) (by norm_num [P]) (by norm_num [P]) (by decide)
  · exact diagonal_from_pair (x := 19) (y := 1) (v := 13) (w := 7) (by norm_num [P]) (by norm_num [P]) (by decide)
  · exact diagonal_from_pair (x := 20) (y := 1) (v := 17) (w := 4) (by norm_num [P]) (by norm_num [P]) (by decide)
  · exact diagonal_from_pair (x := 21) (y := 1) (v := 19) (w := 3) (by norm_num [P]) (by norm_num [P]) (by decide)
  · exact diagonal_from_pair (x := 13) (y := 10) (v := 8) (w := 15) (by norm_num [P]) (by norm_num [P]) (by decide)
  · exact diagonal_from_pair (x := 19) (y := 5) (v := 17) (w := 7) (by norm_num [P]) (by norm_num [P]) (by decide)
  · exact diagonal_from_pair (x := 24) (y := 1) (v := 22) (w := 3) (by norm_num [P]) (by norm_num [P]) (by decide)
  · exact diagonal_from_pair (x := 11) (y := 15) (v := 7) (w := 19) (by norm_num [P]) (by norm_num [P]) (by decide)
  · exact diagonal_from_pair (x := 26) (y := 1) (v := 23) (w := 4) (by norm_num [P]) (by norm_num [P]) (by decide)
  · exact diagonal_from_pair (x := 25) (y := 3) (v := 19) (w := 9) (by norm_num [P]) (by norm_num [P]) (by decide)
  · exact diagonal_from_pair (x := 28) (y := 1) (v := 26) (w := 3) (by norm_num [P]) (by norm_num [P]) (by decide)
  · exact diagonal_from_pair (x := 23) (y := 7) (v := 17) (w := 13) (by norm_num [P]) (by norm_num [P]) (by decide)
  · exact diagonal_from_pair (x := 30) (y := 1) (v := 27) (w := 4) (by norm_num [P]) (by norm_num [P]) (by decide)
  · exact diagonal_from_pair (x := 31) (y := 1) (v := 19) (w := 13) (by norm_num [P]) (by norm_num [P]) (by decide)
  · exact diagonal_from_pair (x := 28) (y := 5) (v := 25) (w := 8) (by norm_num [P]) (by norm_num [P]) (by decide)
  · exact diagonal_from_pair (x := 31) (y := 3) (v := 27) (w := 7) (by norm_num [P]) (by norm_num [P]) (by decide)
  · exact diagonal_from_pair (x := 32) (y := 3) (v := 31) (w := 4) (by norm_num [P]) (by norm_num [P]) (by decide)
  · exact diagonal_from_pair (x := 35) (y := 1) (v := 31) (w := 5) (by norm_num [P]) (by norm_num [P]) (by decide)
  · exact diagonal_from_pair (x := 34) (y := 3) (v := 31) (w := 6) (by norm_num [P]) (by norm_num [P]) (by decide)
  · exact diagonal_from_pair (x := 35) (y := 3) (v := 25) (w := 13) (by norm_num [P]) (by norm_num [P]) (by decide)
  · exact diagonal_from_pair (x := 38) (y := 1) (v := 34) (w := 5) (by norm_num [P]) (by norm_num [P]) (by decide)
  · exact diagonal_from_pair (x := 39) (y := 1) (v := 27) (w := 13) (by norm_num [P]) (by norm_num [P]) (by decide)
  · exact diagonal_from_pair (x := 37) (y := 4) (v := 34) (w := 7) (by norm_num [P]) (by norm_num [P]) (by decide)
  · exact diagonal_from_pair (x := 41) (y := 1) (v := 31) (w := 11) (by norm_num [P]) (by norm_num [P]) (by decide)
  · exact diagonal_from_pair (x := 33) (y := 10) (v := 30) (w := 13) (by norm_num [P]) (by norm_num [P]) (by decide)
  · exact diagonal_from_pair (x := 31) (y := 13) (v := 25) (w := 19) (by norm_num [P]) (by norm_num [P]) (by decide)
  · exact diagonal_from_pair (x := 44) (y := 1) (v := 34) (w := 11) (by norm_num [P]) (by norm_num [P]) (by decide)
  · exact diagonal_from_pair (x := 45) (y := 1) (v := 39) (w := 7) (by norm_num [P]) (by norm_num [P]) (by decide)
  · exact diagonal_from_pair (x := 46) (y := 1) (v := 44) (w := 3) (by norm_num [P]) (by norm_num [P]) (by decide)
  · exact diagonal_from_pair (x := 43) (y := 5) (v := 35) (w := 13) (by norm_num [P]) (by norm_num [P]) (by decide)
  · exact diagonal_from_pair (x := 48) (y := 1) (v := 46) (w := 3) (by norm_num [P]) (by norm_num [P]) (by decide)
  · exact diagonal_from_pair (x := 43) (y := 7) (v := 41) (w := 9) (by norm_num [P]) (by norm_num [P]) (by decide)
  · exact diagonal_from_pair (x := 50) (y := 1) (v := 44) (w := 7) (by norm_num [P]) (by norm_num [P]) (by decide)
  · exact diagonal_from_pair (x := 49) (y := 3) (v := 37) (w := 15) (by norm_num [P]) (by norm_num [P]) (by decide)
  · exact diagonal_from_pair (x := 49) (y := 4) (v := 44) (w := 9) (by norm_num [P]) (by norm_num [P]) (by decide)
  · exact diagonal_from_pair (x := 53) (y := 1) (v := 49) (w := 5) (by norm_num [P]) (by norm_num [P]) (by decide)
  · exact diagonal_from_pair (x := 54) (y := 1) (v := 52) (w := 3) (by norm_num [P]) (by norm_num [P]) (by decide)
  · exact diagonal_from_pair (x := 55) (y := 1) (v := 41) (w := 15) (by norm_num [P]) (by norm_num [P]) (by decide)
  · exact diagonal_from_pair (x := 56) (y := 1) (v := 52) (w := 5) (by norm_num [P]) (by norm_num [P]) (by decide)
  · exact diagonal_from_pair (x := 55) (y := 3) (v := 45) (w := 13) (by norm_num [P]) (by norm_num [P]) (by decide)
  · exact diagonal_from_pair (x := 53) (y := 6) (v := 49) (w := 10) (by norm_num [P]) (by norm_num [P]) (by decide)
  · exact diagonal_from_pair (x := 59) (y := 1) (v := 53) (w := 7) (by norm_num [P]) (by norm_num [P]) (by decide)
  · exact diagonal_from_pair (x := 60) (y := 1) (v := 54) (w := 7) (by norm_num [P]) (by norm_num [P]) (by decide)
  · exact diagonal_from_pair (x := 59) (y := 3) (v := 53) (w := 9) (by norm_num [P]) (by norm_num [P]) (by decide)
  · exact diagonal_from_pair (x := 59) (y := 4) (v := 58) (w := 5) (by norm_num [P]) (by norm_num [P]) (by decide)
  · exact diagonal_from_pair (x := 57) (y := 7) (v := 45) (w := 19) (by norm_num [P]) (by norm_num [P]) (by decide)
  · exact diagonal_from_pair (x := 64) (y := 1) (v := 61) (w := 4) (by norm_num [P]) (by norm_num [P]) (by decide)
  · exact diagonal_from_pair (x := 65) (y := 1) (v := 49) (w := 17) (by norm_num [P]) (by norm_num [P]) (by decide)
  · exact diagonal_from_pair (x := 66) (y := 1) (v := 63) (w := 4) (by norm_num [P]) (by norm_num [P]) (by decide)
  · exact diagonal_from_pair (x := 53) (y := 15) (v := 49) (w := 19) (by norm_num [P]) (by norm_num [P]) (by decide)
  · exact diagonal_from_pair (x := 68) (y := 1) (v := 65) (w := 4) (by norm_num [P]) (by norm_num [P]) (by decide)
  · exact diagonal_from_pair (x := 67) (y := 3) (v := 57) (w := 13) (by norm_num [P]) (by norm_num [P]) (by decide)
  · exact diagonal_from_pair (x := 70) (y := 1) (v := 65) (w := 6) (by norm_num [P]) (by norm_num [P]) (by decide)
  · exact diagonal_from_pair (x := 47) (y := 25) (v := 43) (w := 29) (by norm_num [P]) (by norm_num [P]) (by decide)
  · exact diagonal_from_pair (x := 69) (y := 4) (v := 63) (w := 10) (by norm_num [P]) (by norm_num [P]) (by decide)
  · exact diagonal_from_pair (x := 71) (y := 3) (v := 67) (w := 7) (by norm_num [P]) (by norm_num [P]) (by decide)
  · exact diagonal_from_pair (x := 67) (y := 8) (v := 49) (w := 26) (by norm_num [P]) (by norm_num [P]) (by decide)
  · exact diagonal_from_pair (x := 69) (y := 7) (v := 27) (w := 49) (by norm_num [P]) (by norm_num [P]) (by decide)
  · exact diagonal_from_pair (x := 76) (y := 1) (v := 74) (w := 3) (by norm_num [P]) (by norm_num [P]) (by decide)
  · exact diagonal_from_pair (x := 73) (y := 5) (v := 43) (w := 35) (by norm_num [P]) (by norm_num [P]) (by decide)
  · exact diagonal_from_pair (x := 76) (y := 3) (v := 75) (w := 4) (by norm_num [P]) (by norm_num [P]) (by decide)
  · exact diagonal_from_pair (x := 73) (y := 7) (v := 59) (w := 21) (by norm_num [P]) (by norm_num [P]) (by decide)
  · exact diagonal_from_pair (x := 77) (y := 4) (v := 71) (w := 10) (by norm_num [P]) (by norm_num [P]) (by decide)
  · exact diagonal_from_pair (x := 79) (y := 3) (v := 51) (w := 31) (by norm_num [P]) (by norm_num [P]) (by decide)
  · exact diagonal_from_pair (x := 80) (y := 3) (v := 79) (w := 4) (by norm_num [P]) (by norm_num [P]) (by decide)
  · exact diagonal_from_pair (x := 83) (y := 1) (v := 79) (w := 5) (by norm_num [P]) (by norm_num [P]) (by decide)
  · exact diagonal_from_pair (x := 78) (y := 7) (v := 72) (w := 13) (by norm_num [P]) (by norm_num [P]) (by decide)
  · exact diagonal_from_pair (x := 85) (y := 1) (v := 79) (w := 7) (by norm_num [P]) (by norm_num [P]) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- Verify the two-parameter prime representation in the entire admissible triangle up to 86. -/
theorem general_to_86 (m n : ℕ) (hm : m ≤ 86) (hn : 0 < n)
    (hr : max 2 (n - 1) ≤ m) (hg : Nat.gcd m (n + 1) = 1)
    (hex : ¬(m = 29 ∧ n = 26)) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = m ∧ (x ^ 2 + n * y ^ 2).Prime := by
  -- Each base-128 digit is a candidate y in the corresponding row and column.
  let rows : List ℕ := [
    0,
    0,
    16384,
    538968192,
    268451840,
    17660907651328,
    4398314946560,
    288793361006002432,
    216185976521801728,
    2370407185218801762816,
    3541846932940411420672,
    77824609005768385549599360,
    96715246160795450776485888,
    3171602838737573353404261008000,
    1584582594279208379438004781056,
    10425175944813483416186568579220352,
    5192613829221588240798881216053248,
    341611636118037509028628995925092696960,
    85096553214662695598741303570158583808,
    14003301967839446847082731769584121987302528,
    12544254260342096346680545794827013694046208,
    45850343187397505614042880561808492091515339776,
    22837357135087234699469396286839205673018998784,
    2253637311622862141469673869650578936099832420500736,
    4863991628852746485125562332805510640308354986016768,
    24567822108543868869246229760291026549327731823485224448,
    30655523006445272392468712160842432406517680030133436416,
    403303838130615783389472952027009135142461757783832723981568,
    100452019583422214634567188946860234951952624601368468013056,
    9911594641676561945700708733646773067462510405666733502475929344,
    11519234936642805626166297054687994917562831805164153426700926976,
    162391566814056014153735955392407081417127238729686796323426041759104,
    80881485807438856133070385800678132858076865217526067937175989829632,
    890326338441320162635440011615164318228318275588196619818972463430108928,
    441792650971211682820583673640719432838716431665130145682492751553380352,
    43535122082919047267327870635143554405077988182500108008261319309381590976640,
    36185469598439024900884971819452086240385287886004347322599902492017249222656,
    476137241455046649589568528622789963576492686060851626930882737014278316598921088,
    355735010479037449090982729745427389013014981765222322794643589773490709369896960,
    38868555900523378632661199404305570565474225531529001203212509624333467929871338441088,
    13598800838390499267191890035028169186770786518981842685847591157425490018565665996800,
    766623830346485516469245231277453560003538471198837328849263293218698939794701605253875968,
    31830629799154755854902062755023787385544407947213924512291366322768985676722637677527040,
    3141111969940641733882709513189692101203607256751604080574890179228432393404391293358488881664,
    2607819824585282700182706802159792761129200580954844152184617935408538103162575768146789253120,
    34309295902224486479973515469905825250783183357903839325087386846300552892464796830010606641744640,
    93983951220906446394769311326486653887477080892842273098400917730663644028696241799678336201605120,
    562123507215251618100083495763125586545225273350458350875836512863480525116277294348897385028136438528,
    699962951671314122910714534639930969351658050978407878764226613414948173833206514064366275575033102336,
    22988741144561830348364568094230291972744630247588439723684690048665416257645452748897021497065607342066688,
    6881475744838865690660974832681272898977083920166758547450233048976152469681039893110638633446339581853696,
    75446948669604308226909598681734605794179204411550521854307853294718992861081805525393947090783964538295291008,
    638810463430291292871558310883116528695070437894194936846068506795332061819062799918659248864262119881351413760,
    3732417781464917644270948014579670432329066553184889304848030114983928557248675335956531416423837168019032659758208,
    11697508166236075441331009411818382613055642494678077393072489677072144140846814895277674662926957877629658419167232,
    282512389389164815511725804783168844298390234537435483452381129616997746103462667800852207895020566722344990938566527872,
    30261356753374791114141935724550302815537572660980359787320281440425810245346041948188931462658110049112295214648934400,
    333110315540375355271707035008393322935097244689585288439548503218683571051910386067624308737935982000867311722178868677888,
    165294254785327600129248182189240219698898311607463970592484659645440795772053710034479994177496660561850091578887013449728,
    16351888311948266989088943250686008786553815515291720442228073639201785870423546406666642886675930663333368733434841389280398976,
    2707850512157055861033464544903160352990009341561458733202553101897905798411154027023858698588177789466508364587107408729341952,
    181956470494269244602227870548598458051880490265066783984028849280008889643596640952096556206108208445774377645183044449034354167552,
    221821698750724111953707521281371307440898005760771245620328606124911502960393036592813427785663440923247530941243213937156341219328,
    5820389619064670117892280682761078929711736136227542569997476408650799511750856445062227577003115359225449575659348007346694732130553472,
    2180826720015783302184317147929459579158044418588581092303400160785888175141847431041800095585453230411401930389877137541165106141151232,
    71637230434090809058990394577105362894081884852468020902702094867501599823056405828066505848895623794900423373289084786090706955059969003520,
    154811560403913152400773272019068932246037776204886484266895918701936311135798740439962043420681653706958412052601388578438565982605563396096,
    4684147211264661427205981391107750761154328605558660635045999664373449338999521750042812885858264168890679083404289382002295250429152909653839616,
    975725052039279724396159549312728653837895593932773310720197682499069744384142633060376480056248550308699570230871565205513527331861017880018944,
    83238304917556841251179465667390944318405249535729850567812074630316927591323658917231788122357890182231565895846360287426917259994969446717864284416,
    3197255950553491223235518928665427162364585081227779986956549460766614162125596021649465569540106333565946225482735587793711097004211902401237925888,
    211542894181575844286937260014983686593019143667015075741321512383370282196391842882250952587897609835378133894786905250052067797481016130081808915501440,
    52454166489238271481186887447504016520915507043189097825239912737901978836605472660323659909182316620750502533761077580975432389984969928323635632668672,
    8594406532650896369012903854883102452625286158994252642956507794922672801180603848687659468644494683535490242172156972282237956865709122950128555801191059712,
    9439253908626023299647041197881060432269426263053826496377097072224458698174211258121749133808365552009375383671265536351359952545589985791757298630962561024,
    57444681603463729215115504389779692359151465169392425549863213224733799689347506950226437652392599213861251376659105379158844832740592891385823760106218986672384,
    14065112567787335159197520179961828038072791046692732451182065606818945161790712407176868790095594324988303173769301026136100450705934356530307562068487482785792,
    930375489420008693805664981206902570197722725508029225877492353827585437697925807790507860636413471897259268727482698633050742597117870473208169026077216531898765952,
    230414681808913279475365552938327615984318316455571693973309830333487657476824080878778658750403395854624251183043183379166620483783590286304677339854244620319850496,
    22673264085530977926477381585422448030848860620887192651654356031229565888603272820541615553273692399671229142570558381494476305989463906292706362369524206566821528474496,
    86802748195658521148212793302922937290023951306706933134381844797280119962242553793895417612852198531225554578926760516412797373686899344672647039712986557974733046366208,
    124148386324056884756451233795907197061453192780009765601883885060724469113432445900008940149203393095382670551805070025488727340436808658903013672975601023513352224133615488,
    432839525616943392313372858324603322748408629902440182047370887063049193124815522356202954434989689851526206546023046912442886647944238655034863647918440925275508782521565184,
    10193971321635005820185303296012445621942633564331050666556996211463684433535057910565331550689840180277198935347214612178541993376696722721880184911373433820346653457209564337152,
    11143780401372796507149797376723725002648222436862850977321242235297337299828763787187183263806229716557844142903179221274588926566138109934264386534064817552627947517922888384512,
    66651649475472512462573107150911416000220033471795916554533011552928008803334906106046143999837199777638343262688852439404441974031027891673574005183246376322453521106612756186338560,
    248971947260050578068090854908700134529336420773940470380038340056232538749563752131849881719992136225191184585717552674367421444933728957439539043466853491496526377576934351787474944]
  let cutoffFactorial : ℕ := 3451711455152411758135384489791370527907834853921808983026589424907584991703368373896601865079859228584721567384358539344859729812687618021052419151971359521862664643399447342157436133651837380499687270022661485740778472269183921986483260881457690523598010346209407114507104332808052077349456681317874418926489396378759356591661501119438520971499532805615016969520049131876411226860226663021660566528156450921163713906902429031092330784684282868970194441546817746377557175167465285813933125168777939968211267776723849114408286086465703672199720554570958860530748740741383942065393156567580733955661060562051661253574656000000000000000000000000000000000000000000000000000000000000000000000000000000000
  have hfact : cutoffFactorial = (334 : ℕ).factorial := by decide +kernel
  let primeTest (p : ℕ) : Bool :=
    if p ≤ 334 then decide p.Prime else decide (p.sqrt ≤ 334 ∧ Nat.gcd p cutoffFactorial = 1)
  have prime_of_test (p : ℕ) (h : primeTest p = true) : p.Prime := by
    unfold primeTest at h
    split at h
    · exact of_decide_eq_true h
    · rename_i hp
      obtain ⟨hs, hc⟩ := of_decide_eq_true h
      refine Nat.prime_def_le_sqrt.mpr ⟨by omega, ?_⟩
      intro d hd hds hdiv
      have hf : d ∣ cutoffFactorial := hfact.symm ▸ Nat.dvd_factorial (by omega) (hds.trans hs)
      have hh := Nat.dvd_gcd hdiv hf
      rw [hc] at hh
      have := Nat.le_of_dvd (by decide : 0 < 1) hh
      omega
  let readY (row col : ℕ) := row / 128 ^ col % 128
  let ok (row : ℕ) (a b : ℕ) : Bool :=
    if 0 < b ∧ max 2 (b - 1) ≤ a ∧ Nat.gcd a (b + 1) = 1 ∧ ¬(a = 29 ∧ b = 26) then
      let y := readY row b
      Bool.and (decide (0 < y ∧ y < a)) (primeTest ((a - y) ^ 2 + b * y ^ 2))
    else true
  have hall : rows.zipIdx.all (fun e => (List.range (e.2 + 2)).all (ok e.1 e.2)) = true := by
    decide +kernel
  have hlen : rows.length = 87 := by decide +kernel
  have hrow := List.forall_mem_zipIdx.mp (List.all_eq_true.mp hall) m (by omega)
  simp only [Nat.zero_add] at hrow
  have hbound : n < m + 2 := by omega
  have hw := List.all_eq_true.mp hrow n (List.mem_range.mpr hbound)
  have had : 0 < n ∧ max 2 (n - 1) ≤ m ∧ Nat.gcd m (n + 1) = 1 ∧ ¬(m = 29 ∧ n = 26) :=
    ⟨hn, hr, hg, hex⟩
  simp only [ok, if_pos had, Bool.and_eq_true, decide_eq_true_eq] at hw
  obtain ⟨⟨hypos, hylt⟩, hprime⟩ := hw
  exact ⟨_, _, by omega, hypos, Nat.sub_add_cancel hylt.le, prime_of_test _ hprime⟩

theorem block_lcm_prime_iff (S : Finset ℕ) (B : ℕ) (hB : 2 ≤ B)
    (hS : ∀ n ∈ S, B ≤ n ∧ n < 2*B) :
    (¬ S.lcm id ∣ (Nat.factorial (B-1))^2) ↔ ∃ p ∈ S, p.Prime := by
  constructor
  · intro h
    by_contra! hnp
    apply h
    apply Finset.lcm_dvd
    intro n hn
    obtain ⟨hlo,hhi⟩ := hS n hn
    obtain ⟨a,b,ha,hb,hab⟩ := (Nat.not_prime_iff_exists_mul_eq (hB.trans hlo)).mp (hnp n hn)
    have ha2 : 2 ≤ a := by
      by_contra! hh
      interval_cases a <;> simp_all
    have hb2 : 2 ≤ b := by
      by_contra! hh
      interval_cases b <;> simp_all
    have h1 := Nat.mul_le_mul_left a hb2
    have h2 := Nat.mul_le_mul_right b ha2
    change n ∣ (Nat.factorial (B-1))^2
    rw [← hab, pow_two]
    exact Nat.mul_dvd_mul (Nat.dvd_factorial (by omega) (by omega))
      (Nat.dvd_factorial (by omega) (by omega))
  · rintro ⟨p,hp,hprime⟩ h
    have hd : p ∣ (Nat.factorial (B-1))^2 := (Finset.lcm_dvd_iff.mp h) p hp
    have hle := hprime.dvd_factorial.mp (hprime.dvd_of_dvd_pow hd)
    have := (hS p hp).1
    omega

theorem prime_from_window (m n k : ℕ) (Y : Finset ℕ)
    (h : let B := 2 ^ (k+1)
         let V := Y.image (fun y ↦ (m-y)^2 + n*y^2)
         let S := V.filter (fun z ↦ B ≤ z ∧ z < 2*B)
         ¬ S.lcm id ∣ (Nat.factorial (B-1))^2) :
    ∃ y ∈ Y, ((m-y)^2 + n*y^2).Prime := by
  let B : ℕ := 2^(k+1)
  let V := Y.image (fun y ↦ (m-y)^2+n*y^2)
  let S := V.filter (fun z ↦ B ≤ z ∧ z < 2*B)
  have hB : 2 ≤ B := by
    dsimp [B]
    exact Nat.le_pow (by omega)
  have bounds : ∀ z ∈ S, B ≤ z ∧ z < 2*B := fun _ hz => (Finset.mem_filter.mp hz).2
  obtain ⟨p,hp,hprime⟩ := (block_lcm_prime_iff S B hB bounds).mp h
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hp).1
  exact ⟨y,hy,hprime⟩

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a231883.main := by
  intro hgen hlo hhi
  have lower (m : ℕ) (hm : 86 < m) : ∃ y, 0 < y ∧ y ≤ m / 2 ∧ P m (m-y) y := by
    obtain ⟨k,hk⟩ := hlo m hm
    obtain ⟨y,hy,hp⟩ := prime_from_window m (m-2) k (Finset.Icc 1 (m/2)) hk
    obtain ⟨hy1,hy2⟩ := Finset.mem_Icc.mp hy
    exact ⟨y,by omega, hy2, by exact ⟨by omega,by omega,by omega,hp⟩⟩
  constructor
  · intro m hm
    by_cases hsmall : m ≤ 86
    · exact diagonal_small m hsmall hm
    have hlarge : 86 < m := by omega
    obtain ⟨y,hy,hyl,hrep⟩ := lower m hlarge
    obtain ⟨k,hk⟩ := hhi m hlarge
    obtain ⟨z,hz,hp⟩ := prime_from_window m (m-2) k (Finset.Ioo (m/2) m) hk
    obtain ⟨hz1,hz2⟩ := Finset.mem_Ioo.mp hz
    have hzrep : P m (m-z) z := ⟨by omega,by omega,by omega,hp⟩
    exact diagonal_from_pair hrep hzrep (by omega)
  · intro m n hm hn hr hg hex
    by_cases hsmall : m ≤ 86
    · exact general_to_86 m n hsmall hn hr hg hex
    have hlarge : 86 < m := by omega
    by_cases hdiag : n+2=m
    · obtain ⟨y,_,_,hrep⟩ := lower m hlarge
      have hn' : n=m-2 := by omega
      subst n
      exact ⟨m-y,y,hrep⟩
    · obtain ⟨k,hk⟩ := hgen m n hlarge hn hr hg hdiag
      obtain ⟨y,hy,hp⟩ := prime_from_window m n k (Finset.Ico 1 m) hk
      obtain ⟨hy1,hy2⟩ := Finset.mem_Ico.mp hy
      exact ⟨m-y,y,by omega,by omega,by omega,hp⟩

end OMA.R_oeis_a231883_R1
