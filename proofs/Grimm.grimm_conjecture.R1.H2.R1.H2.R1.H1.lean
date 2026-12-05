import OMAReductions.R_Grimm_grimm_conjecture_R1_H2_R1_H2_R1

/-!
Finite matching certificate for composite runs of length 14 through 25
containing a divisor of lcm(1,...,24).

Each divisor d has a window from d−24 to d+24, restricted at a prime
boundary when needed. A nonzero five-bit label assigns a small prime to a
position. The inverse position table certifies that these primes are distinct.
A zero label certifies that the number does not divide the 35th power of
the primorial of 23. The checked size bound then supplies a prime at least
25, which cannot divide two numbers in a run of length 25.
The bounded prime exponents of d index the certificate blocks.
-/
namespace GrimmFinite25


/-- A number in the certificate's size range with no prime factor above 24
divides the 35th power of the product of all primes below 25. -/
theorem exists_large_prime {x : ℕ} (hx : 2 ≤ x) (hxU : x < 2 ^ 35)
    (hnd : ¬ x ∣ 223092870 ^ 35) : ∃ p : ℕ, p.Prime ∧ 25 ≤ p ∧ p ∣ x := by
  have hsmall : ∀ p : Fin 25, (p : ℕ).Prime → (p : ℕ) ∣ 223092870 := by decide
  have hx0 : x ≠ 0 := by omega
  have hprod : (223092870 : ℕ) ^ 35 ≠ 0 := pow_ne_zero _ (by decide)
  by_contra hnone
  apply hnd
  apply (Nat.factorization_le_iff_dvd hx0 hprod).mp
  intro p
  by_cases hp : p ∈ x.primeFactors
  · obtain ⟨hprime, hdiv, _⟩ := Nat.mem_primeFactors.mp hp
    have hp25 : p < 25 := by
      by_contra! h
      exact hnone ⟨p, hprime, h, hdiv⟩
    have hpow : p ^ x.factorization p ≤ x :=
      Nat.le_of_dvd (by omega) (Nat.ordProj_dvd x p)
    have hexp : x.factorization p ≤ 35 := by
      by_contra! h
      have hlow := (Nat.pow_le_pow_left hprime.two_le 35).trans
        (Nat.pow_le_pow_right hprime.pos (le_of_lt h))
      exact (not_le_of_gt hxU) (hlow.trans hpow)
    have hbase : p ∣ 223092870 := hsmall ⟨p, hp25⟩ hprime
    exact hexp.trans ((hprime.pow_dvd_iff_le_factorization hprod).mp
      (pow_dvd_pow_of_dvd hbase 35))
  · rw [← Nat.support_factorization, Finsupp.mem_support_iff, not_not] at hp
    simp [hp]



structure Band where
  left : ℕ
  right : ℕ
  labels : ℕ
  positions : ℕ

def low (d : ℕ) (b : Band) := max 2 (max (b.left + 1) (d - 24))
def high (d : ℕ) (b : Band) := if b.right = 0 then d + 24 else min (b.right - 1) (d + 24)
def code (b : Band) (j : ℕ) := b.labels / 32 ^ j % 32
def position (b : Band) (p : ℕ) := b.positions / 64 ^ p % 64
noncomputable def large (x : ℕ) : ℕ := by
  classical
  exact if h : ∃ p : ℕ, p.Prime ∧ 25 ≤ p ∧ p ∣ x then Classical.choose h else 0
noncomputable def marker (b : Band) (j x : ℕ) := if code b j = 0 then large x else code b j

def Local (b : Band) (j x : ℕ) : Prop :=
  if code b j = 0 then 2 ≤ x ∧ x < 2^35 ∧ 223092870^35 % x ≠ 0
  else (code b j).Prime ∧ code b j < 25 ∧ code b j ∣ x ∧ position b (code b j) = j + 1

def checkLocal (b : Band) (j x : ℕ) : Bool :=
  let p := code b j
  if p = 0 then decide (2 ≤ x) && decide (x < 2^35) && !(223092870^35 % x == 0)
  else decide p.Prime && decide (p < 25) && (x % p == 0) && (position b p == j+1)

theorem local_sound {b : Band} {j x : ℕ} (h : checkLocal b j x = true) : Local b j x := by
  unfold checkLocal at h
  dsimp only at h
  unfold Local
  by_cases e : code b j = 0
  · simpa [e, and_assoc] using h
  · simpa [e, and_assoc, Nat.dvd_iff_mod_eq_zero] using h

def scan (b : Band) (lo : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | len+1, j => checkLocal b j (lo+j) && scan b lo len (j+1)

theorem scan_sound {b : Band} {lo : ℕ} (len j : ℕ)
    (h : scan b lo len j = true) (i : ℕ) (hlo : j ≤ i) (hhi : i < j+len) :
    Local b i (lo+i) := by
  induction len generalizing j with
  | zero => omega
  | succ m ih =>
    simp only [scan, Bool.and_eq_true] at h
    by_cases e : i = j
    · simpa [e] using local_sound h.1
    · exact ih (j+1) h.2 (by omega) (by omega)

def Valid (d : ℕ) (b : Band) : Prop :=
  d = 1 ∨ (d ≤ 2500 ∧ d.Prime) ∨
  (b.left = 0 ∨ (b.left < d ∧ b.left.Prime)) ∧
  (b.right = 0 ∨ (d < b.right ∧ b.right.Prime)) ∧
  scan b (low d b) (high d b + 1 - low d b) 0 = true

instance (d : ℕ) (b : Band) : Decidable (Valid d b) := by
  unfold Valid
  infer_instance

theorem marker_spec {b : Band} {j x : ℕ} (h : Local b j x) :
    (marker b j x).Prime ∧ marker b j x ∣ x ∧
    (marker b j x < 25 → position b (marker b j x) = j+1) := by
  unfold Local at h
  unfold marker
  split at h <;> rename_i hmode
  · rw [if_pos hmode]
    obtain ⟨hx, hc, hm⟩ := h
    have he := exists_large_prime hx hc (fun hdiv => hm (Nat.mod_eq_zero_of_dvd hdiv))
    have hs := Classical.choose_spec he
    simp only [large, dif_pos he]
    exact ⟨hs.1, hs.2.2, fun hlt => (not_lt_of_ge hs.2.1 hlt).elim⟩
  · rw [if_neg hmode]
    exact ⟨h.1, h.2.2.1, fun _ => h.2.2.2⟩

theorem solve_band {d : ℕ} {b : Band} (hb : Valid d b) (n k : ℕ)
    (_hn : 1 ≤ n) (hk : 14 ≤ k) (hk' : k ≤ 25) (hnd : n ≤ d) (hdn : d < n+k)
    (hc : ∀ i : Fin k, 2 ≤ n + (i : ℕ) ∧ ¬ (n + (i : ℕ)).Prime) :
    ∃ ps : Fin k ↪ ℕ, ∀ i : Fin k, (ps i).Prime ∧ ps i ∣ n + i := by
  have interval (x : ℕ) (hx : n ≤ x) (hy : x < n+k) : 2 ≤ x ∧ ¬x.Prime := by
    have h := hc ⟨x-n, by omega⟩
    simpa [Nat.add_sub_of_le hx] using h
  have hge := (interval n (by omega) (by omega)).1
  rcases hb with rfl | ⟨_, hp⟩ | ⟨hleft, hright, hall⟩
  · omega
  · exact ((interval d hnd hdn).2 hp).elim
  have hl : b.left < n := by
    rcases hleft with hz | ⟨hld, hp⟩
    · omega
    · by_contra! hle
      exact (interval b.left hle (by omega)).2 hp
  have hr : b.right = 0 ∨ n+k ≤ b.right := by
    rcases hright with h | ⟨hdr, hp⟩
    · exact Or.inl h
    · right
      by_contra! hlt
      exact (interval b.right (by omega) hlt).2 hp
  have bounds (i : Fin k) : low d b ≤ n+(i:ℕ) ∧ n+(i:ℕ) ≤ high d b := by
    have hi := i.isLt
    unfold low high
    split <;> omega
  let idx (i : Fin k) : Fin (high d b + 1 - low d b) :=
    ⟨n+(i:ℕ)-low d b, by have := bounds i; omega⟩
  let f (i : Fin k) := marker b (idx i) (n+(i:ℕ))
  have spec (i : Fin k) : (f i).Prime ∧ f i ∣ n+i ∧ (f i < 25 → position b (f i) = (idx i:ℕ)+1) := by
    have := scan_sound _ 0 hall (idx i) (Nat.zero_le _) (by simpa using (idx i).isLt)
    have he : low d b + (idx i:ℕ) = n+i := by dsimp [idx]; have := bounds i; omega
    rw [he] at this
    exact marker_spec this
  have increasing {i j : Fin k} (hij : i < j) (heq : f i = f j) : False := by
    have hi := spec i
    have hj := spec j
    by_cases h : f i < 25
    · have eqidx : (idx i:ℕ) + 1 = (idx j:ℕ) + 1 := calc
        _ = position b (f i) := (hi.2.2 h).symm
        _ = position b (f j) := congrArg (position b) heq
        _ = _ := hj.2.2 (heq ▸ h)
      have bi := bounds i
      have bj := bounds j
      dsimp [idx] at eqidx
      change i.val < j.val at hij
      omega
    · have hd := Nat.dvd_sub (heq ▸ hj.2.1 : f i ∣ n+j) hi.2.1
      have hpos : 0 < (n+(j:ℕ)) - (n+(i:ℕ)) := by change i.val < j.val at hij; omega
      have := Nat.le_of_dvd hpos hd
      have := j.isLt
      omega
  refine ⟨⟨f, fun {i j} eq => ?_⟩, fun i => ⟨(spec i).1, (spec i).2.1⟩⟩
  rcases lt_trichotomy i j with lt | same | gt
  · exact (increasing lt eq).elim
  · exact same
  · exact (increasing gt eq.symm).elim


theorem both {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ j, P j := by
  intro j
  fin_cases j <;> assumption

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem checked0 : ∀ (e f g h i : Fin 2), ∃ b, Valid (2 ^ 0 * 3 ^ 0 * 5 ^ 0 * 7 ^ 0 * 11 ^ (e:ℕ) * 13 ^ (f:ℕ) * 17 ^ (g:ℕ) * 19 ^ (h:ℕ) * 23 ^ (i:ℕ)) b := by
  apply both <;> apply both <;> apply both <;> apply both <;> apply both
  · exact ⟨⟨0,0,0,0⟩, show Valid 1 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,0,0⟩, show Valid 23 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,0,0⟩, show Valid 19 _ from by decide +kernel⟩
  · exact ⟨⟨433,439,622592,83076749736557242056487941267521536⟩, show Valid 437 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,0,0⟩, show Valid 17 _ from by decide +kernel⟩
  · exact ⟨⟨389,397,3221233186,10141204801825835225167767015424⟩, show Valid 391 _ from by decide +kernel⟩
  · exact ⟨⟨317,331,2305843459689288704,30423616823329144887172682010624⟩, show Valid 323 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,165642280915994370848588085798933358800100130578155405979805486535410400,696898287580847033198175319604903047880704⟩, show Valid 7429 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,0,0⟩, show Valid 13 _ from by decide +kernel⟩
  · exact ⟨⟨293,307,2327235111101497351,228461061777346099532673359648968704⟩, show Valid 299 _ from by decide +kernel⟩
  · exact ⟨⟨241,251,2199459627115,1813462516398242895794176⟩, show Valid 247 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,105312291668557186697918027700950396264099001858979067480212766720,7555786372591432345763840⟩, show Valid 5681 _ from by decide +kernel⟩
  · exact ⟨⟨211,223,459595863556096,3022314549036572938113024⟩, show Valid 221 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,11795079511550755630544663551244792108470289131941127629974429237600,126765071507765800639162141024256⟩, show Valid 5083 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,147119571923125330504751870281868203841244300950512861184,7555786372644215352565760⟩, show Valid 4199 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,110427941548649020598956093796432424519181688758632532632092171325931520,7555786372591432343683072⟩, show Valid 96577 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,0,0⟩, show Valid 11 _ from by decide +kernel⟩
  · exact ⟨⟨251,257,2195815,147573956987723993088⟩, show Valid 253 _ from by decide +kernel⟩
  · exact ⟨⟨199,211,2653911834951685,2787593149816327895412785747976910288498688⟩, show Valid 209 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,110427941548649020598956093796432421860725974680797717888000296122057120,606307584302665801859072⟩, show Valid 4807 _ from by decide +kernel⟩
  · exact ⟨⟨181,191,2302471592967,1045347431181122959759929515892559023476736⟩, show Valid 187 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,263280729171728200144359482411563477163060943311018231379756318720,1844674565747876356096⟩, show Valid 4301 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,8627183036332240093664164635181173382959814654923538972335463475445760,126765062443330910587165968080896⟩, show Valid 3553 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,14621507953634074601941877663083790336,1844674407370955161600⟩, show Valid 81719 _ from by decide +kernel⟩
  · exact ⟨⟨139,149,240521674754,295147940363726229504⟩, show Valid 143 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,1269921327809463736983776049963090754178364685280151797983653827016928256,16725558898897967363707796438006587989311488⟩, show Valid 3289 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,29645410104796927770079341897683497244860839834168333130367355591680,914072424213799366046901243205541888⟩, show Valid 2717 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,93536104789192408272989463368444055138941301424128,1844674407370957660160⟩, show Valid 62491 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,368695864874782728820347783292414624779468405477757765338955513856,539998873295178892757624718134517760⟩, show Valid 2431 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,1049065444712165695690082891066107883394076517403973432113557639939489888,996920996838688749352262666166001664⟩, show Valid 55913 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,1000466770851389054601525381063138011672334375231134605774275215360,913844247102131507295774724899618816⟩, show Valid 46189 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,14621507953634074601941877663083790336,1844674407370955161600⟩, show Valid 1062347 _ from by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem checked1 : ∀ (e f g h i : Fin 2), ∃ b, Valid (2 ^ 0 * 3 ^ 0 * 5 ^ 0 * 7 ^ 1 * 11 ^ (e:ℕ) * 13 ^ (f:ℕ) * 17 ^ (g:ℕ) * 19 ^ (h:ℕ) * 23 ^ (i:ℕ)) b := by
  apply both <;> apply both <;> apply both <;> apply both <;> apply both
  · exact ⟨⟨0,0,0,0⟩, show Valid 7 _ from by decide +kernel⟩
  · exact ⟨⟨157,163,2331648,17595407290368⟩, show Valid 161 _ from by decide +kernel⟩
  · exact ⟨⟨131,137,17924322,25353012004564588038730158182400⟩, show Valid 133 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,108840253439600972024221406942208197741861999424064903127721335325024,913976082766971397692414816717299712⟩, show Valid 3059 _ from by decide +kernel⟩
  · exact ⟨⟨113,127,2485987375722169075,696898308223269408521817825593635660156928⟩, show Valid 119 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,165641913197148366413755555085837328727059010696787625204355709621239808,8711229091849488386358146008390596368080896⟩, show Valid 2737 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,105329988387624675917364954924392155810297920221911993277630021632,6272085106356988443037038965491343705161728⟩, show Valid 2261 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,102844034832575377634685583214633201151868618632987636035223552,109974786842624⟩, show Valid 52003 _ from by decide +kernel⟩
  · exact ⟨⟨89,97,3389021410,1045347431181122959759486794039194482905088⟩, show Valid 91 _ from by decide +kernel⟩
  · exact ⟨⟨2089,2099,229378,17592186048512⟩, show Valid 2093 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,270599933442357691220301130358545330492813532393592726068429603209216,7317432932264225900030129524115100256985088⟩, show Valid 1729 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,98079714615416886944238805708114198861925953241712951392,109951163457536⟩, show Valid 39767 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,377440436046607611456796426989327006700278518348903179150229365587968,14634864389652472643764183570140893940441088⟩, show Valid 1547 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,9304595970571782362890072080200499200,109951165997056⟩, show Valid 35581 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,16462445786747632956674664180429367027742677701492736,2582544280270502232064⟩, show Valid 29393 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,9304595970494411110326649421962412032,109951162777600⟩, show Valid 676039 _ from by decide +kernel⟩
  · exact ⟨⟨73,79,2346080,62307562302417931542383548137230336⟩, show Valid 77 _ from by decide +kernel⟩
  · exact ⟨⟨1759,1777,252203778159149061,52777633222656⟩, show Valid 1771 _ from by decide +kernel⟩
  · exact ⟨⟨1459,1471,2251799813914624,17592186089472⟩, show Valid 1463 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,95780971304118062951992659691305434302820617098887168,109951162925056⟩, show Valid 33649 _ from by decide +kernel⟩
  · exact ⟨⟨1307,1319,98528,8796094070784⟩, show Valid 1309 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,9304595970494411184113625716800618496,109951162834944⟩, show Valid 30107 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,9304595970494411110326649421962412032,109951162777600⟩, show Valid 24871 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,9304595970494411110326649421962412032,109951162777600⟩, show Valid 572033 _ from by decide +kernel⟩
  · exact ⟨⟨997,1009,2251799813919744,17595407314944⟩, show Valid 1001 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,102844034832575377634685583214430377055832101928748163421700256,109953310433280⟩, show Valid 23023 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,107839786668602559178668060348087827290519072101383297038278828490752,109957609086976⟩, show Valid 19019 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,9304595970494411110326649421962412032,109951162777600⟩, show Valid 437437 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,91343852342486028358340770033777342723028680704,109959757561856⟩, show Valid 17017 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,9304595970494411110326649421962412032,109951162777600⟩, show Valid 391391 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,9304595970494411110326649421962412032,109951162777600⟩, show Valid 323323 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,9304595970494411110326649421962412032,109951162777600⟩, show Valid 7436429 _ from by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem checked2 : ∀ (e f g h i : Fin 2), ∃ b, Valid (2 ^ 0 * 3 ^ 0 * 5 ^ 1 * 7 ^ 0 * 11 ^ (e:ℕ) * 13 ^ (f:ℕ) * 17 ^ (g:ℕ) * 19 ^ (h:ℕ) * 23 ^ (i:ℕ)) b := by
  apply both <;> apply both <;> apply both <;> apply both <;> apply both
  · exact ⟨⟨0,0,0,0⟩, show Valid 5 _ from by decide +kernel⟩
  · exact ⟨⟨113,127,2485987375722169075,696898308223269408521817825593635660156928⟩, show Valid 115 _ from by decide +kernel⟩
  · exact ⟨⟨89,97,3389021410,1045347431181122959759486794039194482905088⟩, show Valid 95 _ from by decide +kernel⟩
  · exact ⟨⟨2179,2203,6338755914282106693323912642560,124615124610276029272997765738156032⟩, show Valid 2185 _ from by decide +kernel⟩
  · exact ⟨⟨83,89,11534498,368934881476338520064⟩, show Valid 85 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,700958613345916634661342704472949823083347889228100165423676637840096,696898287494646806283384184426128580624384⟩, show Valid 1955 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,110427942422823316695302313621228233990598742998800970389109024011321344,6968983393983470896631110522718056965931008⟩, show Valid 1615 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,6646139978924579364519035370124345344,26844889088⟩, show Valid 37145 _ from by decide +kernel⟩
  · exact ⟨⟨61,67,3311840,8800389312512⟩, show Valid 65 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,110427941908603142512969915740840108288938050133211032252876456481260256,696898287585917643153620231196523514494976⟩, show Valid 1495 _ from by decide +kernel⟩
  · exact ⟨⟨1231,1237,163842,4294971392⟩, show Valid 1235 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,105312291668557186697918027690316572297819674765176232946769592320,26846871552⟩, show Valid 28405 _ from by decide +kernel⟩
  · exact ⟨⟨1103,1109,162,2147487744⟩, show Valid 1105 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,565642191579164576990770663150229294240557332594915972971757664,3099053004410048823296⟩, show Valid 25415 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,89202987440262471490722237609628747526307840,26845241344⟩, show Valid 20995 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,6646139978924579364519035301401722880,26843545600⟩, show Valid 482885 _ from by decide +kernel⟩
  · exact ⟨⟨53,59,105634,13196288069632⟩, show Valid 55 _ from by decide +kernel⟩
  · exact ⟨⟨1259,1277,121600936933893532024834,65977144315904⟩, show Valid 1265 _ from by decide +kernel⟩
  · exact ⟨⟨1039,1049,167772162,6442455040⟩, show Valid 1045 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,5176309760092922840576066896707775735478310653707228222383489407778816,26855923712⟩, show Valid 24035 _ from by decide +kernel⟩
  · exact ⟨⟨929,937,2315256032,8802535501824⟩, show Valid 935 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,110427941548649020598956093796432414009972847084141412486367600883793920,26850033664⟩, show Valid 21505 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,12078161419175155185197520677012484858361738520972941539680973107494912,206735031058432⟩, show Valid 17765 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,6646139978924579364519035301468831744,26843570176⟩, show Valid 408595 _ from by decide +kernel⟩
  · exact ⟨⟨709,719,169869312,6442471424⟩, show Valid 715 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,157968437503362575389049690827212470247850141247211643756118802496,2656331146641030520832⟩, show Valid 16445 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,165641912323224614967849607925202057057262875622807973483556805902598144,1844674407413917442048⟩, show Valid 13585 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,6646139978924579364519035301401722880,26843545600⟩, show Valid 312455 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,672765542440972637143504648656516830892450949953549762560,12892618940976139539364447836408581881151488⟩, show Valid 12155 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,6646139978924579364591092895439650816,26843594752⟩, show Valid 279565 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,6646139978924579364519035301401722880,26843545600⟩, show Valid 230945 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,6646139978924579364519035301401722880,26843545600⟩, show Valid 5311735 _ from by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem checked3 : ∀ (e f g h i : Fin 2), ∃ b, Valid (2 ^ 0 * 3 ^ 0 * 5 ^ 1 * 7 ^ 1 * 11 ^ (e:ℕ) * 13 ^ (f:ℕ) * 17 ^ (g:ℕ) * 19 ^ (h:ℕ) * 23 ^ (i:ℕ)) b := by
  apply both <;> apply both <;> apply both <;> apply both <;> apply both
  · exact ⟨⟨31,37,3327330,15211807202886326770554411159552⟩, show Valid 35 _ from by decide +kernel⟩
  · exact ⟨⟨797,809,240518173698,35187593318400⟩, show Valid 805 _ from by decide +kernel⟩
  · exact ⟨⟨661,673,2251799813849184,4295536640⟩, show Valid 665 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,10984928036926780539700071753085023007295414660960257835008,171550662320128⟩, show Valid 15295 _ from by decide +kernel⟩
  · exact ⟨⟨593,599,2097315,2147766272⟩, show Valid 595 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,18119362119946189455239649879899688669282400,8764712192206088360771584⟩, show Valid 13685 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,4707826301540010572883488207384674391441285618649494716416,26853793792⟩, show Valid 11305 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,6646139978924579364519105670145900544,26843586560⟩, show Valid 260015 _ from by decide +kernel⟩
  · exact ⟨⟨449,457,2315255811,6442741760⟩, show Valid 455 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,110427941548649020598956413499915580020371079535362706088933266810732544,737869903712714162176⟩, show Valid 10465 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,1000466770851293273630221263001515247087656148183999929810903334912,913844247102129662621384972973719552⟩, show Valid 8645 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,6646139978924579364519035301401722880,26843545600⟩, show Valid 198835 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,102844034833089826211026058383182082663173366895431693134462976,3629286216037938871574528⟩, show Valid 7735 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,6646139978924579364519035301401722880,26843545600⟩, show Valid 177905 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,6646139978924579364519035301401722880,26843545600⟩, show Valid 146965 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,6646139978924579364519035301401722880,26843545600⟩, show Valid 3380195 _ from by decide +kernel⟩
  · exact ⟨⟨383,389,162,2147487744⟩, show Valid 385 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,6646139978924579364519105670145900640,26844110848⟩, show Valid 8855 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,6646139978924579364519035301468834816,26844356608⟩, show Valid 7315 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,6646139978924579364519035301401722880,26843545600⟩, show Valid 168245 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,4820814140259950553612451704254712375787538964695109309825024,40564819208336358626010992082944⟩, show Valid 6545 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,6646139979001950616974371568582918144,26843619328⟩, show Valid 150535 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,6646139978924579364519035301401722880,26843545600⟩, show Valid 124355 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,6646139978924579364519035301401722880,26843545600⟩, show Valid 2860165 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,95780971304118062951992857877768599115043362977087488,3626777458953860166598656⟩, show Valid 5005 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,6646139978924579364519035301401722880,26843545600⟩, show Valid 115115 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,6646139978924579364519035301401722880,26843545600⟩, show Valid 95095 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,6646139978924579364519035301401722880,26843545600⟩, show Valid 2187185 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,6646139978924579364519035301401722880,26843545600⟩, show Valid 85085 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,6646139978924579364519035301401722880,26843545600⟩, show Valid 1956955 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,6646139978924579364519035301401722880,26843545600⟩, show Valid 1616615 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,6646139978924579364519035301401722880,26843545600⟩, show Valid 37182145 _ from by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem checked4 : ∀ (e f g h i : Fin 2), ∃ b, Valid (2 ^ 0 * 3 ^ 1 * 5 ^ 0 * 7 ^ 0 * 11 ^ (e:ℕ) * 13 ^ (f:ℕ) * 17 ^ (g:ℕ) * 19 ^ (h:ℕ) * 23 ^ (i:ℕ)) b := by
  apply both <;> apply both <;> apply both <;> apply both <;> apply both
  · exact ⟨⟨0,0,0,0⟩, show Valid 3 _ from by decide +kernel⟩
  · exact ⟨⟨67,71,2161,5070602400912917605986813358080⟩, show Valid 69 _ from by decide +kernel⟩
  · exact ⟨⟨53,59,105634,13196288069632⟩, show Valid 57 _ from by decide +kernel⟩
  · exact ⟨⟨1307,1319,98528,8796094070784⟩, show Valid 1311 _ from by decide +kernel⟩
  · exact ⟨⟨47,53,2659555,20282409603651670432746565816320⟩, show Valid 51 _ from by decide +kernel⟩
  · exact ⟨⟨1171,1181,2097248,544768⟩, show Valid 1173 _ from by decide +kernel⟩
  · exact ⟨⟨967,971,98,528384⟩, show Valid 969 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,107839786668602559188898571809398830805961726266800747090709844066656,147574097739176665088⟩, show Valid 22287 _ from by decide +kernel⟩
  · exact ⟨⟨37,41,2163,20769187434139310514121985317416960⟩, show Valid 39 _ from by decide +kernel⟩
  · exact ⟨⟨887,907,2305956258911715328,295147944761774100480⟩, show Valid 897 _ from by decide +kernel⟩
  · exact ⟨⟨739,743,96,524288⟩, show Valid 741 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3987683987354747618711421180908142592,6578176⟩, show Valid 17043 _ from by decide +kernel⟩
  · exact ⟨⟨661,673,2251799813849184,4295536640⟩, show Valid 663 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3987765116993162225393117210364346368,35184378732544⟩, show Valid 15249 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,87116273615747601394243007240480711770112,885443715538065145856⟩, show Valid 12597 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3987683987354747618711421180841033728,6553600⟩, show Valid 289731 _ from by decide +kernel⟩
  · exact ⟨⟨31,37,3327330,15211807202886326770554411159552⟩, show Valid 33 _ from by decide +kernel⟩
  · exact ⟨⟨757,761,2144,536576⟩, show Valid 759 _ from by decide +kernel⟩
  · exact ⟨⟨619,631,2252177941725920,696898287454081973173581491830626446520320⟩, show Valid 627 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,1000466770851293273630221262998856791016858153923928048465539668992,913844247102129662621380552383832064⟩, show Valid 14421 _ from by decide +kernel⟩
  · exact ⟨⟨557,563,100352,1060864⟩, show Valid 561 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,102844034832575377634685577897518393916168610313519922300321952,2154209280⟩, show Valid 12903 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3987683987354748032610241334766206976,1033017725302346113024⟩, show Valid 10659 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3987683987354747618711421180841033728,6553600⟩, show Valid 245157 _ from by decide +kernel⟩
  · exact ⟨⟨421,431,103079378944,4297064448⟩, show Valid 429 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,98079714615416886938921893724974535628565142032525295616,61572657864704⟩, show Valid 9867 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,93536104789181774449023184041460824679160523784192,6692864⟩, show Valid 8151 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3987683987354747618711421180841033728,6553600⟩, show Valid 187473 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,8627182933488204734293444827976964866050609857672127918981985494630400,1844674460197986590720⟩, show Valid 7293 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3987683987354747618711421180841033728,6553600⟩, show Valid 167739 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3987683987354747618711421180841033728,6553600⟩, show Valid 138567 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3987683987354747618711421180841033728,6553600⟩, show Valid 3187041 _ from by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem checked5 : ∀ (e f g h i : Fin 2), ∃ b, Valid (2 ^ 0 * 3 ^ 1 * 5 ^ 0 * 7 ^ 1 * 11 ^ (e:ℕ) * 13 ^ (f:ℕ) * 17 ^ (g:ℕ) * 19 ^ (h:ℕ) * 23 ^ (i:ℕ)) b := by
  apply both <;> apply both <;> apply both <;> apply both <;> apply both
  · exact ⟨⟨19,23,2149,1074278400⟩, show Valid 21 _ from by decide +kernel⟩
  · exact ⟨⟨479,487,2159116293,368934881475265851392⟩, show Valid 483 _ from by decide +kernel⟩
  · exact ⟨⟨397,401,2144,536576⟩, show Valid 399 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,276070433089226728561917073040320394559037860411234407845417880513413120,3246627005402938982400⟩, show Valid 9177 _ from by decide +kernel⟩
  · exact ⟨⟨353,359,98304,1048576⟩, show Valid 357 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,377439818982300536289915201988953931166816018239624667108548951506944,457048888611090753304040040637161472⟩, show Valid 8211 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,107840043778689640617112147062017284964552761532148510941918427054496,605791075398258965012480⟩, show Valid 6783 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3987683987354823176575147095164452864,6619136⟩, show Valid 156009 _ from by decide +kernel⟩
  · exact ⟨⟨271,277,2261105,5070602400912917605991108333568⟩, show Valid 273 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,161759680003443277198386883400277202159325250149166437952263391543840,10141212360416112981774668726272⟩, show Valid 6279 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,853931035299127126099008684845703675221551249018234511294464,4529838993269481526496822563103123653877760⟩, show Valid 5187 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3987683987354747618711421180841033728,6553600⟩, show Valid 119301 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,7846377169233350954798724462996937767746655727344999792659,20809752253346613854969921701953536⟩, show Valid 4641 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3987683987354747618711421180841099264,6569984⟩, show Valid 106743 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,107839786668602559178668060348082510378535932437781001345595282030592,6742016⟩, show Valid 88179 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3987683987354747618711421180841033728,6553600⟩, show Valid 2028117 _ from by decide +kernel⟩
  · exact ⟨⟨229,233,98,528384⟩, show Valid 231 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,526795433516501637546710148808123063077498166811132064,4838359609715084185698304⟩, show Valid 5313 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,107839786668603085974010812816774000504460753939204425792585596108800,2090695381591931782071336419384353798938624⟩, show Valid 4389 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3987683987354747618711421180841033728,6553600⟩, show Valid 100947 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,27117706165400921727655609169390169508785684480,643844810458318625937781564157231104⟩, show Valid 3927 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3987683987354747618711421180841033728,6553600⟩, show Valid 90321 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3987683987354747618711421180841033728,6553600⟩, show Valid 74613 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3987683987354747618711421180841033728,6553600⟩, show Valid 1716099 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,19087642240342652974624246681609902504821909701943488389954876781625344,70988437243026293213583928385536⟩, show Valid 3003 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3987683987354747618711421180841033728,6553600⟩, show Valid 69069 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3987683987354747618711421180841033728,6553600⟩, show Valid 57057 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3987683987354747618711421180841033728,6553600⟩, show Valid 1312311 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,377439253340108957125338211218278817114907376663186726156631384588288,202310146080768⟩, show Valid 51051 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3987683987354747618711421180841033728,6553600⟩, show Valid 1174173 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3987683987354747618711421180841033728,6553600⟩, show Valid 969969 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3987683987354747618711421180841033728,6553600⟩, show Valid 22309287 _ from by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem checked6 : ∀ (e f g h i : Fin 2), ∃ b, Valid (2 ^ 0 * 3 ^ 1 * 5 ^ 1 * 7 ^ 0 * 11 ^ (e:ℕ) * 13 ^ (f:ℕ) * 17 ^ (g:ℕ) * 19 ^ (h:ℕ) * 23 ^ (i:ℕ)) b := by
  apply both <;> apply both <;> apply both <;> apply both <;> apply both
  · exact ⟨⟨13,17,2151,4398047047680⟩, show Valid 15 _ from by decide +kernel⟩
  · exact ⟨⟨337,347,103316198413,302231454930048796086272⟩, show Valid 345 _ from by decide +kernel⟩
  · exact ⟨⟨283,293,573573280,30423614405477505635923025735680⟩, show Valid 285 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,110427941548649020598956098078175510612713260377442704747458790630457344,519229685853483058001051585412530176⟩, show Valid 6555 _ from by decide +kernel⟩
  · exact ⟨⟨251,257,2195815,147573956987723993088⟩, show Valid 255 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,1269921327809564170515761265551194062527915352466588128608358315382013952,16725558898897967356151788704539074533949440⟩, show Valid 5865 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,1001032563693314087497541099581857948543407186126730867462857818112,913971012162155584614657768395153408⟩, show Valid 4845 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3987683987354747618711421180841033728,6553600⟩, show Valid 111435 _ from by decide +kernel⟩
  · exact ⟨⟨193,197,2144,536576⟩, show Valid 195 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,1269921327809614387329644358997391861129233051343132371024291005475061760,16725558898897967356151788704574258913853440⟩, show Valid 4485 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,108840253439993290882683074489219547494829281516431401164573889265664,8014331219566189793621865280769931461713920⟩, show Valid 3705 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3987683987354747618711421180841033728,6553600⟩, show Valid 85215 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,874174933605511753840980371411404880174771356091500746957127680,212965312323137825944365670162432⟩, show Valid 3315 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3987683987354747618711491549585211392,6594560⟩, show Valid 76245 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,100433627766186892221376618455310017405256398532605393240064,6717440⟩, show Valid 62985 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3987683987354747618711421180841033728,6553600⟩, show Valid 1448655 _ from by decide +kernel⟩
  · exact ⟨⟨163,167,96,524288⟩, show Valid 165 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,343279001154182111728242724300439361932035538533771914240,221361096042500890624⟩, show Valid 3795 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,22969011842119096718737429038722811696451146749020841539590616673943552000,519320956711511192991497582436581376⟩, show Valid 3135 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,110427941548649020598956093796432411226901730909473803594021568421822464,6750208⟩, show Valid 72105 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,526795342172736411334297736254719318211159802861607936,1045347431181122959762143125234202207174656⟩, show Valid 2805 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3987765116993162225393116969846177792,6643712⟩, show Valid 64515 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,102844034832575377634685577897518393916168610313519922300321792,6725632⟩, show Valid 53295 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3987683987354747618711421180841033728,6553600⟩, show Valid 1225785 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,107839786919687155389477463550809148272586906451780474001644284018688,166178852485121705032249230754242560⟩, show Valid 2145 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3987683987354747618711421180841033728,6553600⟩, show Valid 49335 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,98079714615416886938921893724974535370310725000591580160,13194146242560⟩, show Valid 40755 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3987683987354747618711421180841033728,6553600⟩, show Valid 937365 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,251084069415467230553435564612294011391712929270110965727232,42956267520⟩, show Valid 36465 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3987683987354747618711421180841033728,6553600⟩, show Valid 838695 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3987683987354747618711421180841033728,6553600⟩, show Valid 692835 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3987683987354747618711421180841033728,6553600⟩, show Valid 15935205 _ from by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem checked7 : ∀ (e f g h i : Fin 2), ∃ b, Valid (2 ^ 0 * 3 ^ 1 * 5 ^ 1 * 7 ^ 1 * 11 ^ (e:ℕ) * 13 ^ (f:ℕ) * 17 ^ (g:ℕ) * 19 ^ (h:ℕ) * 23 ^ (i:ℕ)) b := by
  apply both <;> apply both <;> apply both <;> apply both <;> apply both
  · exact ⟨⟨103,107,98,528384⟩, show Valid 105 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,1004486928103518203042674791599301222737214206438796219679572384,8711229465689791597557537684366657841020928⟩, show Valid 2415 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,161759680002903838768093657381912255376428599826091966038989598621696,124615124610578998597774332250423296⟩, show Valid 1995 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,251084069415467230553435564612294011391712929199742221615104,42956242944⟩, show Valid 45885 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,32014936918325454265490119241633907453785005847036087711410163908608,3832941515737650451162722606598971943165952⟩, show Valid 1785 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,19922442031256555162646195340308767005755100137972039680,11182563831435319872626688⟩, show Valid 41055 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3987683987354747618711421180841033728,6553600⟩, show Valid 33915 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3987683987354747618711421180841033728,6553600⟩, show Valid 780045 _ from by decide +kernel⟩
  · exact ⟨⟨1361,1367,98304,1048576⟩, show Valid 1365 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,107839786668602559178668060348082510378535932437781001345595282030592,6742016⟩, show Valid 31395 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3987683987354747618719372848933109760,48378518216704⟩, show Valid 25935 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3987683987354747618711421180841033728,6553600⟩, show Valid 596505 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3987683987354747618711421180841099264,6569984⟩, show Valid 23205 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3987683987354747618711421180841033728,6553600⟩, show Valid 533715 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3987683987354747618711421180841033728,6553600⟩, show Valid 440895 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3987683987354747618711421180841033728,6553600⟩, show Valid 10140585 _ from by decide +kernel⟩
  · exact ⟨⟨1153,1163,2144,536576⟩, show Valid 1155 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,110427941548649020598956093796432411226901730909473803594021568421822464,6750208⟩, show Valid 26565 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,105312291668557187017621510853793129663305900175947442984887255040,140737495089152⟩, show Valid 21945 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3987683987354747618711421180841033728,6553600⟩, show Valid 504735 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,107840660842898636069377955175460743970991704516209619184897685979136,212965300838342539451446145245184⟩, show Valid 19635 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3987683987354747618711421180841099264,6569984⟩, show Valid 451605 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3987683987354747618711421180841033728,6553600⟩, show Valid 373065 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3987683987354747618711421180841033728,6553600⟩, show Valid 8580495 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,637518145000209765081060047281883368004106966377963945984,11484795286356569352347648⟩, show Valid 15015 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3987683987354747618711421180841033728,6553600⟩, show Valid 345345 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3987683987354747618711421180841033728,6553600⟩, show Valid 285285 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3987683987354747618711421180841033728,6553600⟩, show Valid 6561555 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3987683987354747618711421180841033728,6553600⟩, show Valid 255255 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3987683987354747618711421180841033728,6553600⟩, show Valid 5870865 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3987683987354747618711421180841033728,6553600⟩, show Valid 4849845 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3987683987354747618711421180841033728,6553600⟩, show Valid 111546435 _ from by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem checked8 : ∀ (e f g h i : Fin 2), ∃ b, Valid (2 ^ 0 * 3 ^ 2 * 5 ^ 0 * 7 ^ 0 * 11 ^ (e:ℕ) * 13 ^ (f:ℕ) * 17 ^ (g:ℕ) * 19 ^ (h:ℕ) * 23 ^ (i:ℕ)) b := by
  apply both <;> apply both <;> apply both <;> apply both <;> apply both
  · exact ⟨⟨7,11,5218,3221753856⟩, show Valid 9 _ from by decide +kernel⟩
  · exact ⟨⟨199,211,2653911834951685,2787593149816327895412785747976910288498688⟩, show Valid 207 _ from by decide +kernel⟩
  · exact ⟨⟨167,173,625059,83076749737161704966295255855149056⟩, show Valid 171 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,684529895845621713536467179969113141996445341806777842108140093504,519229685866780946868810566733668352⟩, show Valid 3933 _ from by decide +kernel⟩
  · exact ⟨⟨151,157,2104435,20769187434139310514135179456958464⟩, show Valid 153 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,110427942217135247011023424788651250391949456240561515993039251055837792,41665139940997083535880453110300672⟩, show Valid 3519 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,126703850913733005550402021278972887302751821564319508559900442624,5575186424374545463240191467511372661309440⟩, show Valid 2907 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,5300541299647444657307079200146783253749759937865522114278649882954694656,126765060022822940149670333562880⟩, show Valid 66861 _ from by decide +kernel⟩
  · exact ⟨⟨113,127,2485987375722169075,696898308223269408521817825593635660156928⟩, show Valid 117 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,637518238536321523268306034747600331126279041502798675968,8711228593176024676147701745426338384846848⟩, show Valid 2691 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,107840146622724473192489781747604487078916746569980827715022067073376,3484491437270409873420889926830059344027648⟩, show Valid 2223 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3987683987354747618711421180841033728,6553600⟩, show Valid 51129 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,98319167053667915921982104615375188535116485833137324032,3627958050600983038681088⟩, show Valid 1989 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,98079714615416886952214173682823807436144384474880147456,7555786372591432346263552⟩, show Valid 45747 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,93536104789181774449023184041460824679160523784192,6692864⟩, show Valid 37791 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3987683987354747618711421180841033728,6553600⟩, show Valid 869193 _ from by decide +kernel⟩
  · exact ⟨⟨97,101,2151,4398047047680⟩, show Valid 99 _ from by decide +kernel⟩
  · exact ⟨⟨2273,2281,2147582112,2148560896⟩, show Valid 2277 _ from by decide +kernel⟩
  · exact ⟨⟨1879,1889,96,524288⟩, show Valid 1881 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,89058275717589363484555073038783086592,6660096⟩, show Valid 43263 _ from by decide +kernel⟩
  · exact ⟨⟨1669,1693,6338253001251829723725587033088,221360928907066912768⟩, show Valid 1683 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,95780971304118057635080676551641942687592375977508864,6701056⟩, show Valid 38709 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,110427941548649020598956093796432411226901730909473803594021568421822464,6750208⟩, show Valid 31977 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,102844034832575377634685577897518393916168610313519922300321792,6725632⟩, show Valid 735471 _ from by decide +kernel⟩
  · exact ⟨⟨1283,1289,2195456,1069056⟩, show Valid 1287 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,110427941548649020598956093796432411226901730909473803594021568421822464,6750208⟩, show Valid 29601 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,105312291668557186697918027687658116306249843019260532435152011264,6733824⟩, show Valid 24453 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,98079714615416886938921893724974535370310725000591572992,6709248⟩, show Valid 562419 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,102844034833463970630182777505616538826901571562523566530363392,706152372760738402154554894282039296⟩, show Valid 21879 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3987683987354747618711421180841033728,6553600⟩, show Valid 503217 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3987683987354747618711421180841033728,6553600⟩, show Valid 415701 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3987683987354747618711421180841033728,6553600⟩, show Valid 9561123 _ from by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem checked9 : ∀ (e f g h i : Fin 2), ∃ b, Valid (2 ^ 0 * 3 ^ 2 * 5 ^ 0 * 7 ^ 1 * 11 ^ (e:ℕ) * 13 ^ (f:ℕ) * 17 ^ (g:ℕ) * 19 ^ (h:ℕ) * 23 ^ (i:ℕ)) b := by
  apply both <;> apply both <;> apply both <;> apply both <;> apply both
  · exact ⟨⟨61,67,3311840,8800389312512⟩, show Valid 63 _ from by decide +kernel⟩
  · exact ⟨⟨1447,1451,96,524288⟩, show Valid 1449 _ from by decide +kernel⟩
  · exact ⟨⟨1193,1201,2147595264,906694364710971882106880⟩, show Valid 1197 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,93536104789181774449023184041460824679160523784608,604462909807314594045952⟩, show Valid 27531 _ from by decide +kernel⟩
  · exact ⟨⟨1069,1087,700978534297358041184,290768624077950347197747376855494656⟩, show Valid 1071 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,91343852342486028358224826491889927021943324672,109951167102976⟩, show Valid 24633 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3987683987354747618711421627517698048,2417851639229258355982336⟩, show Valid 20349 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3987683987354747618711421180841033728,6553600⟩, show Valid 468027 _ from by decide +kernel⟩
  · exact ⟨⟨811,821,103081312256,2117632⟩, show Valid 819 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3987683987354747618711421180841099264,6569984⟩, show Valid 18837 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3987683987354823177043521456410984448,3626777458843887530737664⟩, show Valid 15561 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3987683987354747618711421180841033728,6553600⟩, show Valid 357903 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3987683987360792247809494326714564608,18260164608⟩, show Valid 13923 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3987683987354747618711421180841033728,6553600⟩, show Valid 320229 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3987683987354747618711421180841033728,6553600⟩, show Valid 264537 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3987683987354747618711421180841033728,6553600⟩, show Valid 6084351 _ from by decide +kernel⟩
  · exact ⟨⟨691,701,2199023255648,561152⟩, show Valid 693 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,107839786668602559178668060348082510378535932437781006975094816243712,11817902080⟩, show Valid 15939 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,100433627766186892221376618455310017405662226902227003375616,1033017668127741607936⟩, show Valid 13167 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,91343852337169116375085049663479109909336817664,6684672⟩, show Valid 302841 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,31264586589102914800944414472577344493150597979789320910220099584,6968983767615879399720264067447981603045376⟩, show Valid 11781 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3987683987354747618711421180841033728,6553600⟩, show Valid 270963 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3987683987354747618711421180841033728,6553600⟩, show Valid 223839 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3987683987354747618711421180841033728,6553600⟩, show Valid 5148297 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,8034690221295271081192980584403157423491348230990300773875712,45635421608216258594662833782784⟩, show Valid 9009 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3987683987354747618711421180841033728,6553600⟩, show Valid 207207 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3987683987354747618711421180841033728,6553600⟩, show Valid 171171 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3987683987354747618711421180841033728,6553600⟩, show Valid 3936933 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3987683987354747618711421180841033728,6553600⟩, show Valid 153153 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3987683987354747618711421180841033728,6553600⟩, show Valid 3522519 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3987683987354747618711421180841033728,6553600⟩, show Valid 2909907 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3987683987354747618711421180841033728,6553600⟩, show Valid 66927861 _ from by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem checked10 : ∀ (e f g h i : Fin 2), ∃ b, Valid (2 ^ 0 * 3 ^ 2 * 5 ^ 1 * 7 ^ 0 * 11 ^ (e:ℕ) * 13 ^ (f:ℕ) * 17 ^ (g:ℕ) * 19 ^ (h:ℕ) * 23 ^ (i:ℕ)) b := by
  apply both <;> apply both <;> apply both <;> apply both <;> apply both
  · exact ⟨⟨43,47,2155,73786976294838743040⟩, show Valid 45 _ from by decide +kernel⟩
  · exact ⟨⟨1033,1039,96,524288⟩, show Valid 1035 _ from by decide +kernel⟩
  · exact ⟨⟨853,857,96,524288⟩, show Valid 855 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,4936513671963618126464907554318191493872862519895990355093356544,60847228810955011271868608741376⟩, show Valid 19665 _ from by decide +kernel⟩
  · exact ⟨⟨761,769,2147581952,1077248⟩, show Valid 765 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,89202984781806479920890491802014627301163008,1813388729421943768735744⟩, show Valid 17595 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,11518531901248442295084784281889137522233898678146550593025474560,189116006572032⟩, show Valid 14535 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3987683987354747618711421180841033728,6553600⟩, show Valid 334305 _ from by decide +kernel⟩
  · exact ⟨⟨577,587,103079215106,2101248⟩, show Valid 585 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,11794976666878405003702923889755521324731004558068132859317030223872,197938939305984⟩, show Valid 13455 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,102844034832575377634685577897518402581748885311181846594191360,83562890436608⟩, show Valid 11115 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3987683987354747618711421180841033728,6553600⟩, show Valid 255645 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3987683987354823176575147095164452864,6619136⟩, show Valid 9945 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3987683987354747618711421180841033728,6553600⟩, show Valid 228735 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3987683987354747618711421180841033728,6553600⟩, show Valid 188955 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3987683987354747618711421180841033728,6553600⟩, show Valid 4345965 _ from by decide +kernel⟩
  · exact ⟨⟨491,499,100352,1060864⟩, show Valid 495 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,100433627766186892221376618455310017411159356636192449757600,604462909807330700197888⟩, show Valid 11385 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,87116273615747601394242610923713939931136,20282411417040399845891020013568⟩, show Valid 9405 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,89202984781806479920890491802014626864955392,6676480⟩, show Valid 216315 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,93536104789181774449023184041460824855529060827136,2417851639229269093523456⟩, show Valid 8415 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3987683987354823176575147095164452864,6619136⟩, show Valid 193545 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3987683987354747618711421180841033728,6553600⟩, show Valid 159885 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3987683987354747618711421180841033728,6553600⟩, show Valid 3677355 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,89202987440262471490835574873591980157304832,3626777458843914371981312⟩, show Valid 6435 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3987683987354747618711421180841033728,6553600⟩, show Valid 148005 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3987683987354747618711421180841033728,6553600⟩, show Valid 122265 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3987683987354747618711421180841033728,6553600⟩, show Valid 2812095 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3987683987354747618711421180846276608,5375262720⟩, show Valid 109395 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3987683987354747618711421180841033728,6553600⟩, show Valid 2516085 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3987683987354747618711421180841033728,6553600⟩, show Valid 2078505 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3987683987354747618711421180841033728,6553600⟩, show Valid 47805615 _ from by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem checked11 : ∀ (e f g h i : Fin 2), ∃ b, Valid (2 ^ 0 * 3 ^ 2 * 5 ^ 1 * 7 ^ 1 * 11 ^ (e:ℕ) * 13 ^ (f:ℕ) * 17 ^ (g:ℕ) * 19 ^ (h:ℕ) * 23 ^ (i:ℕ)) b := by
  apply both <;> apply both <;> apply both <;> apply both <;> apply both
  · exact ⟨⟨313,317,96,524288⟩, show Valid 315 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,100433627766186892221376618455310017405256398532605398482944,5375426560⟩, show Valid 7245 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,107839786819253000827948398680144571914150030377157368504905931685888,35494222852790408746156534456320⟩, show Valid 5985 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3987683987354747618711421180841033792,6561792⟩, show Valid 137655 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,377439253340108957125338211218278817114907376738744589882545707941888,202310146129920⟩, show Valid 5355 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3987683987354747618711421180841033728,6553600⟩, show Valid 123165 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3987683987354747618711421249560510464,6586368⟩, show Valid 101745 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3987683987354747618711421180841033728,6553600⟩, show Valid 2340135 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,378018470944286022540769755867813049352231912595255666047116883525632,706152372760739804107306794538606592⟩, show Valid 4095 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,110427941548649020598956093796432411226901730909473803594021568421822464,6750208⟩, show Valid 94185 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,1000466770851293273630221262998856791016858153924000035690833248256,913844247102129662621367353949339648⟩, show Valid 77805 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3987683987354747618711421180841033728,6553600⟩, show Valid 1789515 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,102844034832575377634685577897518393916168610313519922300321792,6725632⟩, show Valid 69615 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3987683987354747618711421180841033728,6553600⟩, show Valid 1601145 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3987683987354747618711421180841033728,6553600⟩, show Valid 1322685 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3987683987354747618711421180841033728,6553600⟩, show Valid 30421755 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,740458418103949722118863314771479787208704,141976867225561693046806340239360⟩, show Valid 3465 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3987683987354747618711421180841033728,6553600⟩, show Valid 79695 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,107839786668602559178668060348082510378535932438186829715216892166144,1033017668127741632512⟩, show Valid 65835 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3987683987354747618711421180841033728,6553600⟩, show Valid 1514205 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3987683987354747618711421180841033728,6553600⟩, show Valid 58905 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3987683987354747618711421180841033728,6553600⟩, show Valid 1354815 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3987683987354747618711421180841033728,6553600⟩, show Valid 1119195 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3987683987354747618711421180841033728,6553600⟩, show Valid 25741485 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,95780971304118057635080676551641942687592375977508864,6701056⟩, show Valid 45045 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3987683987354747618711421180841033728,6553600⟩, show Valid 1036035 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3987683987354747618711421180841033728,6553600⟩, show Valid 855855 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3987683987354747618711421180841033728,6553600⟩, show Valid 19684665 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3987683987354747618711421180841033728,6553600⟩, show Valid 765765 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3987683987354747618711421180841033728,6553600⟩, show Valid 17612595 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3987683987354747618711421180841033728,6553600⟩, show Valid 14549535 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3987683987354747618711421180841033728,6553600⟩, show Valid 334639305 _ from by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem checked12 : ∀ (e f g h i : Fin 2), ∃ b, Valid (2 ^ 1 * 3 ^ 0 * 5 ^ 0 * 7 ^ 0 * 11 ^ (e:ℕ) * 13 ^ (f:ℕ) * 17 ^ (g:ℕ) * 19 ^ (h:ℕ) * 23 ^ (i:ℕ)) b := by
  apply both <;> apply both <;> apply both <;> apply both <;> apply both
  · exact ⟨⟨0,0,0,0⟩, show Valid 2 _ from by decide +kernel⟩
  · exact ⟨⟨43,47,2155,73786976294838743040⟩, show Valid 46 _ from by decide +kernel⟩
  · exact ⟨⟨37,41,2163,20769187434139310514121985317416960⟩, show Valid 38 _ from by decide +kernel⟩
  · exact ⟨⟨863,877,182395784909062147,20282409603651670423960136495104⟩, show Valid 874 _ from by decide +kernel⟩
  · exact ⟨⟨31,37,3327330,15211807202886326770554411159552⟩, show Valid 34 _ from by decide +kernel⟩
  · exact ⟨⟨773,787,7899993193054208,45635421608216258502259827044352⟩, show Valid 782 _ from by decide +kernel⟩
  · exact ⟨⟨643,647,2055,4398046523392⟩, show Valid 646 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,257127349111210757458814485853955829059655283749177137827938304,2877692075543791767552⟩, show Valid 14858 _ from by decide +kernel⟩
  · exact ⟨⟨23,29,7451810,906694364732964262121472⟩, show Valid 26 _ from by decide +kernel⟩
  · exact ⟨⟨593,599,2097315,2147766272⟩, show Valid 598 _ from by decide +kernel⟩
  · exact ⟨⟨491,499,100352,1060864⟩, show Valid 494 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,165641912322973776097720679236865965474314904585465004071651914392012800,7555786372591473156698112⟩, show Valid 11362 _ from by decide +kernel⟩
  · exact ⟨⟨439,443,2149,1074278400⟩, show Valid 442 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2662350214213732866529011992807604448,8796099153920⟩, show Valid 10166 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,154266052248863066452031100403650922553745542149499350213984256,7555786372617820632100864⟩, show Valid 8398 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 193154 _ from by decide +kernel⟩
  · exact ⟨⟨19,23,2149,1074278400⟩, show Valid 22 _ from by decide +kernel⟩
  · exact ⟨⟨503,509,428035,1208925819614629174980608⟩, show Valid 506 _ from by decide +kernel⟩
  · exact ⟨⟨409,419,2212985044992,2115620184325601057083392⟩, show Valid 418 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,684529895845861165964727475080634757787380195923461987983022882816,13298184015826930277126144⟩, show Valid 9614 _ from by decide +kernel⟩
  · exact ⟨⟨373,379,2097259,73786976294838751232⟩, show Valid 374 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,177719969098343243938184918079089650436047652316698501150954481331996672,12695565780567685488193536⟩, show Valid 8602 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,18980065734403221808412323416331031828777338484665587665933085477706752,3467987899098784436224⟩, show Valid 7106 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 163438 _ from by decide +kernel⟩
  · exact ⟨⟨283,293,573573280,30423614405477505635923025735680⟩, show Valid 286 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3450873173395919411862378140903604420096802648780180614933856653410464,11486639960746350264643584⟩, show Valid 6578 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,526795349308887761248937187444180374924031375825698816,2656331146647463104512⟩, show Valid 5434 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,8227522786606030210774845915445208516483511073975513437303734272,46171000832⟩, show Valid 124982 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,637518145000209790941194599500065576726649068839302605824,560768060733246400528623046477320192⟩, show Valid 4862 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560692224,888832⟩, show Valid 111826 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3450873173395281893717377931138527347733508120159795219458925195689984,1844674407370955354112⟩, show Valid 92378 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 2124694 _ from by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem checked13 : ∀ (e f g h i : Fin 2), ∃ b, Valid (2 ^ 1 * 3 ^ 0 * 5 ^ 0 * 7 ^ 1 * 11 ^ (e:ℕ) * 13 ^ (f:ℕ) * 17 ^ (g:ℕ) * 19 ^ (h:ℕ) * 23 ^ (i:ℕ)) b := by
  apply both <;> apply both <;> apply both <;> apply both <;> apply both
  · exact ⟨⟨13,17,2151,4398047047680⟩, show Valid 14 _ from by decide +kernel⟩
  · exact ⟨⟨317,331,2305843459689288704,30423616823329144887172682010624⟩, show Valid 322 _ from by decide +kernel⟩
  · exact ⟨⟨263,269,2051,274432⟩, show Valid 266 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,895154479182736087160662868875715787017936184833910176358990872576,223106505640168374773405286772736⟩, show Valid 6118 _ from by decide +kernel⟩
  · exact ⟨⟨233,239,2097155,282624⟩, show Valid 238 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,977029315837503014220849687375687626737198559430335552750092288,872432637293873864533444577449521152⟩, show Valid 5474 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,4707826301540010572879500523397319643822582078767934477312,48381743173632⟩, show Valid 4522 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455997759531942234515495056310272,20401197056⟩, show Valid 104006 _ from by decide +kernel⟩
  · exact ⟨⟨181,191,2302471592967,1045347431181122959759929515892559023476736⟩, show Valid 182 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3776069012693550147004271670882473579979039029506248704000,11486197238998534543536128⟩, show Valid 4186 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,25441957518434867079430446093101275196691382452355072,177471084031952116319507873624064⟩, show Valid 3458 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 79534 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,1101481169997357619603517917604915855132910190019480576,12544169361096162424367636155541747848286208⟩, show Valid 3094 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745810991820281217024,2985984⟩, show Valid 71162 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,18534963338373891160373583445205496611522856434319217778227318620160,3320413933267729616896⟩, show Valid 58786 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 1352078 _ from by decide +kernel⟩
  · exact ⟨⟨151,157,2104435,20769187434139310514135179456958464⟩, show Valid 154 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,5176309760092923367372002804397232487786655173822276442250294834763488,696898287550423428464399518646040059023360⟩, show Valid 3542 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,37846607956938606662904673126226061063271940718007427215759780864,14983313180293186040949555585050630445494272⟩, show Valid 2926 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3450873173395281893717377931138522030821524980496303604230684074311776,109951163494400⟩, show Valid 67298 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3450873173395281893717606294950744709126986145289362699574671170338816,40564821322923525283481088618496⟩, show Valid 2618 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560692224,888832⟩, show Valid 60214 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614223639904256,2199552⟩, show Valid 49742 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 1144066 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,206243592003713379357239592107036889949761131626690737739816570907012096,16377110129249547898141875390491590136008704⟩, show Valid 2002 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 46046 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745987758105655512064,12885790720⟩, show Valid 38038 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 874874 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,10984928036926691336715289946604986059924933019632341614592,171523816919040⟩, show Valid 34034 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 782782 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 646646 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 14872858 _ from by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem checked14 : ∀ (e f g h i : Fin 2), ∃ b, Valid (2 ^ 1 * 3 ^ 0 * 5 ^ 1 * 7 ^ 0 * 11 ^ (e:ℕ) * 13 ^ (f:ℕ) * 17 ^ (g:ℕ) * 19 ^ (h:ℕ) * 23 ^ (i:ℕ)) b := by
  apply both <;> apply both <;> apply both <;> apply both <;> apply both
  · exact ⟨⟨7,11,5218,3221753856⟩, show Valid 10 _ from by decide +kernel⟩
  · exact ⟨⟨229,233,98,528384⟩, show Valid 230 _ from by decide +kernel⟩
  · exact ⟨⟨181,191,2302471592967,1045347431181122959759929515892559023476736⟩, show Valid 190 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,22969012000087433787418647556760777301662480136449576237449759589650137824,696898806719262058272297419431439812907008⟩, show Valid 4370 _ from by decide +kernel⟩
  · exact ⟨⟨167,173,625059,83076749737161704966295255855149056⟩, show Valid 170 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,1049065444866431747949422001254524148401144165417535272682850146423147232,696899284375078816393367697584374394925056⟩, show Valid 3910 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,9425450104335872699196696145838015106517153431728337918096972972032,5226738069876626962763308261126160453062656⟩, show Valid 3230 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 74290 _ from by decide +kernel⟩
  · exact ⟨⟨127,131,5122,3221229568⟩, show Valid 130 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,147127054811508479615046625939269487732692059176298348544,7557778620995411029544960⟩, show Valid 2990 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,4707826301540233580331485829642352341437908238468790633472,15211810830918164233472343642112⟩, show Valid 2470 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 56810 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,931757288846460425884563304483192965348216710287790702688,8014331094951065192409975749800311518760960⟩, show Valid 2210 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569835287582476272794599424,4034560⟩, show Valid 50830 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,4489733029880536423177711375936167243997145332711424,9277440⟩, show Valid 41990 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 965770 _ from by decide +kernel⟩
  · exact ⟨⟨109,113,7170,13194139537408⟩, show Valid 110 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3391384892639340886281178905921023600047641113769489715693751380992,8711229050098148228723395182881453218123776⟩, show Valid 2530 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,18979802474564244993805607557562832914703972793504070799262488256839680,9756576543586833490299597236330686276055040⟩, show Valid 2090 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560692224,888832⟩, show Valid 48070 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3369993333394739893560989032556369364801470808302718015681937280000,6272085334904250455756204512865167069859840⟩, show Valid 1870 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2662350214213732866529011992807604224,6131712⟩, show Valid 43010 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 35530 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 817190 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3452084265632972375109812335847313351286083410601709317816160398355456,15331763134190937444831440801064141817049088⟩, show Valid 1430 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,18979802453674050415445578621261822652696541243300308834311062176137216,3467987885857395806208⟩, show Valid 32890 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 27170 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 624910 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,40637482489902839580444277492943035913867156511814401687993086160903605248,17074008769546568537614152296765903975845888⟩, show Valid 24310 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 559130 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 461890 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 10623470 _ from by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem checked15 : ∀ (e f g h i : Fin 2), ∃ b, Valid (2 ^ 1 * 3 ^ 0 * 5 ^ 1 * 7 ^ 1 * 11 ^ (e:ℕ) * 13 ^ (f:ℕ) * 17 ^ (g:ℕ) * 19 ^ (h:ℕ) * 23 ^ (i:ℕ)) b := by
  apply both <;> apply both <;> apply both <;> apply both <;> apply both
  · exact ⟨⟨67,71,2161,5070602400912917605986813358080⟩, show Valid 70 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,29332421974512714681568163482612966738150333709959398618572763231683296,696898910768023322286833126597322202779648⟩, show Valid 1610 _ from by decide +kernel⟩
  · exact ⟨⟨1327,1361,17283858167856269949208192060114700288,7556081520571378491469824⟩, show Valid 1330 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,607353678517569613298748248910258776238875300926930184106180576374947840,3541774910530754809856⟩, show Valid 30590 _ from by decide +kernel⟩
  · exact ⟨⟨1187,1193,2051,274432⟩, show Valid 1190 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,18999521285304396392639472660599261731799917658112,9973638011820690695360512⟩, show Valid 27370 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,565642191579164576990770659162545227657647199619157198586773504,3099053004383204773888⟩, show Valid 22610 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 520030 _ from by decide +kernel⟩
  · exact ⟨⟨907,911,2048,12288⟩, show Valid 910 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,10984928036926691336715289946604986059924929641932621086720,171523814035456⟩, show Valid 20930 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,539438430384792878144796609548478667921378647281422565376,2803905099203855880192⟩, show Valid 17290 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 397670 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,18100550130533266463704661010789311546379926267780370317115916288,3172839980678045863936⟩, show Valid 15470 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 355810 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 293930 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 6760390 _ from by decide +kernel⟩
  · exact ⟨⟨769,773,2,4096⟩, show Valid 770 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560918528,17592186146816⟩, show Valid 17710 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,377439253340109483920680383867572548568821016909867087797534670716928,2656331348924320288768⟩, show Valid 14630 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 336490 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3369993338101656275873387458760942041589317444258857178787378899968,221360928911368572928⟩, show Valid 13090 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745810991820281217024,2985984⟩, show Valid 301070 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 248710 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 5720330 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,5176309760092922840576066896707771747794323298965438689970900132954112,48394630172672⟩, show Valid 10010 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 230230 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 190190 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 4374370 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 170170 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 3913910 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 3233230 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 74364290 _ from by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem checked16 : ∀ (e f g h i : Fin 2), ∃ b, Valid (2 ^ 1 * 3 ^ 1 * 5 ^ 0 * 7 ^ 0 * 11 ^ (e:ℕ) * 13 ^ (f:ℕ) * 17 ^ (g:ℕ) * 19 ^ (h:ℕ) * 23 ^ (i:ℕ)) b := by
  apply both <;> apply both <;> apply both <;> apply both <;> apply both
  · exact ⟨⟨5,7,2,4096⟩, show Valid 6 _ from by decide +kernel⟩
  · exact ⟨⟨137,139,2,4096⟩, show Valid 138 _ from by decide +kernel⟩
  · exact ⟨⟨113,127,2485987375722169075,696898308223269408521817825593635660156928⟩, show Valid 114 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,13637850784549163158613489668169558443860619671102122253251901569156822016,16725558898918249766663684266338916214681600⟩, show Valid 2622 _ from by decide +kernel⟩
  · exact ⟨⟨101,103,2,4096⟩, show Valid 102 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,21904956667059894833176940492055050097492871496964025361796620615680,13600415470800917662371840⟩, show Valid 2346 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3450874047569597893050123364264153005819771134034182254255479464132608,6620534250256429910648782686636446610026496⟩, show Valid 1938 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,8034690221294951377709813120161804582442760776528084737196035,44023779328⟩, show Valid 44574 _ from by decide +kernel⟩
  · exact ⟨⟨73,79,2346080,62307562302417931542383548137230336⟩, show Valid 78 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,269599466671507307865901821734786742427073062489340528272110608450272,696899035225959240603735616900559076691968⟩, show Valid 1794 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,8227550101806550604378336412195245124950983487506618200816091139,5226737280718492908755762163249810734682112⟩, show Valid 1482 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 34086 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,8834235328828435319880105630696598673380647724834899404662801898563174400,3484492039617410282670264212463862313463808⟩, show Valid 1326 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455995283651863663754945258061824,5083136⟩, show Valid 30498 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,4281743080776335634744689654156099529708929024,8228864⟩, show Valid 25194 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 579462 _ from by decide +kernel⟩
  · exact ⟨⟨61,67,3311840,8800389312512⟩, show Valid 66 _ from by decide +kernel⟩
  · exact ⟨⟨1511,1523,462896542777347,3022314549036582600732672⟩, show Valid 1518 _ from by decide +kernel⟩
  · exact ⟨⟨1249,1259,2097157,1073762304⟩, show Valid 1254 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 28842 _ from by decide +kernel⟩
  · exact ⟨⟨1117,1123,2102272,3221245952⟩, show Valid 1122 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 25806 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560700419,221360928884514983936⟩, show Valid 21318 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 490314 _ from by decide +kernel⟩
  · exact ⟨⟨857,859,2,4096⟩, show Valid 858 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560696320,13194139635712⟩, show Valid 19734 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,4936513671963618126464907550330507506518039342708353710606516224,11374592⟩, show Valid 16302 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 374946 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,4281743080776335640934389850583000904204550144,20409323520⟩, show Valid 14586 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 335478 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 277134 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 6374082 _ from by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem checked17 : ∀ (e f g h i : Fin 2), ∃ b, Valid (2 ^ 1 * 3 ^ 1 * 5 ^ 0 * 7 ^ 1 * 11 ^ (e:ℕ) * 13 ^ (f:ℕ) * 17 ^ (g:ℕ) * 19 ^ (h:ℕ) * 23 ^ (i:ℕ)) b := by
  apply both <;> apply both <;> apply both <;> apply both <;> apply both
  · exact ⟨⟨41,43,2,4096⟩, show Valid 42 _ from by decide +kernel⟩
  · exact ⟨⟨953,967,2305843012434919424,1888256⟩, show Valid 966 _ from by decide +kernel⟩
  · exact ⟨⟨797,809,240518173698,35187593318400⟩, show Valid 798 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,269599466671506397946674432613277083072006188915059880910565811421184,49400352768⟩, show Valid 18354 _ from by decide +kernel⟩
  · exact ⟨⟨709,719,169869312,6442471424⟩, show Valid 714 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,276069853871622551497390234491081020756500354170467325870255914210033664,51544690688⟩, show Valid 16422 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,263280729171392966744795069211834536788807570247188273555686031360,48425756364800⟩, show Valid 13566 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614123781914624,1937408⟩, show Valid 312018 _ from by decide +kernel⟩
  · exact ⟨⟨541,547,2114560,15211807202738752817960438484992⟩, show Valid 546 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745815495423129812992,48378513559552⟩, show Valid 12558 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,269599466671506397946670150870198965192366727877269388565981360554007,348449143727040986586495598010180045737984⟩, show Valid 10374 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 238602 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,245199286538542217339993980335619301124805873669937135616,40803340288⟩, show Valid 9282 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 213486 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 176358 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 4056234 _ from by decide +kernel⟩
  · exact ⟨⟨461,463,2,4096⟩, show Valid 462 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,19357241707022005749740150183434892925058843608972562273499596757925888,121694457625378010631892920799232⟩, show Valid 10626 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,8627182933488204753748954623995264121269024735785798581770733360250880,10578100921628055750414336⟩, show Valid 8778 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120728461312,6442553344⟩, show Valid 201894 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,269599466671511522228634921186069100915235047903484265465395812499456,2656331195042088980480⟩, show Valid 7854 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614292359380992,8590036992⟩, show Valid 180642 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 149226 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 3432198 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455995283651863663754945258236928,221360928888814669824⟩, show Valid 6006 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745987758105655508992,12885004288⟩, show Valid 138138 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 114114 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 2624622 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 102102 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 2348346 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 1939938 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 44618574 _ from by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem checked18 : ∀ (e f g h i : Fin 2), ∃ b, Valid (2 ^ 1 * 3 ^ 1 * 5 ^ 1 * 7 ^ 0 * 11 ^ (e:ℕ) * 13 ^ (f:ℕ) * 17 ^ (g:ℕ) * 19 ^ (h:ℕ) * 23 ^ (i:ℕ)) b := by
  apply both <;> apply both <;> apply both <;> apply both <;> apply both
  · exact ⟨⟨29,31,2,4096⟩, show Valid 30 _ from by decide +kernel⟩
  · exact ⟨⟨683,691,2147490819,13194139824128⟩, show Valid 690 _ from by decide +kernel⟩
  · exact ⟨⟨569,571,2,4096⟩, show Valid 570 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,351522294668276720441381941196718433281539278665046738075648,5742397643345415818809344⟩, show Valid 13110 _ from by decide +kernel⟩
  · exact ⟨⟨509,521,5629499534837763,83076749736557242056487953078956032⟩, show Valid 510 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 11730 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,4597486622597666577733497073020765199621935074168012800,16115929088⟩, show Valid 9690 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 222870 _ from by decide +kernel⟩
  · exact ⟨⟨389,397,3221233186,10141204801825835225167767015424⟩, show Valid 390 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,938637503163516675091126801551418542309686454959868128616306411202150400,243388915243820045087383129788416⟩, show Valid 8970 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,895154730266805502399533788745434067882388988342298648823728177152,223106505640168374755821692489728⟩, show Valid 7410 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 170430 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,8425857507780651826543337042074526633987422163121918205643638964224,6620533731026744045981758901643976781697024⟩, show Valid 6630 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 152490 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 125970 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 2897310 _ from by decide +kernel⟩
  · exact ⟨⟨317,331,2305843459689288704,30423616823329144887172682010624⟩, show Valid 330 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,150650449132168721466284545815841907590023921960332141002752,70406335729664⟩, show Valid 7590 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,18979802453674050415585882778455117239117881264218046512346419631751168,55776626413510081670464970264576⟩, show Valid 6270 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 144210 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,18979802453925134484861064406035259407103301657670270036871418412236803,1393796574908163955718625482005769741504512⟩, show Valid 5610 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455995283651863663754945258061824,5083136⟩, show Valid 129030 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 106590 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 2451570 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,12078056106883487154806164931634092260927226567868822004406857760768000,2656331353333103955968⟩, show Valid 4290 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 98670 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 81510 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 1874730 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 72930 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 1677390 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 1385670 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 31870410 _ from by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem checked19 : ∀ (e f g h i : Fin 2), ∃ b, Valid (2 ^ 1 * 3 ^ 1 * 5 ^ 1 * 7 ^ 1 * 11 ^ (e:ℕ) * 13 ^ (f:ℕ) * 17 ^ (g:ℕ) * 19 ^ (h:ℕ) * 23 ^ (i:ℕ)) b := by
  apply both <;> apply both <;> apply both <;> apply both <;> apply both
  · exact ⟨⟨199,211,2653911834951685,2787593149816327895412785747976910288498688⟩, show Valid 210 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,377439253490759406257506932684559375246761929241139413655082552525152,147574154937407475712⟩, show Valid 4830 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,10984935519815074950055803774152686123740425523797409497088,124615124608766938033987273584906240⟩, show Valid 3990 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 91770 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,1024482909876381203852399952558460912902576455021678450330682922532864,955423186790825914762795006217261056⟩, show Valid 3570 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,5300541194335152988749892502228755550140907682196688620172432724438548480,12947456⟩, show Valid 82110 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 67830 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 1560090 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,5300549619318497458252866339934314949406694006226475848046057813551611904,11150373243186181065101064282082637972344832⟩, show Valid 2730 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 62790 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 51870 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 1193010 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 46410 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 1067430 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 881790 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 20281170 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,23141859406619099195227720787528779836416,5226737446811145141572651304150293367590912⟩, show Valid 2310 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658456189640238031468458104420564992,21474938880⟩, show Valid 53130 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,10984928036926691336715289946604986059924929747485737353216,171523816656896⟩, show Valid 43890 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 1009470 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 39270 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 903210 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 746130 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 17160990 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 30030 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 690690 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 570570 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 13123110 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 510510 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 11741730 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 9699690 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 223092870 _ from by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem checked20 : ∀ (e f g h i : Fin 2), ∃ b, Valid (2 ^ 1 * 3 ^ 2 * 5 ^ 0 * 7 ^ 0 * 11 ^ (e:ℕ) * 13 ^ (f:ℕ) * 17 ^ (g:ℕ) * 19 ^ (h:ℕ) * 23 ^ (i:ℕ)) b := by
  apply both <;> apply both <;> apply both <;> apply both <;> apply both
  · exact ⟨⟨17,19,2,4096⟩, show Valid 18 _ from by decide +kernel⟩
  · exact ⟨⟨409,419,2212985044992,2115620184325601057083392⟩, show Valid 414 _ from by decide +kernel⟩
  · exact ⟨⟨337,347,103316198413,302231454930048796086272⟩, show Valid 342 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,386497795420271572096580168549486374248780802920588704700194172765732864,1770887642218863316992⟩, show Valid 7866 _ from by decide +kernel⟩
  · exact ⟨⟨293,307,2327235111101497351,228461061777346099532673359648968704⟩, show Valid 306 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,11518531901248442295084791086207247945218252072734821802586406912,189144992944128⟩, show Valid 7038 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,5810687968059964347181718187343636092911220403564860447704219648,10453474312024194909012713353963759135985664⟩, show Valid 5814 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614292359380992,8590036992⟩, show Valid 133722 _ from by decide +kernel⟩
  · exact ⟨⟨233,239,2097155,282624⟩, show Valid 234 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,8227522786606033133778120578580272928303672654443021733743034368,83609061298176⟩, show Valid 5382 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,343279141458116288041608337626983029639575064459211702272,167125776437248⟩, show Valid 4446 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745987758105655508992,12885004288⟩, show Valid 102258 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,8627182934040592751998554466841565281464161099646056308771259903115264,373845373822066327105909380786049024⟩, show Valid 3978 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614123781914624,1937408⟩, show Valid 91494 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,4936513671963618126464907550330507506518039342708353710606516224,11374592⟩, show Valid 75582 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 1738386 _ from by decide +kernel⟩
  · exact ⟨⟨197,199,2,4096⟩, show Valid 198 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,18979802453674050416053566156886865007823370288199235520292754192072704,10279337454641014261542912⟩, show Valid 4554 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3291009114977645483874351556868274082948730860906657172632382464,101412050134099897532565466558464⟩, show Valid 3762 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,17697341535880369932025754641309603201024,8160249282398761961754624⟩, show Valid 86526 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,18979802454045968693501079718492037642934188765509096533681330125294592,62307562314208426271670406172479488⟩, show Valid 3366 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,8627182933488204734293444827846284474019877785044729001567275840438272,50465968128⟩, show Valid 77418 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 63954 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 1470942 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,4936513671989059946967573448199923000427902027848821501954359298,332484470030262765016687433552236544⟩, show Valid 2574 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 59202 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 48906 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 1124838 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,4936513671963618126464907550330507506526501823445656120198168576,74774318256128⟩, show Valid 43758 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 1006434 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 831402 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 19122246 _ from by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem checked21 : ∀ (e f g h i : Fin 2), ∃ b, Valid (2 ^ 1 * 3 ^ 2 * 5 ^ 0 * 7 ^ 1 * 11 ^ (e:ℕ) * 13 ^ (f:ℕ) * 17 ^ (g:ℕ) * 19 ^ (h:ℕ) * 23 ^ (i:ℕ)) b := by
  apply both <;> apply both <;> apply both <;> apply both <;> apply both
  · exact ⟨⟨113,127,2485987375722169075,696898308223269408521817825593635660156928⟩, show Valid 126 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3291029515223192410879329227180628650781395771537579458659615456,696898599078093737867482644769549994078208⟩, show Valid 2898 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,161759680002903838768324648500694603181826742804114004986012954001408,519285462486844644918474413428043776⟩, show Valid 2394 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,4936513671963618126464907550330507506711467473846694378559504384,19338727424⟩, show Valid 55062 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3533694137784308707802397525632914170596127750611942572085879898724368384,228501626594742596688375229019525120⟩, show Valid 2142 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,7846377169233350954797395235001152851873751919703825055744,41877868544⟩, show Valid 49266 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 40698 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 936054 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,37846604821452730051296068919523439677303271563841075322126828128,14983313221897478740742054636054825197260800⟩, show Valid 1638 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 37674 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614123781914624,1937408⟩, show Valid 31122 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 715806 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807619618118828032,9663778816⟩, show Valid 27846 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 640458 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 529074 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 12168702 _ from by decide +kernel⟩
  · exact ⟨⟨1381,1399,2097152,20480⟩, show Valid 1386 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658577686027453655830157804068405248,5869568⟩, show Valid 31878 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569945082603202992045829120,221360928884518916096⟩, show Valid 26334 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,10984928036926691336715289946604986059924929641932621086720,171523814035456⟩, show Valid 605682 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569858899414890621020667904,5226737155905614798797433970151959728066560⟩, show Valid 23562 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 541926 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 447678 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 10296594 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,10984928036926691336715289946604986059924929641935842312192,171523815870464⟩, show Valid 18018 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 414414 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 342342 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 7873866 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 306306 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 7045038 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 5819814 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 133855722 _ from by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem checked22 : ∀ (e f g h i : Fin 2), ∃ b, Valid (2 ^ 1 * 3 ^ 2 * 5 ^ 1 * 7 ^ 0 * 11 ^ (e:ℕ) * 13 ^ (f:ℕ) * 17 ^ (g:ℕ) * 19 ^ (h:ℕ) * 23 ^ (i:ℕ)) b := by
  apply both <;> apply both <;> apply both <;> apply both <;> apply both
  · exact ⟨⟨89,97,3389021410,1045347431181122959759486794039194482905088⟩, show Valid 90 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,386506220403605056691252120102217607018426666656474063057396833670137856,8711228738621183943029128239412189517328384⟩, show Valid 2070 _ from by decide +kernel⟩
  · exact ⟨⟨1709,1721,2315255811,6442741760⟩, show Valid 1710 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658456189640238031468458107641790464,21476773888⟩, show Valid 39330 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,874174296094241661614962938454842236851272850372810706895503360,4529839574816870892037628616390283819323392⟩, show Valid 1530 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,7482888383134225599658857913339114868252495180726272,37581066240⟩, show Valid 35190 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 29070 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 668610 _ from by decide +kernel⟩
  · exact ⟨⟨1163,1171,2147483648,28672⟩, show Valid 1170 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,4936513671963618126464907550330507506518039342708353710606516224,11374592⟩, show Valid 26910 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,386497795420271572096346328287513427995718094011373396355479990913990656,211106236043264⟩, show Valid 22230 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 511290 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614123781914624,1937408⟩, show Valid 19890 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 457470 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 377910 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 8691930 _ from by decide +kernel⟩
  · exact ⟨⟨983,991,2161115136,1511157274518286468411392⟩, show Valid 990 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120565932032,5368811520⟩, show Valid 22770 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,4281743080776335634744689654156099529708929024,8228864⟩, show Valid 18810 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,7482888383134225599658857913339114868252495180726272,37581066240⟩, show Valid 432630 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,4936513671963618126464907550330507506518039342708353710606516448,8796104396800⟩, show Valid 16830 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614123781914624,1937408⟩, show Valid 387090 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 319770 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 7354710 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,7482888383134225599658857913339114868252498401951744,37582901248⟩, show Valid 12870 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 296010 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 244530 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 5624190 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 218790 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 5032170 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 4157010 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 95611230 _ from by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem checked23 : ∀ (e f g h i : Fin 2), ∃ b, Valid (2 ^ 1 * 3 ^ 2 * 5 ^ 1 * 7 ^ 1 * 11 ^ (e:ℕ) * 13 ^ (f:ℕ) * 17 ^ (g:ℕ) * 19 ^ (h:ℕ) * 23 ^ (i:ℕ)) b := by
  apply both <;> apply both <;> apply both <;> apply both <;> apply both
  · exact ⟨⟨619,631,2252177941725920,696898287454081973173581491830626446520320⟩, show Valid 630 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 14490 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,140304157183769352882361674749187914063542046687232,1697100454797393891328⟩, show Valid 11970 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 275310 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,251084069415467230553434235384298226475840025392685162430464,42951610368⟩, show Valid 10710 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 246330 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 203490 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 4680270 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,377470517926698060040139155635469665709869556352340761033489153785856,893075059667990352107447678772031488⟩, show Valid 8190 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 188370 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 155610 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 3579030 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 139230 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 3202290 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 2645370 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 60843510 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,24263210778659773969560693226456912741636505600,157188674428300445833969711026176⟩, show Valid 6930 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807719673676955648,2723840⟩, show Valid 159390 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560700416,221360928884514721792⟩, show Valid 131670 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 3028410 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 117810 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 2709630 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 2238390 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 51482970 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,18979802453674050415445578621261822652696541243300308834311062176137216,3467987885857395806208⟩, show Valid 90090 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 2072070 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 1711710 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 39369330 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 1531530 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 35225190 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 29099070 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 669278610 _ from by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem checked24 : ∀ (e f g h i : Fin 2), ∃ b, Valid (2 ^ 2 * 3 ^ 0 * 5 ^ 0 * 7 ^ 0 * 11 ^ (e:ℕ) * 13 ^ (f:ℕ) * 17 ^ (g:ℕ) * 19 ^ (h:ℕ) * 23 ^ (i:ℕ)) b := by
  apply both <;> apply both <;> apply both <;> apply both <;> apply both
  · exact ⟨⟨3,5,2,4096⟩, show Valid 4 _ from by decide +kernel⟩
  · exact ⟨⟨89,97,3389021410,1045347431181122959759486794039194482905088⟩, show Valid 92 _ from by decide +kernel⟩
  · exact ⟨⟨73,79,2346080,62307562302417931542383548137230336⟩, show Valid 76 _ from by decide +kernel⟩
  · exact ⟨⟨1747,1753,2067,20769187434139310514121985316892672⟩, show Valid 1748 _ from by decide +kernel⟩
  · exact ⟨⟨67,71,2161,5070602400912917605986813358080⟩, show Valid 68 _ from by decide +kernel⟩
  · exact ⟨⟨1559,1567,17825794,25353012004564588029934064111616⟩, show Valid 1564 _ from by decide +kernel⟩
  · exact ⟨⟨1291,1297,3145730,1314816⟩, show Valid 1292 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807617419095572480,2461696⟩, show Valid 29716 _ from by decide +kernel⟩
  · exact ⟨⟨47,53,2659555,20282409603651670432746565816320⟩, show Valid 52 _ from by decide +kernel⟩
  · exact ⟨⟨1193,1201,2147595264,906694364710971882106880⟩, show Valid 1196 _ from by decide +kernel⟩
  · exact ⟨⟨983,991,2161115136,1511157274518286468411392⟩, show Valid 988 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,157968437502835780046877041528164104469912474846631281002027155456,11636736⟩, show Valid 22724 _ from by decide +kernel⟩
  · exact ⟨⟨883,887,2,4096⟩, show Valid 884 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,154266052248863066452028378144718090347238291611442889239822336,7555786372591432353009664⟩, show Valid 20332 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,335233399567200798195668685285728446450172011810390016,7555786372749762016432128⟩, show Valid 16796 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 386308 _ from by decide +kernel⟩
  · exact ⟨⟨43,47,2155,73786976294838743040⟩, show Valid 44 _ from by decide +kernel⟩
  · exact ⟨⟨1009,1013,2048,12288⟩, show Valid 1012 _ from by decide +kernel⟩
  · exact ⟨⟨829,839,2147726336,906694364728564067102720⟩, show Valid 836 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3450873173395281893717377931138527347733508120159795219458925203030016,1844674429361187909632⟩, show Valid 19228 _ from by decide +kernel⟩
  · exact ⟨⟨743,751,2159017984,368934881474191060992⟩, show Valid 748 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658456110412075517204120510876614656,5345280⟩, show Valid 17204 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807617419095572480,2461696⟩, show Valid 14212 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 326876 _ from by decide +kernel⟩
  · exact ⟨⟨571,577,3309570,4296282112⟩, show Valid 572 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,143671456956177083129551025365173231771870913265401856,9539584⟩, show Valid 13156 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3450873173395289556195082260582819139468643871705713313154536113700864,1844674407410683801600⟩, show Valid 10868 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 249964 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,165641912322973530898434140721130748440544060135495829727292114736258048,602306435590040004909550790890328064⟩, show Valid 9724 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 223652 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 184756 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 4249388 _ from by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem checked25 : ∀ (e f g h i : Fin 2), ∃ b, Valid (2 ^ 2 * 3 ^ 0 * 5 ^ 0 * 7 ^ 1 * 11 ^ (e:ℕ) * 13 ^ (f:ℕ) * 17 ^ (g:ℕ) * 19 ^ (h:ℕ) * 23 ^ (i:ℕ)) b := by
  apply both <;> apply both <;> apply both <;> apply both <;> apply both
  · exact ⟨⟨23,29,7451810,906694364732964262121472⟩, show Valid 28 _ from by decide +kernel⟩
  · exact ⟨⟨643,647,2055,4398046523392⟩, show Valid 644 _ from by decide +kernel⟩
  · exact ⟨⟨523,541,2833419889729484484509856,2090694862362245919520154179721085869953024⟩, show Valid 532 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,7846377169233353742397191191307970123203055036047193800704,109993038827520⟩, show Valid 12236 _ from by decide +kernel⟩
  · exact ⟨⟨467,479,2370821947395,8590233600⟩, show Valid 476 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658459794521632430675962595765125728,41538374868278621028243983524270080⟩, show Valid 10948 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120728461312,6442553344⟩, show Valid 9044 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831751572221643594924032,13958746112⟩, show Valid 208012 _ from by decide +kernel⟩
  · exact ⟨⟨359,367,2458211,41538374868278916176149149986869248⟩, show Valid 364 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,137015778502430604573165284818723754736338600288,147573952603643547648⟩, show Valid 8372 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,28644943336986105649527043911885556902116745368795550842814602412032,228177108041524014237136438325248⟩, show Valid 6916 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 159068 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3450873173395281893717377931138522030821524980496303787752746846781440,590295920322756407296⟩, show Valid 6188 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 142324 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 117572 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 2704156 _ from by decide +kernel⟩
  · exact ⟨⟨307,311,2,4096⟩, show Valid 308 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3450873173399989720018917941711398872888930730308395358793591989207040,3929008913857495990988800⟩, show Valid 7084 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,147119571923125330411712400947997261272261268272002400256,20282409603651670533923120107520⟩, show Valid 5852 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 134596 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3138550872077845293919908062185382117494820871358872813568,109966203973632⟩, show Valid 5236 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 120428 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 99484 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 2288132 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,1240157546688929430554682694002912315589617390849228490503913620897792,16028660611443885382978797508575983547494400⟩, show Valid 4004 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 92092 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 76076 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 1749748 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 68068 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 1565564 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 1293292 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 29745716 _ from by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem checked26 : ∀ (e f g h i : Fin 2), ∃ b, Valid (2 ^ 2 * 3 ^ 0 * 5 ^ 1 * 7 ^ 0 * 11 ^ (e:ℕ) * 13 ^ (f:ℕ) * 17 ^ (g:ℕ) * 19 ^ (h:ℕ) * 23 ^ (i:ℕ)) b := by
  apply both <;> apply both <;> apply both <;> apply both <;> apply both
  · exact ⟨⟨19,23,2149,1074278400⟩, show Valid 20 _ from by decide +kernel⟩
  · exact ⟨⟨457,461,2144,536576⟩, show Valid 460 _ from by decide +kernel⟩
  · exact ⟨⟨379,383,2,4096⟩, show Valid 380 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,7487272888046218308422342522038861323121940471218176,30423614405477505728317443379200⟩, show Valid 8740 _ from by decide +kernel⟩
  · exact ⟨⟨337,347,103316198413,302231454930048796086272⟩, show Valid 340 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,8424983333484574935833442214696293041503177463789736515049557590016,40564819207303340847942822367232⟩, show Valid 7820 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,5054990000090744964423068603484632727693258824023442414820201070592,22017088032768⟩, show Valid 6460 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 148580 _ from by decide +kernel⟩
  · exact ⟨⟨257,263,2048,12288⟩, show Valid 260 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3369993333393829974333526022117615147725826652298507305718170779648,3628917281156464683700224⟩, show Valid 5980 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2993155353253695822621125461982320213741183497666560,57201448333312⟩, show Valid 4940 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 113620 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658485147533640536858710696973565952,7317432018267860718316407558212748991893504⟩, show Valid 4420 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120563834880,1413120⟩, show Valid 101660 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,5054990000090744961500065328818839207298534410972164954327487610880,11898880⟩, show Valid 83980 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 1931540 _ from by decide +kernel⟩
  · exact ⟨⟨211,223,459595863556096,3022314549036572938113024⟩, show Valid 220 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,721232493239613915791421720637829708167370569697565320579704899666706432,70988448121735356350304692924416⟩, show Valid 5060 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,4265147812576566061275670855052215736036293440110327525339231685632,223106507153170323725427367923712⟩, show Valid 4180 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 96140 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3450874047569577975097820873965786844485840291345178973269078851988480,3832940581210416162054727670737438575095808⟩, show Valid 3740 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658459794521632430495818610670305280,5607424⟩, show Valid 86020 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 71060 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 1634380 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,8424984489108812391982912525558619278811278470124462768797092151296,13937966060619450987034276918574031178141696⟩, show Valid 2860 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 65780 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 54340 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 1249820 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,8424983333484574935833442214696293041503177463789736514465442037760,48319795200⟩, show Valid 48620 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 1118260 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 923780 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 21246940 _ from by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem checked27 : ∀ (e f g h i : Fin 2), ∃ b, Valid (2 ^ 2 * 3 ^ 0 * 5 ^ 1 * 7 ^ 1 * 11 ^ (e:ℕ) * 13 ^ (f:ℕ) * 17 ^ (g:ℕ) * 19 ^ (h:ℕ) * 23 ^ (i:ℕ)) b := by
  apply both <;> apply both <;> apply both <;> apply both <;> apply both
  · exact ⟨⟨139,149,240521674754,295147940363726229504⟩, show Valid 140 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,5054990003229321271013908367122647796559690067918836690677341880320,8711228593353495753530045345000491578716160⟩, show Valid 3220 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,147119571923125345377483915119307621797352977567170166784,3484491437270409871004882961871824999780352⟩, show Valid 2660 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,5054990000090744961500065328818839207298534410972164954327487610880,11898880⟩, show Valid 61180 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,382494243343373500351971532372757793030131025539829349093302303981568,12892618733284265189812642939459299161042944⟩, show Valid 2380 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,20890194575366873582045509858891105402620384726790427422752768,12391489651049949042151424⟩, show Valid 54740 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 45220 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 1040060 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,38754950651975797107668522582338672074036801748374405510020549574656,15680211675616613436224312413047093818920960⟩, show Valid 1820 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 41860 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120563834880,1413120⟩, show Valid 34580 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 795340 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 30940 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 711620 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 587860 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 13520780 _ from by decide +kernel⟩
  · exact ⟨⟨1531,1543,2851861430272,166153499473114484112975882536390656⟩, show Valid 1540 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689248,626688⟩, show Valid 35420 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,18979802453674050415445578621261822652696541243303850609173215047581696,124615124604839331072617769301020672⟩, show Valid 29260 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 672980 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614223639904256,2199552⟩, show Valid 26180 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 602140 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 497420 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 11440660 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745915700511622823936,5371957248⟩, show Valid 20020 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 460460 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 380380 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 8748740 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 340340 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 7827820 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 6466460 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 148728580 _ from by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem checked28 : ∀ (e f g h i : Fin 2), ∃ b, Valid (2 ^ 2 * 3 ^ 1 * 5 ^ 0 * 7 ^ 0 * 11 ^ (e:ℕ) * 13 ^ (f:ℕ) * 17 ^ (g:ℕ) * 19 ^ (h:ℕ) * 23 ^ (i:ℕ)) b := by
  apply both <;> apply both <;> apply both <;> apply both <;> apply both
  · exact ⟨⟨11,13,2,4096⟩, show Valid 12 _ from by decide +kernel⟩
  · exact ⟨⟨271,277,2261105,5070602400912917605991108333568⟩, show Valid 276 _ from by decide +kernel⟩
  · exact ⟨⟨227,229,2,4096⟩, show Valid 228 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,269599466671506397946673005365585706340120924007444072524894301061120,442721932585218732032⟩, show Valid 5244 _ from by decide +kernel⟩
  · exact ⟨⟨199,211,2653911834951685,2787593149816327895412785747976910288498688⟩, show Valid 204 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,10727468786061222564125731428146999162581289738088480768,7858017827657825949945856⟩, show Valid 4692 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3533694129556768664865562794080861246271960673466622550784442930791710720,12544169174300240580160528544110312821297152⟩, show Valid 3876 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,684529895845621713536467179946516266064387951849376837273582043136,13298184015760920921870336⟩, show Valid 89148 _ from by decide +kernel⟩
  · exact ⟨⟨151,157,2104435,20769187434139310514135179456958464⟩, show Valid 156 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,8627182933488209331780067426340454179209466616550135957191808885194763,8711229174713272824189935591581446900576256⟩, show Valid 3588 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,335233402418908577165492161660449691527010636608307205,1742245718635204932932477990208983997476864⟩, show Valid 2964 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 68172 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,161759680002903855233279536692087340488490951172919682458661246992384,6272084587086737766115289681027680207245312⟩, show Valid 2652 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,637518145000209765079730819286098452134661853462759735296,11484795286338977163218944⟩, show Valid 60996 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,4597486622597666577733497073020759296663831487111495680,9801728⟩, show Valid 50388 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 1158924 _ from by decide +kernel⟩
  · exact ⟨⟨131,137,17924322,25353012004564588038730158182400⟩, show Valid 132 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,4582759574268934354856677911113133892467239618365332220041796805248155648,996920996848057112797594004799033344⟩, show Valid 3036 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3451873640166137784477630750068097291881619080802747901326613595291671,348450057571288092647011807602787371905024⟩, show Valid 2508 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 57684 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,5300541195209327284861204505822238817433841601994532391322494708931264512,12195720030659399832574614289513040287469568⟩, show Valid 2244 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,526795342172649297719137782152750527676661246927568896,2656331146614178156544⟩, show Valid 51612 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 42636 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 980628 _ from by decide +kernel⟩
  · exact ⟨⟨1709,1721,2315255811,6442741760⟩, show Valid 1716 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689312,2147586048⟩, show Valid 39468 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120728461312,6442553344⟩, show Valid 32604 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 749892 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,4597486622597666577733497073020759302428439250663899136,35198340534272⟩, show Valid 29172 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 670956 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 554268 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 12748164 _ from by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem checked29 : ∀ (e f g h i : Fin 2), ∃ b, Valid (2 ^ 2 * 3 ^ 1 * 5 ^ 0 * 7 ^ 1 * 11 ^ (e:ℕ) * 13 ^ (f:ℕ) * 17 ^ (g:ℕ) * 19 ^ (h:ℕ) * 23 ^ (i:ℕ)) b := by
  apply both <;> apply both <;> apply both <;> apply both <;> apply both
  · exact ⟨⟨83,89,11534498,368934881476338520064⟩, show Valid 84 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,938637506454525794331025531310318356032564358472675545624180572109045760,8711229237264224039435901575128536340410368⟩, show Valid 1932 _ from by decide +kernel⟩
  · exact ⟨⟨1583,1597,2305843009214447619,1393796574908163946345982392040522594439168⟩, show Valid 1596 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,4597486622597666577733497073020759296663831487111495680,9801728⟩, show Valid 36708 _ from by decide +kernel⟩
  · exact ⟨⟨1427,1429,2,4096⟩, show Valid 1428 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,319703483168793469348625888905953289184116473856,140737491865600⟩, show Valid 32844 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 27132 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 624036 _ from by decide +kernel⟩
  · exact ⟨⟨1091,1093,2,4096⟩, show Valid 1092 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,161759680002903838768002090522120442497814436366989242500742222184448,12161024⟩, show Valid 25116 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831749266378634381230080,3510272⟩, show Valid 20748 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 477204 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 18564 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 426972 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 352716 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 8112468 _ from by decide +kernel⟩
  · exact ⟨⟨919,929,2097157,1073762304⟩, show Valid 924 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2664946362643000280343277240972214272,24696164352⟩, show Valid 21252 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,21904956667059894833166949758206108378325463495177878895841941389312,13600415470664578220527616⟩, show Valid 17556 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 403788 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,5309168377268641193484185947056601831956471568411901603366385879718297600,50478813184⟩, show Valid 15708 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 361284 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 298452 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 6864396 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991763259880404719302334218240,19330863104⟩, show Valid 12012 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 276276 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 228228 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 5249244 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 204204 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 4696692 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 3879876 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 89237148 _ from by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem checked30 : ∀ (e f g h i : Fin 2), ∃ b, Valid (2 ^ 2 * 3 ^ 1 * 5 ^ 1 * 7 ^ 0 * 11 ^ (e:ℕ) * 13 ^ (f:ℕ) * 17 ^ (g:ℕ) * 19 ^ (h:ℕ) * 23 ^ (i:ℕ)) b := by
  apply both <;> apply both <;> apply both <;> apply both <;> apply both
  · exact ⟨⟨59,61,2,4096⟩, show Valid 60 _ from by decide +kernel⟩
  · exact ⟨⟨1373,1381,2147582112,2148560896⟩, show Valid 1380 _ from by decide +kernel⟩
  · exact ⟨⟨1129,1151,6338253014127657087174857195520,1106804644445123031040⟩, show Valid 1140 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,5300541194335152988749892502228755550140907682196688628242883256686477312,57174617591808⟩, show Valid 26220 _ from by decide +kernel⟩
  · exact ⟨⟨1019,1021,2,4096⟩, show Valid 1020 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,223007454643762222985188928534097735620493312,32212357120⟩, show Valid 23460 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,5300541194335152988749892502228755550140907682196688620172432724443791360,5381656576⟩, show Valid 19380 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 445740 _ from by decide +kernel⟩
  · exact ⟨⟨773,787,7899993193054208,45635421608216258502259827044352⟩, show Valid 780 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,251088666902089828220009310425379677403390881610048499351552,22033192030208⟩, show Valid 17940 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991578294226544916524783632384,74766790791168⟩, show Valid 14820 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 340860 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831749266378634381230080,3510272⟩, show Valid 13260 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 304980 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 251940 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 5794620 _ from by decide +kernel⟩
  · exact ⟨⟨659,661,2,4096⟩, show Valid 660 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,8424983333484574935833442214696293041503177463789736514468660117504,48320319488⟩, show Valid 15180 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3291009114642412084319694945126742144944641226722864565697118208,127543355551744⟩, show Valid 12540 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 288420 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,4597486622597666577733497073020759296663831487116738560,5378510848⟩, show Valid 11220 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831749266378634381230080,3510272⟩, show Valid 258060 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 213180 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 4903140 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,18979802453674050415445578621261822652696739313706597953919559856553984,3467987885878874050560⟩, show Valid 8580 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 197340 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 163020 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 3749460 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 145860 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 3354780 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 2771340 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 63740820 _ from by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem checked31 : ∀ (e f g h i : Fin 2), ∃ b, Valid (2 ^ 2 * 3 ^ 1 * 5 ^ 1 * 7 ^ 1 * 11 ^ (e:ℕ) * 13 ^ (f:ℕ) * 17 ^ (g:ℕ) * 19 ^ (h:ℕ) * 23 ^ (i:ℕ)) b := by
  apply both <;> apply both <;> apply both <;> apply both <;> apply both
  · exact ⟨⟨419,421,2,4096⟩, show Valid 420 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,8424983333484574935833442214696293041503177463789736514465438990336,48319533056⟩, show Valid 9660 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,8424983333484574935849141939316058600194818609453680960965649104899,2287396265188303147008⟩, show Valid 7980 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 183540 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,7482888383134225599658857913339127550494598972309504,959230691870480371712⟩, show Valid 7140 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 164220 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 135660 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 3120180 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,10989525523549289003290364987686436987475786035221050163200,25353012004564588201468625260544⟩, show Valid 5460 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 125580 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 103740 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 2386020 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 92820 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 2134860 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 1763580 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 40562340 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,377439253340108957125338234912819262096430244567781421912964578946048,457069171020691527282388494569541632⟩, show Valid 4620 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569837648765717707617206272,16106229760⟩, show Valid 106260 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 87780 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 2018940 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 78540 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 1806420 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 1492260 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 34321980 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 60060 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 1381380 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 1141140 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 26246220 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 1021020 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 23483460 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 19399380 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 446185740 _ from by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem checked32 : ∀ (e f g h i : Fin 2), ∃ b, Valid (2 ^ 2 * 3 ^ 2 * 5 ^ 0 * 7 ^ 0 * 11 ^ (e:ℕ) * 13 ^ (f:ℕ) * 17 ^ (g:ℕ) * 19 ^ (h:ℕ) * 23 ^ (i:ℕ)) b := by
  apply both <;> apply both <;> apply both <;> apply both <;> apply both
  · exact ⟨⟨31,37,3327330,15211807202886326770554411159552⟩, show Valid 36 _ from by decide +kernel⟩
  · exact ⟨⟨827,829,2,4096⟩, show Valid 828 _ from by decide +kernel⟩
  · exact ⟨⟨683,691,2147490819,13194139824128⟩, show Valid 684 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,4936513671963618126464907572933873805934777716608736855783899138,519229685853482762853049657629347840⟩, show Valid 15732 _ from by decide +kernel⟩
  · exact ⟨⟨607,613,2097171,20769187434139310514121985316900864⟩, show Valid 612 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,7099653961894451671531593617070532524507136,31145955328⟩, show Valid 14076 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,11794976666878421372521261995864217522013776232822700243541374795776,2582544368231433736192⟩, show Valid 11628 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 267444 _ from by decide +kernel⟩
  · exact ⟨⟨467,479,2370821947395,8590233600⟩, show Valid 468 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3213876089406573546581117146634152938083532845388105745694720,706152372760736557480204675385298944⟩, show Valid 10764 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3291009114642412084309938369102384997320219349978580907538251776,6729728⟩, show Valid 8892 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 204516 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3533694129556768659166595001485837035642651781105985534967018489917898752,811656770033847570432⟩, show Valid 7956 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 182988 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 151164 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 3476772 _ from by decide +kernel⟩
  · exact ⟨⟨389,397,3221233186,10141204801825835225167767015424⟩, show Valid 396 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,21391559248240669629746377093949934606436976868283510794613686272,12995952560857281888407552⟩, show Valid 9108 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,12078056106883486628010822758984797200245432271145269970217864299282435,4533471823761567591534592⟩, show Valid 7524 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,18119358132262122872329516904140914284303360,8764712192206064737947648⟩, show Valid 173052 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,8227522786606030210774845915445208516483511077434277951124275200,46174408704⟩, show Valid 6732 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 154836 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 127908 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 2941884 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,28644943333847554781833713286537040606702756239088614398427039531008,228177108041081292396973550047232⟩, show Valid 5148 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 118404 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 97812 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 2249676 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807619618118828032,9663778816⟩, show Valid 87516 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 2012868 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 1662804 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 38244492 _ from by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem checked33 : ∀ (e f g h i : Fin 2), ∃ b, Valid (2 ^ 2 * 3 ^ 2 * 5 ^ 0 * 7 ^ 1 * 11 ^ (e:ℕ) * 13 ^ (f:ℕ) * 17 ^ (g:ℕ) * 19 ^ (h:ℕ) * 23 ^ (i:ℕ)) b := by
  apply both <;> apply both <;> apply both <;> apply both <;> apply both
  · exact ⟨⟨251,257,2195815,147573956987723993088⟩, show Valid 252 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,1269921331100472868387858112493688494295206346852971495934634400454705152,16725559002789539948459287651672992344616960⟩, show Valid 5796 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,579217615166590050387838155550552381919817815145788190655023939584,6350107180105299872026624⟩, show Valid 4788 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745813243620094902272,11811262464⟩, show Valid 110124 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,565642191579164579845266045903692985559323906081269317441159168,3099053004400391221248⟩, show Valid 4284 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,161759680002903838768002090522120442497814436366989242500742222184448,12161024⟩, show Valid 98532 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 81396 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 1872108 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3533694129556769296684740001695602112715015075635021508200266518899982336,65917842697843806837523144445952⟩, show Valid 3276 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 75348 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 62244 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 1431612 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 55692 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 1280916 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 1058148 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 24337404 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,377439253340109483920680383867572548568702174666099150055676428948480,35494216809046754590835229429760⟩, show Valid 2772 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455995283651863663754945258061824,5083136⟩, show Valid 63756 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614123781914624,1937408⟩, show Valid 52668 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 1211364 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120584806400,1742245718635204932932477990050653242757120⟩, show Valid 47124 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 1083852 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 895356 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 20593188 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560787456,1150976⟩, show Valid 36036 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 828828 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 684684 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 15747732 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 612612 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 14090076 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 11639628 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 267711444 _ from by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem checked34 : ∀ (e f g h i : Fin 2), ∃ b, Valid (2 ^ 2 * 3 ^ 2 * 5 ^ 1 * 7 ^ 0 * 11 ^ (e:ℕ) * 13 ^ (f:ℕ) * 17 ^ (g:ℕ) * 19 ^ (h:ℕ) * 23 ^ (i:ℕ)) b := by
  apply both <;> apply both <;> apply both <;> apply both <;> apply both
  · exact ⟨⟨179,181,2,4096⟩, show Valid 180 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,21908247676174537245251259696572552307327500704906035567997831086087,81129652015022152364776011247616⟩, show Valid 4140 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3072473970114911943645580907998873355009537807362293760,25353012004564588060757977354240⟩, show Valid 3420 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569837648765717707617206272,16106229760⟩, show Valid 78660 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3401257919987530375756918966944006179433187482002028222741291728907,893201824730128869018802493335195648⟩, show Valid 3060 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,8424983484135016585113780546755239198487171450246267181602267201760,8844421992448⟩, show Valid 70380 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120795570176,26388279169024⟩, show Valid 58140 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 1337220 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,10727468788915717397908032939523483842941585308891742208,162727727591424⟩, show Valid 2340 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 53820 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689155,364544⟩, show Valid 44460 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 1022580 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831746059815699693436928,52776558235648⟩, show Valid 39780 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 914940 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 755820 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 17383860 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3459298157682885932572291006640027654810618224783127328024229992988672,830767497371921125792285625357627392⟩, show Valid 1980 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 45540 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,4597486622597666577733497073020759296663831487111495680,9801728⟩, show Valid 37620 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,8424983333484574935833442214696293041503177463789736514465438892032,48318484480⟩, show Valid 865260 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569832004062031152494411776,61572651257856⟩, show Valid 33660 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 774180 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 639540 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 14709420 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,8424983333484574935833442214696293041503177463789736620018555158528,48321105920⟩, show Valid 25740 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 592020 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 489060 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 11248380 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 437580 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 10064340 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 8314020 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 191222460 _ from by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem checked35 : ∀ (e f g h i : Fin 2), ∃ b, Valid (2 ^ 2 * 3 ^ 2 * 5 ^ 1 * 7 ^ 1 * 11 ^ (e:ℕ) * 13 ^ (f:ℕ) * 17 ^ (g:ℕ) * 19 ^ (h:ℕ) * 23 ^ (i:ℕ)) b := by
  apply both <;> apply both <;> apply both <;> apply both <;> apply both
  · exact ⟨⟨0,0,3369994198064594023849142720655802238780681271002112028587402985472,2439144400906672254720108181836037964091392⟩, show Valid 1260 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 28980 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,4936513671963618126464907550330521450674641853231770174347018240,1549526502196982419456⟩, show Valid 23940 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 550620 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991840631129401291055694872576,79164837302272⟩, show Valid 21420 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 492660 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 406980 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 9360540 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2787597137500315247439583495502226029281280,6672384⟩, show Valid 16380 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 376740 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 311220 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 7158060 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 278460 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 6404580 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 5290740 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 121687020 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,4597486622597666577733497073021477096369227673183977472,332306998946228968225951765079887872⟩, show Valid 13860 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 318780 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 263340 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 6056820 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 235620 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 5419260 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 4476780 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 102965940 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 180180 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 4144140 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 3423420 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 78738660 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 3063060 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 70450380 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 58198140 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 1338557220 _ from by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem checked36 : ∀ (e f g h i : Fin 2), ∃ b, Valid (2 ^ 3 * 3 ^ 0 * 5 ^ 0 * 7 ^ 0 * 11 ^ (e:ℕ) * 13 ^ (f:ℕ) * 17 ^ (g:ℕ) * 19 ^ (h:ℕ) * 23 ^ (i:ℕ)) b := by
  apply both <;> apply both <;> apply both <;> apply both <;> apply both
  · exact ⟨⟨7,11,5218,3221753856⟩, show Valid 8 _ from by decide +kernel⟩
  · exact ⟨⟨181,191,2302471592967,1045347431181122959759929515892559023476736⟩, show Valid 184 _ from by decide +kernel⟩
  · exact ⟨⟨151,157,2104435,20769187434139310514135179456958464⟩, show Valid 152 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,8999877236214898317365789337759379709170646771081215581026271623336951808,519229685853482762853177228896923648⟩, show Valid 3496 _ from by decide +kernel⟩
  · exact ⟨⟨131,137,17924322,25353012004564588038730158182400⟩, show Valid 136 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3450894564954527069406658848387057387166430015374840245348468701266656,696898287580847046194127880413789230133248⟩, show Valid 3128 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,895064490652261967981784880801238172237672429438818994005999621,124828089918066802079952497526804480⟩, show Valid 2584 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 59432 _ from by decide +kernel⟩
  · exact ⟨⟨103,107,98,528384⟩, show Valid 104 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,165641912322973530898764440064711273658190584631412741105677264897441792,560833978560529702265699060192251904⟩, show Valid 2392 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,8834235481860359788270412550816730946697877052228995828947240281986072576,20282421090586779115109762568192⟩, show Valid 1976 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991685888624490618521332482048,4820992⟩, show Valid 45448 _ from by decide +kernel⟩
  · exact ⟨⟨1759,1777,252203778159149061,52777633222656⟩, show Valid 1768 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991573458523266458008084807680,4558848⟩, show Valid 40664 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,12078056106883486628013745762259473627589793274869956787065512901214208,7555786372798140528070656⟩, show Valid 33592 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 772616 _ from by decide +kernel⟩
  · exact ⟨⟨83,89,11534498,368934881476338520064⟩, show Valid 88 _ from by decide +kernel⟩
  · exact ⟨⟨2017,2027,105461579776,26388281192448⟩, show Valid 2024 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,12078064334406273760839298709754689450392104541660007753228905900674048,3136042812869396183519159734370100728172544⟩, show Valid 1672 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,157968437502835780046877041528164104469912474846631281002262036480,26388290703360⟩, show Valid 38456 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,33573545103973946110286182823982353054106223354703423049068420213824815127,348450161543990326690121665673335327879168⟩, show Valid 1496 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,257110087081438444086713937433042007973387766587723366960988576,604462909842544060633088⟩, show Valid 34408 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,137015778502430604573165284812959147213472137216,6450941952⟩, show Valid 28424 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 653752 _ from by decide +kernel⟩
  · exact ⟨⟨1129,1151,6338253014127657087174857195520,1106804644445123031040⟩, show Valid 1144 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3450873173395429013289301056468929749048114549841422870616233954246656,1844674460147523448832⟩, show Valid 26312 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,8834235323891921647916487503714592581920490600552762399500377038925070336,52619743232⟩, show Valid 21736 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689248,626688⟩, show Valid 499928 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,27768531109289813901861585280132823975455897944064,685383185326597246966025528346513408⟩, show Valid 19448 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 447304 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614223639904256,2199552⟩, show Valid 369512 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 8498776 _ from by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem checked37 : ∀ (e f g h i : Fin 2), ∃ b, Valid (2 ^ 3 * 3 ^ 0 * 5 ^ 0 * 7 ^ 1 * 11 ^ (e:ℕ) * 13 ^ (f:ℕ) * 17 ^ (g:ℕ) * 19 ^ (h:ℕ) * 23 ^ (i:ℕ)) b := by
  apply both <;> apply both <;> apply both <;> apply both <;> apply both
  · exact ⟨⟨53,59,105634,13196288069632⟩, show Valid 56 _ from by decide +kernel⟩
  · exact ⟨⟨1283,1289,2195456,1069056⟩, show Valid 1288 _ from by decide +kernel⟩
  · exact ⟨⟨1063,1069,2,4096⟩, show Valid 1064 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2923003274671110432377864076542892688733928161280,109951164485632⟩, show Valid 24472 _ from by decide +kernel⟩
  · exact ⟨⟨947,953,2102272,3221245952⟩, show Valid 952 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991573458523266458386042093568,590295810363005177856⟩, show Valid 21896 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 18088 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689157,1073844224⟩, show Valid 416024 _ from by decide +kernel⟩
  · exact ⟨⟨727,733,98,528384⟩, show Valid 728 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,1269921327809466875438862771999354610450311625206970287762362502215630853,16725558898897967356151788704596223369310208⟩, show Valid 16744 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,1000466770851293273630221262997527563021076864828483014924039094272,913844247102129662621367353947295744⟩, show Valid 13832 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 318136 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,377440127514405034016048106045655846094491968661605524920785409409024,212965300838342539653756284407808⟩, show Valid 12376 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689248,626688⟩, show Valid 284648 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120661352448,1675264⟩, show Valid 235144 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 5408312 _ from by decide +kernel⟩
  · exact ⟨⟨613,617,2048,12288⟩, show Valid 616 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,137015778502430604573436084602381193770048684045,303264472650949874257920⟩, show Valid 14168 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658459794521632430495818610670305280,5607424⟩, show Valid 11704 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 269192 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3213876088517980551083933489278295892883647452555675586014208,221361038855004917760⟩, show Valid 10472 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 240856 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 198968 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 4576264 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,526795342172649297719137782158795156774628839684836352,2656331146632429932544⟩, show Valid 8008 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 184184 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991685888624490618521332482048,4820992⟩, show Valid 152152 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 3499496 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831856488078562817998848,3772416⟩, show Valid 136136 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 3131128 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 2586584 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 59491432 _ from by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem checked38 : ∀ (e f g h i : Fin 2), ∃ b, Valid (2 ^ 3 * 3 ^ 0 * 5 ^ 1 * 7 ^ 0 * 11 ^ (e:ℕ) * 13 ^ (f:ℕ) * 17 ^ (g:ℕ) * 19 ^ (h:ℕ) * 23 ^ (i:ℕ)) b := by
  apply both <;> apply both <;> apply both <;> apply both <;> apply both
  · exact ⟨⟨37,41,2163,20769187434139310514121985317416960⟩, show Valid 40 _ from by decide +kernel⟩
  · exact ⟨⟨919,929,2097157,1073762304⟩, show Valid 920 _ from by decide +kernel⟩
  · exact ⟨⟨757,761,2144,536576⟩, show Valid 760 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,8424988155132385287035312379529510847760761688768049247716047323488,192682891234838443054903683551232⟩, show Valid 17480 _ from by decide +kernel⟩
  · exact ⟨⟨677,683,2048,12288⟩, show Valid 680 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807790042421133312,10737520640⟩, show Valid 15640 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3213876088517980551083930830822304129623770506600990151540736,26845810688⟩, show Valid 12920 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 297160 _ from by decide +kernel⟩
  · exact ⟨⟨509,521,5629499534837763,83076749736557242056487953078956032⟩, show Valid 520 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,157968437502838789278748305861260369844337785292080173747974176768,2434970217756516036608⟩, show Valid 11960 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3369993333393829974333376885884099974183567632182198681830409895943,4424893386752⟩, show Valid 9880 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 227240 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,251084069415467230553434235384298254281133876529152962592768,5923635443359696771970425166172263976112128⟩, show Valid 8840 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 203320 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 167960 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 3863080 _ from by decide +kernel⟩
  · exact ⟨⟨439,443,2149,1074278400⟩, show Valid 440 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,1269924697802797130717969412169663038542162250594766439707080230501886976,16725559168897403999963046749088952545366016⟩, show Valid 10120 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,157968437505900771128608819248868482511567841238408550048845529088,1033017668154590121984⟩, show Valid 8360 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 192280 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,5055349954212658994321308013629261564567472616040112399433578053632,9973638012005430131527680⟩, show Valid 7480 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991573458523266458008084807680,4558848⟩, show Valid 172040 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 142120 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 3268760 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,343279001153959104274928190073242715653864021377216937984,167131140689920⟩, show Valid 5720 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 131560 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658456110412075517204120510876614656,5345280⟩, show Valid 108680 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 2499640 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 97240 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 2236520 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 1847560 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 42493880 _ from by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem checked39 : ∀ (e f g h i : Fin 2), ∃ b, Valid (2 ^ 3 * 3 ^ 0 * 5 ^ 1 * 7 ^ 1 * 11 ^ (e:ℕ) * 13 ^ (f:ℕ) * 17 ^ (g:ℕ) * 19 ^ (h:ℕ) * 23 ^ (i:ℕ)) b := by
  apply both <;> apply both <;> apply both <;> apply both <;> apply both
  · exact ⟨⟨277,281,2048,12288⟩, show Valid 280 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3369993333393829974333376885884099974302409875953494983142975471616,2115620184374006416330752⟩, show Valid 6440 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,15331764982445795250436935713740102765117440,2139822391715147649024⟩, show Valid 5320 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 122360 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,22969011842118996284582867509657941686727551548654593339007438578278989824,9059677736903065666058226838542620362641408⟩, show Valid 4760 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,165641912322973530898434140694648613517282606901921023131514701931872256,12685312⟩, show Valid 109480 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,157968437502835780046877041528164104469912474846631281002027155456,11636736⟩, show Valid 90440 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 2080120 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,27768754116741799208092997014079686333350572720128,685383185326597246966025547673341952⟩, show Valid 3640 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 83720 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 69160 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 1590680 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,147119571923125330405059770796069919658867413834046373888,21484900352⟩, show Valid 61880 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 1423240 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 1175720 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 27041560 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3138550868013043865090700528349895511781078031828260716544,1393797052624827943554688805016883282997248⟩, show Valid 3080 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 70840 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120563834880,1413120⟩, show Valid 58520 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 1345960 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,143671456956177083129551025365173231771870913265401856,9539584⟩, show Valid 52360 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 1204280 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 994840 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 22881320 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 40040 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 920920 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 760760 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 17497480 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 680680 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 15655640 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 12932920 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 297457160 _ from by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem checked40 : ∀ (e f g h i : Fin 2), ∃ b, Valid (2 ^ 3 * 3 ^ 1 * 5 ^ 0 * 7 ^ 0 * 11 ^ (e:ℕ) * 13 ^ (f:ℕ) * 17 ^ (g:ℕ) * 19 ^ (h:ℕ) * 23 ^ (i:ℕ)) b := by
  apply both <;> apply both <;> apply both <;> apply both <;> apply both
  · exact ⟨⟨23,29,7451810,906694364732964262121472⟩, show Valid 24 _ from by decide +kernel⟩
  · exact ⟨⟨547,557,2102272,3221245952⟩, show Valid 552 _ from by decide +kernel⟩
  · exact ⟨⟨449,457,2315255811,6442741760⟩, show Valid 456 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3064991081731777720704378041655365985948907121789632672,39584572788736⟩, show Valid 10488 _ from by decide +kernel⟩
  · exact ⟨⟨401,409,2147581952,1077248⟩, show Valid 408 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,12368091213128693210921850507290969445856384918139726779789751293231235074,126765068183072222763938720780288⟩, show Valid 9384 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,5322971869962222321059055458781155882861373786369540560492472020886355975,14206132759073311701700608⟩, show Valid 7752 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 178296 _ from by decide +kernel⟩
  · exact ⟨⟨311,313,2,4096⟩, show Valid 312 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,8834235323891921647916487506569087968537023233857876828955744864292569088,74819410718720⟩, show Valid 7176 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3450873173395286491204000528805402828301636962074622516215900199190528,7555786372705794445996032⟩, show Valid 5928 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,386497795420271572096346328287513427995718094011373392896715477093548032,211106233683968⟩, show Valid 136344 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,18534966547542154452479329031812008532307982620442759184926180900867,11847270886719393551499957118926328527491072⟩, show Valid 5304 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689155,364544⟩, show Valid 121992 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,5300541194695107110663906323950155058825328105161662090779778319546056704,184717966413824⟩, show Valid 100776 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 2317848 _ from by decide +kernel⟩
  · exact ⟨⟨263,269,2051,274432⟩, show Valid 264 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,4597514391128993645604461945575721622584375488028879879,685494738579417552514290537974829056⟩, show Valid 6072 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3533694129556768659166595001485837035642651781105985940783008710110740493,303264472602581024575488⟩, show Valid 5016 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 115368 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,38754923334033642191456431854168452793250520365696178314950287032320,15680211467716844396392301910530669606703104⟩, show Valid 4488 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,18979802453674050415445578621261822652696541243300308834311062176137216,3467987885857395806208⟩, show Valid 103224 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,161759680002903838768002090522120442497814436366989242500742222184448,12161024⟩, show Valid 85272 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 1961256 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,5300541197626162103392304586538693927227747173728839161688391885269237760,1844674508539996581888⟩, show Valid 3432 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 78936 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,335233399564413190424466098216583789746756987046068224,158329680269312⟩, show Valid 65208 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 1499784 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,5300541194335152988749892502228755550140907682196688620172432724438548485,1086689280⟩, show Valid 58344 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 1341912 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 1108536 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 25496328 _ from by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem checked41 : ∀ (e f g h i : Fin 2), ∃ b, Valid (2 ^ 3 * 3 ^ 1 * 5 ^ 0 * 7 ^ 1 * 11 ^ (e:ℕ) * 13 ^ (f:ℕ) * 17 ^ (g:ℕ) * 19 ^ (h:ℕ) * 23 ^ (i:ℕ)) b := by
  apply both <;> apply both <;> apply both <;> apply both <;> apply both
  · exact ⟨⟨167,173,625059,83076749737161704966295255855149056⟩, show Valid 168 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,6570462522144616751690327852125849465416438777814150690393022401878163461,16725558899085579651637093634054352923889664⟩, show Valid 3864 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,378439720110960250406275940667926871584960022230342026180055942561803,913905094336380857608083667395907584⟩, show Valid 3192 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,5300541194335152988749892502228755550140907682196688620172432724438548480,12947456⟩, show Valid 73416 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,8834236535651762062735874484400154768898815133089228672254179699637583872,15331762718604364671146427186734720696569856⟩, show Valid 2856 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,10984928036926691336715289946604986059924929641932621086723,171523814297600⟩, show Valid 65688 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 54264 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 1248072 _ from by decide +kernel⟩
  · exact ⟨⟨2179,2203,6338755914282106693323912642560,124615124610276029272997765738156032⟩, show Valid 2184 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,276069853871622551497390234491081020756500350456647208014115089512660992,51539709952⟩, show Valid 50232 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,263280729171392967064498552377969550145863627403867302806073376771,140784733360128⟩, show Valid 41496 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 954408 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,257110087081438444086713937433163702431006134835404657716625408,45103026176⟩, show Valid 37128 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 853944 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 705432 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 16224936 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,22972462715293557538650728305713611015417242815849633710660372551608303635,13937965769916744743622999985002403464671232⟩, show Valid 1848 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,161759680002903838768002090522120442504152689368130389508225738440704,17614746783744⟩, show Valid 42504 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831749266378634381230080,3510272⟩, show Valid 35112 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 807576 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560787456,1150976⟩, show Valid 31416 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 722568 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 596904 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 13728792 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,526795342172649297719137782152750527682185193345515523,2656331146625986957312⟩, show Valid 24024 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 552552 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560787456,1150976⟩, show Valid 456456 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 10498488 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 408408 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 9393384 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 7759752 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 178474296 _ from by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem checked42 : ∀ (e f g h i : Fin 2), ∃ b, Valid (2 ^ 3 * 3 ^ 1 * 5 ^ 1 * 7 ^ 0 * 11 ^ (e:ℕ) * 13 ^ (f:ℕ) * 17 ^ (g:ℕ) * 19 ^ (h:ℕ) * 23 ^ (i:ℕ)) b := by
  apply both <;> apply both <;> apply both <;> apply both <;> apply both
  · exact ⟨⟨113,127,2485987375722169075,696898308223269408521817825593635660156928⟩, show Valid 120 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,607353678517569616359249597612155960520075652251346573612777513825600243,696898308319610852933188919557746822893568⟩, show Valid 2760 _ from by decide +kernel⟩
  · exact ⟨⟨2273,2281,2147582112,2148560896⟩, show Valid 2280 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689155,364544⟩, show Valid 52440 _ from by decide +kernel⟩
  · exact ⟨⟨2039,2053,21905510786553348099,269999436643811036683585809119744000⟩, show Valid 2040 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,7482888383134225599658857913339114868252495180726272,37581066240⟩, show Valid 46920 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 38760 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 891480 _ from by decide +kernel⟩
  · exact ⟨⟨1559,1567,17825794,25353012004564588029934064111616⟩, show Valid 1560 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,5300541194335152988749892502228755550140907682196688620172432724438548480,12947456⟩, show Valid 35880 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,223007454643762222985188928534105432201887744,39614630957056⟩, show Valid 29640 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 681720 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689155,364544⟩, show Valid 26520 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 609960 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 503880 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 11589240 _ from by decide +kernel⟩
  · exact ⟨⟨1319,1321,2,4096⟩, show Valid 1320 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,251084069415467230553434235384298226475840025498235057471488,42952396800⟩, show Valid 30360 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,10230511461318978883417363660759788751712088489984,145135534968832⟩, show Valid 25080 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 576840 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,5300541194335152988749892502228755550140907682196688620172608646298992640,10750365696⟩, show Valid 22440 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689155,364544⟩, show Valid 516120 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 426360 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 9806280 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569837648765717707617206275,16106491904⟩, show Valid 17160 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 394680 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807719673676955648,2723840⟩, show Valid 326040 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 7498920 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 291720 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 6709560 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 5542680 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 127481640 _ from by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem checked43 : ∀ (e f g h i : Fin 2), ∃ b, Valid (2 ^ 3 * 3 ^ 1 * 5 ^ 1 * 7 ^ 1 * 11 ^ (e:ℕ) * 13 ^ (f:ℕ) * 17 ^ (g:ℕ) * 19 ^ (h:ℕ) * 23 ^ (i:ℕ)) b := by
  apply both <;> apply both <;> apply both <;> apply both <;> apply both
  · exact ⟨⟨839,853,5629740488589314,1813388729457139945312256⟩, show Valid 840 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807719673676955648,2723840⟩, show Valid 19320 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,4597486622597666577733497073020759296663831487111725056,17592195846144⟩, show Valid 15960 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 367080 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,8424983333484574935833443216487581256746013899964580793591053418499,9756576024357147624421876744283706477613056⟩, show Valid 14280 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 328440 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 271320 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 6240360 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,5300541194335404072819307970306737299261999668231690008750849023046320128,623075623024179315423659602469031936⟩, show Valid 10920 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 251160 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 207480 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 4772040 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807719673676955648,2723840⟩, show Valid 185640 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 4269720 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 3527160 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 81124680 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,377439253340108957150183739052902837496397754764237055908945040769027,394781891127877026049517595983712256⟩, show Valid 9240 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120565932032,5368811520⟩, show Valid 212520 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 175560 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 4037880 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 157080 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 3612840 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 2984520 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 68643960 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 120120 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 2762760 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 2282280 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 52492440 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 2042040 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 46966920 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 38798760 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 892371480 _ from by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem checked44 : ∀ (e f g h i : Fin 2), ∃ b, Valid (2 ^ 3 * 3 ^ 2 * 5 ^ 0 * 7 ^ 0 * 11 ^ (e:ℕ) * 13 ^ (f:ℕ) * 17 ^ (g:ℕ) * 19 ^ (h:ℕ) * 23 ^ (i:ℕ)) b := by
  apply both <;> apply both <;> apply both <;> apply both <;> apply both
  · exact ⟨⟨71,73,2,4096⟩, show Valid 72 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3533694129574444977663938937774471859098585152405483050753436139529437201,8711228593181095277039966145861984114905088⟩, show Valid 1656 _ from by decide +kernel⟩
  · exact ⟨⟨1367,1373,7340034,21990232559616⟩, show Valid 1368 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658462329822832886954621604076716032,22548680704⟩, show Valid 31464 _ from by decide +kernel⟩
  · exact ⟨⟨1223,1229,162,2147487744⟩, show Valid 1224 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,386497795420271572096353638650195469251456870337024786114611089802002432,211141672693760⟩, show Valid 28152 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,18798244062837457825578367941537830624914344360743823973015070179331,3320413933314964295680⟩, show Valid 23256 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 534888 _ from by decide +kernel⟩
  · exact ⟨⟨929,937,2315256032,8802535501824⟩, show Valid 936 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3291009114642412084309938369102384997320219349978580907538251943,4400200724480⟩, show Valid 21528 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,130671087353631939801681656867919721660416,6449893376⟩, show Valid 17784 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 409032 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,245199286538542217339993980335619301124805874047894159360,590295810399507943424⟩, show Valid 15912 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 365976 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 302328 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 6953544 _ from by decide +kernel⟩
  · exact ⟨⟨787,797,2097152,20480⟩, show Valid 792 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3533694129556768659166828841747809980109564370679862382079456500963606528,81129638414606681735407937720320⟩, show Valid 18216 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120574320640,1511157274518286468485120⟩, show Valid 15048 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,18999521285304396392639472657057486869647683747840,9973638011820690691428352⟩, show Valid 346104 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,335233399564413190424344403759150774383528089346899971,158346854633472⟩, show Valid 13464 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 309672 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 255816 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 5883768 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,10230511461318978883421077481062112333273881378816,145150572335104⟩, show Valid 10296 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 236808 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569945082603202992045817856,4296704⟩, show Valid 195624 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 4499352 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 175032 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 4025736 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 3325608 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 76488984 _ from by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem checked45 : ∀ (e f g h i : Fin 2), ∃ b, Valid (2 ^ 3 * 3 ^ 2 * 5 ^ 0 * 7 ^ 1 * 11 ^ (e:ℕ) * 13 ^ (f:ℕ) * 17 ^ (g:ℕ) * 19 ^ (h:ℕ) * 23 ^ (i:ℕ)) b := by
  apply both <;> apply both <;> apply both <;> apply both <;> apply both
  · exact ⟨⟨503,509,428035,1208925819614629174980608⟩, show Valid 504 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,5300541194335152988749892502228755550140907682197104188422925253217353728,1180591620717424250880⟩, show Valid 11592 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,5300541194335152988749892502228755550140907682212404655827422903709892608,5137934733362178300416000⟩, show Valid 9576 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 220248 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3064991401435260886839391398711423142635809980312190976,140745011253248⟩, show Valid 8568 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 197064 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 162792 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 3744216 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,140304157401550053432946201188452319934368685490193,5070602401429426519245591252992⟩, show Valid 6552 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 150696 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,161759680002903838768002090522120442497814436366989242500742222184448,12161024⟩, show Valid 124488 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 2863224 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569945082603202992045817856,4296704⟩, show Valid 111384 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 2561832 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 2116296 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 48674808 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,18979802453674050415445578621261822652696541243300308834311062343909379,3467987885863838519296⟩, show Valid 5544 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831749266378634381230080,3510272⟩, show Valid 127512 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 105336 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 2422728 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 94248 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 2167704 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 1790712 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 41186376 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 72072 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 1657656 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 1369368 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 31495464 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 1225224 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 28180152 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 23279256 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 535422888 _ from by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem checked46 : ∀ (e f g h i : Fin 2), ∃ b, Valid (2 ^ 3 * 3 ^ 2 * 5 ^ 1 * 7 ^ 0 * 11 ^ (e:ℕ) * 13 ^ (f:ℕ) * 17 ^ (g:ℕ) * 19 ^ (h:ℕ) * 23 ^ (i:ℕ)) b := by
  apply both <;> apply both <;> apply both <;> apply both <;> apply both
  · exact ⟨⟨359,367,2458211,41538374868278916176149149986869248⟩, show Valid 360 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,1049065444712165695690082891066108169178095611160886032645099308596592640,996920996838686904677969644421484544⟩, show Valid 8280 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3533706925000206388864778798526200601600178526860492269922319432849293312,913844247102130843213185994191212544⟩, show Valid 6840 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,368593020839950153442713096895504969107702665647729503510654353408,193519415300096⟩, show Valid 157320 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,5300541195209327284826783212346590380368892888886560179866684010478436352,212965300838342539552633433460736⟩, show Valid 6120 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,359954121914013821721399511342876414534805216414959715668197376,184717953568768⟩, show Valid 140760 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 116280 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 2674440 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,12367929453448690947666218587141972408569128812383725363856461646494957568,11484795286554502920294400⟩, show Valid 4680 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,343279001153959104274928190073239088876405177489687576576,167125767524352⟩, show Valid 107640 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,150650441649280338332061604612975563818202338281257388998656,10588160⟩, show Valid 88920 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 2045160 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 79560 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 1829880 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 1511640 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 34767720 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3291009115169534802849349786416744413321382614898915588949671936,5140591064658321756041216⟩, show Valid 3960 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,335233399564413190424344403758961879724213303538352128,158329674502144⟩, show Valid 91080 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,5300541194335152988749892502228755550140907682196688620172432724438548480,12947456⟩, show Valid 75240 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 1730520 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560696320,13194139635712⟩, show Valid 67320 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 1548360 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 1279080 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 29418840 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 51480 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 1184040 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 978120 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 22496760 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 875160 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 20128680 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 16628040 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 382444920 _ from by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem checked47 : ∀ (e f g h i : Fin 2), ∃ b, Valid (2 ^ 3 * 3 ^ 2 * 5 ^ 1 * 7 ^ 1 * 11 ^ (e:ℕ) * 13 ^ (f:ℕ) * 17 ^ (g:ℕ) * 19 ^ (h:ℕ) * 23 ^ (i:ℕ)) b := by
  apply both <;> apply both <;> apply both <;> apply both <;> apply both
  · exact ⟨⟨0,0,377439253490759433196772878564927187184764203737106007132702575722509,12195720695080714832892124738479855799209984⟩, show Valid 2520 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,319703483168793469348625888902494524670295932928,140737488457728⟩, show Valid 57960 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991583129929823375041482457088,1254378597012249612288⟩, show Valid 47880 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 1101240 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,140304157183769338603545313772508985382389432713216,48378520637440⟩, show Valid 42840 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 985320 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 813960 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 18721080 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,251084069418390233828097370448701381057145495239054086635520,42956361728⟩, show Valid 32760 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 753480 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 622440 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 14316120 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 556920 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 12809160 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 10581480 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 243374040 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,5300541194335152988749892502228755550140907682196688620172432744839643136,145384312038975173598853897231110144⟩, show Valid 27720 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 637560 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 526680 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 12113640 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 471240 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 10838520 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 8953560 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 205931880 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 360360 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 8288280 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 6846840 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 157477320 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 6126120 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 140900760 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 116396280 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 2677114440 _ from by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem checked48 : ∀ (e f g h i : Fin 2), ∃ b, Valid (2 ^ 4 * 3 ^ 0 * 5 ^ 0 * 7 ^ 0 * 11 ^ (e:ℕ) * 13 ^ (f:ℕ) * 17 ^ (g:ℕ) * 19 ^ (h:ℕ) * 23 ^ (i:ℕ)) b := by
  apply both <;> apply both <;> apply both <;> apply both <;> apply both
  · exact ⟨⟨13,17,2151,4398047047680⟩, show Valid 16 _ from by decide +kernel⟩
  · exact ⟨⟨367,373,2,4096⟩, show Valid 368 _ from by decide +kernel⟩
  · exact ⟨⟨293,307,2327235111101497351,228461061777346099532673359648968704⟩, show Valid 304 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,351517697184577126049491268867956602368749643263443124355072,519229685853482762853225554782588928⟩, show Valid 6992 _ from by decide +kernel⟩
  · exact ⟨⟨271,277,2261105,5070602400912917605991108333568⟩, show Valid 272 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,1269921327820715441748675703928148358388979727463484634075741932056739840,16725558899024732418894694738949197402894336⟩, show Valid 6256 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,157971651378924298255787756305240787701217012458095199601921360096,3136042293670133939301652257131150812811264⟩, show Valid 5168 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 118864 _ from by decide +kernel⟩
  · exact ⟨⟨199,211,2653911834951685,2787593149816327895412785747976910288498688⟩, show Valid 208 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,607353690040922328675477781794576014423954885334309997804282382473233125,696898287454081980732319343662962957471744⟩, show Valid 4784 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,579577558298978543583273826447957598529461569953942988589428113408,7559032999733123178172416⟩, show Valid 3952 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745810991820281217024,2985984⟩, show Valid 90896 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,565642534858165733804370331465707025081177648516438472760754176,40564826766188766610845484838912⟩, show Valid 3536 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807617419095572480,2461696⟩, show Valid 81328 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3213876088517980551083941464646270408950753737057369315082240,7555786372591432342081536⟩, show Valid 67184 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 1545232 _ from by decide +kernel⟩
  · exact ⟨⟨173,179,2208,2147495936⟩, show Valid 176 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2923003278759837814673914074612424468462147993760,116623855222841779384652223352832⟩, show Valid 4048 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3450873178216096026494348757764413624756995927726412271272129768456192,2721927768597467656286208⟩, show Valid 3344 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614292359380992,8590036992⟩, show Valid 76912 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,143678764464363749624068970643817859113957089039353856,6953168137226708524740608⟩, show Valid 2992 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120563834880,1413120⟩, show Valid 68816 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,4707826301540010572879500523397319643822574197468586573824,10326016⟩, show Valid 56848 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 1307504 _ from by decide +kernel⟩
  · exact ⟨⟨2287,2293,2,4096⟩, show Valid 2288 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 52624 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,14624104102063342015756142911248400384,1844674407370955255808⟩, show Valid 43472 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 999856 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,30531822840920815235297282412938081017753602689490482966298624,851536684799711731079001397994557440⟩, show Valid 38896 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 894608 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 739024 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 16997552 _ from by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem checked49 : ∀ (e f g h i : Fin 2), ∃ b, Valid (2 ^ 4 * 3 ^ 0 * 5 ^ 0 * 7 ^ 1 * 11 ^ (e:ℕ) * 13 ^ (f:ℕ) * 17 ^ (g:ℕ) * 19 ^ (h:ℕ) * 23 ^ (i:ℕ)) b := by
  apply both <;> apply both <;> apply both <;> apply both <;> apply both
  · exact ⟨⟨109,113,7170,13194139537408⟩, show Valid 112 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,22969011842123817098715669326012401226691115728756448466490758114811314176,290935953971989814769094527486881792⟩, show Valid 2576 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,154277037176899993143365098751776967267797794918946347069486080,4529839387681218680013899992063850681241600⟩, show Valid 2128 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3213876088517980551083933489278295699455516314215007633014784,109951162945536⟩, show Valid 48944 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,377439258160923089902902772884349382647194673016448500039872367559008,126765069694377071221626093481984⟩, show Valid 1904 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807617419095572480,2461696⟩, show Valid 43792 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,479120231080672926388177254878050202419200,2066035336255469883392⟩, show Valid 36176 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 832048 _ from by decide +kernel⟩
  · exact ⟨⟨1453,1459,3147776,1323008⟩, show Valid 1456 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 33488 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807617419095572480,2461696⟩, show Valid 27664 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 636272 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2662350214213732866529011992807604224,6131712⟩, show Valid 24752 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 569296 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 470288 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 10816624 _ from by decide +kernel⟩
  · exact ⟨⟨1231,1237,163842,4294971392⟩, show Valid 1232 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3138550867693340381927199307574327619161523511952395996160,55776626410042093775806104760320⟩, show Valid 28336 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,725758485698567693382937498800592257024,131835662423735857755657137917952⟩, show Valid 23408 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,165641912322973530898434140694648613517282606901921023131514701931872256,12685312⟩, show Valid 538384 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,9304595970494411110328901221776097280,109951162822656⟩, show Valid 20944 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 481712 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,154266052248863066452028363523207601411963233210762232749621248,11112448⟩, show Valid 397936 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 9152528 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,5176309760092922840576066896707771747794323298959535723991511286677504,9676099584⟩, show Valid 16016 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 368368 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,637518145000209765079730819286098452131206466648659722240,11484795286338977162694656⟩, show Valid 304304 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 6998992 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560692224,888832⟩, show Valid 272272 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 6262256 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 5173168 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 118982864 _ from by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem checked50 : ∀ (e f g h i : Fin 2), ∃ b, Valid (2 ^ 4 * 3 ^ 0 * 5 ^ 1 * 7 ^ 0 * 11 ^ (e:ℕ) * 13 ^ (f:ℕ) * 17 ^ (g:ℕ) * 19 ^ (h:ℕ) * 23 ^ (i:ℕ)) b := by
  apply both <;> apply both <;> apply both <;> apply both <;> apply both
  · exact ⟨⟨79,83,98,528384⟩, show Valid 80 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,177720547647461194590974725006060357966095670439346546068994930466881536,8711228780205194222338602474240543582982144⟩, show Valid 1840 _ from by decide +kernel⟩
  · exact ⟨⟨1511,1523,462896542777347,3022314549036582600732672⟩, show Valid 1520 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,717781620066218633893729058253151127540579021736668079167438826625826816,14509618592569574597955584⟩, show Valid 34960 _ from by decide +kernel⟩
  · exact ⟨⟨1327,1361,2658455991585551323237474148647174144,5137934733401756415135744⟩, show Valid 1360 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 31280 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,154266052248863066452028363523207601411963233210762232749621248,11112448⟩, show Valid 25840 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 594320 _ from by decide +kernel⟩
  · exact ⟨⟨1039,1049,167772162,6442455040⟩, show Valid 1040 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3370011009712316823226407847467115726972195376415022206160541319168,3025266028115210194944⟩, show Valid 23920 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,147119571923125330405059770597999513373206569850186498048,10063872⟩, show Valid 19760 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 454480 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,327376366762124912133616972360193204020347985199104,149533583839232⟩, show Valid 17680 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 406640 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 335920 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 7726160 _ from by decide +kernel⟩
  · exact ⟨⟨877,881,2048,12288⟩, show Valid 880 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,4489733029880536423177711375942070202100732389228551,4414161915904⟩, show Valid 20240 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3533694129556768659693390343658486333361789563258736062631189277237578752,2656331146641019965440⟩, show Valid 16720 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 384560 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,4820814132776970826625888935479479377404257747066086123110400,16116977664⟩, show Valid 14960 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807617419095572480,2461696⟩, show Valid 344080 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 284240 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 6537520 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807617419095572480,2461696⟩, show Valid 11440 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 263120 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569835287582476272794599424,4034560⟩, show Valid 217360 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 4999280 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,130264343586921755544573091907473768448,6918144⟩, show Valid 194480 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,165641912322973530898434140694648613517282606901921023131514701931872256,12685312⟩, show Valid 4473040 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,157968437502835780046877041528164104469912474846631281002027155456,11636736⟩, show Valid 3695120 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 84987760 _ from by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem checked51 : ∀ (e f g h i : Fin 2), ∃ b, Valid (2 ^ 4 * 3 ^ 0 * 5 ^ 1 * 7 ^ 1 * 11 ^ (e:ℕ) * 13 ^ (f:ℕ) * 17 ^ (g:ℕ) * 19 ^ (h:ℕ) * 23 ^ (i:ℕ)) b := by
  apply both <;> apply both <;> apply both <;> apply both <;> apply both
  · exact ⟨⟨557,563,100352,1060864⟩, show Valid 560 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,165641912322973530898434140694648617504966594256671003026177317595512832,26856189952⟩, show Valid 12880 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,157968437502835796443098535338218902054856439501145678882000601088,50706024011564146418362132508672⟩, show Valid 10640 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 244720 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,565642191579164576990801965140301953996285830083044219802353664,9408126880630106637838480199277916086177792⟩, show Valid 9520 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 218960 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,251084069415467230553434235384298226475840025392681941204992,42949775360⟩, show Valid 180880 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 4160240 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,30531969967975626743761914401595532715521963668116590081081344,851536684799711731079111386745819136⟩, show Valid 7280 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 167440 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 138320 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 3181360 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569835287582476272794599424,4034560⟩, show Valid 123760 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 2846480 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 2351440 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 54083120 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,262069524247736094539441927580787587027137374993803148001824,436163077321730002963091846221631488⟩, show Valid 6160 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 141680 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,133804473849639730419046055443504289596571648,7966720⟩, show Valid 117040 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 2691920 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,5176309760092922840576066896707771747794323298959535723986013728538624,12423168⟩, show Valid 104720 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 2408560 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 1989680 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 45762640 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 80080 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 1841840 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 1521520 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 34994960 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,137015778502430604573165284812959147213304365056,8491008⟩, show Valid 1361360 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 31311280 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 25865840 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 594914320 _ from by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem checked52 : ∀ (e f g h i : Fin 2), ∃ b, Valid (2 ^ 4 * 3 ^ 1 * 5 ^ 0 * 7 ^ 0 * 11 ^ (e:ℕ) * 13 ^ (f:ℕ) * 17 ^ (g:ℕ) * 19 ^ (h:ℕ) * 23 ^ (i:ℕ)) b := by
  apply both <;> apply both <;> apply both <;> apply both <;> apply both
  · exact ⟨⟨47,53,2659555,20282409603651670432746565816320⟩, show Valid 48 _ from by decide +kernel⟩
  · exact ⟨⟨1103,1109,162,2147487744⟩, show Valid 1104 _ from by decide +kernel⟩
  · exact ⟨⟨911,919,2147483651,290816⟩, show Valid 912 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3533694392837497830559561746280906244818732578343724036327411719203717120,47251394560⟩, show Valid 20976 _ from by decide +kernel⟩
  · exact ⟨⟨811,821,103081312256,2117632⟩, show Valid 816 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,257110087081438444104833292906848139275881995909387771153743872,8764712192206106615713792⟩, show Valid 18768 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,161759680002903838768002090522120442497814436366989242512836850089984,664082786653556019200⟩, show Valid 15504 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 356592 _ from by decide +kernel⟩
  · exact ⟨⟨619,631,2252177941725920,696898287454081973173581491830626446520320⟩, show Valid 624 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,1269921327809463985152272698932967741290906436584186491097071128345051136,16725558898897967356151788704525894356979712⟩, show Valid 14352 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3533694392837497830559561746280915772725006364620701010816419808713637888,118794507194368⟩, show Valid 11856 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 272688 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3548119201723850528396652303876971013723771828983827761186471943,4443150397440⟩, show Valid 10608 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 243984 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 201552 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 4635696 _ from by decide +kernel⟩
  · exact ⟨⟨523,541,2833419889729484484509856,2090694862362245919520154179721085869953024⟩, show Valid 528 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,24238933169958991844551235834667001192280872280839455081161159503595438080,16725559750434652170672861073850478056828928⟩, show Valid 12144 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,1000466770851293273630221262998856791016858153923927978096795322368,913844247102129662621367353949302784⟩, show Valid 10032 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 230736 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,8834235324766095943993378213609419961358695929980800916508059736087724032,212965300838342539491081177083904⟩, show Valid 8976 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 206448 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 170544 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 3922512 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,269599466672144442887012533284571098247074347341801913859173882265603,415383748694273661900017706041970688⟩, show Valid 6864 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 157872 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,12078056106883486628010822758984797200245435984950040135289362649710592,206708191105024⟩, show Valid 130416 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 2999568 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 116688 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 2683824 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 2217072 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 50992656 _ from by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem checked53 : ∀ (e f g h i : Fin 2), ∃ b, Valid (2 ^ 4 * 3 ^ 1 * 5 ^ 0 * 7 ^ 1 * 11 ^ (e:ℕ) * 13 ^ (f:ℕ) * 17 ^ (g:ℕ) * 19 ^ (h:ℕ) * 23 ^ (i:ℕ)) b := by
  apply both <;> apply both <;> apply both <;> apply both <;> apply both
  · exact ⟨⟨331,337,2097152,20480⟩, show Valid 336 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3533694129574444977653444122876429451611985555152705390515409699542663168,5745422909197611312812032⟩, show Valid 7728 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,8034690221294951377709813120161804582556097579998255570223104,48422539333632⟩, show Valid 6384 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 146832 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,377439253340108957128261214492940622951314746328625056803466283843584,202324104843264⟩, show Valid 5712 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 131376 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,140304157183769338603545313772508977501090084814848,9015296⟩, show Valid 108528 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 2496144 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,161759680002903838768324648507492258277306012339966944583105544683520,1393796574953799375510944253918435639685120⟩, show Valid 4368 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 100464 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,10984928036926691336715289946604986059924929641932621086720,171523814035456⟩, show Valid 82992 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 1908816 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455995283651863663754945258061824,5083136⟩, show Valid 74256 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 1707888 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 1410864 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 32449872 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,18979802453674050415586933232747427565456532810293951351655909826920465,11150372599270382173172240041925980428210176⟩, show Valid 3696 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991575876374905687266434220032,18253713408⟩, show Valid 85008 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,740457088875953666328048953385648188817411,141976867225561692967630759366656⟩, show Valid 70224 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 1615152 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 62832 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 1445136 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 1193808 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 27457584 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3450873173395281893717377931138516713909541840832811989002442952933376,6746112⟩, show Valid 48048 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 1105104 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 912912 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 20996976 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 816816 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 18786768 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 15519504 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 356948592 _ from by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem checked54 : ∀ (e f g h i : Fin 2), ∃ b, Valid (2 ^ 4 * 3 ^ 1 * 5 ^ 1 * 7 ^ 0 * 11 ^ (e:ℕ) * 13 ^ (f:ℕ) * 17 ^ (g:ℕ) * 19 ^ (h:ℕ) * 23 ^ (i:ℕ)) b := by
  apply both <;> apply both <;> apply both <;> apply both <;> apply both
  · exact ⟨⟨239,241,2,4096⟩, show Valid 240 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3533694129556768659166595002065656410804447982785914229643156560903405568,65917840278811575987552752439296⟩, show Valid 5520 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,17676318486848893031527815532765225514605054900235715806756871,8465506003334906747129856⟩, show Valid 4560 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 104880 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,33570094230792666788612819775004867790499173328760370431347785848460410893,1017690184273128446646880964675014656⟩, show Valid 4080 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,8424983333484574935833442214696293041503177463789736514465438892032,48318484480⟩, show Valid 93840 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 77520 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 1782960 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,11399216751487058017967873585916807838986982833387813707186176,3484491437437739745095082261279223438217216⟩, show Valid 3120 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 71760 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,7482888383134225599658857913339114868252495180726272,37581066240⟩, show Valid 59280 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 1363440 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 53040 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 1219920 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 1007760 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 23178480 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,18983172447007464167861954271270988168397926543933213041753375010472960,10453474457210753454958812111433304560291840⟩, show Valid 2640 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 60720 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,11248566309812931928793737304844129787487166764093670407798784,180319907057664⟩, show Valid 50160 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 1153680 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 44880 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 1032240 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 852720 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 19612560 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120565932032,5368811520⟩, show Valid 34320 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 789360 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 652080 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 14997840 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,130671087353631939801681656867919553888256,7442432⟩, show Valid 583440 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 13419120 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 11085360 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 254963280 _ from by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem checked55 : ∀ (e f g h i : Fin 2), ∃ b, Valid (2 ^ 4 * 3 ^ 1 * 5 ^ 1 * 7 ^ 1 * 11 ^ (e:ℕ) * 13 ^ (f:ℕ) * 17 ^ (g:ℕ) * 19 ^ (h:ℕ) * 23 ^ (i:ℕ)) b := by
  apply both <;> apply both <;> apply both <;> apply both <;> apply both
  · exact ⟨⟨1669,1693,6338253001251829723725587033088,221360928907066912768⟩, show Valid 1680 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 38640 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,5300918633588493097707017840439973824970338602218604188187168174982037504,202310152458240⟩, show Valid 31920 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 734160 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,4281743633735181881269692782139836606332272640,7858017827495089643819008⟩, show Valid 28560 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,717781620066218633893214609676810649713371324675551947544516639835815936,14507109835375550096576512⟩, show Valid 656880 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,684529895845621713536467179946516266064387951849376837273582043136,13298184015760920921870336⟩, show Valid 542640 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 12480720 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,7482888383134225599658857913339114868252495180726272,37581066240⟩, show Valid 21840 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 502320 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 414960 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 9544080 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,637518145000209765079730819286098452131203088948939194368,11484795286338977159811072⟩, show Valid 371280 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 8539440 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 7054320 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 162249360 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,27317946752402834684213358228255755812709200160686112581353472,207894698437429621845459329191936⟩, show Valid 18480 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 425040 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,150650441649280338332061604612975563818202338281257388998656,10588160⟩, show Valid 351120 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 8075760 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,526795342172649297719137782152750527676555693811302400,2656331146614175535104⟩, show Valid 314160 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 7225680 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 5969040 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 137287920 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 240240 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 5525520 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 4564560 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 104984880 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,161759680002903838768002090522120442497814436366989242500742222184448,12161024⟩, show Valid 4084080 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 93933840 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 77597520 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 1784742960 _ from by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem checked56 : ∀ (e f g h i : Fin 2), ∃ b, Valid (2 ^ 4 * 3 ^ 2 * 5 ^ 0 * 7 ^ 0 * 11 ^ (e:ℕ) * 13 ^ (f:ℕ) * 17 ^ (g:ℕ) * 19 ^ (h:ℕ) * 23 ^ (i:ℕ)) b := by
  apply both <;> apply both <;> apply both <;> apply both <;> apply both
  · exact ⟨⟨139,149,240521674754,295147940363726229504⟩, show Valid 144 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,28644964224385409149861244810408915113566907796406296476291159818592,228177120432718517439085027627008⟩, show Valid 3312 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,5300541222308747725240177762746794519265888342297204006539382707879673856,9059678256350787409787170280013050398715904⟩, show Valid 2736 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,386497795420271572096346328287513427995718094017418021994788622966980608,211124486246400⟩, show Valid 62928 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3450873184643848204138294541068731230800772706989694827127611926249472,187049451977553077329962593763127296⟩, show Valid 2448 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,8034693286286033109487531166083854667977000917813389384744960,44030119936⟩, show Valid 56304 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,359954121914013821721399511342876414534805216414959715668197376,184717953568768⟩, show Valid 46512 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 1069776 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3291009114643300677305653352105829457813936336233123062189391875,5575187005901652408898155969620259008589824⟩, show Valid 1872 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 43056 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,343279001156813599661669337831140576688207974822733414400,167125774102528⟩, show Valid 35568 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 818064 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 31824 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 731952 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 604656 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 13907088 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,8034719338710227830599925180022525339110096922056558895955970,9756576792842435703814015397925248460394496⟩, show Valid 1584 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,8227522786606030210774845915445208516483511073975513440524959744,46172835840⟩, show Valid 36432 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,335233399564413190424344403758961879724213303538352128,158329674502144⟩, show Valid 30096 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,20890194575366873582045509858891105402620384726790427419607040,12391489651049949040840704⟩, show Valid 692208 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,8627182933488204734293444827846285803247873569960601905374338268266496,50472448000⟩, show Valid 26928 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 619344 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 511632 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 11767536 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,11248566309812931928793737304844129787487170223526687298032640,207691874341393105141400176300494848⟩, show Valid 20592 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 473616 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614123781914624,1937408⟩, show Valid 391248 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 8998704 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 350064 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 8051472 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 6651216 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 152977968 _ from by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem checked57 : ∀ (e f g h i : Fin 2), ∃ b, Valid (2 ^ 4 * 3 ^ 2 * 5 ^ 0 * 7 ^ 1 * 11 ^ (e:ℕ) * 13 ^ (f:ℕ) * 17 ^ (g:ℕ) * 19 ^ (h:ℕ) * 23 ^ (i:ℕ)) b := by
  apply both <;> apply both <;> apply both <;> apply both <;> apply both
  · exact ⟨⟨997,1009,2251799813919744,17595407314944⟩, show Valid 1008 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,161759680002903838768002090522127088637793360946353761536045771390976,109951174864896⟩, show Valid 23184 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,319703483168793469348625888902494538963947094016,2720083094273653131546624⟩, show Valid 19152 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 440496 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3533694129556776505543764234836791830379430790689005662898939163469414400,41882685440⟩, show Valid 17136 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 394128 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 325584 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 7488432 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,377444189853780920743467530621225193366142290601451569586596533501952,7555786372793754303983616⟩, show Valid 13104 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 301392 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 248976 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 5726448 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614123781914624,1937408⟩, show Valid 222768 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 5123664 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 4232592 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 97349616 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,161759680002903838768002090522120442497814436366989242500742222184448,12161024⟩, show Valid 11088 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689155,364544⟩, show Valid 255024 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,140304157183769338603545313772508977501090084814848,9015296⟩, show Valid 210672 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 4845456 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 188496 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 4335408 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 3581424 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 82372752 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 144144 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 3315312 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 2738736 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 62990928 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 2450448 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 56360304 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 46558512 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 1070845776 _ from by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem checked58 : ∀ (e f g h i : Fin 2), ∃ b, Valid (2 ^ 4 * 3 ^ 2 * 5 ^ 1 * 7 ^ 0 * 11 ^ (e:ℕ) * 13 ^ (f:ℕ) * 17 ^ (g:ℕ) * 19 ^ (h:ℕ) * 23 ^ (i:ℕ)) b := by
  apply both <;> apply both <;> apply both <;> apply both <;> apply both
  · exact ⟨⟨719,727,2147503107,62307562302417931542365955950931968⟩, show Valid 720 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,150650441649280338341589510886761840795176827289346898919424,118747266387968⟩, show Valid 16560 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,607984904137110257734955875598902270274606779596800,10275869466724380199194624⟩, show Valid 13680 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 314640 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,7482888383134225599667731467540712474062972103163904,92396557799424⟩, show Valid 12240 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 281520 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 232560 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 5348880 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3533694129557019743236010468716390467219580087762642615680240036331126784,1106804644465529524224⟩, show Valid 9360 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 215280 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 177840 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 4090320 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 159120 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 3659760 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 3023280 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 69535440 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,18979807390438806448479172316722801901676362848151999952843507253641216,2723551082018815999840256⟩, show Valid 7920 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,12078056106883486628010822758984797200245432271129922279148537952337920,206708186124288⟩, show Valid 182160 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 150480 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 3461040 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 134640 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 3096720 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 2558160 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 58837680 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 102960 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 2368080 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 1956240 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 44993520 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,140304157183769338603545313772508977501090084814848,9015296⟩, show Valid 1750320 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 40257360 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 33256080 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 764889840 _ from by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem checked59 : ∀ (e f g h i : Fin 2), ∃ b, Valid (2 ^ 4 * 3 ^ 2 * 5 ^ 1 * 7 ^ 1 * 11 ^ (e:ℕ) * 13 ^ (f:ℕ) * 17 ^ (g:ℕ) * 19 ^ (h:ℕ) * 23 ^ (i:ℕ)) b := by
  apply both <;> apply both <;> apply both <;> apply both <;> apply both
  · exact ⟨⟨0,0,3369993344378758806316958930605260511609963026273367701958156091403,172400481631112985751370294808576⟩, show Valid 5040 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,10984928036926691336715289946604986059924929641932621086720,171523814035456⟩, show Valid 115920 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807626215188594688,664082786653543960576⟩, show Valid 95760 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 2202480 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,4936513671963618126465473780189063948121242398055120172910379008,8462480737302404234317824⟩, show Valid 85680 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 1970640 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 1627920 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 37442160 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,3213876088517980551083928172366312559792024698986766511636480,6721536⟩, show Valid 65520 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 1506960 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 1244880 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 28632240 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 1113840 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 25618320 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 21162960 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 486748080 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 55440 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 1275120 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 1053360 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 24227280 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 942480 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 21677040 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 17907120 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 411863760 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 720720 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 16576560 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 13693680 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 314954640 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 12252240 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 281801520 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 232792560 _ from by decide +kernel⟩
  · exact ⟨⟨0,0,2658455991569831745807614120560689152,102400⟩, show Valid 5354228880 _ from by decide +kernel⟩

theorem divisor_digits {divisor : ℕ} (hd : divisor ∣ 5354228880) :
    ∃ (a : Fin 5) (b : Fin 3) (c : Fin 2) (d : Fin 2) (e : Fin 2) (f : Fin 2) (g : Fin 2) (h : Fin 2) (i : Fin 2), divisor = 2 ^ (a:ℕ) * 3 ^ (b:ℕ) * 5 ^ (c:ℕ) * 7 ^ (d:ℕ) * 11 ^ (e:ℕ) * 13 ^ (f:ℕ) * 17 ^ (g:ℕ) * 19 ^ (h:ℕ) * 23 ^ (i:ℕ) := by
  have h0 : divisor ∣ 2^4 * (3^2 * (5^1 * (7^1 * (11^1 * (13^1 * (17^1 * (19^1 * (23^1)))))))) := hd
  obtain ⟨z0,tail1, hz0, h1, rfl⟩ := Nat.dvd_mul.mp h0
  obtain ⟨z1,tail2, hz1, h2, rfl⟩ := Nat.dvd_mul.mp h1
  obtain ⟨z2,tail3, hz2, h3, rfl⟩ := Nat.dvd_mul.mp h2
  obtain ⟨z3,tail4, hz3, h4, rfl⟩ := Nat.dvd_mul.mp h3
  obtain ⟨z4,tail5, hz4, h5, rfl⟩ := Nat.dvd_mul.mp h4
  obtain ⟨z5,tail6, hz5, h6, rfl⟩ := Nat.dvd_mul.mp h5
  obtain ⟨z6,tail7, hz6, h7, rfl⟩ := Nat.dvd_mul.mp h6
  obtain ⟨z7,z8, hz7, h8, rfl⟩ := Nat.dvd_mul.mp h7
  obtain ⟨a,ha,rfl⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 2)).mp hz0
  obtain ⟨b,hb,rfl⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 3)).mp hz1
  obtain ⟨c,hc,rfl⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 5)).mp hz2
  obtain ⟨d,hd,rfl⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 7)).mp hz3
  obtain ⟨e,he,rfl⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 11)).mp hz4
  obtain ⟨f,hf,rfl⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 13)).mp hz5
  obtain ⟨g,hg,rfl⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 17)).mp hz6
  obtain ⟨h,hh,rfl⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 19)).mp hz7
  obtain ⟨i,hi,rfl⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 23)).mp h8
  exact ⟨⟨a,by omega⟩, ⟨b,by omega⟩, ⟨c,by omega⟩, ⟨d,by omega⟩, ⟨e,by omega⟩, ⟨f,by omega⟩, ⟨g,by omega⟩, ⟨h,by omega⟩, ⟨i,by omega⟩, by simp only [mul_assoc]⟩

theorem covered {d : ℕ} (hd : d ∈ (5354228880:ℕ).divisors) : ∃ b, Valid d b := by
  obtain ⟨a,b,c,d₀,e,f,g,h,i,heq⟩ := divisor_digits (Nat.mem_divisors.mp hd).1
  clear hd
  subst d
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d₀
  · exact checked0 e f g h i
  · exact checked1 e f g h i
  · exact checked2 e f g h i
  · exact checked3 e f g h i
  · exact checked4 e f g h i
  · exact checked5 e f g h i
  · exact checked6 e f g h i
  · exact checked7 e f g h i
  · exact checked8 e f g h i
  · exact checked9 e f g h i
  · exact checked10 e f g h i
  · exact checked11 e f g h i
  · exact checked12 e f g h i
  · exact checked13 e f g h i
  · exact checked14 e f g h i
  · exact checked15 e f g h i
  · exact checked16 e f g h i
  · exact checked17 e f g h i
  · exact checked18 e f g h i
  · exact checked19 e f g h i
  · exact checked20 e f g h i
  · exact checked21 e f g h i
  · exact checked22 e f g h i
  · exact checked23 e f g h i
  · exact checked24 e f g h i
  · exact checked25 e f g h i
  · exact checked26 e f g h i
  · exact checked27 e f g h i
  · exact checked28 e f g h i
  · exact checked29 e f g h i
  · exact checked30 e f g h i
  · exact checked31 e f g h i
  · exact checked32 e f g h i
  · exact checked33 e f g h i
  · exact checked34 e f g h i
  · exact checked35 e f g h i
  · exact checked36 e f g h i
  · exact checked37 e f g h i
  · exact checked38 e f g h i
  · exact checked39 e f g h i
  · exact checked40 e f g h i
  · exact checked41 e f g h i
  · exact checked42 e f g h i
  · exact checked43 e f g h i
  · exact checked44 e f g h i
  · exact checked45 e f g h i
  · exact checked46 e f g h i
  · exact checked47 e f g h i
  · exact checked48 e f g h i
  · exact checked49 e f g h i
  · exact checked50 e f g h i
  · exact checked51 e f g h i
  · exact checked52 e f g h i
  · exact checked53 e f g h i
  · exact checked54 e f g h i
  · exact checked55 e f g h i
  · exact checked56 e f g h i
  · exact checked57 e f g h i
  · exact checked58 e f g h i
  · exact checked59 e f g h i

end GrimmFinite25

theorem OMA.solution : OMA.R_Grimm_grimm_conjecture_R1_H2_R1_H2_R1.H1 := by
  intro d hd n k hn hk hk' hnd hdn hc
  obtain ⟨b, hb⟩ := GrimmFinite25.covered hd
  exact GrimmFinite25.solve_band hb n k hn hk (by omega) hnd hdn hc
