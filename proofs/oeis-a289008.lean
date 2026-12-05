import OMAStatements.S_oeis_a289008
import Mathlib

namespace Kimberling289

def safe (n : ℕ) := (scan false)^[n] seed

lemma scan_ext (flush : Bool) (a v : List Bool) :
    (scan false a).IsPrefix (scan flush (a++v)) := by
  match a with
  | [] => simp [scan]
  | [x] => simp [scan]
  | false::false::xs => simpa [scan] using scan_ext flush xs v
  | false::true::xs => simpa [scan] using scan_ext flush xs v
  | true::false::xs => simpa [scan] using scan_ext flush xs v
  | true::true::xs => simpa [scan] using scan_ext flush (true::xs) v

lemma scan_prefix {u v : List Bool} (h : u.IsPrefix v) (flush : Bool) :
    (scan false u).IsPrefix (scan flush v) := by obtain ⟨s,rfl⟩:=h;exact scan_ext flush u s

lemma safe_succ (n : ℕ) : safe (n+1)=scan false (safe n) := Function.iterate_succ_apply' .. 
lemma raw_succ (n : ℕ) : raw (n+1)=scan true (raw n) := Function.iterate_succ_apply' ..
lemma safe_step (n : ℕ) : (safe n).IsPrefix (safe (n+1)) := by
  induction n with
  | zero => exact ⟨[true,false],rfl⟩
  | succ n ih => simpa only [safe_succ] using scan_prefix ih false

lemma safe_mono {n m : ℕ} (h : n ≤ m) : (safe n).IsPrefix (safe m) := by
  induction m,h using Nat.le_induction with
  | base => exact List.prefix_rfl
  | succ m _ ih => exact ih.trans (safe_step m)

lemma safe_raw (n : ℕ) : (safe n).IsPrefix (raw n) := by
  induction n with
  | zero => exact List.prefix_rfl
  | succ n ih => rw [safe_succ,raw_succ];exact scan_prefix ih true

lemma scan_length (a : List Bool) : a.length ≤ (scan false a).length+1 := by
  match a with
  | [] => decide
  | [x] => simp [scan]
  | false::false::xs => simp [scan];have:=scan_length xs;omega
  | false::true::xs => simp [scan];have:=scan_length xs;omega
  | true::false::xs => simp [scan];have:=scan_length xs;omega
  | true::true::xs => simp only [scan,List.length_cons];have:=scan_length (true::xs);simp only [List.length_cons] at this;omega

lemma safe_length (n : ℕ) : n+2 ≤ (safe n).length := by
  induction n with
  | zero => decide
  | succ n ih =>
    have h:=safe_mono (Nat.zero_le n)
    obtain ⟨v,hv⟩:=h
    change seed++v=safe n at hv
    rw [safe_succ,←hv];rw [←hv] at ih
    simp [seed,scan] at ih ⊢
    have:=scan_length v;omega

def word (i : ℕ) : Bool := (safe i).getD i false

lemma safe_value (n i : ℕ) (hi : i<(safe n).length) : (safe n).getD i false=word i := by
  have hp := safe_mono (Nat.le_max_left n i)
  have hq := safe_mono (Nat.le_max_right n i)
  obtain ⟨v,hv⟩:=hp;obtain ⟨u,hu⟩:=hq
  have hii : i<(safe i).length := by have:=safe_length i;omega
  unfold word
  have hs := congrArg (fun w : List Bool => w.getD i false) (hv.trans hu.symm)
  simpa [List.getD_eq_getElem?_getD,List.getElem?_append_left hi,List.getElem?_append_left hii] using hs

lemma stable_prefix (n K : ℕ) (hn : n≤(safe K).length) :
    (List.ofFn (fun i : Fin n => word i)).IsPrefix (safe K) := by
  refine ⟨(safe K).drop n,?_⟩
  suffices E : List.ofFn (fun i : Fin n=>word i)=(safe K).take n by rw [E,List.take_append_drop]
  apply List.ext_getElem
  · simp [hn]
  · intro i hi hj
    have inn : i<n := by simpa using hi
    have ii : i<(safe K).length := lt_of_lt_of_le inn hn
    simp only [List.getElem_ofFn,List.getElem_take]
    simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem ii] using (safe_value K i ii).symm

lemma word_limits : LimitsTo word := by
  intro n;refine ⟨n,?_⟩;intro k hk
  exact (stable_prefix n k (by have:=safe_length k;omega)).trans (safe_raw k)

lemma limits_unique {w : ℕ → Bool} (hw : LimitsTo w) : w=word := by
  funext i;obtain ⟨j,hj⟩:=hw (i+1)
  let k := max j (i+1)
  have h1:=hj k (le_max_left ..)
  have kk : i+1≤k := le_max_right ..
  have h2:=(stable_prefix (i+1) k (by have:=safe_length k;omega)).trans (safe_raw k)
  have eq := (h1.getElem (i:=i) (by simp)).trans (h2.getElem (i:=i) (by simp)).symm
  simpa only [List.getElem_ofFn] using eq

end Kimberling289

namespace Kimberling289

inductive State | run (a b : ℕ) | zero (b : ℕ) | head (a b : ℕ) | inner (a b : ℕ)
  deriving DecidableEq, Repr

def next : State → State
  | .run 0 b => .zero b
  | .run (a+1) b => .run a (b+1)
  | .zero b => .head b (b+1)
  | .head 0 b => .run b b
  | .head (a+1) b => .inner a (b+1)
  | .inner a b => .run a (b+1)
def emits : State → Bool | .inner .. | .head 0 _ => true | _ => false
def st : ℕ → State | 0 => .run 0 0 | k+1 => next (st k)
def S : List Bool := [false,false,true,false,false,true]
def Q (a : ℕ) : List Bool := List.replicate a true++[false]
def tail : ℕ → List Bool | 0 => [false,true] | b+1 => Q (b+2)++tail b
def N (a b : ℕ) := Q a++tail b
def block : State → List Bool
  | .run a b => N (a+1) b
  | .zero b => N 0 (b+1)
  | .head a b => [false,false]++N (a+1) b
  | .inner a b => [false,false,true,false]++N (a+1) b

lemma q_succ (a : ℕ) : Q (a+1)=true::Q a := by simp [Q,List.replicate_succ]
lemma scan_q (f : Bool) (a : ℕ) (v : List Bool) :
    scan f (Q (a+1)++v)=Q a++[true,true]++scan f v := by
  induction a with
  | zero => rfl
  | succ a ih => simpa only [q_succ,List.cons_append,scan] using congrArg (List.cons true) ih

lemma scan_tail (f : Bool) (b : ℕ) (v : List Bool) :
    [true,true]++scan f (tail b++v)=tail (b+1)++scan f v := by
  induction b with
  | zero => rfl
  | succ b ih =>
    simp only [tail,List.append_assoc,scan_q]
    change true::true::(Q (b+1)++([true,true]++scan f (tail b++v)))=_
    rw [ih];simp only [tail,q_succ,List.append_assoc,List.cons_append]

lemma scan_normal (f : Bool) (a b : ℕ) (v : List Bool) :
    scan f (N (a+1) b++v)=N a (b+1)++scan f v := by
  simp only [N,List.append_assoc,scan_q,scan_tail]

lemma block_rule (f : Bool) (x : State) (v : List Bool) :
    scan f (block x++v)=(if emits x then S else [])++block (next x)++scan f v := by
  match x with
  | .run 0 b => simpa [block,next,emits] using scan_normal f 0 b v
  | .run (a+1) b => simpa [block,next,emits] using scan_normal f (a+1) b v
  | .zero b =>
    simp only [block,N,Q,tail,List.append_assoc,List.replicate_zero,List.nil_append,List.cons_append,
      List.replicate_succ,scan]
    rw [←show Q (b+1)++(tail b++v)=true::(List.replicate b true++false::(tail b++v)) by simp [Q,List.replicate_succ,List.append_assoc]]
    rw [scan_q,List.append_assoc,scan_tail]
    simp [next,emits,Q,List.append_assoc]
  | .head 0 b =>
    change false::false::true::false::scan f (N 1 b++v)=_
    rw [scan_normal];simp only [next,emits,if_true,block,S,N,tail,List.append_assoc,List.cons_append,List.nil_append,q_succ];rfl
  | .head (a+1) b =>
    change false::false::true::false::scan f (N (a+1+1) b++v)=_
    rw [scan_normal];rfl
  | .inner a b =>
    change false::false::true::false::false::true::true::scan f (N (a+1) b++v)=_
    rw [scan_normal];rfl

def tok : ℕ → List Bool | 0 => S | j+1 => block (st j)
def sigma : ℕ → List ℕ
  | 0 => [0,1]
  | j+1 => if emits (st j) then [0,j+2] else [j+2]

lemma tok_rule (f : Bool) (i : ℕ) (v : List Bool) :
    scan f (tok i++v)=(sigma i).flatMap tok++scan f v := by
  cases i with
  | zero => rfl
  | succ j =>
    have H:=block_rule f (st j) v
    change scan f (block (st j)++v)=_
    rw [H];cases h : emits (st j) <;> simp [sigma,tok,st,h,List.append_assoc]

def expand : ℕ → ℕ → List ℕ | 0,i => [i] | n+1,i => (sigma i).flatMap (expand n)
def tile (n i : ℕ) := (expand n i).flatMap tok
lemma expand_add (n m i : ℕ) : expand (n+m) i=(expand n i).flatMap (expand m) := by
  induction n generalizing i with
  | zero => simp [expand]
  | succ n ih => simp only [Nat.succ_add,expand,List.flatMap_assoc];congr 1;funext j;exact ih j

lemma scan_dec (f : Bool) (v : List ℕ) : scan f (v.flatMap tok)=(v.flatMap sigma).flatMap tok := by
  induction v with
  | nil => rfl
  | cons i v ih => simp only [List.flatMap_cons,tok_rule,ih,List.flatMap_append]

lemma tile_scan (f : Bool) (n i : ℕ) : tile (n+1) i=scan f (tile n i) := by
  rw [tile,expand_add,List.flatMap_assoc,tile,scan_dec,List.flatMap_assoc]
  congr 1;funext j;simp [expand]

lemma tile_prefix (n : ℕ) : (tile n 0).IsPrefix (safe (n+2)) := by
  induction n with
  | zero => exact ⟨[true],rfl⟩
  | succ n ih => rw [tile_scan false,safe_succ (n+2)];exact scan_prefix ih false

lemma tile_step (n i : ℕ) : tile (n+1) i=(sigma i).flatMap (tile n) := by simp only [tile,expand,List.flatMap_assoc];rfl

end Kimberling289

namespace Kimberling289

def tailLen : ℕ → ℕ | 0=>2 | b+1=>b+3+tailLen b
def norms (a b : ℕ) := (b+2, a+1+tailLen b)
def sizes : State → ℕ × ℕ
  | .run a b => norms (a+1) b
  | .zero b => norms 0 (b+1)
  | .head a b => let q:=norms (a+1) b;(q.1+2,q.2+2)
  | .inner a b => let q:=norms (a+1) b;(q.1+3,q.2+4)

lemma tail_stats (b : ℕ) : (tail b).count false=b+1 ∧ (tail b).length=tailLen b := by
  induction b with
  | zero => decide
  | succ b ih => simp [tail,tailLen,Q,List.count_replicate,ih.1,ih.2];omega

lemma block_stats (s : State) : (block s).count false=(sizes s).1 ∧ (block s).length=(sizes s).2 := by
  cases s <;> simp [block,N,Q,sizes,norms,List.count_replicate,(tail_stats _).1,(tail_stats _).2 ] <;> omega

def score (x y : ℤ) (w : List Bool) : ℤ := x*w.count false+y*w.length
def bScore (x y : ℤ) (s : State) : ℤ := x*(sizes s).1+y*(sizes s).2
lemma score_block (x y : ℤ) (s : State) : score x y (block s)=bScore x y s := by
  simp [score,bScore,(block_stats _).1,(block_stats _).2]
lemma score_add (x y : ℤ) (u v : List Bool) : score x y (u++v)=score x y u+score x y v := by
  simp [score];ring
def obs (x y : ℤ) (n i : ℕ) := score x y (tile n i)

lemma obs0 (x y : ℤ) (n : ℕ) : obs x y (n+1) 0=obs x y n 0+obs x y n 1 := by
  simp [obs,tile_step,sigma,score_add]

lemma obsB (x y : ℤ) (n j : ℕ) : obs x y (n+1) (j+1)=
    (if emits (st j) then obs x y n 0 else 0)+obs x y n (j+2) := by
  cases he : emits (st j) <;> simp [obs,tile_step,sigma,he,score_add]

def extra (x y : ℤ) (s : State) : List ℤ → ℤ
  | [] => bScore x y s
  | d::ds => (if emits s then d else 0)+extra x y (next s) ds

def history (x y : ℤ) : ℕ → List ℤ
  | 0 => []
  | n+1 => obs x y n 0 :: history x y n

lemma extra_obs (x y : ℤ) (n j : ℕ) : obs x y n (j+1)=extra x y (st j) (history x y n) := by
  induction n generalizing j with
  | zero => simpa [obs,tile,expand,tok,extra,history] using score_block x y (st j)
  | succ n ih => rw [obsB,ih (j+1)];rfl

def consistent (x y : ℤ) : List ℤ → Bool
  | [] => false
  | [a] => decide (a=4*x+6*y)
  | a::b::cs => decide (a=b+extra x y (st 0) cs) && consistent x y (b::cs)

lemma valid_history {x y : ℤ} (ds : List ℤ) (h : consistent x y ds=true) : ds=history x y ds.length := by
  match ds with
  | [] => simp [consistent] at h
  | [a] =>
    have ha : a=4*x+6*y := by simpa [consistent] using h
    simp only [List.length_cons,List.length_nil,history,List.cons.injEq,and_true]
    rw [ha];simp [obs,tile,expand,tok,S,score ];ring
  | a::b::cs =>
    obtain ⟨he,hv⟩:=Bool.and_eq_true_iff.mp h
    have hh := valid_history (b::cs) hv
    simp only [List.length_cons,history,List.cons.injEq] at hh
    have ha : a=b+extra x y (st 0) cs := by simpa using he
    simp only [List.length_cons,history,List.cons.injEq,obs0]
    have hExtra := congrArg (extra x y (st 0)) hh.2
    rw [←extra_obs] at hExtra
    exact ⟨by rw [ha,hh.1,hExtra],hh⟩

end Kimberling289

namespace Kimberling289
def M : ℤ := 1000000000000
def H : ℤ := 10000000000000
def Xw : ℤ := 2379224878
def Yw : ℤ := -1000000000
def discData : List ℤ :=
  [120921542049123966108,
   85137398214181432050,
   59941684956283316840,
   42203053478090074476,
   29714995167368995266,
   20922230520505260122,
   14730379379057503510,
   10370566607815881552,
   7301664767474996864,
   5141481028204800994,
   3620222168815553552,
   2548565084054014912,
   1794041970505697516,
   1263256904857630284,
   889743829475100352,
   626493545824281450,
   440870465902124254,
   310267785117551218,
   218569689993104510,
   154050129104129170,
   108441541961986468,
   76215677069961896,
   53618765472005804,
   37839291632810662,
   26714430704576382,
   18772681193348138,
   13144614497607998,
   9251494633870504,
   6569806561417904,
   4653406307673934,
   3244992811094102,
   2249427168147654,
   1593148384422322,
   1153924104092908,
   819696730368348,
   555384899887724,
   376075124664058,
   275582390705708,
   210882393314776,
   147777307428594,
   90826806971300,
   58966065630758,
   50003224672762,
   43175715870414,
   27557249249268,
   12179473034120,
   7895585073500,
   11207552187796,
   11192950892710,
   5172900371128,
   111187410076,
   898032248200,
   4014557446964,
   3920318911434,
   824402242094,
   -905094107168,
   451467485362,
   2186201737174,
   1726790933504,
   41885767990,
   -431501104238,
   612188324606,
   1389719959938,
   870045096332,
   -8599892190,
   -20088080564,
   637454598486,
   913358694172,
   496736990768,
   75275858656,
   196447971576,
   561166204476,
   610753861116,
   328084544758,
   148992727098,
   275150717818,
   455836834420,
   420802472500,
   247156087736,
   182653091596,
   275236765148,
   353720389266,
   301664621712,
   205609167806,
   191608247724,
   247902426206,
   272276139602,
   225610375590,
   173825632546,
   174741517694,
   204457532886,
   203998849526,
   168569342432,
   141149826566,
   143850463966,
   155829417964,
   146241927382,
   123232193396,
   109598768342,
   112481350856,
   115037666862,
   104733690068,
   89078206850,
   80596452842,
   81422046110,
   78611092520,
   69799238422,
   60100273578,
   55280083358,
   53826725326,
   49675079972,
   42448400956,
   35562190718,
   32707300966,
   30333033164,
   26405588288,
   21028841948,
   16065119510,
   13755971218,
   10963722438,
   8309148292,
   5413023902,
   4275349268,
   3516899512]

lemma disc_hist : discData=history Xw Yw 124 :=
  valid_history discData (by decide +kernel)

def zerosData : List ℤ :=
  [4165471562,
   2932801037,
   2064909474,
   1453849256,
   1023617552,
   720702692,
   507428242,
   357267122,
   251542461,
   177104491,
   124694731,
   87794390,
   61813750,
   43521412,
   30642282,
   21574466,
   15190047,
   10694904,
   7529977,
   5301658,
   3732777,
   2628159,
   1850405,
   1302807,
   917273,
   645837,
   454717,
   320144,
   225397,
   158697,
   111738,
   78669,
   55382,
   38989,
   27452,
   19329,
   13606,
   9575,
   6739,
   4745,
   3340,
   2349,
   1651,
   1161,
   817,
   574,
   402,
   281,
   197,
   138,
   96,
   66,
   45,
   31,
   21,
   14,
   9,
   6,
   4]

lemma zeros_hist : zerosData=history 1 0 59 :=
  valid_history zerosData (by decide +kernel)

def lensData : List ℤ :=
  [9910593589,
   6977792552,
   4912883078,
   3459033822,
   2435416270,
   1714713578,
   1207285336,
   850018214,
   598475753,
   421371262,
   296676531,
   208882141,
   147068391,
   103546979,
   72904697,
   51330231,
   36140184,
   25445280,
   17915303,
   12613645,
   8880868,
   6252709,
   4402304,
   3099497,
   2182224,
   1536387,
   1081670,
   761526,
   536129,
   377432,
   265694,
   187025,
   131643,
   92654,
   65202,
   45873,
   32267,
   22692,
   15953,
   11208,
   7868,
   5519,
   3868,
   2707,
   1890,
   1316,
   914,
   633,
   436,
   298,
   202,
   136,
   91,
   60,
   39,
   25,
   16,
   10,
   6]

lemma lens_hist : lensData=history 0 1 59 :=
  valid_history lensData (by decide +kernel)

def Xv : ℤ := -470000000
def Yv : ℤ := 200000000
def altData : List ℤ :=
  [195546905884280979780000000,
   137679521157595435950000000,
   96936591558475931600000000,
   68250548113121706060000000,
   48053446514151608310000000,
   33833189413523596070000000,
   23821074011054830450000000,
   16771802389287328320000000,
   11808592477917701840000000,
   8314124688039069790000000,
   5853760256177829320000000,
   4121481265122172120000000,
   2901828410369277260000000,
   2043102365694461340000000,
   1438495557371809720000000,
   1012807533970933950000000,
   713091601629191890000000,
   502069361901383830000000,
   353494058202043250000000,
   248886027825239350000000,
   175234217998124380000000,
   123377882766946760000000,
   86867177701596740000000,
   61160934113417770000000,
   43061832563296170000000,
   30318723081131030000000,
   21346629136673930000000,
   15029609723085640000000,
   10581959649691040000000,
   7450484219169490000000,
   5245693335106370000000,
   3693357072661290000000,
   2600397232407670000000,
   1830872459526580000000,
   1289069965617780000000,
   907600842073940000000,
   639018292589830000000,
   449916257790380000000,
   316774402542160000000,
   223032667713990000000,
   157031538116300000000,
   110561847401930000000,
   77843736834670000000,
   54807761109090000000,
   38588728266180000000,
   27169327407200000000,
   19129221183500000000,
   13468388989060000000,
   9482743846450000000,
   6676555328680000000,
   4700790704260000000,
   3309705049000000000,
   2330277092540000000,
   1640687640390000000,
   1155166134890000000,
   813322906720000000,
   572639417470000000,
   403180239490000000,
   283868745440000000,
   199864877050000000,
   140719784470000000,
   99076981010000000,
   69757350630000000,
   49114368020000000,
   34580279550000000,
   24347083660000000,
   17142023010000000,
   12069162820000000,
   8497614080000000,
   5983004560000000,
   4212450360000000,
   2965793460000000,
   2088095460000000,
   1470193930000000,
   1035141630000000,
   728782630000000,
   513064900000000,
   361215700000000,
   254332160000000,
   179066860000000,
   126047180000000,
   88714710000000,
   62451120000000,
   43971410000000,
   30949740000000,
   21768410000000,
   15307070000000,
   10770450000000,
   7580110000000,
   5326490000000,
   3734010000000,
   2617010000000,
   1837520000000,
   1289210000000,
   898810000000,
   621940000000,
   430570000000,
   299060000000,
   205970000000,
   137960000000,
   89970000000,
   58580000000,
   38150000000,
   23270000000,
   11450000000,
   3800000000,
   -230000000,
   -2370000000,
   -4270000000,
   -5990000000,
   -6580000000,
   -6140000000,
   -5470000000,
   -5390000000,
   -5260000000,
   -4720000000,
   -3820000000,
   -2950000000,
   -2570000000,
   -2070000000,
   -1580000000,
   -1030000000,
   -820000000,
   -680000000]
lemma alt_hist : altData=history Xv Yv 124 :=
  valid_history altData (by decide +kernel)

lemma obs_get (x y : ℤ) (n i : ℕ) (hi : i<n) : (history x y n).getD (n-1-i) 0=obs x y i 0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : i=n
    · subst i;simp [history]
    · rw [show n+1-1-i=(n-1-i)+1 by omega];exact ih (by omega)

lemma disc_cert {n : ℕ} (hn : n<124) : -M ≤ obs Xw Yw n 0 ∧ (118 ≤ n → H*(n+1)^3 ≤ obs Xw Yw n 0) := by
  rw [←obs_get Xw Yw 124 n hn,←disc_hist]
  have h : ∀ i : Fin 124, -M  ≤  discData.getD (124-1-i.val) 0 ∧ (118 ≤ i.val → H*(i.val+1)^3 ≤ discData.getD (124-1-i.val) 0) := by decide +kernel
  exact h ⟨n,hn⟩

lemma alt_cert {n : ℕ} (hn : n<124) : -M ≤ obs Xv Yv n 0 ∧ (118 ≤ n → H*(n+1)^3 ≤ obs Xv Yv n 0) := by
  rw [←obs_get Xv Yv 124 n hn,←alt_hist]
  have h : ∀ i : Fin 124, -M  ≤  altData.getD (124-1-i.val) 0 ∧ (118 ≤ i.val → H*(i.val+1)^3 ≤ altData.getD (124-1-i.val) 0) := by decide +kernel
  exact h ⟨n,hn⟩

lemma zeros16 : obs 1 0 16 0=1651 := by
  rw [←obs_get 1 0 59 16 (by decide),←zeros_hist];decide +kernel

lemma lens16 : obs 0 1 16 0=3868 := by
  rw [←obs_get 0 1 59 16 (by decide),←lens_hist];decide +kernel

lemma zeros58 : obs 1 0 58 0=4165471562 := by
  rw [←obs_get 1 0 59 58 (by decide),←zeros_hist];decide +kernel

lemma lens58 : obs 0 1 58 0=9910593589 := by
  rw [←obs_get 0 1 59 58 (by decide),←lens_hist];decide +kernel

end Kimberling289

namespace Kimberling289

def small (j : ℕ) : State → Prop
  | .run a b | .head a b | .inner a b => a ≤ j ∧ b ≤ j
  | .zero b => b ≤ j

lemma small_next {s j} (h : small j s) : small (j+1) (next s) := by
  cases s with
  | run a b => cases a <;> simp [small,next] at h ⊢ <;> omega
  | zero b => simp [small,next] at h ⊢;omega
  | head a b => cases a <;> simp [small,next] at h ⊢ <;> omega
  | inner a b => simp [small,next] at h ⊢;omega

lemma st_small (j : ℕ) : small j (st j) := by induction j with
  | zero => simp [small,st]
  | succ j ih => exact small_next ih

lemma tl_le (b : ℕ) : tailLen b ≤ (b+3)^2 := by
  induction b with
  | zero => decide
  | succ b ih => rw [tailLen];nlinarith

lemma sizes_le {j s} (hs : small j s) : (sizes s).2  ≤  4*(j+6)^2 := by
  cases s with
  | run a b | head a b | inner a b =>
    obtain ⟨ha,hb⟩:=hs
    simp [sizes,norms]
    have h1 := tl_le b
    have h2 := Nat.pow_le_pow_left (show b+3 ≤ j+3 by omega) 2
    nlinarith
  | zero b =>
    change b ≤ j at hs
    simp [sizes,norms];have h1:=tl_le (b+1)
    have h2:=Nat.pow_le_pow_left (show b+1+3 ≤ j+4 by omega) 2
    nlinarith

lemma single_lower (j : ℕ) : -(4000000000:ℤ)*(j+6)^2  ≤  obs Xw Yw 0 (j+1) := by
  change _  ≤  score Xw Yw (([j+1].flatMap tok))
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,tok,score_block,bScore,Xw,Yw]
  have h : ((sizes (st j)).2:ℤ)  ≤  4*((j:ℤ)+6)^2 := by exact_mod_cast sizes_le (st_small j)
  have h0 := Int.natCast_nonneg (sizes (st j)).1
  linarith

lemma single_lower_alt (j : ℕ) : -(4000000000:ℤ)*(j+6)^2 ≤ obs Xv Yv 0 (j+1) := by
  change _ ≤ score Xv Yv ([j+1].flatMap tok)
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,tok,score_block,bScore,Xv,Yv]
  have h : ((sizes (st j)).2:ℤ) ≤ 4*((j:ℤ)+6)^2 := by exact_mod_cast sizes_le (st_small j)
  have h0 : ((sizes (st j)).1:ℤ) ≤ (sizes (st j)).2 := by
    exact_mod_cast (show (sizes (st j)).1 ≤ (sizes (st j)).2 by
      rw [←(block_stats _).1,←(block_stats _).2];exact List.count_le_length)
  have hh:=Int.natCast_nonneg (sizes (st j)).2
  linarith

lemma branch_lower {x y : ℤ} (single : ∀ j : ℕ, -(4000000000:ℤ)*(j+6)^2 ≤ obs x y 0 (j+1)) (n j : ℕ) (hs : ∀ i<n, -M ≤ obs x y i 0) :
    -(n:ℤ)*M-4000000000*(j+n+6:ℤ)^2 ≤ obs x y n (j+1) := by
  induction n generalizing j with
  | zero => simpa using single j
  | succ n ih =>
    rw [obsB]
    have hh:=ih (j+1) (fun i hi=>hs i (by omega))
    have h:=hs n (by omega)
    push_cast at hh ⊢
    cases emits (st j) <;> simp only [Bool.false_eq_true,if_false,if_true,zero_add]
    all_goals dsimp [M] at hh h ⊢;nlinarith

lemma four_step (x y : ℤ) (n : ℕ) : obs x y (n+4) 0 =
    obs x y (n+3) 0+obs x y n 0+obs x y n 4 := by
  rw [obs0,show obs x y (n+3) 1=obs x y (n+2) 2 by exact (obsB x y (n+2) 0).trans (by simp [st,emits]),
    show obs x y (n+2) 2=obs x y (n+1) 3 by exact (obsB x y (n+1) 1).trans (by simp [st,next,emits]),
    show obs x y (n+1) 3=obs x y n 0+obs x y n 4 by exact obsB x y n 2]
  ring

lemma barrierGen {x y : ℤ} (single : ∀ j : ℕ, -(4000000000:ℤ)*(j+6)^2 ≤ obs x y 0 (j+1))
    (cert : ∀ {n : ℕ},n<124 → -M ≤ obs x y n 0 ∧ (118 ≤ n → H*(n+1:ℤ)^3 ≤ obs x y n 0)) (n : ℕ) : -M ≤ obs x y n 0 ∧ (118 ≤ n → H*(n+1:ℤ)^3 ≤ obs x y n 0) := by
  induction n using Nat.strong_induction_on with
  | h n all =>
    by_cases hn : n<124
    · exact cert hn
    obtain ⟨m,rfl⟩ : ∃m, n=m+4 := ⟨n-4,by omega⟩
    have h1 := (all (m+3) (by omega)).2 (by omega)
    have h2 := (all m (by omega)).2 (by omega)
    have h3 := branch_lower single m 3 (fun i hi=>(all i (by omega)).1)
    rw [four_step]
    have large : (120:ℤ) ≤ m := by exact_mod_cast (show 120 ≤ m by omega)
    push_cast at h1 h3 ⊢
    have e : 0 ≤ (m:ℤ)-120 := by omega
    obtain ⟨t,ht⟩:=Int.le.dest large
    dsimp [H,M] at h1 h2 h3 ⊢
    rw [←ht] at h1 h2 h3 ⊢
    have ht0 : 0 ≤ (t:ℤ) := by positivity
    constructor <;> (try intro _) <;> nlinarith [sq_nonneg (t:ℤ),mul_nonneg ht0 (sq_nonneg (t:ℤ))]

theorem barrier : ∀ n : ℕ, -M ≤ obs Xw Yw n 0 ∧ (118 ≤ n → H*(n+1:ℤ)^3 ≤ obs Xw Yw n 0) := @barrierGen Xw Yw single_lower (fun {_} hn=>disc_cert hn)
theorem barrierAlt : ∀ n : ℕ, -M ≤ obs Xv Yv n 0 ∧ (118 ≤ n → H*(n+1:ℤ)^3 ≤ obs Xv Yv n 0) := @barrierGen Xv Yv single_lower_alt (fun {_} hn=>alt_cert hn)

end Kimberling289

namespace Kimberling289

lemma tail_ends (b : ℕ) : ∃ v, tail b=v++[false,true] := by
  induction b with
  | zero => exact ⟨[],rfl⟩
  | succ b ih => obtain ⟨v,h⟩:=ih;exact ⟨Q (b+2)++v,by simp [tail,h,List.append_assoc]⟩

lemma tok_ends (i : ℕ) : ∃ v, tok i=v++[false,true] := by
  cases i with
  | zero => exact ⟨[false,false,true,false],rfl⟩
  | succ j =>
    rw [tok];cases st j with
    | run a b => obtain ⟨v,h⟩:=tail_ends b; exact ⟨Q (a+1)++v,by simp [block,N,h,List.append_assoc]⟩
    | head a b => obtain ⟨v,h⟩:=tail_ends b; exact ⟨[false,false]++Q (a+1)++v,by simp [block,N,h,List.append_assoc]⟩
    | inner a b => obtain ⟨v,h⟩:=tail_ends b; exact ⟨[false,false,true,false]++Q (a+1)++v,by simp [block,N,h,List.append_assoc]⟩
    | zero b => obtain ⟨v,h⟩:=tail_ends (b+1);simp [block,N,h,←List.append_assoc]

lemma tile_ends (n i : ℕ) : ∃ v, tile n i=v++[false,true] := by
  induction n generalizing i with
  | zero => simpa [tile,expand] using tok_ends i
  | succ n ih =>
    rw [tile_step]
    cases i with
    | zero => obtain ⟨v,h⟩:=ih 1;exact ⟨tile n 0++v,by simp [sigma,h,List.append_assoc]⟩
    | succ j => obtain ⟨v,h⟩:=ih (j+2);cases e : emits (st j) <;> simp [sigma,e,h,←List.append_assoc]

lemma zero_grows (n : ℕ) : n+1 ≤ (tile n 0).count false := by
  induction n with
  | zero => decide
  | succ n ih => rw [tile_step];obtain ⟨v,h⟩:=tile_ends n 1;simp [sigma,h];omega

lemma word_first {u : List Bool} {n : ℕ} (hp : u.IsPrefix (safe n)) :
    List.ofFn (fun i : Fin u.length => word i)=u := by
  apply List.ext_getElem (by simp);intro i hi hi'
  simp only [List.getElem_ofFn]
  have hn : i<(safe n).length := lt_of_lt_of_le hi' hp.length_le
  have H:=safe_value n i hn
  rw [←H];simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hn] using (hp.getElem hi').symm

lemma positions_end (n : ℕ) : At word false ((tile n 0).count false) ((tile n 0).length-1) ∧
    At word true ((tile n 0).count true) (tile n 0).length := by
  obtain ⟨v,h⟩:=tile_ends n 0
  have hp:=tile_prefix n
  rw [h] at hp ⊢
  have hv : v.IsPrefix (safe (n+2)) := (List.prefix_append v _).trans hp
  have h0 : (v++[false]).IsPrefix (safe (n+2)) :=
    (show (v++[false]).IsPrefix (v++[false,true]) from ⟨[true],by simp⟩).trans hp
  have wv (u : List Bool) (b : Bool) (w : List Bool) (hp : (u++b::w).IsPrefix (safe (n+2))) :
      word u.length=b := by
    have hi : u.length<(u++b::w).length := by simp
    have H:=hp.getElem hi
    have hh : u.length<(safe (n+2)).length := lt_of_lt_of_le hi hp.length_le
    rw [←safe_value (n+2) _ hh]
    simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hh] using H.symm
  constructor
  · refine ⟨v.length,by simp, wv v false [true] hp,?_⟩
    rw [word_first hv];simp
  · refine ⟨(v++[false]).length,by simp,?_,?_⟩
    · exact wv (v++[false]) true [] (by simpa using hp)
    · rw [word_first h0];simp

lemma obs_zeros {n z : ℕ} (h : obs 1 0 n 0=(z:ℤ)) : (tile n 0).count false=z := by
  simp only [obs,score,one_mul,zero_mul,add_zero] at h;exact_mod_cast h
lemma obs_len {n l : ℕ} (h : obs 0 1 n 0=(l:ℤ)) : (tile n 0).length=l := by
  simp only [obs,score,one_mul,zero_mul,zero_add] at h;exact_mod_cast h

lemma zero_witness : At word false 4165471562 9910593588 := by
  have Z : (tile 58 0).count false=4165471562 := obs_zeros zeros58
  have L : (tile 58 0).length=9910593589 := obs_len lens58
  simpa only [Z,L] using (positions_end 58).1

lemma one_witness : At word true 2217 3868 := by
  have Z : (tile 16 0).count false=1651 := obs_zeros zeros16
  have L : (tile 16 0).length=3868 := obs_len lens16
  have zo (w : List Bool) : w.count false+w.count true=w.length := by
    induction w with
    | nil => rfl
    | cons b w ih => cases b <;> simp <;> omega
  have O : (tile 16 0).count true=2217 := by have:=zo (tile 16 0);omega
  simpa only [O,L] using (positions_end 16).2

end Kimberling289

namespace Kimberling289

lemma arb (N : ℕ) : ∃ n p : ℕ, N  ≤  n ∧ 0 < n ∧ At word false n p ∧ (p:ℝ)/n  ≤  2379224878/1000000000 := by
  let k:=max 118 N
  let v:=tile k 0
  have h1 : 118 ≤ k := le_max_left ..;have h2 : N ≤ k := le_max_right ..
  have g:=zero_grows k
  obtain ⟨u,hu⟩:=tile_ends k 0
  have ln : 1 ≤ v.length := by change 1 ≤ (tile k 0).length;rw [hu];simp
  have zpos : 0 < v.count false := by dsimp [v];omega
  refine ⟨v.count false,v.length-1,by dsimp [v];omega,zpos,(positions_end k).1,?_⟩
  have d:= (barrier k).2 h1
  have non : 0 ≤ obs Xw Yw k 0 := by
    exact (mul_nonneg (by decide : (0:ℤ) ≤ H) (by positivity)).trans d
  change 0 ≤ Xw*v.count false+Yw*v.length at non
  dsimp [Xw,Yw] at non
  rw [div_le_div_iff₀ (by exact_mod_cast zpos) (by norm_num)]
  have eq : ((v.length-1:ℕ):ℝ)=v.length-1 := by push_cast [Nat.cast_sub ln];rfl
  rw [eq]
  have nn : (0:ℝ) ≤ 2379224878*(v.count false:ℝ)+(-1000000000)*(v.length:ℝ) := by exact_mod_cast non
  linarith

lemma counts (w : List Bool) : w.count false+w.count true=w.length := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp <;> omega

lemma one58 : At word true 5745122027 9910593589 := by
  have Z : (tile 58 0).count false=4165471562 := obs_zeros zeros58
  have L : (tile 58 0).length=9910593589 := obs_len lens58
  have O : (tile 58 0).count true=5745122027 := by have:=counts (tile 58 0);omega
  simpa only [O,L] using (positions_end 58).2

lemma arb_one (N : ℕ) : ∃ n p : ℕ, N ≤ n ∧ 0<n ∧ At word true n p ∧
    (2379224878/1379224878:ℝ) ≤ (p:ℝ)/n ∧ (p:ℝ)/n ≤ 47/27 := by
  have grows (k : ℕ) : k+1 ≤ (tile k 0).count true := by
    induction k with
    | zero => decide
    | succ k ih => rw [tile_step];obtain ⟨u,h⟩:=tile_ends k 1;simp [sigma,h];omega
  let k:=max N 118
  let v:=tile k 0
  have h118 : 118 ≤ k := le_max_right ..
  have hN : N ≤ k := le_max_left ..
  have g : k+1 ≤ v.count true := grows k
  have op : 0<(v.count true:ℝ) := by exact_mod_cast (show 0<v.count true by omega)
  refine ⟨v.count true,v.length,by omega,by omega,(positions_end k).2,?_⟩
  have dt : (0:ℤ) ≤ obs Xw Yw k 0 :=
    (mul_nonneg (by decide : (0:ℤ) ≤ H) (by positivity)).trans ((barrier k).2 h118)
  have et : (0:ℤ) ≤ obs Xv Yv k 0 :=
    (mul_nonneg (by decide : (0:ℤ) ≤ H) (by positivity)).trans ((barrierAlt k).2 h118)
  change 0 ≤ 2379224878*(v.count false:ℤ)+(-1000000000)*(v.length:ℤ) at dt
  change 0 ≤ -470000000*(v.count false:ℤ)+200000000*(v.length:ℤ) at et
  have d : (0:ℝ) ≤ 2379224878*(v.count false:ℝ)+(-1000000000)*(v.length:ℝ) := by exact_mod_cast dt
  have e : (0:ℝ) ≤ -470000000*(v.count false:ℝ)+200000000*(v.length:ℝ) := by exact_mod_cast et
  have zo : (v.count false:ℝ)+(v.count true:ℝ)=v.length := by exact_mod_cast counts v
  exact ⟨(div_le_div_iff₀ (by norm_num) op).mpr (by linarith),
    (div_le_div_iff₀ op (by norm_num)).mpr (by linarith)⟩

lemma corrected_one_limit (m : ℝ) (hm : Converges word true m) :
    2379224878/1379224878 ≤ m ∧ m ≤ 47/27 := by
  constructor
  · by_contra! contra
    obtain ⟨N,hN⟩:=hm _ (sub_pos.mpr contra)
    obtain ⟨n,p,hi,hp,atP,lo,hi'⟩:=arb_one N
    have h:=(abs_lt.mp (hN n p hi hp atP)).2;linarith
  · by_contra! contra
    obtain ⟨N,hN⟩:=hm _ (sub_pos.mpr contra)
    obtain ⟨n,p,hi,hp,atP,lo,hi'⟩:=arb_one N
    have h:=(abs_lt.mp (hN n p hi hp atP)).1;linarith

theorem result : OMA.S_oeis_a289008.Statement := by
  refine ⟨⟨word,word_limits,fun w hw=>limits_unique hw⟩,?_⟩
  intro w hw;rw [limits_unique hw]
  have wh : (2379224878/1000000000:ℝ) < 9910593588/4165471562 := by norm_num
  refine ⟨⟨4165471562,9910593588,by decide,zero_witness,wh⟩,arb,one_witness,one58,arb_one,?_,?_,?_,?_⟩
  · intro m hm hc;linarith [(corrected_one_limit m hc).2]
  · intro m hc
    exact ⟨5745122027,9910593589,by decide,one58,lt_of_lt_of_le (by norm_num) (corrected_one_limit m hc).1⟩
  · rintro ⟨m,ml,mu,conv,hb⟩
    have B:= (hb 4165471562 9910593588 (by decide) zero_witness).1
    norm_num at B
    have gap : (2379224878/1000000000:ℝ) < m := by norm_num at wh;linarith
    obtain ⟨N,hn⟩:=conv (m-2379224878/1000000000) (by linarith)
    obtain ⟨n,p,hN,hp,ha,hb'⟩:=arb N
    have H:=(abs_lt.mp (hn n p hN hp ha)).1
    linarith
  · rintro ⟨m,ml,mu,conv,hb⟩
    have B:=(hb 2217 3868 (by decide) one_witness).2
    norm_num at B;linarith
end Kimberling289

theorem OMA.solution : type_of% @OMA.S_oeis_a289008.main := Kimberling289.result
