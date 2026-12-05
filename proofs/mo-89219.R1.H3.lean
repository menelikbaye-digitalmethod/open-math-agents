import OMAReductions.R_mo_89219_R1

/-!
# Strict concavity of the binary minimax integrals at every positive depth

Fold the two sides of the fixed point together using the coordinates (z^2)
and (1-z). Their common iterate is U(z)=2z²-z⁴ on [r,1], where r²=1-r.
Integrating by parts expresses the second difference as the integral of an
explicit polynomial score against the derivative of U iterated n+2 times.

The score is nonnegative up to 4/5, at least 1/100 on [17/25,39/50], and
at least −1/10 on [4/5,1]. The integer interpolation coefficients verify
these bounds in the kernel. At depth three the image of the middle interval
is more than ten times as long as the image of the tail. Concavity preserves
that inequality under every subsequent iteration, giving a positive integral.
The all-arity argument uses U(z)=1-(1-z^c)^c. Its derivative decreases
on [r,1] by Bernoulli's inequality, so the same interval comparison
applies in every arity. For c=3 a rational interval checker verifies the
score bounds. A divided-difference factorization controls the fixed point.
Source https://mathoverflow.net/questions/89219
Credit @Oceanswave
-/

namespace MinimaxBinary
open Set MeasureTheory intervalIntegral OMA.S_mo_89219
noncomputable def U (z : ℝ) := 2*z^2-z^4
noncomputable def B (n : ℕ) := U^[n]
noncomputable def speed (z : ℝ) := 4*z*(1-z^2)
noncomputable def J : ℕ → ℝ → ℝ
  | 0 => fun _ => 1
  | n+1 => fun z => speed (B n z)*J n z
noncomputable def r := (Real.sqrt 5-1)/2

theorem r_bounds : 3/5 ≤ r ∧ r ≤ 17/25 := by
  have h := Real.sq_sqrt (by norm_num : 0 ≤ (5:ℝ))
  dsimp [r]
  constructor <;> nlinarith [Real.sqrt_nonneg 5]
theorem r_eq : r^2=1-r := by
  dsimp [r]; nlinarith [Real.sq_sqrt (by norm_num : 0 ≤ (5:ℝ))]
theorem U_r : U r=r := by
  unfold U
  rw [show r^4=(r^2)^2 by ring,r_eq]
  nlinarith only [r_eq]
theorem U_one : U 1=1 := by norm_num [U]
theorem U_step (n : ℕ) (z : ℝ) : B (n+1) z=U (B n z) := Function.iterate_succ_apply' _ _ _
theorem B_add (i n : ℕ) (z : ℝ) : B i (B n z)=B (i+n) z :=
  (Function.iterate_add_apply _ _ _ _).symm
theorem B_r (n : ℕ) : B n r=r := by induction n with | zero => rfl | succ n ih => rw [U_step,ih,U_r]
theorem B_one (n : ℕ) : B n 1=1 := by induction n with | zero => rfl | succ n ih => rw [U_step,ih,U_one]
theorem B_cont (n : ℕ) : Continuous (B n) := (show Continuous U by unfold U; fun_prop).iterate _
theorem J_cont (n : ℕ) : Continuous (J n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih => exact ((show Continuous speed by unfold speed; fun_prop).comp (B_cont n)).mul ih
theorem B_deriv (n : ℕ) (z : ℝ) : HasDerivAt (B n) (J n z) z := by
  induction n with
  | zero => exact hasDerivAt_id _
  | succ n ih =>
    have h (v : ℝ) : HasDerivAt U (speed v) v := by
      convert (((hasDerivAt_id v).pow 2).const_mul 2).sub ((hasDerivAt_id v).pow 4) using 1 <;> try rfl
      simp [speed]; ring
    rw [show B (n+1) = U ∘ B n from funext (U_step n)]
    exact (h (B n z)).comp z ih

theorem U_le (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) : U a ≤ U b := by
  have aa := mul_self_le_mul_self ha (hab.trans hb)
  have bb := mul_self_le_mul_self (ha.trans hab) hb
  have h := mul_nonneg (mul_nonneg (sub_nonneg.mpr hab) (by linarith : 0 ≤ a+b))
    (show 0 ≤ 2-a^2-b^2 by nlinarith only [aa,bb])
  unfold U; linarith only [h]
theorem B_mem (n : ℕ) {z : ℝ} (hz : z ∈ Icc r 1) : B n z ∈ Icc r 1 := by
  induction n with
  | zero => exact hz
  | succ n ih =>
    rw [U_step]
    exact ⟨U_r ▸ U_le _ _ (by linarith [r_bounds.1]) ih.1 ih.2,
      U_one ▸ U_le _ _ (by linarith [r_bounds.1,ih.1]) ih.2 le_rfl⟩
theorem B_order (n : ℕ) {x y : ℝ} (hx : r ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    B n x ≤ B n y := by
  induction n with
  | zero => exact hxy
  | succ n ih =>
    rw [U_step,U_step]
    exact U_le _ _ (by linarith [(B_mem n ⟨hx,hxy.trans hy⟩).1,r_bounds.1]) ih (B_mem n ⟨hx.trans hxy,hy⟩).2
theorem J_nonneg (n : ℕ) {z : ℝ} (hz : z ∈ Icc r 1) : 0 ≤ J n z := by
  induction n with
  | zero => exact zero_le_one
  | succ n ih =>
    have mem := B_mem n hz
    have hp : 0 ≤ B n z := by linarith [r_bounds.1,mem.1]
    have h := mul_self_le_mul_self hp mem.2
    exact mul_nonneg (mul_nonneg (by positivity) (by nlinarith [h] : 0≤1-(B n z)^2)) ih

theorem U_lt_one {z : ℝ} (ha : r ≤ z) (hb : z < 1) : U z < 1 := by
  have h : 0 < (1-z^2)^2 := by
    apply sq_pos_of_pos
    nlinarith [mul_pos (sub_pos.mpr hb) (show 0 < 1+z by linarith [r_bounds.1])]
  unfold U; linarith only [h]
theorem B_lt_one (n : ℕ) {z : ℝ} (ha : r ≤ z) (hb : z < 1) : B n z < 1 := by
  induction n with
  | zero => exact hb
  | succ n ih => rw [U_step]; exact U_lt_one (B_mem n ⟨ha,hb.le⟩).1 ih

/-- The middle interval remains more than ten times as long as the upper tail
after three applications of U and after every subsequent application. -/
theorem separation (n : ℕ) : 10*(1-B (3+n) (4/5)) < B (3+n) (39/50)-B (3+n) (17/25) := by
  induction n with
  | zero => norm_num [B,Function.iterate_succ_apply',U]
  | succ n ih =>
    let a := B (3+n) (17/25)
    let b := B (3+n) (39/50)
    let t := B (3+n) (4/5)
    have ha : 3/5 ≤ a := r_bounds.1.trans (B_mem _ ⟨r_bounds.2,by norm_num⟩).1
    have ab : a ≤ b := B_order _ r_bounds.2 (by norm_num) (by norm_num)
    have bt : b ≤ t := B_order _ (by linarith [r_bounds.2]) (by norm_num) (by norm_num)
    have ht : t < 1 := B_lt_one _ (by linarith [r_bounds.2]) (by norm_num)
    have ta : 0 < speed t := by
      dsimp [speed]; apply mul_pos (by linarith) ; nlinarith [mul_pos (sub_pos.mpr ht) (show 0<1+t by linarith)]
    have bb : 9/25 ≤ b*b := by nlinarith only [mul_self_le_mul_self (by norm_num : (0:ℝ)≤3/5) (ha.trans ab)]
    have aa : 9/25 ≤ a*a := by nlinarith only [mul_self_le_mul_self (by norm_num : (0:ℝ)≤3/5) ha]
    have cross : a*a ≤ a*b := mul_le_mul_of_nonneg_left ab (by linarith)
    have sl : (b-a)*speed b ≤ U b-U a := by
      dsimp [U,speed]
      nlinarith only [mul_nonneg (sq_nonneg (b-a)) (show 0≤a^2+2*a*b+3*b^2-2 by nlinarith only [aa,bb,cross])]
    have cross2 : b*b ≤ b*t := mul_le_mul_of_nonneg_left bt (by linarith)
    have tt := mul_self_le_mul_self (by linarith : 0≤b) bt
    have dec : speed t ≤ speed b := by
      dsimp [speed]
      nlinarith only [mul_nonneg (sub_nonneg.mpr bt) (show 0≤b^2+b*t+t^2-1 by nlinarith only [bb,cross2,tt])]
    have tail : 1-U t ≤ (1-t)*speed t := by
      dsimp [U,speed]
      nlinarith only [mul_nonneg (sq_nonneg (1-t)) (show 0≤(1+t)*(3*t-1) by apply mul_nonneg <;> linarith)]
    have mult := mul_lt_mul_of_pos_right ih ta
    have more := mul_le_mul_of_nonneg_left dec (sub_nonneg.mpr ab)
    rw [Nat.add_succ,U_step,U_step,U_step]
    change 10*(1-U t) < U b-U a
    change (10*(1-t))*speed t < (b-a)*speed t at mult
    linarith only [mult,more,sl,tail]

end MinimaxBinary

namespace MinimaxBinary
noncomputable def P (z : ℝ) := U (U z)^2-2*U z^2+z^2
noncomputable def Q (z : ℝ) := U (U z)-2*U z+z
noncomputable def score (w z : ℝ) := 2*w*P z-Q z
noncomputable def mixPoly : List ℕ → ℝ → ℝ
  | [] , _ => 0
  | [n], _ => n
  | n::m::l, t => (n:ℝ)*(1-t)+t*mixPoly (m::l) t

private theorem mix_nonneg (s : List ℕ) (t : ℝ) (hl : 0≤t) (hr : t≤1) : 0 ≤ mixPoly s t := by
  induction s with
  | nil => exact le_rfl
  | cons a l ih =>
    cases l with
    | nil => exact Nat.cast_nonneg _
    | cons b tail =>
      exact add_nonneg (mul_nonneg (Nat.cast_nonneg a) (sub_nonneg.mpr hr)) (mul_nonneg hl ih)

private theorem left_factor {z : ℝ} (hz : r ≤ z) (h1 : z ≤ 1) : 0 ≤ U z-z := by
  have hz0 : 0≤z := by linarith [r_bounds.1]
  have e := mul_self_le_mul_self (by linarith [r_bounds.1] : 0≤r) hz
  have h : 0≤z^2+z-1 := by nlinarith only [r_eq,hz,e]
  dsimp [U]
  nlinarith only [mul_nonneg (mul_nonneg hz0 (sub_nonneg.mpr h1)) h]

private theorem piece0 (z : ℝ) (ha : 3/5 ≤ z) (hb : z ≤ 4/5) (hzr : r≤z) :
    0 ≤ score (3/5) z := by
  let t := (z-(3/5))/((4/5)-(3/5))
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr ha) (by norm_num)
  have ht' : t ≤ 1 := by dsimp [t]; rw [div_le_one (by norm_num)]; linarith
  let co : List ℕ := [34513600693032081509,184450773007003702743,131866267966613018821,11332876240218675338,6929481641756436988,31936348962104823128,36529954781596425043,33664548538021118073,32658015333748342443,32816450562813106768,32940401572762289278,32947368983285725738,32939117504043601733,32937243443365015763,32937406941831488363,32937529666173259283,32937542542412457053,32937539896742490293,32937539061395235953,32937539010849183503,32937539023627387823,32937539026454428943,32937539026624309433,32937539026607557193,32937539026603490093,32937539026603123931,32937539026603105619,32937539026603105115,32937539026603105109]
  have val := mix_nonneg co t ht ht'

  have ident : (186264514923095703125:ℝ)*score (3/5) z = (U z-z)*mixPoly co t := by
    simp only [score,P,Q,U,co,t,mixPoly]
    ring
  have pos := mul_nonneg (left_factor hzr (by linarith)) val
  linarith only [ident,pos]

private theorem lowFirst (z : ℝ) (ha : 3/5 ≤ z) (hb : z ≤ 4/5) (hzr : r≤z) : 0 ≤ score (3/5) z := by

  exact piece0 z (by linarith) hb hzr

private theorem piece1 (z : ℝ) (ha : 3/5 ≤ z) (hb : z ≤ 4/5) (hzr : r≤z) :
    0 ≤ score (1) z := by
  let t := (z-(3/5))/((4/5)-(3/5))
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr ha) (by norm_num)
  have ht' : t ≤ 1 := by dsimp [t]; rw [div_le_one (by norm_num)]; linarith
  let co : List ℕ := [24848913345431266753,73275975340713473831,44200996487731683357,2692290533848933446,2219245345429228996,10828732938540149376,12347902916293860431,11378368901508341441,11041176314862728731,11094121826601764756,11135483995933783926,11137810128217637746,11135059736862190161,11134435049969328171,11134489549458152371,11134530457572076011,11134534749651808601,11134533867761819681,11134533589312734901,11134533572464050751,11134533576723452191,11134533577665799231,11134533577722426061,11134533577716841981,11134533577715486281,11134533577715364227,11134533577715358123,11134533577715357955,11134533577715357953]
  have val := mix_nonneg co t ht ht'

  have ident : (37252902984619140625:ℝ)*score (1) z = (U z-z)*mixPoly co t := by
    simp only [score,P,Q,U,co,t,mixPoly]
    ring
  have pos := mul_nonneg (left_factor hzr (by linarith)) val
  linarith only [ident,pos]

private theorem lowSecond (z : ℝ) (ha : 3/5 ≤ z) (hb : z ≤ 4/5) (hzr : r≤z) : 0 ≤ score (1) z := by

  exact piece1 z (by linarith) hb hzr

theorem low_score (w z : ℝ) (hw : r≤w) (hw' : w≤1) (ha : r≤z) (hb : z≤4/5) :
    0 ≤ score w z := by
  have h0 := lowFirst z (r_bounds.1.trans ha) hb ha
  have h1 := lowSecond z (r_bounds.1.trans ha) hb ha
  dsimp [score] at *
  by_cases hp : 0 ≤ P z
  · nlinarith only [h0,mul_nonneg (sub_nonneg.mpr (r_bounds.1.trans hw)) hp]
  · nlinarith only [h1,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hw') (le_of_not_ge hp)]

private theorem piece2 (z : ℝ) (ha : 17/25 ≤ z) (hb : z ≤ 39/50) :
    1/100 ≤ score (3/5) z := by
  let t := (z-(17/25))/((39/50)-(17/25))
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr ha) (by norm_num)
  have ht' : t ≤ 1 := by dsimp [t]; rw [div_le_one (by norm_num)]; linarith
  let co : List ℕ := [17822570191207779407922920584451987827182746434797568,156558804210098369663458739427144161021347661912997888,130675919865662210623642675370845902475987355422425088,40821235314150141334460790920490596238342892277465088,37154940292079061527143432149252748138854152130265088,48669809246362097697904610319270034431639327067865088,49946897534791551581718605559390922153905394011865088,49365383231318187823751004515622500112717615451865088,49271052162890569046920357128069673575307055451865088,49288655245541280044487760026396257005655855451865088,49293054271435664679701045414399016279332655451865088,49292789737019703547588440711904392686884655451865088,49292643905411612117876469757400419380004655451865088,49292638634744975830383039090741912116004655451865088,49292641461858003499434730321544610036004655451865088,49292641825424621787483359048935927316004655451865088,49292641810430875020998233006537570641004655451865088,49292641803530330989385985514943842641004655451865088,49292641803083490812247843568648042641004655451865088,49292641803121267331670510076724542641004655451865088,49292641803129127996503322347606855141004655451865088,49292641803129501027558717071305605141004655451865088,49292641803129475111161622700547011391004655451865088,49292641803129470532540257360341933266004655451865088,49292641803129470292857311533977797523817155451865088,49292641803129470294410439943831313148817155451865088,49292641803129470295455944812505019203504655451865088,49292641803129470295532679109708083168348405451865088,49292641803129470295535879906240714088758561701865088,49292641803129470295535966043058646217664811701865088,49292641803129470295535967533293974891981217951865088,49292641803129470295535967548493159309705827326865088,49292641803129470295535967548563008502801988215536963]
  have val := mix_nonneg co t ht ht'

  have ident : (5820766091346740722656250000000000000000000000000000000:ℝ)*(score (3/5) z-(1/100)) = mixPoly co t := by
    simp only [score,P,Q,U,co,t,mixPoly]
    ring
  linarith only [ident,val]

private theorem middleFirst (z : ℝ) (ha : 17/25 ≤ z) (hb : z ≤ 39/50) : 1/100 ≤ score (3/5) z := by

  exact piece2 z (by linarith) hb

private theorem piece3 (z : ℝ) (ha : 17/25 ≤ z) (hb : z ≤ 39/50) :
    1/100 ≤ score (1) z := by
  let t := (z-(17/25))/((39/50)-(17/25))
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr ha) (by norm_num)
  have ht' : t ≤ 1 := by dsimp [t]; rw [div_le_one (by norm_num)]; linarith
  let co : List ℕ := [24178238670427228004315973528150662609060915478265856,80659518796653220834244579809048053673782553970999296,58457250306675286262639225123615300825329118474141696,24673441959139549770411930306830198746114297425821696,24828685201519077503910310716417582712951384043421696,29058860210248934144164036773090011477213109022621696,29472207279520905490852035186463640717968464670621696,29267336834873622128821168171874166704239205150621696,29235105959305401994552098209356557858435685150621696,29241064386942471676032899175465419001885285150621696,29242547806894444085361806804799672093110885150621696,29242460286174855214338594820634797562294885150621696,29242411616256266868810418304550139793334885150621696,29242409851612426456735785165663970705334885150621696,29242410793614880292891850211348203345334885150621696,29242410914795309064231546115270309105334885150621696,29242410909797315865188619477927888130334885150621696,29242410907497134521317870314063312130334885150621696,29242410907348187795605156331964712130334885150621696,29242410907360779968746045167990212130334885150621696,29242410907363400190356982591617649630334885150621696,29242410907363524534042114166183899630334885150621696,29242410907363515895243082709264368380334885150621696,29242410907363514369035960929196009005334885150621696,29242410907363514289141645653741297091272385150621696,29242410907363514289659355123692468966272385150621696,29242410907363514290007856746583704317834885150621696,29242410907363514290033434845651392306116135150621696,29242410907363514290034501777828935946252853900621696,29242410907363514290034530490101579989221603900621696,29242410907363514290034530986846689547327072650621696,29242410907363514290034530991913084353235275775621696,29242410907363514290034530991936367417600662738512321]
  have val := mix_nonneg co t ht ht'

  have ident : (1164153218269348144531250000000000000000000000000000000:ℝ)*(score (1) z-(1/100)) = mixPoly co t := by
    simp only [score,P,Q,U,co,t,mixPoly]
    ring
  linarith only [ident,val]

private theorem middleSecond (z : ℝ) (ha : 17/25 ≤ z) (hb : z ≤ 39/50) : 1/100 ≤ score (1) z := by

  exact piece3 z (by linarith) hb

theorem middle_score (w z : ℝ) (hw : r≤w) (hw' : w≤1) (ha : 17/25≤z) (hb : z≤39/50) :
    1/100 ≤ score w z := by
  have h0 := middleFirst z ha hb
  have h1 := middleSecond z ha hb
  dsimp [score] at *
  by_cases hp : 0 ≤ P z
  · nlinarith only [h0,mul_nonneg (sub_nonneg.mpr (r_bounds.1.trans hw)) hp]
  · nlinarith only [h1,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hw') (le_of_not_ge hp)]

private theorem piece4 (z : ℝ) (ha : 4/5 ≤ z) (hb : z ≤ 9/10) :
    -1/10 ≤ score (3/5) z := by
  let t := (z-(4/5))/((9/10)-(4/5))
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr ha) (by norm_num)
  have ht' : t ≤ 1 := by dsimp [t]; rw [div_le_one (by norm_num)]; linarith
  let co : List ℕ := [28112244364459648229134521335808,18988655303123396501585096867840,11359767489275965739050469425152,13640477458309954557674145185792,15865328240167161522099293519872,15890301508504066555089180950528,15734189192402508530801151311872,15729260272874256027362835562496,15736595970925035921059029712896,15736780127661783588532645789696,15736442187315278148635539275776,15736416484630368427517774135296,15736427314075481048886663970816,15736429228434845858202875068416,15736429139838869612629108719616,15736429085487538585453168951296,15736429081038291655523691298816,15736429081447053339715950247936,15736429081557068509597338075136,15736429081564154895287808065536,15736429081563749574186423648256,15736429081563641231418327924736,15736429081563633095628760662016,15736429081563632992357562761216,15736429081563633028787094639616,15736429081563633032905190167552,15736429081563633033158985450496,15736429081563633033169556300800,15736429081563633033169867905280,15736429081563633033169874371840,15736429081563633033169874462272,15736429081563633033169874463040,15736429081563633033169874463043]
  have val := mix_nonneg co t ht ht'

  have ident : (250000000000000000000000000000000:ℝ)*(score (3/5) z-(-1/10)) = mixPoly co t := by
    simp only [score,P,Q,U,co,t,mixPoly]
    ring
  linarith only [ident,val]

private theorem piece5 (z : ℝ) (ha : 9/10 ≤ z) (hb : z ≤ 1) :
    -1/10 ≤ score (3/5) z := by
  let t := (z-(9/10))/((1)-(9/10))
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr ha) (by norm_num)
  have ht' : t ≤ 1 := by dsimp [t]; rw [div_le_one (by norm_num)]; linarith
  let co : List ℕ := [15736429081563633033169874463043,6307121019743441686476177052707,16870266494484255386018887087795,25389699129247947838475969148115,25689032286177882509778237929595,25021475805991019207208413976027,24981612658785014415931135064843,25004133250565902895261770959275,25000844601056038388162084538175,24999502491150110002346127663775,24999869840111322107610544482095,25000006521486554639704556431055,25000006188510734899794946905575,25000000714271991423353929336775,24999999942599439255581995219575,24999999976352849857933986558615,24999999997787481114116953612585,25000000000071069135238030868425,25000000000038963669656318623225,25000000000004218486582291406425,25000000000000150455855513122545,24999999999999983047151784927505,24999999999999996837951121192225,24999999999999999723689983021825,24999999999999999983678892584725,24999999999999999999293900132917,24999999999999999999977135176933,24999999999999999999999448299205,24999999999999999999999990331885,24999999999999999999999999883405,24999999999999999999999999999133,24999999999999999999999999999997,25000000000000000000000000000000]
  have val := mix_nonneg co t ht ht'

  have ident : (250000000000000000000000000000000:ℝ)*(score (3/5) z-(-1/10)) = mixPoly co t := by
    simp only [score,P,Q,U,co,t,mixPoly]
    ring
  linarith only [ident,val]

private theorem tailFirst (z : ℝ) (ha : 4/5 ≤ z) (hb : z ≤ 1) : -1/10 ≤ score (3/5) z := by

  by_cases hpiece4 : z ≤ 9/10
  · exact piece4 z (by linarith) hpiece4

  exact piece5 z (by linarith) hb

private theorem piece6 (z : ℝ) (ha : 4/5 ≤ z) (hb : z ≤ 17/20) :
    -1/10 ≤ score (1) z := by
  let t := (z-(4/5))/((17/20)-(4/5))
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr ha) (by norm_num)
  have ht' : t ≤ 1 := by dsimp [t]; rw [div_le_one (by norm_num)]; linarith
  let co : List ℕ := [25993546088341297390869107840636531245056,17087753810565379684569807788379071315968,13909475475717907646662860543888315121664,14481696001365779139898425674024011956224,14712133973310972885539305830999480336384,14712837858294685467909968410305615626240,14709012450409603248116990384356104077312,14708942829026651086962373473687115399168,14708984860257807102400306169566847827968,14708985487498734362830623008103772192768,14708985017807052767369735610290518622208,14708984999720202288392421755823889317888,14708985003494757789798043257499946057728,14708985003828971845181892183394592227328,14708985003821224198813852286926012284928,14708985003818849497003000952000241205248,14708985003818752301502280999251096895488,14708985003818756766269903536564845150208,14708985003818757367099417982117565431808,14708985003818757386449975174227619217408,14708985003818757385896576763804094824448,14708985003818757385822614767450747568128,14708985003818757385819837751278455226368,14708985003818757385819820126327346823168,14708985003818757385819823234980733779968,14708985003818757385819823410686142971904,14708985003818757385819823416100442341376,14708985003818757385819823416213198077952,14708985003818757385819823416214859968512,14708985003818757385819823416214877212672,14708985003818757385819823416214877333248,14708985003818757385819823416214877333760,14708985003818757385819823416214877333761]
  have val := mix_nonneg co t ht ht'

  have ident : (214748364800000000000000000000000000000000:ℝ)*(score (1) z-(-1/10)) = mixPoly co t := by
    simp only [score,P,Q,U,co,t,mixPoly]
    ring
  linarith only [ident,val]

private theorem piece7 (z : ℝ) (ha : 17/20 ≤ z) (hb : z ≤ 9/10) :
    -1/10 ≤ score (1) z := by
  let t := (z-(17/20))/((9/10)-(17/20))
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr ha) (by norm_num)
  have ht' : t ≤ 1 := by dsimp [t]; rw [div_le_one (by norm_num)]; linarith
  let co : List ℕ := [14708985003818757385819823416214877333761,2065466197639004878496443321347107043617,1935850552392527370896520250015034888721,3360264921439748290961401841673977513841,3537323162454710338131988366002977620201,3515922010506692169982233351391464122249,3512735849610752068183598851808646686297,3512966247171085682523873146208808876089,3512992061990960895639349385868426210389,3512988038534890963950771535651651084789,3512987699043551234054081411971238002149,3512987745909620200722297150536920314309,3512987752106201022959125131140238491149,3512987752044414589440095120808717371949,3512987751994451598901404087650205172349,3512987751991681186194002089078545069789,3512987751991766174233711836491592377379,3512987751991783615715869401911283614339,3512987751991784360295765495699233046739,3512987751991784348780732712156928349939,3512987751991784346045147639698347557179,3512987751991784345914538335750999093019,3512987751991784345912708756756440768779,3512987751991784345912834678922375262379,3512987751991784345912844305816807892679,3512987751991784345912844667742746892967,3512987751991784345912844676896048228215,3512987751991784345912844677062843879447,3512987751991784345912844677065060638607,3512987751991784345912844677065081743087,3512987751991784345912844677065081880031,3512987751991784345912844677065081880575,3512987751991784345912844677065081880576]
  have val := mix_nonneg co t ht ht'

  have ident : (214748364800000000000000000000000000000000:ℝ)*(score (1) z-(-1/10)) = mixPoly co t := by
    simp only [score,P,Q,U,co,t,mixPoly]
    ring
  linarith only [ident,val]

private theorem piece8 (z : ℝ) (ha : 9/10 ≤ z) (hb : z ≤ 73/80) :
    -1/10 ≤ score (1) z := by
  let t := (z-(9/10))/((73/80)-(9/10))
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr ha) (by norm_num)
  have ht' : t ≤ 1 := by dsimp [t]; rw [div_le_one (by norm_num)]; linarith
  let co : List ℕ := [64803185995068687964075927122585860151543548811583019810816,27699329025587980991890475853899641603558418780054578266112,33405802780936522571113069929456993110689442569810415190016,33943079331311135328463615910762244423592739941829979406336,33945354276494515840209766377789723852994599087731581648896,33944727370499638275908646375230438659968749446269537091584,33944721818832374621313179831632155317263465307520003735552,33944722124415393803093107457046242490578024445879301177344,33944722120159767262113780560494366650762932095179653382144,33944722119904038371492049299315762010001448255000143724544,33944722119913011390563963099637190960388950759128856264704,33944722119913429411502502124528763036769453518526835851264,33944722119913429259386799834849014982222259859927391535104,33944722119913428996265461894027469804453773267044510203904,33944722119913428991631187308052031449730518167328395362304,33944722119913428991656521535089993510333434296981933522944,33944722119913428991658532638262955454568953950011742224384,33944722119913428991658559420466499695745721430434165817344,33944722119913428991658559373399389399406023487655975583744,33944722119913428991658559367032267266222892045740166610944,33944722119913428991658559366939082951926167561966278672384,33944722119913428991658559366938603608654448661319672397824,33944722119913428991658559366938608544573793240942938947584,33944722119913428991658559366938608673679564452967883997184,33944722119913428991658559366938608675133527817414963625984,33944722119913428991658559366938608675144443498851532275712,33944722119913428991658559366938608675144503200840658452480,33944722119913428991658559366938608675144503444559455322112,33944722119913428991658559366938608675144503445299510607872,33944722119913428991658559366938608675144503445301140733952,33944722119913428991658559366938608675144503445301143202816,33944722119913428991658559366938608675144503445301143205120,33944722119913428991658559366938608675144503445301143205121]
  have val := mix_nonneg co t ht ht'

  have ident : (3961408125713216879677197516800000000000000000000000000000000:ℝ)*(score (1) z-(-1/10)) = mixPoly co t := by
    simp only [score,P,Q,U,co,t,mixPoly]
    ring
  linarith only [ident,val]

private theorem piece9 (z : ℝ) (ha : 73/80 ≤ z) (hb : z ≤ 37/40) :
    -1/10 ≤ score (1) z := by
  let t := (z-(73/80))/((37/40)-(73/80))
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr ha) (by norm_num)
  have ht' : t ≤ 1 := by dsimp [t]; rw [div_le_one (by norm_num)]; linarith
  let co : List ℕ := [33944722119913428991658559366938608675144503445301143205121,9871576355838080787515481392151309268994298511233217917985,17197183387759378882839549510400908319868506277146547196689,17737190062328448558610850546135935025578565745804079693169,17736257569840472590512502877587021532488934050100444509929,17735603503002347576976493393897385989118639808331075006601,17735599951854302069282591896144713285552939091281264441689,17735600215400190349062419869386526360290233396779811107897,17735600209315335443978598387457870142473673512902875098197,17735600209172097171119808576119145459880012880385740567797,17735600209185578581969582066904907125938433185475232470757,17735600209185972610874565133686514792476245454642960505797,17735600209185968631814285185820344398273939428100373786637,17735600209185968307662572959280935399096078397286639489837,17735600209185968303667634329911479737863959130331087226237,17735600209185968303728724031837798527291246271135623282397,17735600209185968303731176600630658075551019511060518961187,17735600209185968303731201337892874986379262339776523492227,17735600209185968303731201151548549461141419123941184412627,17735600209185968303731201143225887274601775576106798301427,17735600209185968303731201143124021639017169036797902347067,17735600209185968303731201143123686634636590676660911936027,17735600209185968303731201143123694967301130547460544139787,17735600209185968303731201143123695134736302885819408854187,17735600209185968303731201143123695136483289657817173196487,17735600209185968303731201143123695136495845599760492049319,17735600209185968303731201143123695136495912167922564018807,17735600209185968303731201143123695136495912433034836362775,17735600209185968303731201143123695136495912433823249653135,17735600209185968303731201143123695136495912433824954921455,17735600209185968303731201143123695136495912433824957462239,17735600209185968303731201143123695136495912433824957464575,17735600209185968303731201143123695136495912433824957464576]
  have val := mix_nonneg co t ht ht'

  have ident : (3961408125713216879677197516800000000000000000000000000000000:ℝ)*(score (1) z-(-1/10)) = mixPoly co t := by
    simp only [score,P,Q,U,co,t,mixPoly]
    ring
  linarith only [ident,val]

private theorem piece10 (z : ℝ) (ha : 37/40 ≤ z) (hb : z ≤ 19/20) :
    -1/10 ≤ score (1) z := by
  let t := (z-(37/40))/((19/20)-(37/40))
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr ha) (by norm_num)
  have ht' : t ≤ 1 := by dsimp [t]; rw [div_le_one (by norm_num)]; linarith
  let co : List ℕ := [4129391212292473833945393828471120245870182391681,493074120967169222557276336977285626562156817697,8812991744533543491654120398376791036871682682001,9799586239485470124016370627975937706492906071921,9783763773685203067610425989738931068251409247081,9778770435645232941418382334796805085683560721289,9778742336139827123390980461547594962592017536217,9778748637976469977161535652930315578867588094009,9778748238344046285741498053679059518214883460309,9778748239790364937526054695676030163069190366709,9778748243952344628921840961982026703402242247269,9778748244104759232271726421127491501543789081029,9778748244096629956680838736229395910101924745869,9778748244095919972947668273506011622772092378669,9778748244095909413352632577322931197872214371069,9778748244095910203064841648089417767567021209309,9778748244095910246339182730215832907582539323299,9778748244095910246944712339916453691629777264259,9778748244095910246922482841325682891343198232659,9778748244095910246921211364964068497827272111859,9778748244095910246921185324898581360916624883899,9778748244095910246921185273323644868222349114139,9778748244095910246921185285721825937982194805899,9778748244095910246921185286138442042848509923499,9778748244095910246921185286146579979463497417799,9778748244095910246921185286146692341903125153447,9778748244095910246921185286146693498629917769975,9778748244095910246921185286146693507626498166807,9778748244095910246921185286146693507678934532367,9778748244095910246921185286146693507679157355247,9778748244095910246921185286146693507679158008671,9778748244095910246921185286146693507679158009855,9778748244095910246921185286146693507679158009856]
  have val := mix_nonneg co t ht ht'

  have ident : (922337203685477580800000000000000000000000000000000:ℝ)*(score (1) z-(-1/10)) = mixPoly co t := by
    simp only [score,P,Q,U,co,t,mixPoly]
    ring
  linarith only [ident,val]

private theorem piece11 (z : ℝ) (ha : 19/20 ≤ z) (hb : z ≤ 1) :
    -1/10 ≤ score (1) z := by
  let t := (z-(19/20))/((1)-(19/20))
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr ha) (by norm_num)
  have ht' : t ≤ 1 := by dsimp [t]; rw [div_le_one (by norm_num)]; linarith
  let co : List ℕ := [2276792247801998221995584966183335871361,9669126749169661040648409196018440531169,20038968537737242230661248077589460074065,21665072822172003135747683341300616865905,21512272751823990283949827274386814684265,21474642239863869093096165745536035673929,21474729870733203875226285117435170160281,21474840106297192402609462053502526522425,21474829428610339075136424897460334656725,21474835286097126795897676802357647455925,21474836499912664477464731846723518262565,21474836498441401586544898841102833919685,21474836481390999975582372783409476976525,21474836479961536641045857681626766770925,21474836479987503099112485371814668590525,21474836479999259858648950733919039952605,21474836480000004624737443296290656908195,21474836480000003353781578390747145601475,21474836480000000222806605040549891869075,21474836480000000005526392872093410431475,21474836479999999999806516356934559222715,21474836479999999999974758693732386783835,21474836479999999999998687302193864048075,21474836479999999999999954501326270383275,21474836479999999999999998838628215573575,21474836479999999999999999977474338595559,21474836479999999999999999999666334118711,21474836479999999999999999999996270214935,21474836479999999999999999999999969454095,21474836479999999999999999999999999826735,21474836479999999999999999999999999999391,21474836479999999999999999999999999999999,21474836480000000000000000000000000000000]
  have val := mix_nonneg co t ht ht'

  have ident : (214748364800000000000000000000000000000000:ℝ)*(score (1) z-(-1/10)) = mixPoly co t := by
    simp only [score,P,Q,U,co,t,mixPoly]
    ring
  linarith only [ident,val]

private theorem tailSecond (z : ℝ) (ha : 4/5 ≤ z) (hb : z ≤ 1) : -1/10 ≤ score (1) z := by

  by_cases hpiece6 : z ≤ 17/20
  · exact piece6 z (by linarith) hpiece6

  by_cases hpiece7 : z ≤ 9/10
  · exact piece7 z (by linarith) hpiece7

  by_cases hpiece8 : z ≤ 73/80
  · exact piece8 z (by linarith) hpiece8

  by_cases hpiece9 : z ≤ 37/40
  · exact piece9 z (by linarith) hpiece9

  by_cases hpiece10 : z ≤ 19/20
  · exact piece10 z (by linarith) hpiece10

  exact piece11 z (by linarith) hb

theorem tail_score (w z : ℝ) (hw : r≤w) (hw' : w≤1) (ha : 4/5≤z) (hb : z≤1) :
    -1/10 ≤ score w z := by
  have h0 := tailFirst z ha hb
  have h1 := tailSecond z ha hb
  dsimp [score] at *
  by_cases hp : 0 ≤ P z
  · nlinarith only [h0,mul_nonneg (sub_nonneg.mpr (r_bounds.1.trans hw)) hp]
  · nlinarith only [h1,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hw') (le_of_not_ge hp)]

end MinimaxBinary

namespace MinimaxBinary
open Set intervalIntegral OMA.S_mo_89219

private theorem two_coords (n : ℕ) (z : ℝ) :
    distribution 2 n (z^2)=(B n z)^2 ∧ distribution 2 n (1-z)=1-B n z := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    have step (x : ℝ) : distribution 2 (n+1) x = (1-(1-distribution 2 n x)^2)^2 :=
      Function.iterate_succ_apply' _ _ _
    rw [step,step,ih.1,ih.2,U_step]
    dsimp [U]
    constructor <;> ring

noncomputable def density (n : ℕ) (z : ℝ) := 2*z*(B n z)^2+1-B n z
theorem density_cont (n : ℕ) : Continuous (density n) :=
  ((((continuous_id.const_mul 2).mul ((B_cont n).pow 2)).add continuous_const).sub (B_cont n))

theorem folded (n : ℕ) : integralValue 2 n = ∫ z in r..1, density n z := by
  let f := distribution 2 n
  have cf : Continuous f := (show Continuous (fun y : ℝ => (1-(1-y)^2)^2) by fun_prop).iterate _
  have sq := integral_comp_mul_deriv (a:=r) (b:=1) (g:=f) (f:=fun z : ℝ => z^2) (f':=fun z => 2*z)
    (fun z _ => by convert (hasDerivAt_id z).pow 2 using 1 <;> first | rfl | norm_num) (continuous_const.mul continuous_id).continuousOn cf
  have flip := integral_comp_mul_deriv (a:=r) (b:=1) (g:=f) (f:=fun z : ℝ => 1-z) (f':=fun _ => -1)
    (fun z _ => by convert (hasDerivAt_const z (1:ℝ)).sub (hasDerivAt_id z) using 1 <;> first | rfl | norm_num) continuous_const.continuousOn cf
  have lo : (∫ z in r..1, 1-B n z) = ∫ x in (0:ℝ)..(1-r), f x := by
    simp only [Function.comp_apply,f,(two_coords n _).2,mul_neg_one,integral_neg,sub_self] at flip
    rw [integral_symm (a:=0) (b:=1-r)] at flip
    exact neg_inj.mp flip
  have hi : (∫ z in r..1, 2*z*(B n z)^2) = ∫ x in (1-r)..1, f x := by
    simpa only [Function.comp_apply,f,(two_coords n _).1,mul_comm (B n _ ^ 2),r_eq,one_pow] using sq
  have join := integral_add_adjacent_intervals (μ:=MeasureTheory.volume) (cf.intervalIntegrable (0:ℝ) (1-r)) (cf.intervalIntegrable (1-r) 1)
  change (∫ x in (0:ℝ)..1, f x) = _
  rw [← join,←lo,←hi,add_comm,←integral_add]
  · apply integral_congr
    intro z _
    dsimp [density]; ring
  · exact (((continuous_id.const_mul 2).mul ((B_cont n).pow _))).intervalIntegrable _ _
  · exact (continuous_const.sub (B_cont n)).intervalIntegrable _ _

noncomputable def kernel (m j : ℕ) (z : ℝ) :=
    (2*B m z*(B j z)^2-B j z)*J m z
theorem kernel_cont (m j : ℕ) : Continuous (kernel m j) :=
  (((((B_cont m).const_mul 2).mul ((B_cont j).pow 2)).sub (B_cont j)).mul (J_cont m))

/-- Integration by parts after the two-coordinate change of variables. -/
theorem primitive (n j : ℕ) :
    integralValue 2 n + (∫ z in r..1, kernel (n+j) j z) = 1-(r^4+r*(1-r)) := by
  let m := n+j
  let Z := fun z : ℝ => B j z ^ 2 * B m z ^ 2 + B j z*(1-B m z)
  let D := fun z : ℝ => density n (B j z) * J j z + kernel m j z
  have differentiates (z : ℝ) : HasDerivAt Z (D z) z := by
    have h := (((B_deriv j z).pow 2).mul ((B_deriv m z).pow 2)).add
      ((B_deriv j z).mul ((hasDerivAt_const z (1:ℝ)).sub (B_deriv m z)))
    convert h using 1 <;> try rfl
    change density n (B j z)*J j z + kernel m j z = _
    simp only [density,kernel,B_add,Nat.cast_ofNat,Nat.reduceSub,pow_one,Pi.pow_apply,Pi.sub_apply,Pi.one_apply]
    dsimp only [m]
    ring
  have reg : Continuous D := (((density_cont n).comp (B_cont j)).mul (J_cont j)).add (kernel_cont _ _)
  have h := integral_eq_sub_of_hasDerivAt (a:=r) (b:=1) (fun z _ => differentiates z) (reg.intervalIntegrable _ _)
  change (∫ z in r..1, density n (B j z)*J j z + kernel m j z) = Z 1-Z r at h
  rw [integral_add (f:=fun z => density n (B j z)*J j z) (g:=kernel m j)
      ((((density_cont n).comp (B_cont j)).mul (J_cont j)).intervalIntegrable _ _) ((kernel_cont m j).intervalIntegrable _ _)] at h
  have sub := integral_comp_mul_deriv (a:=r) (b:=1) (g:=density n)
    (fun z _ => B_deriv j z) (J_cont j).continuousOn (density_cont n)
  simp only [B_r,B_one,Function.comp_apply] at sub
  rw [sub,←folded] at h
  dsimp [Z] at h
  simp only [B_one,B_r,one_pow,mul_one,sub_self,mul_zero,add_zero] at h
  linarith only [h,show r^2*r^2=r^4 by ring]

theorem gap_identity (n : ℕ) :
    2*integralValue 2 (n+1)-integralValue 2 n-integralValue 2 (n+2) =
      ∫ z in r..1, (2*B (n+2) z*(U (U z)^2-2*U z^2+z^2) -
        (U (U z)-2*U z+z))*J (n+2) z := by
  let m := n+2
  have a := primitive n 2
  have b := primitive (n+1) 1
  have c := primitive (n+2) 0
  have cf (j : ℕ) := (kernel_cont m j).intervalIntegrable (μ:=MeasureTheory.volume) r 1
  have eq : (∫ z in r..1, (2*B m z*(U (U z)^2-2*U z^2+z^2) -
      (U (U z)-2*U z+z))*J m z) =
      (∫ z in r..1, kernel m 2 z) + (∫ z in r..1, kernel m 0 z) - 2*(∫ z in r..1, kernel m 1 z) := by
    have p (z : ℝ) : (2*B m z*(U (U z)^2-2*U z^2+z^2) -
      (U (U z)-2*U z+z))*J m z = kernel m 2 z + kernel m 0 z - 2*kernel m 1 z := by
      dsimp only [kernel]
      change _ = (2*B m z*(U (U z))^2-U (U z))*J m z+
        (2*B m z*z^2-z)*J m z-2*((2*B m z*(U z)^2-U z)*J m z)
      ring
    simp_rw [p]
    rw [integral_sub ((cf 2).add (cf 0)) ((cf 1).const_mul _),integral_add (cf 2) (cf 0),integral_const_mul]
  change _ = ∫ z in r..1, (2*B m z*(U (U z)^2-2*U z^2+z^2) - (U (U z)-2*U z+z))*J m z
  rw [eq]
  change integralValue 2 n + _ = _ at a
  change integralValue 2 (n+1) + (∫ z in r..1, kernel m 1 z) = _ at b
  change integralValue 2 (n+2) + (∫ z in r..1, kernel m 0 z) = _ at c
  dsimp only [m] at *
  linarith only [a,b,c]

end MinimaxBinary

namespace MinimaxBinary
open Set intervalIntegral OMA.S_mo_89219

theorem binary_gap (n : ℕ) (hn : 1 ≤ n) :
    integralValue 2 (n+2)-integralValue 2 (n+1) < integralValue 2 (n+1)-integralValue 2 n := by
  let m := n+2
  let F := fun z => score (B m z) z * J m z
  have contP : Continuous P := by
    have uc : Continuous U := by unfold U; fun_prop
    exact ((((uc.comp uc).pow 2).sub ((uc.pow 2).const_mul 2)).add (continuous_id.pow 2))
  have contQ : Continuous Q := by
    have uc : Continuous U := by unfold U; fun_prop
    exact (((uc.comp uc).sub (uc.const_mul 2)).add continuous_id)
  have cont : Continuous F :=
    (((((B_cont m).const_mul 2).mul contP).sub contQ).mul (J_cont m))
  have bound (a b v : ℝ) (ha : r≤a) (hab : a≤b) (hb : b≤1)
      (score_bound : ∀ z ∈ Icc a b, v ≤ score (B m z) z) :
      v*(B m b-B m a) ≤ ∫ z in a..b, F z := by
    have est := integral_mono_on (μ:=MeasureTheory.volume) (f:=fun z => v*J m z) (g:=F) hab
      (((J_cont m).const_mul _).intervalIntegrable _ _) (cont.intervalIntegrable _ _)
      (fun z hz => mul_le_mul_of_nonneg_right (score_bound z hz) (J_nonneg m ⟨ha.trans hz.1,hz.2.trans hb⟩))
    rw [integral_const_mul, integral_eq_sub_of_hasDerivAt (fun z _ => B_deriv m z) ((J_cont m).intervalIntegrable _ _)] at est
    exact est
  have start := bound r (17/25) 0 le_rfl r_bounds.2 (by norm_num) (fun z hz =>
    low_score _ _ (B_mem m ⟨hz.1,by linarith [hz.2]⟩).1 (B_mem m ⟨hz.1,by linarith [hz.2]⟩).2 hz.1 (by linarith [hz.2]))
  have main := bound (17/25) (39/50) (1/100) r_bounds.2 (by norm_num) (by norm_num) (fun z hz =>
    middle_score _ _ (B_mem m ⟨r_bounds.2.trans hz.1,by linarith [hz.2]⟩).1
      (B_mem m ⟨r_bounds.2.trans hz.1,by linarith [hz.2]⟩).2 hz.1 hz.2)
  have extra := bound (39/50) (4/5) 0 (by linarith [r_bounds.2]) (by norm_num) (by norm_num) (fun z hz =>
    low_score _ _ (B_mem m ⟨by linarith [r_bounds.2,hz.1],by linarith [hz.2]⟩).1
      (B_mem m ⟨by linarith [r_bounds.2,hz.1],by linarith [hz.2]⟩).2 (by linarith [r_bounds.2,hz.1]) hz.2)
  have last := bound (4/5) 1 (-1/10) (by linarith [r_bounds.2]) (by norm_num) le_rfl (fun z hz =>
    tail_score _ _ (B_mem m ⟨by linarith [r_bounds.2,hz.1],hz.2⟩).1
      (B_mem m ⟨by linarith [r_bounds.2,hz.1],hz.2⟩).2 hz.1 hz.2)
  have split (x y z : ℝ) := integral_add_adjacent_intervals (μ:=MeasureTheory.volume)
    (cont.intervalIntegrable x y) (cont.intervalIntegrable y z)
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
  have em : 3+k=m := by dsimp [m];omega
  have sep := separation k
  rw [em] at sep
  rw [B_one] at last
  have pos : 0 < ∫ z in r..1, F z := by
    linarith only [start,main,extra,last,sep,split r (17/25) (39/50),split r (39/50) (4/5),split r (4/5) 1]
  have identity := gap_identity n
  change _ = ∫ z in r..1, F z at identity
  linarith only [identity,pos]

end MinimaxBinary


namespace MinimaxArity
open Set MeasureTheory intervalIntegral OMA.S_mo_89219

noncomputable def U (k : ℕ) (z : ℝ) := 1-(1-z^(k+1))^(k+1)
noncomputable def B (k n : ℕ) := (U k)^[n]
noncomputable def v (k : ℕ) (z : ℝ) := (k+1:ℕ)*z^k
noncomputable def speed (k : ℕ) (z : ℝ) := ((k+1:ℕ):ℝ)^2*(z*(1-z^(k+1)))^k
noncomputable def J (k : ℕ) : ℕ → ℝ → ℝ
  | 0 => fun _ => 1
  | n+1 => fun z => speed k (B k n z)*J k n z

theorem pow_deriv (k : ℕ) (z : ℝ) : HasDerivAt (fun y : ℝ => y^(k+1)) (v k z) z := by
  convert (hasDerivAt_id z).pow (k+1) using 1 <;> first | rfl | simp [v]
theorem U_deriv (k : ℕ) (z : ℝ) : HasDerivAt (U k) (speed k z) z := by
  have h := (hasDerivAt_const z (1:ℝ)).sub (((hasDerivAt_const z (1:ℝ)).sub (pow_deriv k z)).pow (k+1))
  convert h using 1 <;> try rfl
  simp [speed,v,mul_pow]
  ring
theorem U_cont (k : ℕ) : Continuous (U k) := by unfold U; fun_prop
theorem U_step (k n : ℕ) (z : ℝ) : B k (n+1) z=U k (B k n z) := Function.iterate_succ_apply' _ _ _
theorem B_add (k i n : ℕ) (z : ℝ) : B k i (B k n z)=B k (i+n) z :=
  (Function.iterate_add_apply _ _ _ _).symm
theorem U_r {k : ℕ} {r : ℝ} (hr : r^(k+1)=1-r) : U k r=r := by simp [U,hr]
theorem U_one (k : ℕ) : U k 1=1 := by simp [U]
theorem B_r (k n : ℕ) {r : ℝ} (hr : r^(k+1)=1-r) : B k n r=r := by
  induction n with | zero => rfl | succ n ih => rw [U_step,ih,U_r hr]
theorem B_one (k n : ℕ) : B k n 1=1 := by induction n with | zero => rfl | succ n ih => rw [U_step,ih,U_one]
theorem B_cont (k n : ℕ) : Continuous (B k n) := (U_cont k).iterate _
theorem J_cont (k n : ℕ) : Continuous (J k n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih => exact ((show Continuous (speed k) by unfold speed; fun_prop).comp (B_cont k n)).mul ih
theorem B_deriv (k n : ℕ) (z : ℝ) : HasDerivAt (B k n) (J k n z) z := by
  induction n with
  | zero => exact hasDerivAt_id _
  | succ n ih =>
    rw [show B k (n+1) = U k ∘ B k n from funext (U_step k n)]
    exact (U_deriv k (B k n z)).comp z ih
theorem U_le (k : ℕ) {x y : ℝ} (hx : 0≤x) (xy : x≤y) (hy : y≤1) : U k x≤U k y := by
  have h : y^(k+1) ≤ 1 := pow_le_one₀ (hx.trans xy) hy
  exact sub_le_sub_left (pow_le_pow_left₀ (sub_nonneg.mpr h)
    (sub_le_sub_left (pow_le_pow_left₀ hx xy _) 1) _) 1
theorem B_mem (k n : ℕ) {r z : ℝ} (hr₀ : 0≤r) (hr : r^(k+1)=1-r) (hz : z ∈ Icc r 1) :
    B k n z ∈ Icc r 1 := by
  induction n with
  | zero => exact hz
  | succ n ih =>
    rw [U_step]
    exact ⟨U_r hr ▸ U_le k hr₀ ih.1 ih.2,U_one k ▸ U_le k (hr₀.trans ih.1) ih.2 le_rfl⟩
theorem B_order (k n : ℕ) {r x y : ℝ} (h₀ : 0≤r) (hr : r^(k+1)=1-r) (hx : r≤x) (xy : x≤y) (hy : y≤1) :
    B k n x≤B k n y := by
  induction n with
  | zero => exact xy
  | succ n ih =>
    rw [U_step,U_step]
    exact U_le k (h₀.trans (B_mem k n h₀ hr ⟨hx,xy.trans hy⟩).1) ih (B_mem k n h₀ hr ⟨hx.trans xy,hy⟩).2
theorem B_lt_one (k n : ℕ) {r z : ℝ} (h₀ : 0≤r) (hr : r^(k+1)=1-r) (hz : r≤z) (z1 : z<1) :
    B k n z < 1 := by
  induction n with
  | zero => exact z1
  | succ n ih =>
    rw [U_step,U]
    have h := pow_lt_one₀ (h₀.trans (B_mem k n h₀ hr ⟨hz,z1.le⟩).1) ih (Nat.succ_ne_zero k)
    exact sub_lt_self _ (pow_pos (sub_pos.mpr h) (k+1))
theorem J_nonneg (k n : ℕ) {r z : ℝ} (h₀ : 0≤r) (hr : r^(k+1)=1-r) (hz : z ∈ Icc r 1) : 0 ≤ J k n z := by
  induction n with
  | zero => exact zero_le_one
  | succ n ih =>
    have ⟨lx,ux⟩ := B_mem k n h₀ hr hz
    have hs := pow_nonneg (mul_nonneg (h₀.trans lx) (sub_nonneg.mpr (pow_le_one₀ (n:=k+1) (h₀.trans lx) ux))) k
    exact mul_nonneg (mul_nonneg (sq_nonneg _) hs) ih

end MinimaxArity

namespace MinimaxArity
open Set intervalIntegral OMA.S_mo_89219
theorem two_coords (k n : ℕ) (z : ℝ) :
    distribution (k+1) n (z^(k+1))=(B k n z)^(k+1) ∧ distribution (k+1) n (1-z)=1-B k n z := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    have step (x : ℝ) : distribution (k+1) (n+1) x = (1-(1-distribution (k+1) n x)^(k+1))^(k+1) :=
      Function.iterate_succ_apply' _ _ _
    rw [step,step,ih.1,ih.2,U_step]
    simp [U]
noncomputable def density (k n : ℕ) (z : ℝ) := v k z*(B k n z)^(k+1)+1-B k n z
theorem density_cont (k n : ℕ) : Continuous (density k n) := by
  exact (((show Continuous (v k) by unfold v; fun_prop).mul ((B_cont k n).pow _)).add continuous_const).sub (B_cont k n)
theorem folded (k n : ℕ) {r : ℝ} (hr : r^(k+1)=1-r) : integralValue (k+1) n = ∫ z in r..1, density k n z := by
  let f := distribution (k+1) n
  have cf : Continuous f := (show Continuous (fun y : ℝ => (1-(1-y)^(k+1))^(k+1)) by fun_prop).iterate _
  have sq := integral_comp_mul_deriv (a:=r) (b:=1) (g:=f) (f:=fun z : ℝ => z^(k+1)) (f':=v k)
    (fun z _ => pow_deriv k z) (show Continuous (v k) by unfold v; fun_prop).continuousOn cf
  have flip := integral_comp_mul_deriv (a:=r) (b:=1) (g:=f) (f:=fun z : ℝ => 1-z) (f':=fun _ => -1)
    (fun z _ => by convert (hasDerivAt_const z (1:ℝ)).sub (hasDerivAt_id z) using 1 <;> first | rfl | norm_num) continuous_const.continuousOn cf
  have lo : (∫ z in r..1, 1-B k n z) = ∫ x in (0:ℝ)..(1-r), f x := by
    simp only [Function.comp_apply,f,(two_coords k n _).2,mul_neg_one,integral_neg,sub_self] at flip
    rw [integral_symm (a:=0) (b:=1-r)] at flip
    exact neg_inj.mp flip
  have hi : (∫ z in r..1, v k z*(B k n z)^(k+1)) = ∫ x in (1-r)..1, f x := by
    simpa only [Function.comp_apply,f,(two_coords k n _).1,mul_comm (B k n _ ^ (k+1)),hr,one_pow] using sq
  have join := integral_add_adjacent_intervals (μ:=MeasureTheory.volume) (cf.intervalIntegrable (0:ℝ) (1-r)) (cf.intervalIntegrable (1-r) 1)
  change (∫ x in (0:ℝ)..1, f x) = _
  rw [← join,←lo,←hi,add_comm,←integral_add]
  · apply integral_congr; intro z _; dsimp [density];ring
  · exact ((show Continuous (v k) by unfold v; fun_prop).mul ((B_cont k n).pow _)).intervalIntegrable _ _
  · exact (continuous_const.sub (B_cont k n)).intervalIntegrable _ _

noncomputable def kernel (k m j : ℕ) (z : ℝ) :=
    (v k (B k m z)*(B k j z)^(k+1)-B k j z)*J k m z
theorem kernel_cont (k m j : ℕ) : Continuous (kernel k m j) :=
  (((((show Continuous (v k) by unfold v; fun_prop).comp (B_cont k m)).mul ((B_cont k j).pow _)).sub (B_cont k j)).mul (J_cont k m))

theorem primitive (k n j : ℕ) {r : ℝ} (hr : r^(k+1)=1-r) :
    integralValue (k+1) n + (∫ z in r..1, kernel k (n+j) j z) = 1-(r^(k+1)*r^(k+1)+r*(1-r)) := by
  let m := n+j
  let Z := fun z : ℝ => B k j z ^ (k+1) * B k m z ^ (k+1) + B k j z*(1-B k m z)
  let D := fun z : ℝ => density k n (B k j z) * J k j z + kernel k m j z
  have differentiates (z : ℝ) : HasDerivAt Z (D z) z := by
    have h := (((pow_deriv k _).comp z (B_deriv k j z)).mul ((pow_deriv k _).comp z (B_deriv k m z))).add
      ((B_deriv k j z).mul ((hasDerivAt_const z (1:ℝ)).sub (B_deriv k m z)))
    convert h using 1 <;> try rfl
    change density k n (B k j z)*J k j z + kernel k m j z = _
    simp only [density,kernel,B_add,Function.comp_apply,Pi.sub_apply]
    dsimp only [m]
    ring
  have reg : Continuous D := (((density_cont k n).comp (B_cont k j)).mul (J_cont k j)).add (kernel_cont _ _ _)
  have h := integral_eq_sub_of_hasDerivAt (a:=r) (b:=1) (fun z _ => differentiates z) (reg.intervalIntegrable _ _)
  change (∫ z in r..1, density k n (B k j z)*J k j z + kernel k m j z) = Z 1-Z r at h
  rw [integral_add (f:=fun z => density k n (B k j z)*J k j z) (g:=kernel k m j)
      ((((density_cont k n).comp (B_cont k j)).mul (J_cont k j)).intervalIntegrable _ _) ((kernel_cont k m j).intervalIntegrable _ _)] at h
  have sub := integral_comp_mul_deriv (a:=r) (b:=1) (g:=density k n)
    (fun z _ => B_deriv k j z) (J_cont k j).continuousOn (density_cont k n)
  simp only [B_r k j hr,B_one,Function.comp_apply] at sub
  rw [sub,←folded k n hr] at h
  dsimp [Z] at h
  simpa only [B_one,B_r k _ hr,one_pow,mul_one,sub_self,mul_zero,add_zero] using h

noncomputable def score (k : ℕ) (w z : ℝ) :=
    v k w*((U k (U k z))^(k+1)-2*(U k z)^(k+1)+z^(k+1)) - (U k (U k z)-2*U k z+z)
theorem gap_identity (k n : ℕ) {r : ℝ} (hr : r^(k+1)=1-r) :
    2*integralValue (k+1) (n+1)-integralValue (k+1) n-integralValue (k+1) (n+2) =
      ∫ z in r..1, score k (B k (n+2) z) z*J k (n+2) z := by
  let m := n+2
  have a := primitive k n 2 hr
  have b := primitive k (n+1) 1 hr
  have c := primitive k (n+2) 0 hr
  have cf (j : ℕ) := (kernel_cont k m j).intervalIntegrable (μ:=MeasureTheory.volume) r 1
  have eq : (∫ z in r..1, score k (B k m z) z*J k m z) =
      (∫ z in r..1, kernel k m 2 z) + (∫ z in r..1, kernel k m 0 z) - 2*(∫ z in r..1, kernel k m 1 z) := by
    have p (z : ℝ) : score k (B k m z) z*J k m z = kernel k m 2 z + kernel k m 0 z - 2*kernel k m 1 z := by
      dsimp only [kernel,score]
      change _ = (v k (B k m z)*(U k (U k z))^(k+1)-U k (U k z))*J k m z+
        (v k (B k m z)*z^(k+1)-z)*J k m z-2*((v k (B k m z)*(U k z)^(k+1)-U k z)*J k m z)
      ring
    simp_rw [p]
    rw [integral_sub ((cf 2).add (cf 0)) ((cf 1).const_mul _),integral_add (cf 2) (cf 0),integral_const_mul]
  change _ = ∫ z in r..1, score k (B k m z) z*J k m z
  rw [eq]
  change integralValue (k+1) n + _ = _ at a
  change integralValue (k+1) (n+1) + (∫ z in r..1, kernel k m 1 z) = _ at b
  change integralValue (k+1) (n+2) + (∫ z in r..1, kernel k m 0 z) = _ at c
  dsimp only [m] at *
  linarith only [a,b,c]

end MinimaxArity

namespace MinimaxArity
open Set

theorem speed_dec (k : ℕ) {r x y : ℝ} (h₀ : 0≤r) (hr : r^(k+1)=1-r) (hx : r≤x) (xy : x≤y) (hy : y≤1) :
    speed k y ≤ speed k x := by
  rcases eq_or_lt_of_le xy with rfl|xy
  · exact le_rfl
  obtain ⟨s,hs,hslope⟩ := exists_hasDerivAt_eq_slope (fun z : ℝ => z-z^(k+2)) (fun z => 1-v (k+1) z) xy
    (by fun_prop) (fun z _ => (hasDerivAt_id z).sub (pow_deriv (k+1) z))
  have bern := one_add_mul_sub_le_pow (by linarith : -1 ≤ r) (k+1)
  have hp := pow_le_pow_left₀ h₀ (hx.trans hs.1.le) (k+1)
  have hcrit : 1 ≤ ((k+1:ℕ)+1:ℝ)*r^(k+1) := by
    rw [hr] at bern ⊢
    push_cast at *
    linarith only [bern]
  have d : 1-v (k+1) s ≤ 0 := by
    change 1-((k+1+1:ℕ):ℝ)*s^(k+1) ≤ 0
    push_cast at *
    linarith only [mul_le_mul_of_nonneg_left hp (show 0≤(k:ℝ)+1+1 by positivity),hcrit]
  have delta := (eq_div_iff (sub_ne_zero.mpr xy.ne')).mp hslope
  have nn := mul_nonpos_of_nonpos_of_nonneg d (sub_nonneg.mpr xy.le)
  have core : y*(1-y^(k+1)) ≤ x*(1-x^(k+1)) := by
    rw [pow_succ y (k+1),pow_succ x (k+1)] at delta
    linarith only [delta,nn]
  have yn := h₀.trans (hx.trans xy.le)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg yn (sub_nonneg.mpr (pow_le_one₀ yn hy))) core k) (sq_nonneg _)

theorem separation (k : ℕ) {r a b t γ β : ℝ} (hr₀ : 0<r) (hr : r^(k+1)=1-r)
    (ha : r≤a) (hab : a≤b) (hbt : b≤t) (ht : t<1) (hg : 0<γ) (hb : 0<β)
    (base : β*(1-B k 3 t) < γ*(B k 3 b-B k 3 a)) (n : ℕ) :
    β*(1-B k (3+n) t) < γ*(B k (3+n) b-B k (3+n) a) := by
  induction n with
  | zero => exact base
  | succ n ih =>
    let A := B k (3+n) a
    let C := B k (3+n) b
    let T := B k (3+n) t
    have ra : r≤A := (B_mem k _ hr₀.le hr ⟨ha,hab.trans (hbt.trans ht.le)⟩).1
    have ct : C≤T := B_order k _ hr₀.le hr (ha.trans hab) hbt ht.le
    have tu : T<1 := B_lt_one k _ hr₀.le hr (ha.trans (hab.trans hbt)) ht
    have ac : A<C := by
      apply lt_of_not_ge
      intro hh
      have aux := mul_nonpos_of_nonneg_of_nonpos hg.le (sub_nonpos.mpr hh)
      have pos := mul_nonneg hb.le (sub_nonneg.mpr tu.le)
      exact (not_lt_of_ge (aux.trans pos)) ih
    obtain ⟨x,hx,dx⟩ := exists_hasDerivAt_eq_slope (U k) (speed k) ac (U_cont k).continuousOn (fun z _ => U_deriv k z)
    obtain ⟨y,hy,dy⟩ := exists_hasDerivAt_eq_slope (U k) (speed k) tu (U_cont k).continuousOn (fun z _ => U_deriv k z)
    have dec := speed_dec k hr₀.le hr (ra.trans hx.1.le) (hx.2.le.trans (ct.trans hy.1.le)) hy.2.le
    have ypos : 0<y := hr₀.trans_le (ra.trans (ac.le.trans (ct.trans hy.1.le)))
    have sy : 0<speed k y := by
      unfold speed
      have hp := pow_lt_one₀ ypos.le hy.2 (Nat.succ_ne_zero k)
      exact mul_pos (sq_pos_of_pos (by positivity)) (pow_pos (mul_pos ypos (sub_pos.mpr hp)) k)
    have dx' := (eq_div_iff (sub_ne_zero.mpr ac.ne')).mp dx
    have dy' := (eq_div_iff (sub_ne_zero.mpr tu.ne')).mp dy
    rw [U_one] at dy'
    have order := mul_le_mul_of_nonneg_right dec (sub_nonneg.mpr ac.le)
    rw [Nat.add_succ,U_step,U_step,U_step]
    change β*(1-U k T) < γ*(U k C-U k A)
    rw [←dx',←dy']
    have strict := mul_lt_mul_of_pos_left ih sy
    change speed k y*(β*(1-T)) < speed k y*(γ*(C-A)) at strict
    linarith only [strict,mul_le_mul_of_nonneg_left order hg.le]

end MinimaxArity

namespace MinimaxArity
open Set intervalIntegral OMA.S_mo_89219

def HasBands (k : ℕ) : Prop :=
  ∃ r a b t γ β : ℝ, 0<r ∧ r^(k+1)=1-r ∧ r≤a ∧ a≤b ∧ b≤t ∧ t<1 ∧ 0<γ ∧ 0<β ∧
    (∀ w ∈ Icc r 1, ∀ z ∈ Icc r t, 0 ≤ score k w z) ∧
    (∀ w ∈ Icc r 1, ∀ z ∈ Icc a b, γ ≤ score k w z) ∧
    (∀ w ∈ Icc r 1, ∀ z ∈ Icc t 1, -β ≤ score k w z) ∧
    β*(1-B k 3 t) < γ*(B k 3 b-B k 3 a)

theorem bands_gap (k n : ℕ) (hn : 1≤n) (bands : HasBands k) :
    0 < 2*integralValue (k+1) (n+1)-integralValue (k+1) n-integralValue (k+1) (n+2) := by
  obtain ⟨r,a,b,t,γ,β,hr₀,hr,ha,ab,bt,ht,hg,hb,low,middle,tail,base⟩ := bands
  let m := n+2
  let F := fun z => score k (B k m z) z * J k m z
  have cont : Continuous F := by
    unfold F score v
    have cu := U_cont k
    have cb := B_cont k m
    have cj := J_cont k m
    fun_prop
  have bound (x y v : ℝ) (hx : r≤x) (hxy : x≤y) (hy : y≤1)
      (score_bound : ∀ z ∈ Icc x y, v ≤ score k (B k m z) z) :
      v*(B k m y-B k m x) ≤ ∫ z in x..y, F z := by
    have est := integral_mono_on (μ:=MeasureTheory.volume) (f:=fun z => v*J k m z) (g:=F) hxy
      (((J_cont k m).const_mul _).intervalIntegrable _ _) (cont.intervalIntegrable _ _)
      (fun z hz => mul_le_mul_of_nonneg_right (score_bound z hz) (J_nonneg k m hr₀.le hr ⟨hx.trans hz.1,hz.2.trans hy⟩))
    rw [integral_const_mul, integral_eq_sub_of_hasDerivAt (fun z _ => B_deriv k m z) ((J_cont k m).intervalIntegrable _ _)] at est
    exact est
  have mem {z : ℝ} (h1 : r≤z) (h2 : z≤1) := B_mem k m hr₀.le hr (show z ∈ Icc r 1 from ⟨h1,h2⟩)
  have start := bound r a 0 le_rfl ha (by linarith) (fun z hz =>
    low _ (mem hz.1 (by linarith [hz.2])) z ⟨hz.1,by linarith [hz.2]⟩)
  have main := bound a b γ ha ab (by linarith) (fun z hz =>
    middle _ (mem (ha.trans hz.1) (by linarith [hz.2])) z hz)
  have extra := bound b t 0 (ha.trans ab) bt ht.le (fun z hz =>
    low _ (mem (by linarith [hz.1]) (hz.2.trans ht.le)) z ⟨by linarith [hz.1],hz.2⟩)
  have last := bound t 1 (-β) (by linarith) ht.le le_rfl (fun z hz =>
    tail _ (mem (by linarith [hz.1]) hz.2) z hz)
  have split (x y z : ℝ) := integral_add_adjacent_intervals (μ:=MeasureTheory.volume)
    (cont.intervalIntegrable x y) (cont.intervalIntegrable y z)
  have sep := separation k hr₀ hr ha ab bt ht hg hb base (n-1)
  rw [show 3+(n-1)=m by dsimp [m];omega] at sep
  rw [B_one] at last
  rw [gap_identity k n hr]
  change 0 < ∫ z in r..1, F z
  linarith only [start,main,extra,last,sep,split r a b,split r b t,split r t 1]

end MinimaxArity

namespace MinimaxTernary
open MinimaxArity Set

def C {α : Type*} [Ring α] (x : α) := 1-(1-x^3)^3
def D {α : Type*} [Ring α] (x y : α) := x^2+x*y+y^2
def K {α : Type*} [Ring α] (z : α) := D z (C z) * D (1-(C z)^3) (1-z^3)
def raw {α : Type*} [Ring α] (s z : α) :=
  s*((C (C z))^3-2*(C z)^3+z^3) - (C (C z)-2*C z+z)
def factor {α : Type*} [Ring α] (s z : α) :=
  K z*(s*D (C z) (C (C z))-1)-s*D z (C z)+1

theorem raw_factor (s z : ℝ) : raw s z = (C z-z)*factor s z := by
  have dd (x y : ℝ) : y^3-x^3=(y-x)*D x y := by unfold D;ring
  have dv : C (C z)-C z=(C z-z)*K z := by
    calc
      _ = (1-z^3)^3-(1-(C z)^3)^3 := by unfold C;ring
      _ = ((1-z^3)-(1-(C z)^3))*D (1-(C z)^3) (1-z^3) := dd _ _
      _ = ((C z)^3-z^3)*D (1-(C z)^3) (1-z^3) := by ring
      _ = _ := by rw [dd];unfold K;ring
  have y := dd (C z) (C (C z))
  rw [dv] at y
  dsimp only [raw,factor]
  linear_combination s*y - s*(dd z (C z)) - dv

def directLower {α : Type*} [Ring α] (s l h : α) :=
  s*((C (C l))^3-2*(C h)^3+l^3)-(C (C h)-2*C l+h)

def factorTerm {α : Type*} [Ring α] (s l : α) := s*D (C l) (C (C l))-1
def factorLower {α : Type*} [Ring α] (s l h : α) :=
  D l (C l)*D (1-(C h)^3) (1-h^3)*factorTerm s l-s*D h (C h)+1

theorem C_mem {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : C x ∈ Icc (0:ℝ) 1 := by
  have h := pow_le_one₀ (n:=3) hx.1 hx.2
  have h' : 1-x^3 ≤ 1 := sub_le_self _ (pow_nonneg hx.1 _)
  exact ⟨sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr h) h'),sub_le_self _ (pow_nonneg (sub_nonneg.mpr h) _)⟩
theorem D_nn {x y : ℝ} (hx : 0≤x) (hy : 0≤y) : 0 ≤ D x y := by unfold D; positivity
theorem D_le {x y X Y : ℝ} (hx : 0≤x) (hy : 0≤y) (hX : x≤X) (hY : y≤Y) : D x y ≤ D X Y :=
  add_le_add (add_le_add (pow_le_pow_left₀ hx hX _) (mul_le_mul hX hY hy (hx.trans hX))) (pow_le_pow_left₀ hy hY _)

theorem cell_bound (s l z h : ℝ) (hs : 0 ≤ s) (hl : 0≤l) (lz : l≤z) (zh : z≤h) (hh : h≤1) :
    directLower s l h ≤ raw s z ∧ (0≤factorTerm s l → factorLower s l h ≤ factor s z) := by
  have cz : C l≤C z := U_le 2 hl lz (zh.trans hh)
  have ch : C z≤C h := U_le 2 (hl.trans lz) zh hh
  have lm := C_mem (show l ∈ Icc (0:ℝ) 1 from ⟨hl,lz.trans (zh.trans hh)⟩)
  have hm := C_mem (show h ∈ Icc (0:ℝ) 1 from ⟨hl.trans (lz.trans zh),hh⟩)
  have zm := C_mem (show z ∈ Icc (0:ℝ) 1 from ⟨hl.trans lz,zh.trans hh⟩)
  have ccz : C (C l) ≤ C (C z) := U_le 2 lm.1 cz zm.2
  have cch : C (C z) ≤ C (C h) := U_le 2 zm.1 ch hm.2
  have d₁ := D_le hl lm.1 lz cz
  have d₂ := D_le (hl.trans lz) zm.1 zh ch
  have zp := pow_le_pow_left₀ hl lz 3
  have zp' := pow_le_pow_left₀ (hl.trans lz) zh 3
  have cp := pow_le_pow_left₀ zm.1 ch 3
  have ccp := pow_le_pow_left₀ (C_mem lm).1 ccz 3
  constructor
  · unfold directLower raw
    have p : (C (C l))^3-2*(C h)^3+l^3 ≤ (C (C z))^3-2*(C z)^3+z^3 := by linarith only [zp,cp,ccp]
    linarith only [mul_le_mul_of_nonneg_left p hs,cch,cz,zh]
  · intro ft
    have ha := sub_nonneg.mpr (pow_le_one₀ (n:=3) hm.1 hm.2)
    have hb := sub_nonneg.mpr (pow_le_one₀ (n:=3) (hl.trans (lz.trans zh)) hh)
    have d₃ := D_le ha hb (sub_le_sub_left cp 1) (sub_le_sub_left zp' 1)
    have kl : D l (C l)*D (1-(C h)^3) (1-h^3) ≤ K z :=
      mul_le_mul d₁ d₃ (D_nn ha hb) (D_nn (hl.trans lz) zm.1)
    have kn : 0 ≤ K z := (mul_nonneg (D_nn hl lm.1) (D_nn ha hb)).trans kl
    have e := D_le lm.1 (C_mem lm).1 cz ccz
    have term : factorTerm s l ≤ s*D (C z) (C (C z))-1 :=
      sub_le_sub_right (mul_le_mul_of_nonneg_left e hs) 1
    unfold factorLower factor
    linarith only [mul_le_mul kl term ft kn,mul_le_mul_of_nonneg_left d₂ hs]

end MinimaxTernary

namespace MinimaxTernary
open Set
def test (fact : Bool) (s g l h : ℚ) : Bool :=
  if fact then decide (0≤factorTerm s l ∧ g≤factorLower s l h) else decide (g≤directLower s l h)

def check (fact : Bool) (s g : ℚ) : ℕ → ℚ → ℚ → Bool
  | 0,l,h => test fact s g l h
  | n+1,l,h => test fact s g l h ||
    (check fact s g n l ((l+h)/2) && check fact s g n ((l+h)/2) h)

theorem test_sound (fact : Bool) (s g l h : ℚ) (z : ℝ) (hs : 0 ≤ s) (hl : 0≤l)
    (lz : (l:ℝ)≤z) (zh : z≤(h:ℝ)) (hh : h≤1) (pass : test fact s g l h=true) :
    (g:ℝ) ≤ if fact then factor (s:ℝ) z else raw (s:ℝ) z := by
  have b := cell_bound s l z h (by exact_mod_cast hs) (by exact_mod_cast hl) lz zh (by exact_mod_cast hh)
  cases fact with
  | false =>
    simp only [test,Bool.false_eq_true,if_false,decide_eq_true_eq] at pass ⊢
    apply le_trans _ b.1
    unfold directLower C at pass ⊢
    exact_mod_cast pass
  | true =>
    simp only [test,if_true,decide_eq_true_eq] at pass ⊢
    have ⟨nn,fl⟩ := pass
    have nn' : 0≤factorTerm (s:ℝ) (l:ℝ) := by
      unfold factorTerm D C at nn ⊢
      exact_mod_cast nn
    apply le_trans _ (b.2 nn')
    unfold factorLower factorTerm D C at fl ⊢
    exact_mod_cast fl

theorem check_sound (fact : Bool) (s g : ℚ) (n : ℕ) (l h : ℚ) (z : ℝ)
    (hs : 0 ≤ s) (hl : 0≤l) (lz : (l:ℝ)≤z) (zh : z≤(h:ℝ)) (hh : h≤1) (pass : check fact s g n l h=true) :
    (g:ℝ) ≤ if fact then factor (s:ℝ) z else raw (s:ℝ) z := by
  induction n generalizing l h with
  | zero => exact test_sound fact s g l h z hs hl lz zh hh pass
  | succ n ih =>
    simp only [check,Bool.or_eq_true,Bool.and_eq_true] at pass
    rcases pass with ok|⟨lo,hi⟩
    · exact test_sound fact s g l h z hs hl lz zh hh ok
    · have lh : l≤h := by exact_mod_cast lz.trans zh
      by_cases mid : z ≤ (((l+h)/2:ℚ):ℝ)
      · exact ih l _ hl lz mid (by linarith) lo
      · exact ih _ h (by linarith) (le_of_lt (lt_of_not_ge mid)) zh hh hi

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem certificates : ∀ s ∈ [3*(17/25:ℚ)^2,3],
    check true s 0 10 (17/25) (41/50)=true ∧
    check false s (7/200) 10 (143/200) (4/5)=true ∧
    check false s (-(43/100)) 10 (41/50) 1=true := by
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl|rfl <;> decide +kernel

end MinimaxTernary

namespace MinimaxTernary
open Set MinimaxArity

theorem left_factor {r z : ℝ} (hr : r^3=1-r) (h0 : 17/25≤r) (hz : r≤z) (h1 : z≤1) :
    0≤C z-z := by
  have hpos : 0≤r := by linarith
  have zp := hpos.trans hz
  have p := pow_le_pow_left₀ hpos hz 3
  have q := pow_le_one₀ (n:=3) zp h1
  have q' := pow_le_one₀ (n:=4) zp h1
  have hnon := mul_nonneg (mul_nonneg (mul_nonneg zp (sub_nonneg.mpr h1))
    (show 0≤z^3+z-1 by linarith only [hr,hz,p])) (show 0≤1+2*z-z^4-z^3 by linarith only [q,q',h0,hz])
  unfold C
  linarith only [hnon]

theorem extend (s g z : ℝ) (lo : 3*(17/25:ℝ)^2 ≤ s) (hi : s≤3)
    (p : g ≤ raw (3*(17/25:ℝ)^2) z) (q : g ≤ raw 3 z) : g≤raw s z := by
  unfold raw at *
  by_cases sign : 0 ≤ (C (C z))^3-2*(C z)^3+z^3
  · linarith only [p,mul_le_mul_of_nonneg_right lo sign]
  · linarith only [q,mul_le_mul_of_nonpos_right hi (le_of_not_ge sign)]

theorem ternary_bands : HasBands 2 := by
  let f := fun z : ℝ => z^3+z
  obtain ⟨r,hrb,hrv⟩ := intermediate_value_Icc (show (17/25:ℝ)≤143/200 by norm_num)
    (show ContinuousOn f _ from (show Continuous f by dsimp [f];fun_prop).continuousOn)
    (show (1:ℝ) ∈ Icc (f (17/25)) (f (143/200)) by constructor <;> norm_num [f])
  have hr : r^3=1-r := by change r^3+r=1 at hrv;linarith
  have hr₀ : 0<r := by linarith [hrb.1]
  refine ⟨r,143/200,4/5,41/50,7/200,43/100,hr₀,hr,hrb.2,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,?_,?_,?_,?_⟩
  · intro w hw z hz
    have one (s : ℚ) (hs : s ∈ [3*(17/25:ℚ)^2,3]) (hs₀ : 0 ≤ s) : 0≤raw (s:ℝ) z := by
      have f := check_sound true s 0 10 (17/25) (41/50) z hs₀ (by norm_num)
        (by push_cast;linarith [hrb.1,hz.1]) (by push_cast;linarith [hz.2]) (by norm_num) (certificates s hs).1
      rw [raw_factor]
      exact mul_nonneg (left_factor hr hrb.1 hz.1 (by linarith [hz.2])) (by simpa using f)
    change 0 ≤ raw (3*w^2) z
    apply extend
    · linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ)≤17/25) (hrb.1.trans hw.1) 2]
    · linarith only [pow_le_one₀ (n:=2) (hr₀.le.trans hw.1) hw.2]
    · simpa only [Rat.cast_mul,Rat.cast_ofNat,Rat.cast_pow,Rat.cast_div] using one _ (List.mem_cons_self ..) (by norm_num)
    · exact_mod_cast one 3 (by simp) (by norm_num)
  · intro w hw z hz
    have one (s : ℚ) (hs : s ∈ [3*(17/25:ℚ)^2,3]) (hs₀ : 0 ≤ s) : (7/200:ℝ)≤raw (s:ℝ) z := by
      have f := check_sound false s (7/200) 10 (143/200) (4/5) z hs₀ (by norm_num)
        (by push_cast;exact hz.1) (by push_cast;exact hz.2) (by norm_num) (certificates s hs).2.1
      simpa using f
    change 7/200 ≤ raw (3*w^2) z
    apply extend
    · linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ)≤17/25) (hrb.1.trans hw.1) 2]
    · linarith only [pow_le_one₀ (n:=2) (hr₀.le.trans hw.1) hw.2]
    · simpa only [Rat.cast_mul,Rat.cast_ofNat,Rat.cast_pow,Rat.cast_div] using one _ (List.mem_cons_self ..) (by norm_num)
    · exact_mod_cast one 3 (by simp) (by norm_num)
  · intro w hw z hz
    have one (s : ℚ) (hs : s ∈ [3*(17/25:ℚ)^2,3]) (hs₀ : 0 ≤ s) : -(43/100:ℝ)≤raw (s:ℝ) z := by
      have f := check_sound false s (-(43/100)) 10 (41/50) 1 z hs₀ (by norm_num)
        (by push_cast;exact hz.1) (by push_cast;exact hz.2) (by norm_num) (certificates s hs).2.2
      simpa using f
    change -(43/100) ≤ raw (3*w^2) z
    apply extend
    · linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ)≤17/25) (hrb.1.trans hw.1) 2]
    · linarith only [pow_le_one₀ (n:=2) (hr₀.le.trans hw.1) hw.2]
    · simpa only [Rat.cast_mul,Rat.cast_ofNat,Rat.cast_pow,Rat.cast_div] using one _ (List.mem_cons_self ..) (by norm_num)
    · exact_mod_cast one 3 (by simp) (by norm_num)
  · norm_num [B,Function.iterate_succ_apply',U]

end MinimaxTernary

theorem OMA.solution : OMA.R_mo_89219_R1.H3 := by
  intro k n hk hn condition
  rcases condition with small|bands
  · interval_cases k
    · exact MinimaxBinary.binary_gap n hn
    · linarith only [MinimaxArity.bands_gap 2 n hn MinimaxTernary.ternary_bands]
  · linarith only [MinimaxArity.bands_gap k n hn bands]
