import OMAStatements.S_oeis_a227728

namespace HarmonicMidpoint
open Real Finset

private theorem series_bound (t : ℝ) (ht : 0 ≤ t) (hu : t<1) :
    0 ≤ log (1+t)-log (1-t)-2*t ∧
    log (1+t)-log (1-t)-2*t ≤ (2/3)*t^3/(1-t^2)^2 := by
  let f (n : ℕ) := 2*(1/(2*(n:ℝ)+1))*t^(2*n+1)
  have hf : HasSum f (log (1+t)-log (1-t)) :=
    hasSum_log_sub_log_of_abs_lt_one (by simpa [abs_of_nonneg ht] using hu)
  have tail := (hasSum_nat_add_iff' 1).mpr hf
  have hzero : ∑ i ∈ range 1, f i = 2*t := by simp [f]
  rw [hzero] at tail
  have ht2 : t^2<1 := by nlinarith [mul_pos (by linarith : 0<1-t) (by linarith : 0<1+t)]
  have hg := (hasSum_geometric_of_lt_one (sq_nonneg t) ht2).mul_left ((2/3)*t^3)
  have less (n : ℕ) : f (n+1) ≤ ((2/3)*t^3)*(t^2)^n := by
    have hh : 2*(1/(2*((n+1:ℕ):ℝ)+1)) ≤ 2/3 := by
      rw [mul_one_div,div_le_div_iff₀ (by positivity) (by norm_num)]
      push_cast; linarith [Nat.cast_nonneg (α:=ℝ) n]
    have hpow : t^(2*(n+1)+1)=t^3*(t^2)^n := by rw [←pow_mul,←pow_add]; congr 1; omega
    dsimp only [f]; rw [hpow,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh (by positivity)) (by positivity)
  have lo : 0 ≤ log (1+t)-log (1-t)-2*t := by
    rw [← tail.tsum_eq]; exact tsum_nonneg fun n ↦ by dsimp [f]; positivity
  refine ⟨lo,?_⟩
  have hle := hasSum_le less tail hg
  have hden : 0<1-t^2 := by linarith
  have hz : 0≤(2/3)*t^3 := by positivity
  calc
    _ ≤ (2/3)*t^3/(1-t^2) := by simpa only [div_eq_mul_inv] using hle
    _ ≤ (2/3)*t^3/(1-t^2)^2 := by
      apply div_le_div_of_nonneg_left hz (by positivity)
      nlinarith [mul_nonneg (sq_nonneg t) hden.le]

private lemma step (k : ℕ) :
    let A := 2*(k:ℝ)+1
    let B := 2*((k+1:ℕ):ℝ)+1
    0 ≤ log (B/A)-1/(k+1) ∧ log (B/A)-1/(k+1) ≤ (1/A^2-1/B^2)/6 := by
  let m : ℝ := (k:ℝ)+1
  have mp : 1 ≤ m := by dsimp [m]; linarith [Nat.cast_nonneg (α:=ℝ) k]
  let t := 1/(2*m)
  have tp : 0<t := by dsimp [t]; positivity
  have ts : t<1 := by dsimp [t]; apply (div_lt_iff₀ (by positivity)).mpr; linarith
  have hn := series_bound t tp.le ts
  have eqlog : log ((2*m+1)/(2*m-1))=log (1+t)-log (1-t) := by
    rw [←log_div (by linarith : 1+t ≠ 0) (by linarith : 1-t ≠ 0)]
    congr 1; dsimp [t]; field_simp
  have eqnum : (2/3)*t^3/(1-t^2)^2 = (1/(2*m-1)^2-1/(2*m+1)^2)/6 := by
    dsimp [t]
    have h1 : 2*m-1 ≠ 0 := by linarith
    have h2 : 2*m+1 ≠ 0 := by linarith
    have h3 : 1-4*m^2 ≠ 0 := by nlinarith [sq_nonneg (m-1)]
    have h4 : 1-(1/(2*m))^2 ≠ 0 := by change 1-t^2 ≠ 0; nlinarith [mul_pos (by linarith : 0<1-t) (by linarith : 0<1+t)]
    have hm : m ≠ 0 := by linarith
    have hh : 1-(1/(2*m))^2=((2*m-1)*(2*m+1))/(2*m)^2 := by field_simp; ring
    rw [hh,div_pow,mul_pow]
    field_simp [h1,h2,hm]; ring
  have eqinv : 2*t=1/m := by dsimp [t]; ring
  simp only [Nat.cast_add,Nat.cast_one]
  change 0 ≤ log ((2*m+1)/(2*(k:ℝ)+1))-1/m ∧ _
  rw [show 2*(k:ℝ)+1=2*m-1 by dsimp [m]; ring]
  change 0 ≤ log ((2*m+1)/(2*m-1))-1/m ∧ log ((2*m+1)/(2*m-1))-1/m ≤ _
  rw [eqlog,←eqinv,←eqnum]
  exact hn

theorem block (a b : ℕ) (hab : a ≤ b) :
    0 ≤ Real.log ((2*(b:ℝ)+1)/(2*(a:ℝ)+1))-((harmonic b:ℝ)-(harmonic a:ℝ)) ∧
    Real.log ((2*(b:ℝ)+1)/(2*(a:ℝ)+1))-((harmonic b:ℝ)-(harmonic a:ℝ)) ≤
      (1/(2*(a:ℝ)+1)^2-1/(2*(b:ℝ)+1)^2)/6 := by
  induction b, hab using Nat.le_induction with
  | base => simp [div_self (by positivity : 2*(a:ℝ)+1 ≠ 0)]
  | succ b _ ih =>
    have h := step b
    have ha : 0<2*(a:ℝ)+1 := by positivity
    have hb : 0<2*(b:ℝ)+1 := by positivity
    have hc : 0<2*((b+1:ℕ):ℝ)+1 := by positivity
    dsimp only at h
    rw [Real.log_div hc.ne' hb.ne'] at h
    rw [Real.log_div hb.ne' ha.ne'] at ih
    rw [Real.log_div hc.ne' ha.ne',harmonic_succ]
    push_cast at h ih ⊢
    simp only [one_div] at h ih ⊢
    constructor <;> linarith

end HarmonicMidpoint

namespace OMA.S_oeis_a227728

open Finset
private def f : ℕ → ℕ
  | 0 => 0
  | 1 => 2
  | 2 => 10
  | 3 => 43
  | 4 => 179
  | 5 => 740
  | 6 => 3054
  | 7 => 12599
  | 8 => 51971
  | n+9 => 4*f (n+8)+2*(f (n+6)+f (n+4)+f (n+2)+f n)+6

private def u (n : ℕ) : ℤ := 11*(f n : ℤ)+6
private def d (n : ℕ) : ℤ := u n*u (n+2)-(u (n+1))^2
private def wZ (n : ℕ) : ℤ := 2*(f n : ℤ)+1
private def delta (n : ℕ) : ℤ := (wZ (n+1))^2 - wZ n*wZ (n+2)

private theorem urec (n : ℕ) :
    u (n+9) = 4*u (n+8)+2*(u (n+6)+u (n+4)+u (n+2)+u n) := by
  simp only [u,f,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]; ring

private def sample : Array ℕ := #[0, 2, 10, 43, 179, 740, 3054, 12599, 51971, 214376, 884278, 3647546, 15045706, 62061794, 255997704, 1055960840, 4355715996, 17966823308, 74111062350, 305699536774, 1260975134078, 5201376179830, 21455073484758, 88499689759294, 365050956038686, 1505792854949114, 6211220884394874, 25620565769019246, 105681862316927014, 435925425045812854, 1798141819563066390, 7417126456713956230, 30594786393574905942, 126199945481740477702, 520560138407729385702, 2147250196223596131254, 8857158020752923057086, 36534749579978060798446, 150701604707086435949870, 621626641003093324629726, 2564137797708653521246174, 10576771026139895411581902, 43627953786009135090401870, 179960249385186341580885150, 742315156874583747109823262, 3061963928191226244380603054, 12630246076368723594278202670, 52098300205600911621427653038, 214899445972890757635106011822, 886435290541217080800423395246, 3656442764473275251407295027278, 15082402328212941153852348988366, 62213160342700553425425021026446, 256622070914161032334467662235854, 1058536279422420030082907810222830, 4366339383288126296647754641427758, 18010643546818746769552502290256046, 74291815751226120577244759625600942, 306445123588546565283412788654498222, 1264050593212882942390275639451058094, 5214062092067045011255864226360738222, 21507401401418440910296404152994959982, 88715536346510386341778621854740485230, 365941298177005210853792312269193371566, 1509465413007552519614290393690199579822, 6226369760441635671787336477504890274734, 25683053125741318208803458383662091080110, 105939615416104709830279050119768274923438, 436988626685645383734103831418206159022510, 1802527403016956431255956892199691419856814, 7435216479820075263331488519426156386486702, 30669405640801782583023680795339451926282158, 126507741222190489896032477323576275261981742, 521829760138850898619717929493548530720265262, 2152487238613394165198435126122466955903735342, 8878760213217220564516354250755476423412083502, 36623856118465053742753072695484320578330989358, 151069158843744395722495357173531057500746410030, 623142759187777363294282132329997358197942615598, 2570391609380670370123350272894889012723536848686, 10602567273968164018429829997648706894707757476654, 43734360316444812077103579335852683022845908550702, 180399163982174789983032280747908070281740465417774, 744125628681725199591393250267232903207841731305006, 3069431914416665686492600883709275329970354133005870, 12661050653409561138807401826738265837591865525022254, 52225365513171033408098292657419371362969285946317870, 215423575629548126468107885182851809660887144382303278, 888597264586226729514123584744635731269219130932666414, 3665360656662594602153679050282291332017108700335101998, 15119187599194290123851883768807551650237854196434770478, 62364895319132753702204930096363231173016297808693897774, 257247960093679482838740091846537221972902782338723056174, 1061117999697134140459881563880335519948011155289785745966, 4376988679992693173823457304388652304953108392197015634478, 18054570660616719036744857612540102877263979218692136159790]

private def rows : Array (Array ℤ) := #[
  #[1, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 1, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 1, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 1, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 1, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 1, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 1, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 1, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 1],
  #[2, 0, 2, 0, 2, 0, 2, 0, 4],
  #[8, 2, 8, 2, 8, 2, 8, 2, 16],
  #[32, 8, 34, 8, 34, 8, 34, 8, 66],
  #[132, 32, 140, 34, 140, 34, 140, 34, 272],
  #[544, 132, 576, 140, 578, 140, 578, 140, 1122],
  #[2244, 544, 2376, 576, 2384, 578, 2384, 578, 4628],
  #[9256, 2244, 9800, 2376, 9832, 2384, 9834, 2384, 19090],
  #[38180, 9256, 40424, 9800, 40556, 9832, 40564, 9834, 78744],
  #[157488, 38180, 166744, 40424, 167288, 40556, 167320, 40564, 324810],
  #[649620, 157488, 687800, 166744, 690044, 167288, 690176, 167320, 1339804],
  #[2679608, 649620, 2837096, 687800, 2846352, 690044, 2846896, 690176, 5526536],
  #[11053072, 2679608, 11702692, 2837096, 11740872, 2846352, 11743116, 2846896, 22796320],
  #[45592640, 11053072, 48272248, 11702692, 48429736, 11740872, 48438992, 11743116, 94032176],
  #[188064352, 45592640, 199117424, 48272248, 199767044, 48429736, 199805224, 48438992, 387871820],
  #[775743640, 188064352, 821336280, 199117424, 824015888, 199767044, 824173376, 199805224, 1599926272],
  #[3199852544, 775743640, 3387916896, 821336280, 3398969968, 824015888, 3399619588, 824173376, 6599510312],
  #[13199020624, 3199852544, 13974764264, 3387916896, 14020356904, 3398969968, 14023036512, 3399619588, 27222214624],
  #[54444429248, 13199020624, 57644281792, 13974764264, 57832346144, 14020356904, 57843399216, 14023036512, 112288478084],
  #[224576956168, 54444429248, 237775976792, 57644281792, 238551720432, 57832346144, 238597313072, 57843399216, 463176948848],
  #[926353897696, 224576956168, 980798326944, 237775976792, 983998179488, 238551720432, 984186243840, 238597313072, 1910551194608],
  #[3821102389216, 926353897696, 4045679345384, 980798326944, 4058878366008, 983998179488, 4059654109648, 984186243840, 7880802091504],
  #[15761604183008, 3821102389216, 16687958080704, 4045679345384, 16742402509952, 4058878366008, 16745602362496, 4059654109648, 32507394609856],
  #[65014789219712, 15761604183008, 68835891608928, 16687958080704, 69060468565096, 16742402509952, 69073667585720, 16745602362496, 134089232549072],
  #[268178465098144, 65014789219712, 283940069281152, 68835891608928, 284866423178848, 69060468565096, 284920867608096, 69073667585720, 553102532558784],
  #[1106205065117568, 268178465098144, 1171219854337280, 283940069281152, 1175040956726496, 284866423178848, 1175265533682664, 284920867608096, 2281483797820856],
  #[4562967595641712, 1106205065117568, 4831146060739856, 1171219854337280, 4846907664922864, 1175040956726496, 4847834018820560, 1175265533682664, 9410856058891520],
  #[18821712117783040, 4562967595641712, 19927917182900608, 4831146060739856, 19992931972120320, 4846907664922864, 19996753074509536, 4847834018820560, 38818689769248744],
  #[77637379538497488, 18821712117783040, 82200347134139200, 19927917182900608, 82468525599237344, 19992931972120320, 82484287203420352, 19996753074509536, 160122593095815536],
  #[320245186191631072, 77637379538497488, 339066898309414112, 82200347134139200, 340173103374531680, 82468525599237344, 340238118163751392, 82484287203420352, 660487125457771680],
  #[1320974250915543360, 320245186191631072, 1398611630454040848, 339066898309414112, 1403174598049682560, 340173103374531680, 1403442776514780704, 340238118163751392, 2724432789034507072],
  #[5448865578069014144, 1320974250915543360, 5769110764260645216, 1398611630454040848, 5787932476378428256, 1403174598049682560, 5789038681443545824, 1403442776514780704, 11237969274301779680],
  #[22475938548603559360, 5448865578069014144, 23796912799519102720, 5769110764260645216, 23874550179057600208, 5787932476378428256, 23879113146653241920, 5789038681443545824, 46355319873721899424],
  #[92710639747443798848, 22475938548603559360, 98159505325512812992, 23796912799519102720, 98479750511704444064, 23874550179057600208, 98498572223822227104, 23879113146653241920, 191210318176331143520],
  #[382420636352662287040, 92710639747443798848, 404896574901265846400, 98159505325512812992, 406217549152181389760, 98479750511704444064, 406295186531719887248, 98498572223822227104, 788720385851977816000],
  #[1577440771703955632000, 382420636352662287040, 1670151411451399430848, 404896574901265846400, 1675600277029468444992, 406217549152181389760, 1675920522215660076064, 406295186531719887248, 3253380115631733491104],
  #[6506760231263466982208, 1577440771703955632000, 6889180867616129269248, 1670151411451399430848, 6911656806164732828608, 1675600277029468444992, 6912977780415648371968, 1675920522215660076064, 13419815649058653851664],
  #[26839631298117307703328, 6506760231263466982208, 28417072069821263335328, 6889180867616129269248, 28509782709568707134176, 6911656806164732828608, 28515231575146776148320, 6912977780415648371968, 55355183118450275482720],
  #[110710366236900550965440, 26839631298117307703328, 117217126468164017947648, 28417072069821263335328, 117599547104516680234688, 28509782709568707134176, 117622023043065283794048, 28515231575146776148320, 228333710254216750302848],
  #[456667420508433500605696, 110710366236900550965440, 483507051806550808309024, 117217126468164017947648, 485084492578254763941024, 117599547104516680234688, 485177203218002207739872, 117622023043065283794048, 941850072592013777359712],
  #[1883700145184027554719424, 456667420508433500605696, 1994410511420928105684864, 483507051806550808309024, 2000917271652191572667072, 485084492578254763941024, 2001299692288544234954112, 485177203218002207739872, 3885022313411120393232896],
  #[7770044626822240786465792, 1883700145184027554719424, 8226712047330674287071488, 1994410511420928105684864, 8253551678628791594774816, 2000917271652191572667072, 8255129119400495550406816, 2001299692288544234954112, 16025266456862483780671456],
  #[32050532913724967561342912, 7770044626822240786465792, 33934233058908995116062336, 8226712047330674287071488, 34044943425145895667027776, 8253551678628791594774816, 34051450185377159134009984, 8255129119400495550406816, 66102365519738479357639936],
  #[132204731039476958715279872, 32050532913724967561342912, 139974775666299199501745664, 33934233058908995116062336, 140431443086807633002351360, 34044943425145895667027776, 140458282718105750310054688, 34051450185377159134009984, 272664591198354412980966560],
  #[545329182396708825961933120, 132204731039476958715279872, 577379715310433793523276032, 139974775666299199501745664, 579263415455617821077995456, 140431443086807633002351360, 579374125821854721628960896, 140458282718105750310054688, 1124709814978794811057876224],
  #[2249419629957589622115752448, 545329182396708825961933120, 2381624360997066580831032320, 577379715310433793523276032, 2389394405623888821617498112, 579263415455617821077995456, 2389851073044397255118103808, 579374125821854721628960896, 4639297542633284994541559584],
  #[9278595085266569989083119168, 2249419629957589622115752448, 9823924267663278815045052288, 2381624360997066580831032320, 9855974800577003782606395200, 2389394405623888821617498112, 9857858500722187810161114624, 2389851073044397255118103808, 19136564296354994699795199232],
  #[38273128592709989399590398464, 9278595085266569989083119168, 40522548222667579021706150912, 9823924267663278815045052288, 40654752953707055980421430784, 9855974800577003782606395200, 40662522998333878221207896576, 9857858500722187810161114624, 78936108258464376054298900736],
  #[157872216516928752108597801472, 38273128592709989399590398464, 167150811602195322097680920640, 40522548222667579021706150912, 167696140784592030923642853760, 40654752953707055980421430784, 167728191317505755891204196672, 40662522998333878221207896576, 325602291534579692027356717568],
  #[651204583069159384054713435136, 157872216516928752108597801472, 689477711661869373454303833600, 167150811602195322097680920640, 691727131291826963076419586048, 167696140784592030923642853760, 691859336022866440035134865920, 167728191317505755891204196672, 1343071689136652646330634766848],
  #[2686143378273305292661269533696, 651204583069159384054713435136, 2844015594790234044769867335168, 689477711661869373454303833600, 2853294189875500614758950454336, 691727131291826963076419586048, 2853839519057897323584912387456, 691859336022866440035134865920, 5540014947864116341213743264064]]

private def weights : Array ℤ := #[-85803473256448, 70377224912896, 102747081613312, -71956962906112, 69135913840640, -240601249325056, 37728508051456, 277635973697536, 301771887284224, 42425093898240, 188517407133696, -909559601897472, -1332148979831808, 1631806222172160, 154019272250368, 1436070952897536, -1953153561968640, -3628118875928576, 99051021165568, 1703798014946304, 2204386305791744, 2179586972261632, 2519054103930624, -7534817926911488, 1121586928204032, 155671794460160, 6817718770455552, 8668940606782208, -11575368980634368, -2761144571960064, -643760465712832, -188974615349376, -7944816093504, -7988917813184, 1844941202880, 65804650816]

private def b (i : ℕ) (j : Fin 9) : ℤ := (rows.getD i #[]).getD j 0
private def c (i : Fin 36) : ℤ := weights.getD i 0
private def gram (m : ℕ) (j k : Fin 9) : ℤ :=
  b m j*b (m+2) k + b (m+2) j*b m k - 2*b (m+1) j*b (m+1) k
private def sampleU (i : ℕ) : ℤ := 11*(sample.getD i 0 : ℤ)+6
private def sampleW (i : ℕ) : ℤ := 2*(sample.getD i 0 : ℤ)+1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem row_seed : ∀ j k : Fin 9, b j k = if j = k then 1 else 0 := by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem row_rec : ∀ i : Fin 50, ∀ j : Fin 9,
    b (i.val+9) j = 4*b (i.val+8) j + 2*(b (i.val+6) j+b (i.val+4) j+b (i.val+2) j+b i j) := by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem weight_bound : ∑ j : Fin 36, |c j| * (4:ℤ)^j.val ≤ 4^56 := by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem sample_seed : ∀ i : Fin 9, sample.getD i 0 = f i := by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem sample_rec : ∀ i : Fin 87, sample.getD (i.val+9) 0 =
    4*sample.getD (i.val+8) 0 + 2*(sample.getD (i.val+6) 0+sample.getD (i.val+4) 0+
    sample.getD (i.val+2) 0+sample.getD i 0)+6 := by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem sample_det : ∀ i : Fin 56,
    |sampleU (i.val+38)*sampleU (i.val+40)-(sampleU (i.val+39))^2| ≤ sampleU (i.val+38) := by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem sample_margin : ∀ i : Fin 37,
    let a := sampleW (i.val+1)
    let b := sampleW (i.val+2)
    let c := sampleW (i.val+3)
    let δ := b^2-a*c
    6*δ*a^2 > b^2 ∧ δ < 2*a := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem gram_check_0 : ∀ k : Fin 9, gram 56 0 k = ∑ i : Fin 36, c i*gram i 0 k := by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem gram_check_1 : ∀ k : Fin 9, gram 56 1 k = ∑ i : Fin 36, c i*gram i 1 k := by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem gram_check_2 : ∀ k : Fin 9, gram 56 2 k = ∑ i : Fin 36, c i*gram i 2 k := by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem gram_check_3 : ∀ k : Fin 9, gram 56 3 k = ∑ i : Fin 36, c i*gram i 3 k := by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem gram_check_4 : ∀ k : Fin 9, gram 56 4 k = ∑ i : Fin 36, c i*gram i 4 k := by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem gram_check_5 : ∀ k : Fin 9, gram 56 5 k = ∑ i : Fin 36, c i*gram i 5 k := by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem gram_check_6 : ∀ k : Fin 9, gram 56 6 k = ∑ i : Fin 36, c i*gram i 6 k := by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem gram_check_7 : ∀ k : Fin 9, gram 56 7 k = ∑ i : Fin 36, c i*gram i 7 k := by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem gram_check_8 : ∀ k : Fin 9, gram 56 8 k = ∑ i : Fin 36, c i*gram i 8 k := by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem gram_check (j k : Fin 9) : gram 56 j k = ∑ i : Fin 36, c i*gram i j k := by
  fin_cases j
  · exact gram_check_0 k
  · exact gram_check_1 k
  · exact gram_check_2 k
  · exact gram_check_3 k
  · exact gram_check_4 k
  · exact gram_check_5 k
  · exact gram_check_6 k
  · exact gram_check_7 k
  · exact gram_check_8 k

private theorem sample_ok (i : ℕ) (hi : i < 96) : sample.getD i 0 = f i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hs : i < 9
    · exact sample_seed ⟨i,hs⟩
    let k := i-9
    have he : i=k+9 := by dsimp [k]; omega
    have hk : k<87 := by omega
    rw [he,sample_rec ⟨k,hk⟩]
    change 4*sample.getD (k+8) 0 + 2*(sample.getD (k+6) 0+sample.getD (k+4) 0+
      sample.getD (k+2) 0+sample.getD k 0)+6 = f (k+9)
    rw [ih (k+8) (by omega) (by omega),ih (k+6) (by omega) (by omega),
      ih (k+4) (by omega) (by omega),ih (k+2) (by omega) (by omega),ih k (by omega) (by omega)]
    rfl

private theorem u_pos (n : ℕ) : 0 < u n := by simp only [u]; positivity

private theorem growth (n : ℕ) : 4*u n ≤ u (n+1) ∧ u (n+1) ≤ 5*u n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n<9
    · interval_cases n <;> decide
    let k := n-9
    have he : n=k+9 := by dsimp [k]; omega
    have H (i : ℕ) (hi : i<9) := ih (k+i) (by omega)
    have h₀ := H 0 (by decide)
    have h₂ := H 2 (by decide)
    have h₄ := H 4 (by decide)
    have h₆ := H 6 (by decide)
    have h₈ := H 8 (by decide)
    have left := urec k
    have right := urec (k+1)
    rw [he]
    simp only [Nat.add_assoc,Nat.reduceAdd,Nat.add_zero] at *
    omega

private def dot (n i : ℕ) : ℤ := ∑ j : Fin 9, b i j*u (n+j.val)

private theorem dot_rec (n k : ℕ) (hk : k < 50) :
    dot n (k+9) = 4*dot n (k+8)+2*(dot n (k+6)+dot n (k+4)+dot n (k+2)+dot n k) := by
  have h (j : Fin 9) := row_rec ⟨k,hk⟩ j
  simp only at h
  simp only [dot,h,add_mul,mul_assoc,mul_add,Finset.sum_add_distrib,Finset.mul_sum]

private theorem dot_ok (n i : ℕ) (hi : i < 59) : dot n i = u (n+i) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hs : i<9
    · let z : Fin 9 := ⟨i,hs⟩
      change (∑ j : Fin 9, b z j*u (n+j.val)) = _
      have eqn (j : Fin 9) : b i j = if z=j then 1 else 0 := row_seed z j
      simp [eqn,z,ite_mul]
    let k := i-9
    have he : i=k+9 := by dsimp [k]; omega
    rw [he,dot_rec _ _ (by omega),ih (k+8) (by omega) (by omega),
      ih (k+6) (by omega) (by omega), ih (k+4) (by omega) (by omega),
      ih (k+2) (by omega) (by omega), ih k (by omega) (by omega)]
    exact (urec (n+k)).symm

private theorem expandGram (n m : ℕ) :
    (∑ j : Fin 9, ∑ k : Fin 9, gram m j k * (u (n+j.val)*u (n+k.val))) =
     2*(dot n m * dot n (m+2) - (dot n (m+1))^2) := by
  have prod (i l : ℕ) : (∑ j : Fin 9, ∑ k : Fin 9,
      (b i j*b l k)*(u (n+j.val)*u (n+k.val))) = dot n i*dot n l := by
    unfold dot
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  let T (i l : ℕ) (j k : Fin 9) := (b i j*b l k)*(u (n+j.val)*u (n+k.val))
  have eqn (j k : Fin 9) : gram m j k * (u (n+j.val)*u (n+k.val)) =
      T m (m+2) j k + T (m+2) m j k - 2*T (m+1) (m+1) j k := by
    dsimp [gram,T]; ring
  simp_rw [eqn,Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum]
  dsimp only [T]
  rw [prod,prod,prod]
  ring

private theorem transfer (n : ℕ) : d (n+56) = ∑ i : Fin 36, c i*d (n+i.val) := by
  have H (m : ℕ) (hm : m ≤ 56) :
      (∑ j : Fin 9, ∑ k : Fin 9, gram m j k*(u (n+j.val)*u (n+k.val))) = 2*d (n+m) := by
    rw [expandGram,dot_ok _ _ (by omega),dot_ok _ _ (by omega),dot_ok _ _ (by omega)]
    rfl
  have T : 2*d (n+56) = ∑ i : Fin 36, c i*(2*d (n+i.val)) := by
    rw [←H 56 le_rfl]
    simp_rw [gram_check, Finset.sum_mul]
    have perm (F : Fin 9 → Fin 9 → Fin 36 → ℤ) :
        (∑ j, ∑ k, ∑ i, F j k i) = ∑ i, ∑ j, ∑ k, F j k i := calc
      _ = ∑ j, ∑ i, ∑ k, F j k i := Finset.sum_congr rfl (fun j _ => Finset.sum_comm)
      _ = _ := Finset.sum_comm
    calc _ = ∑ i : Fin 36, ∑ j : Fin 9, ∑ k : Fin 9,
        (c i * gram i j k)*(u (n+j.val)*u (n+k.val)) := perm _
         _ = _ := by
          apply Finset.sum_congr rfl; intro i _
          simp_rw [mul_assoc,←Finset.mul_sum]
          rw [H i.val (by omega)]
  have he : (∑ i : Fin 36, c i*(2*d (n+i.val))) = 2*∑ i : Fin 36, c i*d (n+i.val) := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring
  omega

private theorem grow_pow (n j : ℕ) : 4^j*u n ≤ u (n+j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := (growth (n+j)).1
    rw [pow_succ',mul_assoc]
    exact (mul_le_mul_of_nonneg_left ih (by decide : (0:ℤ) ≤ 4)).trans h

private theorem tail_bound (n : ℕ) : |d (n+38)| ≤ u (n+38) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n<56
    · have h := sample_det ⟨n,hn⟩
      change |sampleU (n+38)*sampleU (n+40)-sampleU (n+39)^2| ≤ sampleU (n+38) at h
      simp only [sampleU,sample_ok _ (show n+38<96 by omega),sample_ok _ (show n+39<96 by omega),
        sample_ok _ (show n+40<96 by omega)] at h
      exact h
    let k := n-56
    let s := k+38
    have hns : s+56=n+38 := by dsimp [k,s]; omega
    have hs (i : Fin 36) : |d (s+i.val)| ≤ u (s+i.val) := by
      have h := ih (k+i.val) (by dsimp [k] at *; omega)
      rw [show s+i.val=k+i.val+38 by dsimp [s]; omega]
      exact h
    have scale (i : Fin 36) : u (s+i.val)*4^56 ≤ u (s+56)*4^i.val := by
      have h := grow_pow (s+i.val) (56-i.val)
      have eq : s+i.val+(56-i.val)=s+56 := by omega
      rw [eq] at h
      calc u (s+i.val)*4^56 = (4^(56-i.val)*u (s+i.val))*4^i.val := by
             rw [mul_right_comm,←pow_add,Nat.sub_add_cancel (by omega : i.val ≤ 56)]; ring
           _ ≤ _ := mul_le_mul_of_nonneg_right h (by positivity)
    rw [← hns]
    apply (mul_le_mul_iff_left₀ (by positivity : (0:ℤ)<4^56)).mp
    calc |d (s+56)| * 4^56 ≤ (∑ i : Fin 36, |c i| * |d (s+i.val)|)*4^56 := by
           rw [transfer]; apply mul_le_mul_of_nonneg_right _ (by positivity)
           simpa only [abs_mul] using Finset.abs_sum_le_sum_abs
             (fun i : Fin 36 => c i*d (s+i.val)) Finset.univ
         _ ≤ ∑ i : Fin 36, |c i| * (u (s+56)*4^i.val) := by
           rw [Finset.sum_mul]; apply Finset.sum_le_sum; intro i _
           calc |c i| * |d (s+i.val)| * 4^56 ≤ |c i| * (u (s+i.val)*4^56) := by
                  rw [mul_assoc]; gcongr; exact hs i
                _ ≤ _ := mul_le_mul_of_nonneg_left (scale i) (abs_nonneg _)
         _ ≤ u (s+56)*4^56 := by
           calc _ = u (s+56)*∑ i : Fin 36, |c i| * 4^i.val := by
                  rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring
                _ ≤ _ := mul_le_mul_of_nonneg_left weight_bound (u_pos _).le

private theorem u_size (n : ℕ) : 6*((n:ℤ)+1) ≤ u n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have h := (growth n).1
    have h' := u_pos n
    push_cast; omega

private theorem f_mono (n : ℕ) : f n ≤ f (n+1) := by
  have h := (growth n).1
  simp only [u] at h
  omega

private theorem integral_margin {U V W A B D δ : ℤ}
    (gu : 4*U ≤ V ∧ V ≤ 5*U) (gv : 4*V ≤ W ∧ W ≤ 5*V)
    (hd : |D| ≤ U) (hz : 121*δ=2*(U+W-2*V)-4*D)
    (hA : 11*A=2*U-1) (hB : 11*B=2*V-1) (hU : 100 ≤ U) :
    6*δ*A^2 > B^2 ∧ δ<2*A := by
  obtain ⟨hd₁,hd₂⟩ := abs_le.mp hd
  have hlow : 9*U ≤ U+W-2*V := by linarith only [gu.1,gv.1]
  have hhigh : U+W-2*V ≤ 16*U := by linarith only [gu.2,gv.2]
  have hδ : 7 ≤ δ := by linarith only [hz,hd₂,hlow,hU]
  have hr : B ≤ 6*A := by linarith only [hB,hA,gu.2,hU]
  have ha : 0 < A := by linarith only [hA,hU]
  have hb : 0 ≤ B := by linarith only [hB,gu.1,hU]
  refine ⟨?_,by linarith only [hA,hU,hz,hhigh,hd₁]⟩
  nlinarith only [mul_self_le_mul_self hb hr,mul_nonneg (sub_nonneg.mpr hδ) (sq_nonneg A),
    sq_pos_of_pos ha]

private theorem delta_eq (s : ℕ) : 121*delta s =
    2*(u s+u (s+2)-2*u (s+1))-4*d s := by
  dsimp only [delta,d,wZ,u]; ring

private theorem wZ_eq (i : ℕ) : 11*wZ i = 2*u i-1 := by dsimp [wZ,u]; ring

private theorem tail_margin (n : ℕ) :
    6*delta (n+38)*wZ (n+38)^2 > wZ (n+39)^2 ∧ delta (n+38) < 2*wZ (n+38) := by
  let s := n+38
  have hu : 100 ≤ u s := by
    apply le_trans _ (u_size s)
    dsimp only [s]; push_cast; omega
  exact integral_margin (growth s) (growth (s+1)) (tail_bound n) (delta_eq s)
    (wZ_eq s) (wZ_eq (s+1)) hu

private theorem margins (n : ℕ) (hn : 0 < n) :
    6*delta n*wZ n^2 > wZ (n+1)^2 ∧ delta n < 2*wZ n := by
  by_cases hi : n < 38
  · let i : Fin 37 := ⟨n-1,by omega⟩
    have h := sample_margin i
    have h₁ : i.val+1=n := by dsimp [i]; omega
    have h₂ : i.val+2=n+1 := by omega
    have h₃ : i.val+3=n+2 := by omega
    simpa only [h₁,h₂,h₃,sampleW,sample_ok _ (by omega : n<96),
      sample_ok _ (by omega : n+1<96),sample_ok _ (by omega : n+2<96),delta,wZ] using h
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 38 ≤ n)
    simpa only [Nat.add_comm 38 k,Nat.add_assoc,Nat.reduceAdd] using tail_margin k

private theorem log_margin {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (x-y)/x ≤ Real.log (x/y) := by
  have h := Real.one_sub_inv_le_log_of_pos (div_pos hx hy)
  convert h using 1
  field_simp

private theorem margin_sufficient {u v w : ℝ} (hu : 0 < u) (hv : 0 < v)
    (h : v < 6*u*w) : 1/u/6 < w/v := by
  calc 1/u/6 = 1/(6*u) := by ring
       _ < w/v := (div_lt_div_iff₀ (by positivity) hv).mpr (by nlinarith only [h])

/-- An integer strictly between the two midpoint products controls both comparisons. -/
private theorem greedy_certificate {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c)
    (hl : (2*(b:ℤ)+1)^2 < 6*((2*(b:ℤ)+1)^2-(2*(a:ℤ)+1)*(2*(c:ℤ)+1))*(2*(a:ℤ)+1)^2)
    (hr : (2*(b:ℤ)+1)^2-(2*(a:ℤ)+1)*(2*(c:ℤ)+1)<2*(2*(a:ℤ)+1)) :
    cut a b = c := by
  let A := 2*(a:ℝ)+1
  let B := 2*(b:ℝ)+1
  let C := 2*(c:ℝ)+1
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hC' : 0 < C+2 := by positivity
  have h₁ : B^2 < 6*(B^2-A*C)*A^2 := by dsimp [A,B,C]; exact_mod_cast hl
  have h₂ : B^2-A*C+1 ≤ 2*A := by dsimp [A,B,C]; exact_mod_cast (show _ from Int.add_one_le_of_lt hr)
  have hAB : A ≤ B := by dsimp [A,B]; exact_mod_cast (show 2*a+1 ≤ 2*b+1 by omega)
  have hBB : (1:ℝ) ≤ B := by dsimp [B]; linarith only [Nat.cast_nonneg (α := ℝ) b]
  have hδ : 0 < B^2-A*C := by
    by_contra! hj
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hj (sq_nonneg A),sq_nonneg B]
  have hlt₂ : A*(C+2) < 6*B^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hBB) hB.le]
  have h₃ := margin_sufficient (u := A^2) (by positivity) (by positivity : 0 < B^2)
    (show B^2 < 6*A^2*(B^2-A*C) by nlinarith only [h₁])
  have h₄ := margin_sufficient (u := B^2) (by positivity) (by positivity : 0 < A*(C+2)) (by
    have hδ : 1 ≤ A*(C+2)-B^2 := by nlinarith only [h₂]
    nlinarith [mul_nonneg (sq_nonneg B) (sub_nonneg.mpr hδ)] : A*(C+2) < 6*B^2*(A*(C+2)-B^2))
  have lm := log_margin (sq_pos_of_pos hB) (mul_pos hA hC)
  have ln := log_margin (mul_pos hA hC') (sq_pos_of_pos hB)
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow,Real.log_mul hA.ne' hC.ne'] at lm
  rw [Real.log_div (by positivity) (by positivity),Real.log_pow,Real.log_mul hA.ne' hC'.ne'] at ln
  have e₁ := HarmonicMidpoint.block a b hab
  have e₂ := HarmonicMidpoint.block b c hbc
  have e₃ := HarmonicMidpoint.block b (c+1) (by omega)
  change 0 ≤ Real.log (B/A) - _ ∧ Real.log (B/A) - _ ≤ (1/A^2-1/B^2)/6 at e₁
  change 0 ≤ Real.log (C/B) - _ ∧ Real.log (C/B) - _ ≤ (1/B^2-1/C^2)/6 at e₂
  have hc : 2*((c+1:ℕ):ℝ)+1 = C+2 := by simp [C]; ring
  rw [hc] at e₃
  change 0 ≤ Real.log ((C+2)/B) - _ ∧ Real.log ((C+2)/B) - _ ≤ (1/B^2-1/(C+2)^2)/6 at e₃
  rw [Real.log_div hB.ne' hA.ne'] at e₁
  rw [Real.log_div hC.ne' hB.ne'] at e₂
  rw [Real.log_div hC'.ne' hB.ne'] at e₃
  have hlo : (harmonic c:ℝ)-harmonic b < (harmonic b:ℝ)-harmonic a := by
    linarith only [e₁.2,e₂.1,h₃,lm,show 0 ≤ 1/B^2 by positivity]
  have hhi : (harmonic b:ℝ)-harmonic a < (harmonic (c+1):ℝ)-harmonic b := by
    linarith only [e₁.1,e₃.2,h₄,ln,show 0 ≤ 1/(C+2)^2 by positivity]
  apply IsGreatest.csSup_eq
  constructor
  · exact_mod_cast hlo
  · intro j hj
    change harmonic j-harmonic b < harmonic b-harmonic a at hj
    by_contra! h
    have hm : Monotone harmonic := monotone_nat_of_le_succ (fun x => by
      rw [harmonic_succ]; exact le_add_of_nonneg_right (by positivity))
    have h₅ := hm (show c+1 ≤ j by omega)
    have h₆ : harmonic b-harmonic a < harmonic (c+1)-harmonic b := by exact_mod_cast hhi
    linarith

private theorem initial_cut : cut 0 2 = 10 := by
  apply IsGreatest.csSup_eq
  constructor
  · change harmonic 10-harmonic 2 < harmonic 2-harmonic 0
    norm_num [harmonic, Finset.sum_range_succ]
  · intro j hj
    change harmonic j-harmonic 2 < harmonic 2-harmonic 0 at hj
    by_contra! h
    have hm : Monotone harmonic := monotone_nat_of_le_succ (fun x => by
      rw [harmonic_succ]; exact le_add_of_nonneg_right (by positivity))
    have h₅ := hm (show 11 ≤ j by omega)
    have h₆ : harmonic 2-harmonic 0 ≤ harmonic 11-harmonic 2 := by
      norm_num [harmonic, Finset.sum_range_succ]
    linarith

private theorem f_cut (n : ℕ) : cut (f n) (f (n+1)) = f (n+2) := by
  cases n with
  | zero => exact initial_cut
  | succ n =>
    have hm := margins (n+1) (by omega)
    apply greedy_certificate (f_mono _) (f_mono _)
    · exact hm.1
    · exact hm.2

private theorem endpoint_eq (n : ℕ) : endpoint n = f n := by
  match n with
  | 0 | 1 => rfl
  | n+2 => rw [endpoint,endpoint_eq n,endpoint_eq (n+1),f_cut]

private theorem recurrence (n : ℕ) :
    a (n+11) = 5*a (n+10)-4*a (n+9)+2*a (n+8)-2*a (n+7)+
      2*a (n+6)-2*a (n+5)+2*a (n+4)-2*a (n+3)+2*a (n+2)-2*a (n+1) := by
  simp only [a,endpoint_eq,Nat.add_assoc,Nat.reduceAdd]
  have h₁ := urec (n+2)
  have h₂ := urec (n+3)
  simp only [u,Nat.add_assoc,Nat.reduceAdd] at h₁ h₂
  omega

open PowerSeries in
private theorem generating :
    (let x := (PowerSeries.X : PowerSeries ℤ)
     PowerSeries.mk a * ((x-1)*(2*x^9+2*x^7+2*x^5+2*x^3+4*x-1)) =
       -x*(4*x^9-4*x^8+3*x^7-4*x^6+3*x^5-4*x^4+3*x^3-4*x^2+7*x-10)) := by
  let x := (PowerSeries.X : PowerSeries ℤ)
  let s := PowerSeries.mk a
  change s*((x-1)*(2*x^9+2*x^7+2*x^5+2*x^3+4*x-1)) =
       -x*(4*x^9-4*x^8+3*x^7-4*x^6+3*x^5-4*x^4+3*x^3-4*x^2+7*x-10)
  have hd : s*((x-1)*(2*x^9+2*x^7+2*x^5+2*x^3+4*x-1)) =
      C (1:ℤ)*(s*x^0) +
      C (-5:ℤ)*(s*x^1) +
      C (4:ℤ)*(s*x^2) +
      C (-2:ℤ)*(s*x^3) +
      C (2:ℤ)*(s*x^4) +
      C (-2:ℤ)*(s*x^5) +
      C (2:ℤ)*(s*x^6) +
      C (-2:ℤ)*(s*x^7) +
      C (2:ℤ)*(s*x^8) +
      C (-2:ℤ)*(s*x^9) +
      C (2:ℤ)*(s*x^10) := by simp; ring
  have hn : -x*(4*x^9-4*x^8+3*x^7-4*x^6+3*x^5-4*x^4+3*x^3-4*x^2+7*x-10) =
      C (10:ℤ)*x^1 +
      C (-7:ℤ)*x^2 +
      C (4:ℤ)*x^3 +
      C (-3:ℤ)*x^4 +
      C (4:ℤ)*x^5 +
      C (-3:ℤ)*x^6 +
      C (4:ℤ)*x^7 +
      C (-3:ℤ)*x^8 +
      C (4:ℤ)*x^9 +
      C (-4:ℤ)*x^10 := by simp; ring
  rw [hd,hn]
  ext j
  simp only [map_add,coeff_C_mul,x,coeff_mul_X_pow',coeff_C,s,coeff_mk]
  match j with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 => norm_num [a,endpoint_eq,f]
  | n+11 =>
    simp (disch := omega) only [if_pos,if_neg,add_zero,Nat.sub_zero,
      show n+11-1=n+10 by omega,
      show n+11-2=n+9 by omega,
      show n+11-3=n+8 by omega,
      show n+11-4=n+7 by omega,
      show n+11-5=n+6 by omega,
      show n+11-6=n+5 by omega,
      show n+11-7=n+4 by omega,
      show n+11-8=n+3 by omega,
      show n+11-9=n+2 by omega,
      show n+11-10=n+1 by omega]
    linarith only [recurrence n]

/-- At every 48th position record nine residues of u modulo 11000. -/
private def bres : Array (Array ℤ) := #[
  #[6, 28, 116, 479, 1975, 8146, 600, 6595, 10687],
  #[9048, 2712, 3064, 4032, 4912, 9400, 9136, 8344, 512],
  #[2184, 9752, 6672, 952, 2008, 7112, 512, 1304, 3240],
  #[600, 4912, 8872, 6936, 5088, 4384, 9928, 6672, 10456],
  #[72, 4032, 1216, 2184, 2008, 8432, 1480, 2712, 2712],
  #[2360, 5704, 9840, 10896, 9224, 3592, 3504, 3240, 4736],
  #[6408, 6848, 3944, 2888, 1744, 10368, 8784, 1216, 6672],
  #[2800, 4560, 9576, 5000, 600, 10632, 6144, 1304, 2976],
  #[5704, 9840, 5264, 10984, 6672, 4032, 8872, 10368, 10808],
  #[5528, 8608, 8432, 8168, 9224, 10192, 3416, 776, 4120],
  #[9840, 10632, 6584, 1832, 3680, 5264, 5000, 3680, 1480],
  #[4912, 10016, 1128, 776, 8520, 10808, 6056, 3680, 10368],
  #[1832, 5176, 1392, 8520, 7200, 3416, 4824, 8784, 5528],
  #[9840, 8256, 72, 2888, 3064, 7640, 1656, 3328, 6848]]
private def res (j : ℕ) (i : Fin 9) : ℤ := (bres.getD j #[]).getD i 0

private theorem res0 : ∀ i : Fin 9, u i ≡ res 0 i [ZMOD 11000] := by decide

set_option maxRecDepth 4096 in
private theorem resnext : ∀ k : Fin 13, ∀ j : Fin 9,
    (∑ i : Fin 9, b (48+j.val) i*res k i) ≡ res (k.val+1) j [ZMOD 11000] := by decide

private theorem res_valid (k : ℕ) (hk : k≤13) (j : Fin 9) :
    u (48*k+j.val) ≡ res k j [ZMOD 11000] := by
  induction k generalizing j with
  | zero => simpa using res0 j
  | succ k ih =>
    have eqn : 48*(k+1)+j.val = (48*k)+(48+j.val) := by omega
    rw [eqn,←dot_ok _ _ (by omega : 48+j.val<59)]
    unfold dot
    apply Int.ModEq.trans _ (resnext ⟨k,by omega⟩ j)
    apply Int.ModEq.sum
    intro i _
    exact (ih (by omega) i).mul_left _

private theorem recover_residue {q : ℤ} (h : (11*q+6)%11000=10632%11000) : q%1000=966 := by omega

private theorem checkpoint : a 643 % 1000 = 966 := by
  have h : u 644 ≡ 10632 [ZMOD 11000] := by
    calc u 644 = dot 624 20 := (dot_ok 624 20 (by decide)).symm
         _ ≡ ∑ i : Fin 9, b 20 i*res 13 i [ZMOD 11000] := by
           apply Int.ModEq.sum; intro i _
           exact (res_valid 13 (by decide) i).mul_left _
         _ ≡ _ [ZMOD 11000] := by decide
  change (endpoint 644:ℤ)%1000 = 966
  rw [endpoint_eq]
  change (11*(f 644:ℤ)+6)%11000=10632%11000 at h
  exact recover_residue h

open Filter
open scoped Topology

private def w (n : ℕ) : ℝ := 2*(f n : ℝ)+1
private noncomputable def rat (n : ℕ) : ℝ := w (n+1)/w n

private theorem w_eq (n : ℕ) : w n = (wZ n : ℝ) := by
  simp [w,wZ]

private theorem w_pos (n : ℕ) : 0 < w n := by
  dsimp [w]; positivity

private theorem w_recur (n : ℕ) :
    w (n+9) = 4*w (n+8)+2*(w (n+6)+w (n+4)+w (n+2)+w n)+1 := by
  simp [w,f]; ring

private theorem rat_anti : Antitone rat := by
  apply antitone_nat_of_succ_le
  intro n
  apply (div_le_div_iff₀ (w_pos _) (w_pos _)).mpr
  have h : 0 ≤ delta n := by
    cases n with
    | zero => decide
    | succ n =>
      have h := (margins (n+1) (by omega)).1
      by_contra! he
      have hm := mul_nonpos_of_nonpos_of_nonneg (show 6*delta (n+1) ≤ 0 by omega)
        (sq_nonneg (wZ (n+1)))
      nlinarith only [h,hm,sq_nonneg (wZ (n+1+1))]
  have hr : 0 ≤ w (n+1)^2 - w n*w (n+2) := by
    simpa only [delta,w_eq,←Int.cast_pow,←Int.cast_mul,←Int.cast_sub] using
      (show (0:ℝ) ≤ (delta n:ℝ) by exact_mod_cast h)
  nlinarith only [hr]

private theorem w_top : Tendsto w atTop atTop := by
  apply tendsto_atTop_mono (f := fun n : ℕ => (n:ℝ)) _ tendsto_natCast_atTop_atTop
  intro n
  have hgg : ∀ j, j ≤ f j := by
    intro j
    induction j with
    | zero => omega
    | succ j ih =>
      have g := (growth j).1
      simp only [u] at g; omega
  have hf := hgg n
  dsimp [w]
  have h₅ : (n:ℝ) ≤ f n := by exact_mod_cast hf
  linarith [Nat.cast_nonneg (α := ℝ) (f n)]

private theorem limits :
    ∃ r : ℝ, 4 ≤ r ∧ r^9 = 4*r^8+2*(r^6+r^4+r^2+1) ∧
      Tendsto (fun n : ℕ => (endpoint (n+2):ℝ)/endpoint (n+1)) atTop (𝓝 r) ∧
      Tendsto (fun n : ℕ => (harmonic (endpoint (n+2)):ℝ)-harmonic (endpoint (n+1))) atTop
        (𝓝 (Real.log r)) := by
  let r := ⨅ n, rat n
  have hr₁ (n : ℕ) : 4 ≤ rat n := by
    apply (le_div_iff₀ (w_pos n)).mpr
    dsimp only [w]
    have hh := (growth n).1
    simp only [u] at hh
    exact_mod_cast (show 4*(2*f n+1) ≤ 2*f (n+1)+1 by omega)
  have hr : Tendsto rat atTop (𝓝 r) := tendsto_atTop_ciInf rat_anti
    ⟨4, by rintro _ ⟨j,rfl⟩; exact hr₁ j⟩
  have rootgt : 4 ≤ r := le_ciInf hr₁
  have hi : Tendsto (fun n => (w n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp w_top
  have hr' (j : ℕ) : Tendsto (fun n => rat (n+j)) atTop (𝓝 r) :=
    (tendsto_add_atTop_iff_nat j).mpr hr
  have ratios (j : ℕ) : Tendsto (fun n => w (n+j)/w n) atTop (𝓝 (r^j)) := by
    induction j with
    | zero => simp [div_self (w_pos _).ne']
    | succ j ih =>
      rw [pow_succ]
      apply (ih.mul (hr' j)).congr
      intro n
      change (w (n+j)/w n)*(w (n+j+1)/w (n+j)) = w (n+(j+1))/w n
      rw [←Nat.add_assoc]
      field_simp [(w_pos _).ne']
  have hroot : r^9 = 4*r^8+2*(r^6+r^4+r^2+1) := by
    have he (n : ℕ) : 4*(w (n+8)/w n)+2*(w (n+6)/w n+w (n+4)/w n+w (n+2)/w n+1)+(w n)⁻¹ =
        w (n+9)/w n := by
      rw [w_recur]; field_simp [(w_pos _).ne']
    have H := (((ratios 8).const_mul 4).add (((((ratios 6).add (ratios 4)).add (ratios 2)).add_const 1).const_mul 2)).add hi
    have hh := tendsto_nhds_unique (ratios 9) (H.congr he)
    simpa only [add_zero] using hh
  have hpos : 0 < r := by linarith
  refine ⟨r,rootgt,hroot,?_,?_⟩
  · have H := (hr.sub hi).div (tendsto_const_nhds.sub hi (a := (1:ℝ))) (by norm_num)
    simp only [sub_zero,div_one] at H
    apply ((tendsto_add_atTop_iff_nat 1).mpr H).congr
    intro n
    change (rat (n+1)-(w (n+1))⁻¹)/(1-(w (n+1))⁻¹) = (endpoint (n+2):ℝ)/endpoint (n+1)
    rw [endpoint_eq, endpoint_eq]
    simp only [rat,w]
    have hh := (growth n).1
    simp only [u] at hh
    have hf : (0:ℝ) < f (n+1) := by exact_mod_cast (show 0 < f (n+1) by omega)
    have hw₀ : 0 < 2*(f (n+1):ℝ)+1 := by positivity
    have hden : 1-(2*(f (n+1):ℝ)+1)⁻¹ ≠ 0 := by
      rw [ne_eq,sub_eq_zero,eq_comm,inv_eq_one]; linarith
    field_simp
    ring
  · have hw := hr.log hpos.ne'
    have herr : Tendsto (fun n => 1/(w n)^2/6) atTop (𝓝 0) := by
      simpa only [one_div,inv_pow,zero_pow (by decide : 2 ≠ 0),zero_div] using
        (hi.pow 2).div_const 6
    have hlo := hw.sub herr
    rw [sub_zero] at hlo
    apply (tendsto_add_atTop_iff_nat (f := fun n => (harmonic (endpoint (n+1)):ℝ)-harmonic (endpoint n)) 1).mpr
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hw
    · intro n
      dsimp only
      rw [endpoint_eq,endpoint_eq]
      have he := (HarmonicMidpoint.block _ _ (f_mono n)).2
      change Real.log (rat n) - _ ≤ (1/(w n)^2-1/(w (n+1))^2)/6 at he
      change Real.log (rat n) - 1/(w n)^2/6 ≤ _
      linarith only [he,show 0 ≤ 1/(w (n+1))^2 by positivity]
    · intro n
      dsimp only
      rw [endpoint_eq,endpoint_eq]
      have he := (HarmonicMidpoint.block _ _ (f_mono n)).1
      change 0 ≤ Real.log (rat n) - _ at he
      change _ ≤ Real.log (rat n)
      linarith only [he]



end OMA.S_oeis_a227728

open OMA.S_oeis_a227728 in
theorem OMA.solution : type_of% @OMA.S_oeis_a227728.main :=
  ⟨recurrence, generating, checkpoint, limits⟩
