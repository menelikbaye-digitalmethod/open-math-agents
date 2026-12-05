import OMAReductions.R_oeis_a281543_R1

open OMA.S_oeis_a281543

private def eligible (p : ℕ) : Bool :=
  if p ≤ 100 then decide (p.Prime)
  else decide (p ≤ 10000 ∧ p.gcd 93326215443944152681699238856266700490715968264381621468592963895217599993229915608941463976156518286253697920827223758251185210916864000000000000000000000000 = 1)

set_option maxRecDepth 4096 in
private theorem eligible_sound {p : ℕ} (h : eligible p = true) : p.Prime := by
  unfold eligible at h
  split at h
  · exact of_decide_eq_true h
  · rename_i hp
    obtain ⟨hle, hgcd⟩ : p ≤ 10000 ∧ p.gcd (Nat.factorial 100) = 1 := of_decide_eq_true h
    refine Nat.prime_def_le_sqrt.mpr ⟨by omega, ?_⟩
    intro m htwo hsmall hdvd
    have hs : p.sqrt < 101 := Nat.sqrt_lt.mpr (by omega)
    have hfac : m ∣ Nat.factorial 100 := Nat.dvd_factorial (by omega) (by omega)
    have hdiv := Nat.dvd_gcd hdvd hfac
    rw [hgcd, Nat.dvd_one] at hdiv
    omega



private def multiple : ℕ := 757324235491031676321772573157702253299742045000661274546067632622144574321663507145530529253295156921956276945658459354652418232674980474980172325274938057679360525914298356629335525874503384835375991866458710824409341056514524075623279415897035334260392236006889586085514955501255440350786146506644629062806945462089980205419191228993888755914480859679474531762707686322678967220135848685335845689194231993551703317914029465702321088436681282553811113383577159286929217873621776231547946728133345377617889054217879395429268941361918501776874861652618842084321861977729934874221524235637548347443866878799360641977135800528434255515040257384783677560124681328517261427753262614199752433570472090140271468479286155526657389644882040914249395665962090337325596180462531857303634811673593861660005720221204666544792196662017242326320749986024101742366692553791858049834345038754916267225923546412431174403124705480698160179131973588095606030468755107245049366051417512299095268037915324139914513028495562580563941941238745533312346572618025151580611897479827855552098811308911913626086651024748324645086987861265630142736741195403017829752470959430962758378298925579025229804271914054967838642113955596906874993659466232340579665000086526194088065416288907315028320025621915471920042490074258305095431697581266498454941936766487914698525295938696416128139922081158117155325067114665089826031294129230288663231075438493723040362425717387365682803820110941737737950851802764407405291279753063599703688803736504268888777061098991019081363110600874956943262094798649044594969572042554691621285639057817464215118057799642905758668134327890955508006424044685617177533197738548158910171880765285105870248773401287605771528459938300489389086903965262592023505114771560488014005894444861576229500486066200680564346238926345570697869714058875701585602466473778594468781066059115577427265852612523585734735838369134303698123192130472172492812542296627507359565279765735323743117951642534344576444368567711504143091616104507020166346171869902319121735879752325985122769463746272901151317650481738592204690066945863922678900808421061820271482924275524554869955665978589504315635934219930688790718448720377067559017740885068368442519099771293884707828778436364589465493289440076257602522321880051634401685921013535195901221610809502016004538607537653944254308124892186112569885171895535736335938624658932149837733586768889938349798841182504581215582084963326001230078134708098251136400061843162165482594344224466899800507400866751579523446839277920406946457547449169514177445753230689721128468221274947512860423566740847372830998243300869337219779709789535318729041728328354890860805139828866481258849931278483094387537275049923306914221925168414151877427779586518819685787791786472759994414254841550511848384155369110618553419605167905584599075553522350811172304882739592407754546612195976654734467307641646017632787834105778792112767572835522820577457160154514365748846866793703111758866879444495860417559999594557711608604613129938664429838565289214682699563773323089300273377624892773302793203200000

private def divTest (i : ℕ) := decide (i+1 ∣ multiple)

private def divisibilityBlock (j : ℕ) := (List.range 50).all (fun i => divTest (50*j+i))

private theorem divisibility_0 : divisibilityBlock 0 = true := by decide +kernel
private theorem divisibility_1 : divisibilityBlock 1 = true := by decide +kernel
private theorem divisibility_2 : divisibilityBlock 2 = true := by decide +kernel
private theorem divisibility_3 : divisibilityBlock 3 = true := by decide +kernel
private theorem divisibility_4 : divisibilityBlock 4 = true := by decide +kernel
private theorem divisibility_5 : divisibilityBlock 5 = true := by decide +kernel
private theorem divisibility_6 : divisibilityBlock 6 = true := by decide +kernel
private theorem divisibility_7 : divisibilityBlock 7 = true := by decide +kernel
private theorem divisibility_8 : divisibilityBlock 8 = true := by decide +kernel
private theorem divisibility_9 : divisibilityBlock 9 = true := by decide +kernel
private theorem divisibility_10 : divisibilityBlock 10 = true := by decide +kernel
private theorem divisibility_11 : divisibilityBlock 11 = true := by decide +kernel
private theorem divisibility_12 : divisibilityBlock 12 = true := by decide +kernel
private theorem divisibility_13 : divisibilityBlock 13 = true := by decide +kernel
private theorem divisibility_14 : divisibilityBlock 14 = true := by decide +kernel
private theorem divisibility_15 : divisibilityBlock 15 = true := by decide +kernel
private theorem divisibility_16 : divisibilityBlock 16 = true := by decide +kernel
private theorem divisibility_17 : divisibilityBlock 17 = true := by decide +kernel
private theorem divisibility_18 : divisibilityBlock 18 = true := by decide +kernel
private theorem divisibility_19 : divisibilityBlock 19 = true := by decide +kernel
private theorem divisibility_20 : divisibilityBlock 20 = true := by decide +kernel
private theorem divisibility_21 : divisibilityBlock 21 = true := by decide +kernel
private theorem divisibility_22 : divisibilityBlock 22 = true := by decide +kernel
private theorem divisibility_23 : divisibilityBlock 23 = true := by decide +kernel
private theorem divisibility_24 : divisibilityBlock 24 = true := by decide +kernel
private theorem divisibility_25 : divisibilityBlock 25 = true := by decide +kernel
private theorem divisibility_26 : divisibilityBlock 26 = true := by decide +kernel
private theorem divisibility_27 : divisibilityBlock 27 = true := by decide +kernel
private theorem divisibility_28 : divisibilityBlock 28 = true := by decide +kernel
private theorem divisibility_29 : divisibilityBlock 29 = true := by decide +kernel
private theorem divisibility_30 : divisibilityBlock 30 = true := by decide +kernel
private theorem divisibility_31 : divisibilityBlock 31 = true := by decide +kernel
private theorem divisibility_32 : divisibilityBlock 32 = true := by decide +kernel
private theorem divisibility_33 : divisibilityBlock 33 = true := by decide +kernel
private theorem divisibility_34 : divisibilityBlock 34 = true := by decide +kernel
private theorem divisibility_35 : divisibilityBlock 35 = true := by decide +kernel
private theorem divisibility_36 : divisibilityBlock 36 = true := by decide +kernel
private theorem divisibility_37 : divisibilityBlock 37 = true := by decide +kernel
private theorem divisibility_38 : divisibilityBlock 38 = true := by decide +kernel
private theorem divisibility_39 : divisibilityBlock 39 = true := by decide +kernel
private theorem divisibility_40 : divisibilityBlock 40 = true := by decide +kernel
private theorem divisibility_41 : divisibilityBlock 41 = true := by decide +kernel
private theorem divisibility_42 : divisibilityBlock 42 = true := by decide +kernel
private theorem divisibility_43 : divisibilityBlock 43 = true := by decide +kernel
private theorem divisibility_44 : divisibilityBlock 44 = true := by decide +kernel
private theorem divisibility_45 : divisibilityBlock 45 = true := by decide +kernel
private theorem divisibility_46 : divisibilityBlock 46 = true := by decide +kernel
private theorem divisibility_47 : divisibilityBlock 47 = true := by decide +kernel
private theorem divisibility_48 : divisibilityBlock 48 = true := by decide +kernel
private theorem divisibility_49 : divisibilityBlock 49 = true := by decide +kernel
private theorem divisibility_50 : divisibilityBlock 50 = true := by decide +kernel
private theorem divisibility_51 : divisibilityBlock 51 = true := by decide +kernel
private theorem divisibility_52 : divisibilityBlock 52 = true := by decide +kernel
private theorem divisibility_53 : divisibilityBlock 53 = true := by decide +kernel
private theorem divisibility_54 : divisibilityBlock 54 = true := by decide +kernel
private theorem divisibility_55 : divisibilityBlock 55 = true := by decide +kernel
private theorem divisibility_56 : divisibilityBlock 56 = true := by decide +kernel
private theorem divisibility_57 : divisibilityBlock 57 = true := by decide +kernel
private theorem divisibility_58 : divisibilityBlock 58 = true := by decide +kernel
private theorem divisibility_59 : divisibilityBlock 59 = true := by decide +kernel
private theorem divisibility_60 : divisibilityBlock 60 = true := by decide +kernel
private theorem divisibility_61 : divisibilityBlock 61 = true := by decide +kernel
private theorem divisibility_62 : divisibilityBlock 62 = true := by decide +kernel
private theorem divisibility_63 : divisibilityBlock 63 = true := by decide +kernel
private theorem divisibility_64 : divisibilityBlock 64 = true := by decide +kernel
private theorem divisibility_65 : divisibilityBlock 65 = true := by decide +kernel
private theorem divisibility_66 : divisibilityBlock 66 = true := by decide +kernel
private theorem divisibility_67 : divisibilityBlock 67 = true := by decide +kernel
private theorem divisibility_68 : divisibilityBlock 68 = true := by decide +kernel
private theorem divisibility_69 : divisibilityBlock 69 = true := by decide +kernel
private theorem divisibility_70 : divisibilityBlock 70 = true := by decide +kernel
private theorem divisibility_71 : divisibilityBlock 71 = true := by decide +kernel
private theorem divisibility_72 : divisibilityBlock 72 = true := by decide +kernel
private theorem divisibility_73 : divisibilityBlock 73 = true := by decide +kernel
private theorem divisibility_74 : divisibilityBlock 74 = true := by decide +kernel
private theorem divisibility_75 : divisibilityBlock 75 = true := by decide +kernel
private theorem divisibility_76 : divisibilityBlock 76 = true := by decide +kernel
private theorem divisibility_77 : divisibilityBlock 77 = true := by decide +kernel
private theorem divisibility_78 : divisibilityBlock 78 = true := by decide +kernel
private theorem divisibility_79 : divisibilityBlock 79 = true := by decide +kernel
private theorem divisibility_80 : divisibilityBlock 80 = true := by decide +kernel
private theorem divisibility_81 : divisibilityBlock 81 = true := by decide +kernel
private theorem divisibility_82 : divisibilityBlock 82 = true := by decide +kernel
private theorem divisibility_83 : divisibilityBlock 83 = true := by decide +kernel
private theorem divisibility_84 : divisibilityBlock 84 = true := by decide +kernel
private theorem divisibility_85 : divisibilityBlock 85 = true := by decide +kernel
private theorem divisibility_86 : divisibilityBlock 86 = true := by decide +kernel
private theorem divisibility_87 : divisibilityBlock 87 = true := by decide +kernel
private theorem divisibility_88 : divisibilityBlock 88 = true := by decide +kernel
private theorem divisibility_89 : divisibilityBlock 89 = true := by decide +kernel
private theorem divisibility_90 : divisibilityBlock 90 = true := by decide +kernel
private theorem divisibility_91 : divisibilityBlock 91 = true := by decide +kernel
private theorem divisibility_92 : divisibilityBlock 92 = true := by decide +kernel
private theorem divisibility_93 : divisibilityBlock 93 = true := by decide +kernel
private theorem divisibility_94 : divisibilityBlock 94 = true := by decide +kernel
private theorem divisibility_95 : divisibilityBlock 95 = true := by decide +kernel
private theorem divisibility_96 : divisibilityBlock 96 = true := by decide +kernel
private theorem divisibility_97 : divisibilityBlock 97 = true := by decide +kernel
private theorem divisibility_98 : divisibilityBlock 98 = true := by decide +kernel
private theorem divisibility_99 : divisibilityBlock 99 = true := by decide +kernel
private theorem divisibility_100 : divisibilityBlock 100 = true := by decide +kernel
private theorem divisibility_101 : divisibilityBlock 101 = true := by decide +kernel
private theorem divisibility_102 : divisibilityBlock 102 = true := by decide +kernel
private theorem divisibility_103 : divisibilityBlock 103 = true := by decide +kernel
private theorem divisibility_104 : divisibilityBlock 104 = true := by decide +kernel
private theorem divisibility_105 : divisibilityBlock 105 = true := by decide +kernel
private theorem divisibility_106 : divisibilityBlock 106 = true := by decide +kernel
private theorem divisibility_107 : divisibilityBlock 107 = true := by decide +kernel
private theorem divisibility_108 : divisibilityBlock 108 = true := by decide +kernel
private theorem divisibility_109 : divisibilityBlock 109 = true := by decide +kernel
private theorem divisibility_110 : divisibilityBlock 110 = true := by decide +kernel
private theorem divisibility_111 : divisibilityBlock 111 = true := by decide +kernel
private theorem divisibility_112 : divisibilityBlock 112 = true := by decide +kernel
private theorem divisibility_113 : divisibilityBlock 113 = true := by decide +kernel
private theorem divisibility_114 : divisibilityBlock 114 = true := by decide +kernel
private theorem divisibility_115 : divisibilityBlock 115 = true := by decide +kernel
private theorem divisibility_116 : divisibilityBlock 116 = true := by decide +kernel
private theorem divisibility_117 : divisibilityBlock 117 = true := by decide +kernel
private theorem divisibility_118 : divisibilityBlock 118 = true := by decide +kernel
private theorem divisibility_119 : divisibilityBlock 119 = true := by decide +kernel
private theorem divisibility_120 : divisibilityBlock 120 = true := by decide +kernel
private theorem divisibility_121 : divisibilityBlock 121 = true := by decide +kernel
private theorem divisibility_122 : divisibilityBlock 122 = true := by decide +kernel
private theorem divisibility_123 : divisibilityBlock 123 = true := by decide +kernel
private theorem divisibility_124 : divisibilityBlock 124 = true := by decide +kernel
private theorem divisibility_125 : divisibilityBlock 125 = true := by decide +kernel
private theorem divisibility_126 : divisibilityBlock 126 = true := by decide +kernel
private theorem divisibility_127 : divisibilityBlock 127 = true := by decide +kernel
private theorem divisibility_128 : divisibilityBlock 128 = true := by decide +kernel
private theorem divisibility_129 : divisibilityBlock 129 = true := by decide +kernel
private theorem divisibility_130 : divisibilityBlock 130 = true := by decide +kernel
private theorem divisibility_131 : divisibilityBlock 131 = true := by decide +kernel
private theorem divisibility_132 : divisibilityBlock 132 = true := by decide +kernel
private theorem divisibility_133 : divisibilityBlock 133 = true := by decide +kernel
private theorem divisibility_134 : divisibilityBlock 134 = true := by decide +kernel
private theorem divisibility_135 : divisibilityBlock 135 = true := by decide +kernel
private theorem divisibility_136 : divisibilityBlock 136 = true := by decide +kernel
private theorem divisibility_137 : divisibilityBlock 137 = true := by decide +kernel
private theorem divisibility_138 : divisibilityBlock 138 = true := by decide +kernel
private theorem divisibility_139 : divisibilityBlock 139 = true := by decide +kernel
private theorem divisibility_140 : divisibilityBlock 140 = true := by decide +kernel
private theorem divisibility_141 : divisibilityBlock 141 = true := by decide +kernel

private theorem divisibilityBlocks (j : Fin 142) : divisibilityBlock j.val = true := by
  fin_cases j
  · exact divisibility_0
  · exact divisibility_1
  · exact divisibility_2
  · exact divisibility_3
  · exact divisibility_4
  · exact divisibility_5
  · exact divisibility_6
  · exact divisibility_7
  · exact divisibility_8
  · exact divisibility_9
  · exact divisibility_10
  · exact divisibility_11
  · exact divisibility_12
  · exact divisibility_13
  · exact divisibility_14
  · exact divisibility_15
  · exact divisibility_16
  · exact divisibility_17
  · exact divisibility_18
  · exact divisibility_19
  · exact divisibility_20
  · exact divisibility_21
  · exact divisibility_22
  · exact divisibility_23
  · exact divisibility_24
  · exact divisibility_25
  · exact divisibility_26
  · exact divisibility_27
  · exact divisibility_28
  · exact divisibility_29
  · exact divisibility_30
  · exact divisibility_31
  · exact divisibility_32
  · exact divisibility_33
  · exact divisibility_34
  · exact divisibility_35
  · exact divisibility_36
  · exact divisibility_37
  · exact divisibility_38
  · exact divisibility_39
  · exact divisibility_40
  · exact divisibility_41
  · exact divisibility_42
  · exact divisibility_43
  · exact divisibility_44
  · exact divisibility_45
  · exact divisibility_46
  · exact divisibility_47
  · exact divisibility_48
  · exact divisibility_49
  · exact divisibility_50
  · exact divisibility_51
  · exact divisibility_52
  · exact divisibility_53
  · exact divisibility_54
  · exact divisibility_55
  · exact divisibility_56
  · exact divisibility_57
  · exact divisibility_58
  · exact divisibility_59
  · exact divisibility_60
  · exact divisibility_61
  · exact divisibility_62
  · exact divisibility_63
  · exact divisibility_64
  · exact divisibility_65
  · exact divisibility_66
  · exact divisibility_67
  · exact divisibility_68
  · exact divisibility_69
  · exact divisibility_70
  · exact divisibility_71
  · exact divisibility_72
  · exact divisibility_73
  · exact divisibility_74
  · exact divisibility_75
  · exact divisibility_76
  · exact divisibility_77
  · exact divisibility_78
  · exact divisibility_79
  · exact divisibility_80
  · exact divisibility_81
  · exact divisibility_82
  · exact divisibility_83
  · exact divisibility_84
  · exact divisibility_85
  · exact divisibility_86
  · exact divisibility_87
  · exact divisibility_88
  · exact divisibility_89
  · exact divisibility_90
  · exact divisibility_91
  · exact divisibility_92
  · exact divisibility_93
  · exact divisibility_94
  · exact divisibility_95
  · exact divisibility_96
  · exact divisibility_97
  · exact divisibility_98
  · exact divisibility_99
  · exact divisibility_100
  · exact divisibility_101
  · exact divisibility_102
  · exact divisibility_103
  · exact divisibility_104
  · exact divisibility_105
  · exact divisibility_106
  · exact divisibility_107
  · exact divisibility_108
  · exact divisibility_109
  · exact divisibility_110
  · exact divisibility_111
  · exact divisibility_112
  · exact divisibility_113
  · exact divisibility_114
  · exact divisibility_115
  · exact divisibility_116
  · exact divisibility_117
  · exact divisibility_118
  · exact divisibility_119
  · exact divisibility_120
  · exact divisibility_121
  · exact divisibility_122
  · exact divisibility_123
  · exact divisibility_124
  · exact divisibility_125
  · exact divisibility_126
  · exact divisibility_127
  · exact divisibility_128
  · exact divisibility_129
  · exact divisibility_130
  · exact divisibility_131
  · exact divisibility_132
  · exact divisibility_133
  · exact divisibility_134
  · exact divisibility_135
  · exact divisibility_136
  · exact divisibility_137
  · exact divisibility_138
  · exact divisibility_139
  · exact divisibility_140
  · exact divisibility_141

private theorem divisibilityAt (i : ℕ) (hi : i < 7100) : divTest i = true := by
  have h := List.all_eq_true.mp (divisibilityBlocks ⟨i/50, by omega⟩) (i%50) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  change divTest (50*(i/50)+i%50) = true at h
  rwa [show 50*(i/50)+i%50=i by omega] at h

private theorem divides_multiple (i : Fin 7101) (hi : 0 < i.val) : i.val ∣ multiple := by
  have h := divisibilityAt (i.val - 1) (by omega)
  have hd : (i.val - 1 + 1) ∣ multiple := of_decide_eq_true h
  simpa only [Nat.sub_add_cancel hi] using hd

private def largePrime (x : ℕ) : Bool :=
  if x ≤ 7100 then eligible x
  else decide (x < 50424201 ∧ x.gcd multiple = 1)

private theorem largePrime_sound {x : ℕ} (h : largePrime x = true) : x.Prime := by
  unfold largePrime at h
  split at h
  · exact eligible_sound h
  · rename_i hx
    obtain ⟨ht, hg⟩ : x < 50424201 ∧ x.gcd multiple = 1 := of_decide_eq_true h
    apply Nat.prime_def_le_sqrt.mpr
    refine ⟨by omega, ?_⟩
    intro m hm hs hd
    have hroot : x.sqrt < 7101 := Nat.sqrt_lt.mpr (by omega)
    have hmpos : 0 < m := by omega
    have hmdiv : m ∣ multiple := divides_multiple ⟨m, lt_of_le_of_lt hs hroot⟩ hmpos
    have hdiv := Nat.dvd_gcd hd hmdiv
    rw [hg, Nat.dvd_one] at hdiv
    omega


private def valid (n x : ℕ) :=
  let y := n-x
  let t := x^2+y^2
  decide (0<x ∧ x≤y ∧ x+y=n) && (largePrime t || (decide (2∣t) && largePrime (t/2)))

private theorem represented (n x : ℕ) (h : valid n x = true) : 0<a n := by
  let y := n-x
  let t := x^2+y^2
  obtain ⟨hd,hp⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hx,hxy,hn⟩ : 0<x ∧ x≤y ∧ x+y=n := of_decide_eq_true hd
  have hxmem : x ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  have hymem : y ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  apply Finset.card_pos.mpr
  refine ⟨(x,y),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
    ⟨hxmem,hymem⟩,hxy,hn,?_⟩⟩
  rcases Bool.or_eq_true_iff.mp hp with hp|hp
  · exact Or.inl (largePrime_sound hp)
  · obtain ⟨he,hq⟩ := Bool.and_eq_true_iff.mp hp
    exact Or.inr ⟨of_decide_eq_true he,largePrime_sound hq⟩

private def block (start data : ℕ) : Prop :=
  (List.range 50).all (fun i => decide (start+i+1 ≤ 1) ||
    valid (start+i+1) (data / 8192 ^ i % 8192)) = true

private theorem block_at {start data : ℕ} (h : block start data) (i : Fin 50)
    (hi : 1 < start+i.val+1) : valid (start+i.val+1) (data / 8192 ^ i.val % 8192) = true := by
  have hv := List.all_eq_true.mp h i.val (List.mem_range.mpr i.isLt)
  simpa only [show ¬ start+i.val+1 ≤ 1 by omega, decide_false, Bool.false_or] using hv

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_0 : block 0 11978077632395735544101634543689681965521683901570289090987288352720156826961879598064655500152255063966981287843153690663707699950455094311021497632683231473888674030708312485485510437275443200 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_1 : block 50 24525903394945119783192309652793568392568155492503273570310221492499840473858823403529440675381267791673747360999875522393876552299763212320034893156795897788153105441160320450233186759632691225 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_2 : block 100 40496673548803274062666473304283751983797302326495253119485039031643157015027360498453127262058432527500163731366861614784835211459308152365798050322608489259300879802280388550776256519521820722 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_3 : block 150 55326485410678919963232471782735262685084364745284263293665240702799744068066417341526689869217010988051776320565258307687944711059962551319602223175116257952709790069497395359144682464419045441 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_4 : block 200 70156018854264722613810124588039938487304876205049034237826699408064800555559791214064907458063713344277265254901068232222827544180565158446149847510985532234223627748736827240501165821757448292 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_5 : block 250 84985830631152065896857284948473962200935493040441753635112502726248045240064111774812026765439250597685953470109366416757365613391443767610449641728913603873783874706207616823715326122959806587 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_6 : block 300 96393672778174585390409879019713803629634678272597998020872068697025504663132606881589619150935552152837958092813065971610543360743156536376167925880565857153924583694404311216882338070220923026 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_7 : block 350 112363955610802889691666139624551052259292450355527369501134129050580543529960669011522476555958041711285284957040713430112632121544413534207547670131296827826860068398822940448184920176021856429 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_8 : block 400 120349967464568769943969132468659514128300892450386379876839483307574917112614027226250711396707092444894440641966555748784257809911044623534031432456102845630361896817403197390781820107429994689 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_9 : block 450 142023161783598620138136812496169415479125099840508764259374625274740131594004657132638738544469884567064720996204118342517946861444847775687897014501369374927577202338602295598146689485376266465 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_10 : block 500 155711736833214083885582449835698400167005547802055908488712853224074403237877594484629312693614369196524382796730433737292541651157548623340452508326185209581274056511317390052805093197080273134 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_11 : block 550 170541757700007195782420274203780798847457789137497074093190214392709814582415836392079700391125727631323660174218893511508543644914515918893950958506677237795916730041309751470127229643977138449 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_12 : block 600 178528047836094705766766688076302474290669961822792815080121244390532587956413547181973217681580589504562068838418821748938238429009727549984706317669593677563918464778214215308816356956354978077 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_13 : block 650 199060771235351805928084164621395905914765926227055203614176626016182095455146605277249493600035517210610045123757080402632979228225823014390640972026148132867361830775410375968139245035868168508 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_14 : block 700 212749694575523385134657922228731104906191442478160570027957628213173872188644204086086000578638803959441129653290474518648090227806118355679415134221526864846082375107771694360901289609244926298 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_15 : block 750 227579506369411292943580559599430563162719862635790274856384328341860841592944259116935819321053125221419310364970798562973061301239913737972515939414514042920826050580807633807121595355573887351 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_16 : block 800 241268220874607778898480444024676035799364222483698146040152761106019867136924925497197241844357006553947657377930164578115149306885362809699668300303645265241474847069632157627997938726391095691 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_17 : block 850 252676271873594543988671815402168293310038200000326897031349310694217617596356126908556407932573889597522656933873501686031099290445359818299332156294686407659906957021480563407430417487949504932 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_18 : block 900 269787304146245258055087598281831878607295345187600406210925406812696042966807046985029650220027938291561883727453872013608506366243130148945629237658947987355627509270971557661847729670469444034 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_19 : block 950 281194519754402579161927788262777741720426379747730654587162453440060876279276531034732184001405010266896600436016211169140647644864674156306607680567636334641238110145913471134625233383487889883 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_20 : block 1000 297165289823281766220863222201271533717728888927629854821277101201337197340388236637844439390346342824394975502300136842092503748151198309207053231681537493122643772070404645474030679713482858996 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_21 : block 1050 308573271255929446972369023895687969514385852140880986243236276152196654079102230270456613498798558761549958415003321687110236753394394616486842563971775065553574265470219943102696167888264356365 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_22 : block 1100 325683537670096972639698471056075656743248192181357611531775982134829739668111140479678179360198678069140089672754860562283203238900759389988637653284546681109618893569680944398131327235558498852 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_23 : block 1150 338232616561379486888315189082431435403106316008920414822302997942816925604435844865472825700147300878195592350794971736173417840029805987833902198904922849788448183205955536771202898638146101823 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_24 : block 1200 348499570169702559270485123451965623327980999691394556375662726164575866196634772407679054572140996936338448819984033823277725891603250365684823677353637976398854913299437343894469636155926815318 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_25 : block 1250 366751351678439443464412386015480045091736854661552540198246787543614923943776670669981373171002808410283966987840420102328607588086187998615046694253049978955372027341070932845852200830692516465 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_26 : block 1300 375877973669620682037657778072993150180503879418177069800012396766030288782847172168928484092963337148610099104069009816837779475379094202539321961888005972003899576365481141306163681135663194758 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_27 : block 1350 398691430056449696965668326998012532988955334547992975110253388596233560635409765494253428710849449866543909589044514647029682324248676111652913884378009280175809829158067268829239883460909458063 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_28 : block 1400 411240021626516884540620076918643570174696814724405266588640868954392743402416391410116999914352605403847437779424809967928848459576763168788726774154658607485955811205153277524469539519562457776 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_29 : block 1450 427210652477754498411159560409583840946365647347001757383225052008432893723918544872024728813997865862667395704908862000988704580101594483581570255054828711956059963780741890150037138464675701454 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_30 : block 1500 439758617372966489124701935973070289917347624689633966670334040738523770566057886146473392145373725428130414560300897913734823787951878690653714740182143819966492205082569388814409559342780867310 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_31 : block 1550 454588777508386270231850309586866791327427276432577154839433850004289197547209095674336555300964635702233515211955417634623503109593802941978989256226654716781584493983460580315105996869164098309 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_32 : block 1600 461433900483528538751893846556139084216842387442641208788932674006225241230409934594819076744176048905823492407422369251167168855420461471530011657065304471380174083729284754518030369816842527511 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_33 : block 1650 483107234156175435785266359541108169236129832107363746813316121513740437260449656081164906104871022234290354843172006855242996094198585500368081015716355401447586113277542549930946680422652126000 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_34 : block 1700 489952914239826554162753747541922518560901647796348401558680493314084466154709962661657805253223225907211462047136815969084820674275540486719280519281934497073241627073590078357390094077111296850 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_35 : block 1750 509344749049402224340376782126635231391292967850023387859257278807907566832707467614392860108035528544634157477966964494785754392866272851789871478853974795278899261554100291938613601069680845671 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_36 : block 1800 525314474705524600483721867873801295572849439085980577825137334935391420619470484196341670114806922091896880439429455328636278491340700567778684151393183592058479661429244550997548969711866143615 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_37 : block 1850 541285593081958389730788718761913719206017797680163622424089177319321134562689757488512687618325412478524922888159043758367494076323650064813213132086046367709285283296041209490155800537565537172 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_38 : block 1900 551552825108560931573993872473167870740999387660814177986804190441897772066243754713505985794115331610707676058926950639681865223140638361388215442280965383403701263384342383485229299438326145974 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_39 : block 1950 565241609197077354421607415007272325617314627572019174474540344590030820872974995348331819016565200637925930360007549916574808264843140221725286707296953512824244588519983182577958051708931728328 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_40 : block 2000 577790200767156989530293217277185373281052643307388378908844366400738227868063765828747991184234833935842459160009627293183052022983983141732385521900176352790664776707046672144749478593934697448 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_41 : block 2050 591479263103992877705576669342222500898928232625921205292162414260535806073192681845275541065383589324058505005264581537716058546986811223832887708431114730649317794979095599249498993834539803649 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_42 : block 2100 612011986639234791979716023925211436054157933902396695889580838853384916456572985762167811273359139781747754031356290728796977802091498797603194330515711004610186222948760530919971140840506631192 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_43 : block 2150 623419968020902562337235682597522597828786565312008130266412687248798979998379319993138709343497665290830291216310980119729545090456315504169706121278489838335423696211958344321186079840202384435 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_44 : block 2200 626843400022405148301849914432937249239899894009635636742044571853564399019499812634152011567661729338475395151624745872590937236713910488630391862832165924192399415970352619200493290312329356364 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_45 : block 2250 655360394451512881683792681996217088332457893921687033428833644534152786594628586452419245653544208898542981776169234414117503652899763312509096709824984568451965006371912524865760542449317160028 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_46 : block 2300 669049596260950050329154746747861877424636273017953362966059411254853823493558932707176935545500293287067271427963060075540216989690605728219055965907996128415833459408219187432571786765181854841 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_47 : block 2350 666769768400539884657605891252178820755563920383210116145946001158563428337073132082759810549258212697601180879349258920844445045195302350729560395338567443283297439426619910074963911996161057943 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_48 : block 2400 691865001966757699597030930957433716910252878253000322069212663819537295747373490561292584125498895229826143545226523953581607105835394071991653050880394732780973121701793338654094529429511693486 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_49 : block 2450 697569932780340190348829552294183404597317179391204432057372496055615909786962253956617647673924948404978377745479942953551209927610534776752822531747578231483418914300972701526424143907178063044 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_50 : block 2500 726087066563067049633242791096184203572960751457297870756085730709983879144763841134166273688340209989325056349200949408814395836972036322967663093075747582263194322458637084161168236003670615264 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_51 : block 2550 739776128933911327499411123065483747878384295726145835850155296334770287812255522941474816731140021889942502253905718617653985818227939561079464278796675863766895949466813464698837575926693192953 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_52 : block 2600 754604757454332843269676954907438025584120137929708651999641762758219124354711476739495949711819287229300997891209316784873463814238460514138477694496786085414414974288321859831698823402238371083 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_53 : block 2650 769435195736095667308766292756230241524162727778154430792447124905295627941290086844242912162342395663827830681151210046185497201470596439063084005316998434768524941578306214151296395492792280361 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_54 : block 2700 781983300154882640062111669587724702618804030484094133346981330549942465678049297259682215851515262112260496752918933927983136661707354520630471756051222505701002026931729162975891779547195532614 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_55 : block 2750 796813599287008225293828606110784862112782025161066282296408104765596548982719468377660166430972442000491467300085014872041764419951525788303428692523813941527808520751905284989178305017753101648 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_56 : block 2800 803659000901388555687768976512735976784682620542720905832819783544395699437104033827225773812589998305376002997806823896546659524544060167309110796883924152135975315480772208472837308912726091119 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_57 : block 2850 823050974809623625237830478990675715777219074512929143572909743853845626707453470025380116012664865988902752781390380777817625218664111698789189904008731426655398704039952253493327020517921564047 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_58 : block 2900 840162007133279145778394838420331216964392460423116816795487346135496151188662373957360388585177553452745280767227075218374349956547122761753247623559890253565267007090787268686368225833254184362 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_59 : block 2950 834460000791021228529643864995594985121008031710621774136527017815234802714259700141246531815402424458835013154864919279778278790334193871703030661088892293679229643143862118587491689535691433411 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_60 : block 3000 868680742318305058022031147160621149746881773006242143842542361885532745390085822684034805038495081991046300031227487794656857227480559172986089126248568838512815582693701249959682949743797528028 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_61 : block 3050 883509440218108198822226003180600520955043750370987180475387445681646043553796812567056042692774570781571703963503753425276373537919383574650009710877194724169415490609308859968757988364061009383 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_62 : block 3100 880089628861123244303604897526992878482966287616138615862644216721073714303220730797567872790645106210092763226643380255739312368529465004788453517522986607117333012922327310985684609868140422670 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_63 : block 3150 908606971461806991047322175316105488921963748294304236735447223042843672551561743069995869085681671850840423018687119133072180121019442673722772661403597099171131057161975747871176318977879369253 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_64 : block 3200 922296382072225394662239672462023147720620610810070054357941638237942336619355921905241095931711071243221881388381447985391514294175484863661697117986735194388275632313388892766095670339577554496 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_65 : block 3250 931422864641802885177382957721111229987773928256836377875867178015931677962939230124317232979253389837996226957677182597009547181368217322471213297415273784160909687267731446782642285084993316437 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_66 : block 3300 950814769221661140730318822754254616789790482122794330008449547929326805212198983683619500938083561880611676549679576131922212230416791851867061248813814985871445295693370354160349280891271243374 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_67 : block 3350 969066620092772857609341291615507404417293650779594634625105906985856580200238564324771792374503659951551680554560261896913785764501704508774875523147294183456272912677101818426609902871850870402 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_68 : block 3400 979332877748852128811320053200001566373270481830010064215689818700643954483978422409338389090208907796032505901311722785912677363499747840240494468206875916052672037670860019457514251663992448671 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_69 : block 3450 996444745293373974532514941032541310159237019087455379514089429305164205268854192248283046772721415017973097348996020902785870100240934787887183517547619115354818442903624954949171697719086196401 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_70 : block 3500 1005571228066909491161439924797268610557361439439227422324280786073449331504606762950975048849391958233876785937501213785935909111584449323647693637858233619900269452516614320957101151898090235606 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_71 : block 3550 1019259942436146061616621899859584331924760067758783665640568680397687717911786230636609643642133519279318539240583041318648903263989611808130147385666000188615203308911582277392850925504174057182 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_72 : block 3600 1038652403835567875421064157248509998310025496876181254469182794328413984303293353724198554122623022217792701175020380370838210834554168679609860020500539257298813795556748182283629153080752236289 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_73 : block 3650 1054621154985215365974061623399422993303906668699531921240954390422381285432266971360461666682779734254798111114077907895637009070635494876106776356075203598667682914441411099133711671716372260636 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_74 : block 3700 1064889361586301278570461240670680770909437927586386360767838087005921259690058547188186549538776514835014168372645467566102600857372889306876827332804495949758462169158051183854327791198681884474 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_75 : block 3750 1078578981099655538638441399473649373235882908506779216314431208752797733525785756626025882689509866469888541260716492393436307305756041432961322480181877132453972741988518237976376904106050742099 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_76 : block 3800 1096830623237784147370971151014054706330902976838991023314506828441639889324410709933235752287214887465753936914943749669394780947077095015290199831081033374263567642360591519171927419568526255971 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_77 : block 3850 1105956966895660734441371117792399405667118792119857125264041898166554057083776129868474304186486259356923850730319249486004747709819857014222912869869636702481112854752186792890088450690951161733 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_78 : block 3900 1117364948362297097470770173166607774405370195243811603208682871395239061547187356521520116040413195231578512035290081498765611977923850557449243919904475534931027286498550625400118499726870128542 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_79 : block 3950 1135616242600795455527599765013500385856439498002870450039149036613756833709246195992985170827121703512117392180083350464354009965199934675980534952578941659746424825790736995239708457235939452855 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_80 : block 4000 1152727483606431355284098690245201141706431736197239100608156273692021588570609406237579746648617447329225674478350490759192916604448259687439182218903761020328528617318789205890710670278462465998 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_81 : block 4050 1168697766269096539009553532035279443819077101096788125079831370396734379426694383389963611997322115843174414965498434278984576202117575595612654690985247752972328755625595377314263630405967882215 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_82 : block 4100 1182386202424009591866493034273834547699296454361752872740882723906304624908667569156544357791741249787382969588198599982787036276539652886816975993964795507381087713789887401105467071218463959033 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_83 : block 4150 1191513450699113942549801387252113917705967175332372643431110319522742223632758096877192548874573035495091466951500756147704463157696722243419554953030773768175515595917575475704186051693755115542 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_84 : block 4200 1210905215891363355582661841136968208379090623609676548844814263766003114269432440591688918104075793648040548039334162603683451303561066816942400080513874193980274751404646086700633048776484202548 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_85 : block 4250 1224594626603758175515225579233390874252456313808971977401397255709921798871547065492749707094571075074593320844486691935054034849959375682012901331339783625849537272091697861040512262473626789963 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_86 : block 4300 1236002468818764286624002225852459912902779133546671066311987922110459762205250771918451358689493976430257762004983730165625350049642388817650049524400912903242848995940881287024685129144132593766 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_87 : block 4350 1250831514890126842470352574582471237414530944620076199714138660292265985798775449757542326363834960792381739604571629246115616849511275431942437664788024378071589570468483175656145883539096610943 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_88 : block 4400 1267942407877161731182358840531589200218484228131184871083819914716325388704313673121943033381966980154745749917395308162406706998403867840471524145795413248217117204884545064869527193086378289302 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_89 : block 4450 1277068681628774033687184000891061252877417296731484869123821403798200629557777801232883184356155558978686720437759470294005705879422599568393287101538196101219119082017968399778841701230983882922 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_90 : block 4500 1294179574547822222446068185331968122069664475406970377173569100519959143611387378763735806466774823141734565735103496975519694751797293300056101123489655860340469251345766164000884722602731874504 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_91 : block 4550 1307868776340272324394702039215518695482966044167830593704524062791254812733092995384270085899423438071009896284237813529178548756942870399562662453732456390628763300576119438384213789644991178974 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_92 : block 4600 1323839755108135565052897308096047300498239172012377389529086795534654055381152207185319110131531206266611922347701053565404686785266185774314945211602047499446030437106738111091594390825022122232 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_93 : block 4650 1329544546687085256019990596746624745480526133760023818620677610583013564335662720217165114272482190048066789145506321758106195160350307570074090316097322553878908290276431534955802192429709437205 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_94 : block 4700 1353499100583548723518498803945448807814850048932981677773872260804362831592935550579122208977477946615820440116198324076375540274671553885566861538550027927005042738773699381463362482307705678111 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_95 : block 4750 1362625861724392095206677426178668037802036791643036883274222665295990183821400423146551333996249646168299213649342510833678061012125486469550344733246395862966165087675060827657516696416037120325 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_96 : block 4800 1382017626797671786009343860252350461019504500404384202877077424854232008757234836402633418131286886485241536842718245740800853350837101377600667726183446530070507214752745858039935344268920203616 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_97 : block 4850 1395706410937188866828957952676219476811680625204756499406694291300130828618969017096003845251691664923317385530756512006073236288056768154384700464692490563407535453572158901124400345512191895917 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_98 : block 4900 1407114879487114596731071240472396316652955681831385069111001603285903305194326422353560702374057501172508556974066587349009300396136720068020655569108683178376306207659337672075639078093753198994 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_99 : block 4950 1424225772661113172824027807603019631518774654751303901100342298043012492869074672776355956651545362478777125448921760706720119020355169022176990440342933231416334414348574209446957884790514395556 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_100 : block 5000 1433351767756486841837700669681773544908347876107286795057220147737120310407114775327756565831282671401175939529673198212306051830499937900822818882843300533123207173219843504668401238323295005112 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_101 : block 5050 1453884839310331846726223687659448535608281209391968590383275596751883023391483989286797622012662869181955678936580843183485686599299235765927804578604847971033810561216976426035388553043400518107 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_102 : block 5100 1466432247572928400060731954030462701244093627154414881475863917484298141641875371883410849127763941954803901403117278352126483304145655960310647993053565094100420448878780058556717384200458447343 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_103 : block 5150 1482403226561748158880413359555529760707120614315292467514853916781343844741534953640682886834128154903572734996132264751375943266375303625053234613785199759386291170852679020990133119980950120973 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_104 : block 5200 1494951678931154631392887467011868327566337074391006566098696357427765078244334842606024191169601431360414453966766377642702753655258970669908556275191382901598076718491520217815117377975066339875 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_105 : block 5250 1507499365408085079660366293445954324260236831502318000743412190967263414749449953110825394494758655671761539655808565639930616906335965792545381274579925810623023186462860315461733212007218784833 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_106 : block 5300 1518907973396603707939632330978063725883144333980306341613049498749728753292242526375087440138540926690471915476428715289057797411179215389763607071060735742106215136771421642245741610496881764954 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_107 : block 5350 1539441323419717426813701310275371056840404398671604206167671500945322683594826484094088816644386253875804612742334390406789749854107344717616369113929312387652553494461673766689516422815795800689 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_108 : block 5400 1550848330073925784442440143257492832970692078413668347833419324287990405849704886501551418114579391403232050560247671462101239833770413845120778839949896801151559044303206537129242537677437250181 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_109 : block 5450 1557694566926176114147069897065534087563453329798650474743221953285311465678766445621208953434237470520981792870233126829087503698731578545572519503754947071141939817522793661539113204223447378595 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_110 : block 5500 1581648981791965844340496842920436387610145733028403985170878205607200462388491674082291143280523796081137525345109326343339360717991985395553634473813691319723492411008076782267643350012197726908 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_111 : block 5550 1591916353019219766609153056458512005702497356124109334377562786185392414788129056399795980498853353007403246234054773229467381879232442642348074046453101011109147024176325732120079789477580171979 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_112 : block 5600 1610167508159044200216281558266636544978116744393710565166001964466947139553116304478866622896808109252040534420791262857097569508887435859247025200048636622433799693972322548222263051308085603054 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_113 : block 5650 1624997389638231577677567503810280008903189443791548688520420178750223621492705971091718871360140693909217963323355330244106733821674743989055696100705613286599708749412775775521064901055011023625 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_114 : block 5700 1638686312723451731411377616092309906526047248028492996495861638107959783005147464724396878887062221466421666016107352568548187482307462144854803894234989911617588732401752118780006556174815324957 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_115 : block 5750 1653515915920334075936625864279609293983940176382920857451953918453304379469378305231523755211074026562169289904244177195845265122807607982383604227220296828983544319942060193636551182735005674297 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_116 : block 5800 1667205326547740598570062735165568161682620376811873229503362893910284528540810417423301137033772415395944101339924737810179970159237242563491666931399334612574741945152149246290274227017726094160 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_117 : block 5850 1663785097469849412187391730837123195720299080021221159760275401848190131221679786062558152158469555551728078543637283441532343662369932265965543918493212534176587538380846831995425714622140623725 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_118 : block 5900 1694582476901921916691102318668722666604674620654998351569295249077553046664904941996387243119642779554390772571979355631204675225332577550376759995344964801452134035776219956237368843845847985025 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_119 : block 5950 1707131764628146325787444934784780805392575183354846133051285513932448335821311112480474048778221054993373571765332008134973563011388519683162432387816854641122257552500030315112405935888586959771 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_120 : block 6000 1711695736979804976340466489733840251338266348923935614323006474358399014978235072352578151545557983076526648270991171841693679157060610566057233028031199819913262612469430852981384125584290180017 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_121 : block 6050 1735650499762225520469292054867952901294194033485959246043123197845207158907136458187972320695345437769463967862218943896978440370601536833116278982763458912831232825270952793710070081405505383377 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_122 : block 6100 1745917871074460485222804127251541236714010713079720319767800981287235706857878496101909886670514076466941204477669375028837460938321295329396946564964012813231423344416372208010131984702722862058 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_123 : block 6150 1760747543701693992649206925852241181428360745252053967985324397846275591744555334889485405424173963769444052197190393906880431128316091297600598964969906015185860779935295427726288271506369457140 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_124 : block 6200 1781280267117952692689130542038211263132801326996269832471995231053185544656316083542501878559054926361455618881285194698785246613978106109269858164439157133342671986879217220565802162202551102490 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_125 : block 6250 1783563088846077934633908532232608804835007992636868811558406883369003808251055015467085971301393650748336688911833528550064398211557868770668790998281186287807701613026160834659234436392776199219 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_126 : block 6300 1808658113679314712132364008704414128300324218934066419030370526279005560904695045970483965838374968350757462601018877388621389449460005108361172948360812956056823057951580747173780609788941954126 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_127 : block 6350 1821206844467006879139056506235225012520326284634207949130850978124827958614909483876814630924414166948971274669582562821133874585684610585430211799637316351391511006880194144727397738843506191463 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_128 : block 6400 1837176779145049357269840190150397469494373816909375581706243845878018850628378878914517688197419358449588783258582848782733011569764962768131917861422574973381191880228015703571579297974365170797 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_129 : block 6450 1848584969463658265686737457196767392766852209467763706555150674592599566957852969320887428132196046170083706044148369110577348245456552587404360745197700085760626548522898945489558753633016867991 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_130 : block 6500 1866836333370453455885196552323137222489072752859673543310358045367401223116657420946183582053428006123854332162767758351548352613405498985318178450695599943865143135358684511258246911726777003174 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_131 : block 6550 1878244036248837888162232289861014304482649489559289716979916508656342038149585324321293765091381434527756549462102677295737956721292123529003403577538807271952117528771274609871267522461979536583 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_132 : block 6600 1891932889937700756525170264131299061928961224574178012512251622606573272138239651815003106995763517183275045493662921303607575727633581869053408667188439638282371793849982396336867299789465464034 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_133 : block 6650 1910184741046748806487548463318144166801943195198780721374405319306460792995214801437467991679429758326282477078941569852649340925968762064333863458934934674098402368469021366559665451795409251576 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_134 : block 6700 1922732288493007592714386818961380174675003849506720097527549652889926423188265840827607379292523384463797887296462072944713810075422471961654442122328403804262440247291348893305788674854459960588 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_135 : block 6750 1928438124093786155055734415952045571062122160697126813568937969137593971301932707797921001447623074275945852940105027660072022756572314561247410485756478337402586480994282150997992814045087100207 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_136 : block 6800 1943267796704024285610815469029020382848909235172115587459740144961906119511923664746782932481175709496622682603739221337358358017334714142929685463586595634236690335355955136603273560969057955144 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_137 : block 6850 1956956858904914776272078238812198662084451477292530259649701414508293773449148311079269149058608017736124385585867554407169492515429555336161400832373505864375964400271359409623088919214746742109 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_138 : block 6900 1979770315733651639109002108997220531456374685922010030883218156910580709661068113061140338842201676053497309525369626648053516149215341233938710356883259039600725331272115681220339229351425699192 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_139 : block 6950 1994600336362497001436215961697238567881986314593425379421063899797840517301157435777818822212395054648170498551823454783384836922050523459594695307775930849248003109095871912310658837590217469331 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_140 : block 7000 2009430148207376231819911717711570371509301196460080903874776239226528375589986330705854874300808106669519412167758591090927809627692330033046050088366135071050413125049599087492304982960348753317 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_141 : block 7050 2020837990473376774347613999156814270768200008503487865230663413510820673325875346606700485020602909857558510831619532807486041911887785841892571333946341594969374488583793058282277573334673141179 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_142 : block 7100 2037948883443409026815017212645486566083220175536756384595906018399607810831833964290359426703002407953941827912625147349824526131888938596025650201476207793970387597385481472797152800209878183390 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_143 : block 7150 2043653674903390031158083462032361325232919499974454528885304132404043315971735824062929444103326952852492160617940848035239267863622632203220990763404060873133833017100507521834825163056883805680 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_144 : block 7200 2063045509729948623835582486480948158171156463054999687005818455293718110794871219932435734988274126461925075492332332222735153225813692131727667198756513237751770563616524257992150700473586904592 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_145 : block 7250 2081297291187706638813472625501997052277610457975928250377311608382738482336814826875070672285489134185689954647526673647139393552384890610031588478228623232979118317776749977037603927507433942555 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_146 : block 7300 2093845604390461821813601840867862355023145116903037903335210981948087916556819566713130483246880598415619328914120371979786488273811391876503438549105720358080463168713297155190734107024621563456 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_147 : block 7350 2099550395765459710180436740981305036525807735830079046244435889467736324923412443911160743558890675314804754439531160656824641122193832785757633542520915314764576745172698415386440552636536663641 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_148 : block 7400 2121223868621749125095034224227239533989005088497520849891108025236378525865730213558817422852598410188561268713049599699803264317168580966564891764974110094257436849730102299543263788493682912884 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_149 : block 7450 2110959073609261683104150312887687298515078363928417239715657457237696040525447667014044946014642432646491429118078008645189082332981777796904641047276305317933469620173882512540544563598813163149 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_150 : block 7500 2148601854417749131977279469958219272054938078968296167237989285589017488585667976928631608639677791148474642215425075843793008300469814042142237343899977734263275922328025927302226053213776293537 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_151 : block 7550 2166853357491193534650314615676145067076937335935781545350292271690804671780984528995727634431075921062420291659671222891415817397821216271843623272624384451418507077847572370857899718240800075455 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_152 : block 7600 2172558148917183781704328689336850239127011619953073633615482744126390895843125721238774347686231839669558121028859520019139832352215030094481362148233111967737465250906937017027749524814803152600 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_153 : block 7650 2195372092608261790764375922794194126005475161455754316434829462854823716531845240370861767554173563205828885716500686577013662914172289556394947514116389374642939165440399575997489570520938458865 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_154 : block 7700 2203358243611680467468284946358531565482272462592538817374573631767547705316494716819523301818027320444740501799888604630450385424301211740635928140845802137087162293107851555703179179332594527995 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_155 : block 7750 2223890340353096426284993999633226791472782607130894518610941517752413561225721343419787033734737971019024793008351500788907171452329376703599514777771134423510267058569970226442130682706714160931 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_156 : block 7800 2235298670025306822124013516284838657769024135227189749107837296285838772795857051332746078468696881111467895282428310000279804606959108300436899096498333082279933034153726934768757848906211422007 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_157 : block 7850 2246706512189323683642906250701965012788299628788289709343663137920120469831436059766229273085917437952890363454606524180421145376047280741179410507068391277979290855628407485784540203368258793296 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_158 : block 7900 2262676794987959155390824103878028573406455145380828371890790980280260329764505769787307768494608302752593924616979528266002839061162701220052892920369413664241749685555195237914221492181280845666 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_159 : block 7950 2276365996729413785249131454021154699124136716782999594460941474823316058742776056601350027891564626186203649895648603651842027491989492670153340996676772534091076844544225832372902255258164555653 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_160 : block 8000 2294617360636214160822268147066130081993890986272722908611084077450356973159925909221727781088717307940138837259369315838733645637333938829902140580890270482987621756184597998222749731601033424800 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_161 : block 8050 2303743634353840891159653346914464247483763684476862082745695274384210742307615039282913496315226529525213556017674337884458086812504624919704707187003583262253869964783467947463218918517380689842 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_162 : block 8100 2323135886901321282969432793703327943143169948518354330803540083706526970102570537560185744654128119359124917875837636326194647046014787234383806617568879369334403532636065457554672971671152390096 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_163 : block 8150 2334543937781318608792364349106262811457004766704676539857524904874571847282347268356551551009170425102542501238281536573044897979238113884804055615335511533836950985105213235943320608211839168474 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_164 : block 8200 2350513663845362230896311323012407273321249833293396279964653539196228143646626293742567088322213809477278152430564257281539271708474157322832864778076958661297164316060996407403032966582496866306 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_165 : block 8250 2357359483010690861498983738970911185881294922898158580477536869781154299759413838123840595463800415384075706010416563366663536776649910040634375758588085968687855648139434766431311598316438056987 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_166 : block 8300 2373329905162939230823695600236124756553018109452087294229588117964415806865284116528458580021115442366734948815539001377787464498213435259856227363550766632564501472842873899839707259434416009261 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_167 : block 8350 2389300327162217787258373646571485855329193110259564580905995895279656948862119832623441550305150251503893593781795136689762613660412797223312127152470946854434837560533709898734889620786616332362 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_168 : block 8400 2402989041276510196678982625939774469115631514723426016217444406414982050090724375834451369587899045570166620419341747792695844197379604742246375460705647821912315956705149166930262580068902203487 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_169 : block 8450 2423521486410452458946511379640069207351643888558450092431313771570042985176999016059145758165301940630086153632914241889520771864857723962605278810749503950445532383959031616833492490024163225720 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_170 : block 8500 2436070217317124717920120679623931428296258630669597377614817866248340625619913244848842494014399076232380777629920417998060214185302517045802706412336867250631525193046971180390716536477537366165 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_171 : block 8550 2452040360881110790554664142710164316196054730356575133183508761748038399217134795019924246274700485906172955499816776725346885611033476311698309076570275216503474920304322434389195851951771054249 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_172 : block 8600 2465728936100698713820496341740607745935370017239169729450870222241709417444146575641452973629358027503190993494436655988238945690667079128807430429894529825056484579003777092611670939808376107203 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_173 : block 8650 2474856393261758065110067721281680436256354349140217208103955915847885291248478476876941727232502982861300790659263769488769348392292231040282622827102264003020439002051234382677149687881666212054 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_174 : block 8700 2494248645928200920790304358971787901681366513690685030119274003963564866992316710371733698498399930202583982404752051058916882046633151831209694692480165698782812993607033466537146687446088200442 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_175 : block 8750 2507936872993212355561870973433500289999655967020237146547285230462572836706193290455543313743154929334892805463960576504614965151293516958054797017590872293280797363310416662284481881412793921813 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_176 : block 8800 2521626631231315242354663110181270894212599809330743382406760813099626001185624174220089778585356457392372597115579809416704863106073651305487452405605778306582098134823484027423540218825468571945 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_177 : block 8850 2536455399241317873271666406581897494759351512625061786380668423257081882369190805771599787408380394902899618387053306326680760893076076881589397273586666327167897568705655914192438308357131514176 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_178 : block 8900 2549004756686860520818865111663862226107879635229117448763022591115343481207281972518371602227606553294901655469978500086787587622925558156632476484417394729715673526911387008905729565248170226006 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_179 : block 8950 2562693679925053604898102382255280283116495146089286788142576680517736282559776763123407497296619732021624082844668118453588583858645206109483427166571815739884600003419277608700722528509011882361 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_180 : block 9000 2578664241226953737094229296896884964660282616524133627351430926992084480513706710914101496053383649625351335581688387377895588652598122967800295963350025986745724099986746382423667358680067289487 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_181 : block 9050 2588930498509123271508138681259405049069288194779665717547677621397962479762546848654228468911471713291675049369800501130852498837750969417327227867963793049766191991340252716856888968559816077741 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_182 : block 9100 2608322959942550365906216931654786974303487973004456217421263986509570184607370135996848476930984297367151035186776011027780373214640496431616298906713365149833086278789275545215370576504613794246 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_183 : block 9150 2623153119925010704619946000105162276368242333045283055342586599532981126101782072882436216397344942504501547072220364340035290167870359814151384697797334980709186179121377480419767269590296097247 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_184 : block 9200 2623154373206742700967019164901806639939913316777405010606789169818236524624239212240377157105215136946932382394588722512426004610819987378736032079638303083216104517920244546800506619590843658732 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_185 : block 9250 2651671715824427010970357645486060422030645623300100102417713684538320030355467012831933886904669596155893706334993779697690627716929618996676025943024334741759756719118432466654820934066026689034 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_186 : block 9300 2657376646485045912852240294416758379897830179410284260402510689824327567889624514881588587613707318153946646331741138589988973250576955089735926714867331272495859938360465223117204986608228823585 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_187 : block 9350 2680190729359766439286902469694430943087142828598028055406851608798704388850093027492654430354917971542279457398182055734520604480767698987197739289580413235771214589651681273624667626596129567297 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_188 : block 9400 2693879513482298514490943626782883571282200497497800444633185904680154528467618457720342306634034014086368221817845756559542389751921095164624393199339324071610539854803594259842839334370635625052 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_189 : block 9450 2704146884505589226790135666465077512349900923332495774374239822682968602063042868370400491110775200691665607603229524111149051073508139950467763628494575446378095007188874200845624838665150575219 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_190 : block 9500 2722398178897054289146081968086682509990599078774665608389884354930809017738747440103509447845212672014083490640049119307569837784840128190605781536480389061649882465261373472425517663682848436858 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_191 : block 9550 2728103179073011612836257615168887229522399530380660227957455638867682228393487893890994606784186337094171146941439859743015575341517190077360762724304030616471017478494846118968797105204325757603 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_192 : block 9600 2749776025424425549780680692786659639717406606882132070835122590743098123546572636611363768412384046929638582430540015877138327511611363041198903117148787488664809774494722275656040310091927761595 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_193 : block 9650 2765746934914903298003411694910725478714747954465235504675307043696962648240989066500495027874023633359558517414324213783835201020652924721825504956463532444526583841463979774500818418803636941505 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_194 : block 9700 2778295108747048124199418903116924524406787108462923238966758211763166444568330711470011391532924928509757306736357316471074960205725477506273608260743783688557487718495145115164361851060109390578 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_195 : block 9750 2784000039135724376545278342154454119126411702542834481451204091607885036280541688880084394285003182505289267332683865089548054696576381662233721626308291992327174205029616026852777915778880074507 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_196 : block 9800 2802251333527185288372451348965017606547989248551275241605807585606612712066262153887660854121323236489548027618048981285249405551305307755694622754175801528202368620732012950556153360666469774104 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_197 : block 9850 2798831452688855778178803769672670215770560398579946744601547522960849886993270790531752711648089640903237662965837552946259522179363146966872390796890728313069338437290247355070750161741164098365 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_198 : block 9900 2835332509465827541798709438878494846155114669756068117931796312441899153056055542510784049462689996515176573288917855705854709141133301486121614029299012818279897661518034357563677285583539385172 := by
  unfold block
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem block_199 : block 9950 2850161485936868557074605801760335828888436090902751399559659178671285993867389917538624822387101701738580388036541257314933676051425588010437260767179403815504449412173563099361626179185265947503 := by
  unfold block
  decide +kernel

private def packed : ℕ → ℕ
  | 0 => 11978077632395735544101634543689681965521683901570289090987288352720156826961879598064655500152255063966981287843153690663707699950455094311021497632683231473888674030708312485485510437275443200
  | 1 => 24525903394945119783192309652793568392568155492503273570310221492499840473858823403529440675381267791673747360999875522393876552299763212320034893156795897788153105441160320450233186759632691225
  | 2 => 40496673548803274062666473304283751983797302326495253119485039031643157015027360498453127262058432527500163731366861614784835211459308152365798050322608489259300879802280388550776256519521820722
  | 3 => 55326485410678919963232471782735262685084364745284263293665240702799744068066417341526689869217010988051776320565258307687944711059962551319602223175116257952709790069497395359144682464419045441
  | 4 => 70156018854264722613810124588039938487304876205049034237826699408064800555559791214064907458063713344277265254901068232222827544180565158446149847510985532234223627748736827240501165821757448292
  | 5 => 84985830631152065896857284948473962200935493040441753635112502726248045240064111774812026765439250597685953470109366416757365613391443767610449641728913603873783874706207616823715326122959806587
  | 6 => 96393672778174585390409879019713803629634678272597998020872068697025504663132606881589619150935552152837958092813065971610543360743156536376167925880565857153924583694404311216882338070220923026
  | 7 => 112363955610802889691666139624551052259292450355527369501134129050580543529960669011522476555958041711285284957040713430112632121544413534207547670131296827826860068398822940448184920176021856429
  | 8 => 120349967464568769943969132468659514128300892450386379876839483307574917112614027226250711396707092444894440641966555748784257809911044623534031432456102845630361896817403197390781820107429994689
  | 9 => 142023161783598620138136812496169415479125099840508764259374625274740131594004657132638738544469884567064720996204118342517946861444847775687897014501369374927577202338602295598146689485376266465
  | 10 => 155711736833214083885582449835698400167005547802055908488712853224074403237877594484629312693614369196524382796730433737292541651157548623340452508326185209581274056511317390052805093197080273134
  | 11 => 170541757700007195782420274203780798847457789137497074093190214392709814582415836392079700391125727631323660174218893511508543644914515918893950958506677237795916730041309751470127229643977138449
  | 12 => 178528047836094705766766688076302474290669961822792815080121244390532587956413547181973217681580589504562068838418821748938238429009727549984706317669593677563918464778214215308816356956354978077
  | 13 => 199060771235351805928084164621395905914765926227055203614176626016182095455146605277249493600035517210610045123757080402632979228225823014390640972026148132867361830775410375968139245035868168508
  | 14 => 212749694575523385134657922228731104906191442478160570027957628213173872188644204086086000578638803959441129653290474518648090227806118355679415134221526864846082375107771694360901289609244926298
  | 15 => 227579506369411292943580559599430563162719862635790274856384328341860841592944259116935819321053125221419310364970798562973061301239913737972515939414514042920826050580807633807121595355573887351
  | 16 => 241268220874607778898480444024676035799364222483698146040152761106019867136924925497197241844357006553947657377930164578115149306885362809699668300303645265241474847069632157627997938726391095691
  | 17 => 252676271873594543988671815402168293310038200000326897031349310694217617596356126908556407932573889597522656933873501686031099290445359818299332156294686407659906957021480563407430417487949504932
  | 18 => 269787304146245258055087598281831878607295345187600406210925406812696042966807046985029650220027938291561883727453872013608506366243130148945629237658947987355627509270971557661847729670469444034
  | 19 => 281194519754402579161927788262777741720426379747730654587162453440060876279276531034732184001405010266896600436016211169140647644864674156306607680567636334641238110145913471134625233383487889883
  | 20 => 297165289823281766220863222201271533717728888927629854821277101201337197340388236637844439390346342824394975502300136842092503748151198309207053231681537493122643772070404645474030679713482858996
  | 21 => 308573271255929446972369023895687969514385852140880986243236276152196654079102230270456613498798558761549958415003321687110236753394394616486842563971775065553574265470219943102696167888264356365
  | 22 => 325683537670096972639698471056075656743248192181357611531775982134829739668111140479678179360198678069140089672754860562283203238900759389988637653284546681109618893569680944398131327235558498852
  | 23 => 338232616561379486888315189082431435403106316008920414822302997942816925604435844865472825700147300878195592350794971736173417840029805987833902198904922849788448183205955536771202898638146101823
  | 24 => 348499570169702559270485123451965623327980999691394556375662726164575866196634772407679054572140996936338448819984033823277725891603250365684823677353637976398854913299437343894469636155926815318
  | 25 => 366751351678439443464412386015480045091736854661552540198246787543614923943776670669981373171002808410283966987840420102328607588086187998615046694253049978955372027341070932845852200830692516465
  | 26 => 375877973669620682037657778072993150180503879418177069800012396766030288782847172168928484092963337148610099104069009816837779475379094202539321961888005972003899576365481141306163681135663194758
  | 27 => 398691430056449696965668326998012532988955334547992975110253388596233560635409765494253428710849449866543909589044514647029682324248676111652913884378009280175809829158067268829239883460909458063
  | 28 => 411240021626516884540620076918643570174696814724405266588640868954392743402416391410116999914352605403847437779424809967928848459576763168788726774154658607485955811205153277524469539519562457776
  | 29 => 427210652477754498411159560409583840946365647347001757383225052008432893723918544872024728813997865862667395704908862000988704580101594483581570255054828711956059963780741890150037138464675701454
  | 30 => 439758617372966489124701935973070289917347624689633966670334040738523770566057886146473392145373725428130414560300897913734823787951878690653714740182143819966492205082569388814409559342780867310
  | 31 => 454588777508386270231850309586866791327427276432577154839433850004289197547209095674336555300964635702233515211955417634623503109593802941978989256226654716781584493983460580315105996869164098309
  | 32 => 461433900483528538751893846556139084216842387442641208788932674006225241230409934594819076744176048905823492407422369251167168855420461471530011657065304471380174083729284754518030369816842527511
  | 33 => 483107234156175435785266359541108169236129832107363746813316121513740437260449656081164906104871022234290354843172006855242996094198585500368081015716355401447586113277542549930946680422652126000
  | 34 => 489952914239826554162753747541922518560901647796348401558680493314084466154709962661657805253223225907211462047136815969084820674275540486719280519281934497073241627073590078357390094077111296850
  | 35 => 509344749049402224340376782126635231391292967850023387859257278807907566832707467614392860108035528544634157477966964494785754392866272851789871478853974795278899261554100291938613601069680845671
  | 36 => 525314474705524600483721867873801295572849439085980577825137334935391420619470484196341670114806922091896880439429455328636278491340700567778684151393183592058479661429244550997548969711866143615
  | 37 => 541285593081958389730788718761913719206017797680163622424089177319321134562689757488512687618325412478524922888159043758367494076323650064813213132086046367709285283296041209490155800537565537172
  | 38 => 551552825108560931573993872473167870740999387660814177986804190441897772066243754713505985794115331610707676058926950639681865223140638361388215442280965383403701263384342383485229299438326145974
  | 39 => 565241609197077354421607415007272325617314627572019174474540344590030820872974995348331819016565200637925930360007549916574808264843140221725286707296953512824244588519983182577958051708931728328
  | 40 => 577790200767156989530293217277185373281052643307388378908844366400738227868063765828747991184234833935842459160009627293183052022983983141732385521900176352790664776707046672144749478593934697448
  | 41 => 591479263103992877705576669342222500898928232625921205292162414260535806073192681845275541065383589324058505005264581537716058546986811223832887708431114730649317794979095599249498993834539803649
  | 42 => 612011986639234791979716023925211436054157933902396695889580838853384916456572985762167811273359139781747754031356290728796977802091498797603194330515711004610186222948760530919971140840506631192
  | 43 => 623419968020902562337235682597522597828786565312008130266412687248798979998379319993138709343497665290830291216310980119729545090456315504169706121278489838335423696211958344321186079840202384435
  | 44 => 626843400022405148301849914432937249239899894009635636742044571853564399019499812634152011567661729338475395151624745872590937236713910488630391862832165924192399415970352619200493290312329356364
  | 45 => 655360394451512881683792681996217088332457893921687033428833644534152786594628586452419245653544208898542981776169234414117503652899763312509096709824984568451965006371912524865760542449317160028
  | 46 => 669049596260950050329154746747861877424636273017953362966059411254853823493558932707176935545500293287067271427963060075540216989690605728219055965907996128415833459408219187432571786765181854841
  | 47 => 666769768400539884657605891252178820755563920383210116145946001158563428337073132082759810549258212697601180879349258920844445045195302350729560395338567443283297439426619910074963911996161057943
  | 48 => 691865001966757699597030930957433716910252878253000322069212663819537295747373490561292584125498895229826143545226523953581607105835394071991653050880394732780973121701793338654094529429511693486
  | 49 => 697569932780340190348829552294183404597317179391204432057372496055615909786962253956617647673924948404978377745479942953551209927610534776752822531747578231483418914300972701526424143907178063044
  | 50 => 726087066563067049633242791096184203572960751457297870756085730709983879144763841134166273688340209989325056349200949408814395836972036322967663093075747582263194322458637084161168236003670615264
  | 51 => 739776128933911327499411123065483747878384295726145835850155296334770287812255522941474816731140021889942502253905718617653985818227939561079464278796675863766895949466813464698837575926693192953
  | 52 => 754604757454332843269676954907438025584120137929708651999641762758219124354711476739495949711819287229300997891209316784873463814238460514138477694496786085414414974288321859831698823402238371083
  | 53 => 769435195736095667308766292756230241524162727778154430792447124905295627941290086844242912162342395663827830681151210046185497201470596439063084005316998434768524941578306214151296395492792280361
  | 54 => 781983300154882640062111669587724702618804030484094133346981330549942465678049297259682215851515262112260496752918933927983136661707354520630471756051222505701002026931729162975891779547195532614
  | 55 => 796813599287008225293828606110784862112782025161066282296408104765596548982719468377660166430972442000491467300085014872041764419951525788303428692523813941527808520751905284989178305017753101648
  | 56 => 803659000901388555687768976512735976784682620542720905832819783544395699437104033827225773812589998305376002997806823896546659524544060167309110796883924152135975315480772208472837308912726091119
  | 57 => 823050974809623625237830478990675715777219074512929143572909743853845626707453470025380116012664865988902752781390380777817625218664111698789189904008731426655398704039952253493327020517921564047
  | 58 => 840162007133279145778394838420331216964392460423116816795487346135496151188662373957360388585177553452745280767227075218374349956547122761753247623559890253565267007090787268686368225833254184362
  | 59 => 834460000791021228529643864995594985121008031710621774136527017815234802714259700141246531815402424458835013154864919279778278790334193871703030661088892293679229643143862118587491689535691433411
  | 60 => 868680742318305058022031147160621149746881773006242143842542361885532745390085822684034805038495081991046300031227487794656857227480559172986089126248568838512815582693701249959682949743797528028
  | 61 => 883509440218108198822226003180600520955043750370987180475387445681646043553796812567056042692774570781571703963503753425276373537919383574650009710877194724169415490609308859968757988364061009383
  | 62 => 880089628861123244303604897526992878482966287616138615862644216721073714303220730797567872790645106210092763226643380255739312368529465004788453517522986607117333012922327310985684609868140422670
  | 63 => 908606971461806991047322175316105488921963748294304236735447223042843672551561743069995869085681671850840423018687119133072180121019442673722772661403597099171131057161975747871176318977879369253
  | 64 => 922296382072225394662239672462023147720620610810070054357941638237942336619355921905241095931711071243221881388381447985391514294175484863661697117986735194388275632313388892766095670339577554496
  | 65 => 931422864641802885177382957721111229987773928256836377875867178015931677962939230124317232979253389837996226957677182597009547181368217322471213297415273784160909687267731446782642285084993316437
  | 66 => 950814769221661140730318822754254616789790482122794330008449547929326805212198983683619500938083561880611676549679576131922212230416791851867061248813814985871445295693370354160349280891271243374
  | 67 => 969066620092772857609341291615507404417293650779594634625105906985856580200238564324771792374503659951551680554560261896913785764501704508774875523147294183456272912677101818426609902871850870402
  | 68 => 979332877748852128811320053200001566373270481830010064215689818700643954483978422409338389090208907796032505901311722785912677363499747840240494468206875916052672037670860019457514251663992448671
  | 69 => 996444745293373974532514941032541310159237019087455379514089429305164205268854192248283046772721415017973097348996020902785870100240934787887183517547619115354818442903624954949171697719086196401
  | 70 => 1005571228066909491161439924797268610557361439439227422324280786073449331504606762950975048849391958233876785937501213785935909111584449323647693637858233619900269452516614320957101151898090235606
  | 71 => 1019259942436146061616621899859584331924760067758783665640568680397687717911786230636609643642133519279318539240583041318648903263989611808130147385666000188615203308911582277392850925504174057182
  | 72 => 1038652403835567875421064157248509998310025496876181254469182794328413984303293353724198554122623022217792701175020380370838210834554168679609860020500539257298813795556748182283629153080752236289
  | 73 => 1054621154985215365974061623399422993303906668699531921240954390422381285432266971360461666682779734254798111114077907895637009070635494876106776356075203598667682914441411099133711671716372260636
  | 74 => 1064889361586301278570461240670680770909437927586386360767838087005921259690058547188186549538776514835014168372645467566102600857372889306876827332804495949758462169158051183854327791198681884474
  | 75 => 1078578981099655538638441399473649373235882908506779216314431208752797733525785756626025882689509866469888541260716492393436307305756041432961322480181877132453972741988518237976376904106050742099
  | 76 => 1096830623237784147370971151014054706330902976838991023314506828441639889324410709933235752287214887465753936914943749669394780947077095015290199831081033374263567642360591519171927419568526255971
  | 77 => 1105956966895660734441371117792399405667118792119857125264041898166554057083776129868474304186486259356923850730319249486004747709819857014222912869869636702481112854752186792890088450690951161733
  | 78 => 1117364948362297097470770173166607774405370195243811603208682871395239061547187356521520116040413195231578512035290081498765611977923850557449243919904475534931027286498550625400118499726870128542
  | 79 => 1135616242600795455527599765013500385856439498002870450039149036613756833709246195992985170827121703512117392180083350464354009965199934675980534952578941659746424825790736995239708457235939452855
  | 80 => 1152727483606431355284098690245201141706431736197239100608156273692021588570609406237579746648617447329225674478350490759192916604448259687439182218903761020328528617318789205890710670278462465998
  | 81 => 1168697766269096539009553532035279443819077101096788125079831370396734379426694383389963611997322115843174414965498434278984576202117575595612654690985247752972328755625595377314263630405967882215
  | 82 => 1182386202424009591866493034273834547699296454361752872740882723906304624908667569156544357791741249787382969588198599982787036276539652886816975993964795507381087713789887401105467071218463959033
  | 83 => 1191513450699113942549801387252113917705967175332372643431110319522742223632758096877192548874573035495091466951500756147704463157696722243419554953030773768175515595917575475704186051693755115542
  | 84 => 1210905215891363355582661841136968208379090623609676548844814263766003114269432440591688918104075793648040548039334162603683451303561066816942400080513874193980274751404646086700633048776484202548
  | 85 => 1224594626603758175515225579233390874252456313808971977401397255709921798871547065492749707094571075074593320844486691935054034849959375682012901331339783625849537272091697861040512262473626789963
  | 86 => 1236002468818764286624002225852459912902779133546671066311987922110459762205250771918451358689493976430257762004983730165625350049642388817650049524400912903242848995940881287024685129144132593766
  | 87 => 1250831514890126842470352574582471237414530944620076199714138660292265985798775449757542326363834960792381739604571629246115616849511275431942437664788024378071589570468483175656145883539096610943
  | 88 => 1267942407877161731182358840531589200218484228131184871083819914716325388704313673121943033381966980154745749917395308162406706998403867840471524145795413248217117204884545064869527193086378289302
  | 89 => 1277068681628774033687184000891061252877417296731484869123821403798200629557777801232883184356155558978686720437759470294005705879422599568393287101538196101219119082017968399778841701230983882922
  | 90 => 1294179574547822222446068185331968122069664475406970377173569100519959143611387378763735806466774823141734565735103496975519694751797293300056101123489655860340469251345766164000884722602731874504
  | 91 => 1307868776340272324394702039215518695482966044167830593704524062791254812733092995384270085899423438071009896284237813529178548756942870399562662453732456390628763300576119438384213789644991178974
  | 92 => 1323839755108135565052897308096047300498239172012377389529086795534654055381152207185319110131531206266611922347701053565404686785266185774314945211602047499446030437106738111091594390825022122232
  | 93 => 1329544546687085256019990596746624745480526133760023818620677610583013564335662720217165114272482190048066789145506321758106195160350307570074090316097322553878908290276431534955802192429709437205
  | 94 => 1353499100583548723518498803945448807814850048932981677773872260804362831592935550579122208977477946615820440116198324076375540274671553885566861538550027927005042738773699381463362482307705678111
  | 95 => 1362625861724392095206677426178668037802036791643036883274222665295990183821400423146551333996249646168299213649342510833678061012125486469550344733246395862966165087675060827657516696416037120325
  | 96 => 1382017626797671786009343860252350461019504500404384202877077424854232008757234836402633418131286886485241536842718245740800853350837101377600667726183446530070507214752745858039935344268920203616
  | 97 => 1395706410937188866828957952676219476811680625204756499406694291300130828618969017096003845251691664923317385530756512006073236288056768154384700464692490563407535453572158901124400345512191895917
  | 98 => 1407114879487114596731071240472396316652955681831385069111001603285903305194326422353560702374057501172508556974066587349009300396136720068020655569108683178376306207659337672075639078093753198994
  | 99 => 1424225772661113172824027807603019631518774654751303901100342298043012492869074672776355956651545362478777125448921760706720119020355169022176990440342933231416334414348574209446957884790514395556
  | 100 => 1433351767756486841837700669681773544908347876107286795057220147737120310407114775327756565831282671401175939529673198212306051830499937900822818882843300533123207173219843504668401238323295005112
  | 101 => 1453884839310331846726223687659448535608281209391968590383275596751883023391483989286797622012662869181955678936580843183485686599299235765927804578604847971033810561216976426035388553043400518107
  | 102 => 1466432247572928400060731954030462701244093627154414881475863917484298141641875371883410849127763941954803901403117278352126483304145655960310647993053565094100420448878780058556717384200458447343
  | 103 => 1482403226561748158880413359555529760707120614315292467514853916781343844741534953640682886834128154903572734996132264751375943266375303625053234613785199759386291170852679020990133119980950120973
  | 104 => 1494951678931154631392887467011868327566337074391006566098696357427765078244334842606024191169601431360414453966766377642702753655258970669908556275191382901598076718491520217815117377975066339875
  | 105 => 1507499365408085079660366293445954324260236831502318000743412190967263414749449953110825394494758655671761539655808565639930616906335965792545381274579925810623023186462860315461733212007218784833
  | 106 => 1518907973396603707939632330978063725883144333980306341613049498749728753292242526375087440138540926690471915476428715289057797411179215389763607071060735742106215136771421642245741610496881764954
  | 107 => 1539441323419717426813701310275371056840404398671604206167671500945322683594826484094088816644386253875804612742334390406789749854107344717616369113929312387652553494461673766689516422815795800689
  | 108 => 1550848330073925784442440143257492832970692078413668347833419324287990405849704886501551418114579391403232050560247671462101239833770413845120778839949896801151559044303206537129242537677437250181
  | 109 => 1557694566926176114147069897065534087563453329798650474743221953285311465678766445621208953434237470520981792870233126829087503698731578545572519503754947071141939817522793661539113204223447378595
  | 110 => 1581648981791965844340496842920436387610145733028403985170878205607200462388491674082291143280523796081137525345109326343339360717991985395553634473813691319723492411008076782267643350012197726908
  | 111 => 1591916353019219766609153056458512005702497356124109334377562786185392414788129056399795980498853353007403246234054773229467381879232442642348074046453101011109147024176325732120079789477580171979
  | 112 => 1610167508159044200216281558266636544978116744393710565166001964466947139553116304478866622896808109252040534420791262857097569508887435859247025200048636622433799693972322548222263051308085603054
  | 113 => 1624997389638231577677567503810280008903189443791548688520420178750223621492705971091718871360140693909217963323355330244106733821674743989055696100705613286599708749412775775521064901055011023625
  | 114 => 1638686312723451731411377616092309906526047248028492996495861638107959783005147464724396878887062221466421666016107352568548187482307462144854803894234989911617588732401752118780006556174815324957
  | 115 => 1653515915920334075936625864279609293983940176382920857451953918453304379469378305231523755211074026562169289904244177195845265122807607982383604227220296828983544319942060193636551182735005674297
  | 116 => 1667205326547740598570062735165568161682620376811873229503362893910284528540810417423301137033772415395944101339924737810179970159237242563491666931399334612574741945152149246290274227017726094160
  | 117 => 1663785097469849412187391730837123195720299080021221159760275401848190131221679786062558152158469555551728078543637283441532343662369932265965543918493212534176587538380846831995425714622140623725
  | 118 => 1694582476901921916691102318668722666604674620654998351569295249077553046664904941996387243119642779554390772571979355631204675225332577550376759995344964801452134035776219956237368843845847985025
  | 119 => 1707131764628146325787444934784780805392575183354846133051285513932448335821311112480474048778221054993373571765332008134973563011388519683162432387816854641122257552500030315112405935888586959771
  | 120 => 1711695736979804976340466489733840251338266348923935614323006474358399014978235072352578151545557983076526648270991171841693679157060610566057233028031199819913262612469430852981384125584290180017
  | 121 => 1735650499762225520469292054867952901294194033485959246043123197845207158907136458187972320695345437769463967862218943896978440370601536833116278982763458912831232825270952793710070081405505383377
  | 122 => 1745917871074460485222804127251541236714010713079720319767800981287235706857878496101909886670514076466941204477669375028837460938321295329396946564964012813231423344416372208010131984702722862058
  | 123 => 1760747543701693992649206925852241181428360745252053967985324397846275591744555334889485405424173963769444052197190393906880431128316091297600598964969906015185860779935295427726288271506369457140
  | 124 => 1781280267117952692689130542038211263132801326996269832471995231053185544656316083542501878559054926361455618881285194698785246613978106109269858164439157133342671986879217220565802162202551102490
  | 125 => 1783563088846077934633908532232608804835007992636868811558406883369003808251055015467085971301393650748336688911833528550064398211557868770668790998281186287807701613026160834659234436392776199219
  | 126 => 1808658113679314712132364008704414128300324218934066419030370526279005560904695045970483965838374968350757462601018877388621389449460005108361172948360812956056823057951580747173780609788941954126
  | 127 => 1821206844467006879139056506235225012520326284634207949130850978124827958614909483876814630924414166948971274669582562821133874585684610585430211799637316351391511006880194144727397738843506191463
  | 128 => 1837176779145049357269840190150397469494373816909375581706243845878018850628378878914517688197419358449588783258582848782733011569764962768131917861422574973381191880228015703571579297974365170797
  | 129 => 1848584969463658265686737457196767392766852209467763706555150674592599566957852969320887428132196046170083706044148369110577348245456552587404360745197700085760626548522898945489558753633016867991
  | 130 => 1866836333370453455885196552323137222489072752859673543310358045367401223116657420946183582053428006123854332162767758351548352613405498985318178450695599943865143135358684511258246911726777003174
  | 131 => 1878244036248837888162232289861014304482649489559289716979916508656342038149585324321293765091381434527756549462102677295737956721292123529003403577538807271952117528771274609871267522461979536583
  | 132 => 1891932889937700756525170264131299061928961224574178012512251622606573272138239651815003106995763517183275045493662921303607575727633581869053408667188439638282371793849982396336867299789465464034
  | 133 => 1910184741046748806487548463318144166801943195198780721374405319306460792995214801437467991679429758326282477078941569852649340925968762064333863458934934674098402368469021366559665451795409251576
  | 134 => 1922732288493007592714386818961380174675003849506720097527549652889926423188265840827607379292523384463797887296462072944713810075422471961654442122328403804262440247291348893305788674854459960588
  | 135 => 1928438124093786155055734415952045571062122160697126813568937969137593971301932707797921001447623074275945852940105027660072022756572314561247410485756478337402586480994282150997992814045087100207
  | 136 => 1943267796704024285610815469029020382848909235172115587459740144961906119511923664746782932481175709496622682603739221337358358017334714142929685463586595634236690335355955136603273560969057955144
  | 137 => 1956956858904914776272078238812198662084451477292530259649701414508293773449148311079269149058608017736124385585867554407169492515429555336161400832373505864375964400271359409623088919214746742109
  | 138 => 1979770315733651639109002108997220531456374685922010030883218156910580709661068113061140338842201676053497309525369626648053516149215341233938710356883259039600725331272115681220339229351425699192
  | 139 => 1994600336362497001436215961697238567881986314593425379421063899797840517301157435777818822212395054648170498551823454783384836922050523459594695307775930849248003109095871912310658837590217469331
  | 140 => 2009430148207376231819911717711570371509301196460080903874776239226528375589986330705854874300808106669519412167758591090927809627692330033046050088366135071050413125049599087492304982960348753317
  | 141 => 2020837990473376774347613999156814270768200008503487865230663413510820673325875346606700485020602909857558510831619532807486041911887785841892571333946341594969374488583793058282277573334673141179
  | 142 => 2037948883443409026815017212645486566083220175536756384595906018399607810831833964290359426703002407953941827912625147349824526131888938596025650201476207793970387597385481472797152800209878183390
  | 143 => 2043653674903390031158083462032361325232919499974454528885304132404043315971735824062929444103326952852492160617940848035239267863622632203220990763404060873133833017100507521834825163056883805680
  | 144 => 2063045509729948623835582486480948158171156463054999687005818455293718110794871219932435734988274126461925075492332332222735153225813692131727667198756513237751770563616524257992150700473586904592
  | 145 => 2081297291187706638813472625501997052277610457975928250377311608382738482336814826875070672285489134185689954647526673647139393552384890610031588478228623232979118317776749977037603927507433942555
  | 146 => 2093845604390461821813601840867862355023145116903037903335210981948087916556819566713130483246880598415619328914120371979786488273811391876503438549105720358080463168713297155190734107024621563456
  | 147 => 2099550395765459710180436740981305036525807735830079046244435889467736324923412443911160743558890675314804754439531160656824641122193832785757633542520915314764576745172698415386440552636536663641
  | 148 => 2121223868621749125095034224227239533989005088497520849891108025236378525865730213558817422852598410188561268713049599699803264317168580966564891764974110094257436849730102299543263788493682912884
  | 149 => 2110959073609261683104150312887687298515078363928417239715657457237696040525447667014044946014642432646491429118078008645189082332981777796904641047276305317933469620173882512540544563598813163149
  | 150 => 2148601854417749131977279469958219272054938078968296167237989285589017488585667976928631608639677791148474642215425075843793008300469814042142237343899977734263275922328025927302226053213776293537
  | 151 => 2166853357491193534650314615676145067076937335935781545350292271690804671780984528995727634431075921062420291659671222891415817397821216271843623272624384451418507077847572370857899718240800075455
  | 152 => 2172558148917183781704328689336850239127011619953073633615482744126390895843125721238774347686231839669558121028859520019139832352215030094481362148233111967737465250906937017027749524814803152600
  | 153 => 2195372092608261790764375922794194126005475161455754316434829462854823716531845240370861767554173563205828885716500686577013662914172289556394947514116389374642939165440399575997489570520938458865
  | 154 => 2203358243611680467468284946358531565482272462592538817374573631767547705316494716819523301818027320444740501799888604630450385424301211740635928140845802137087162293107851555703179179332594527995
  | 155 => 2223890340353096426284993999633226791472782607130894518610941517752413561225721343419787033734737971019024793008351500788907171452329376703599514777771134423510267058569970226442130682706714160931
  | 156 => 2235298670025306822124013516284838657769024135227189749107837296285838772795857051332746078468696881111467895282428310000279804606959108300436899096498333082279933034153726934768757848906211422007
  | 157 => 2246706512189323683642906250701965012788299628788289709343663137920120469831436059766229273085917437952890363454606524180421145376047280741179410507068391277979290855628407485784540203368258793296
  | 158 => 2262676794987959155390824103878028573406455145380828371890790980280260329764505769787307768494608302752593924616979528266002839061162701220052892920369413664241749685555195237914221492181280845666
  | 159 => 2276365996729413785249131454021154699124136716782999594460941474823316058742776056601350027891564626186203649895648603651842027491989492670153340996676772534091076844544225832372902255258164555653
  | 160 => 2294617360636214160822268147066130081993890986272722908611084077450356973159925909221727781088717307940138837259369315838733645637333938829902140580890270482987621756184597998222749731601033424800
  | 161 => 2303743634353840891159653346914464247483763684476862082745695274384210742307615039282913496315226529525213556017674337884458086812504624919704707187003583262253869964783467947463218918517380689842
  | 162 => 2323135886901321282969432793703327943143169948518354330803540083706526970102570537560185744654128119359124917875837636326194647046014787234383806617568879369334403532636065457554672971671152390096
  | 163 => 2334543937781318608792364349106262811457004766704676539857524904874571847282347268356551551009170425102542501238281536573044897979238113884804055615335511533836950985105213235943320608211839168474
  | 164 => 2350513663845362230896311323012407273321249833293396279964653539196228143646626293742567088322213809477278152430564257281539271708474157322832864778076958661297164316060996407403032966582496866306
  | 165 => 2357359483010690861498983738970911185881294922898158580477536869781154299759413838123840595463800415384075706010416563366663536776649910040634375758588085968687855648139434766431311598316438056987
  | 166 => 2373329905162939230823695600236124756553018109452087294229588117964415806865284116528458580021115442366734948815539001377787464498213435259856227363550766632564501472842873899839707259434416009261
  | 167 => 2389300327162217787258373646571485855329193110259564580905995895279656948862119832623441550305150251503893593781795136689762613660412797223312127152470946854434837560533709898734889620786616332362
  | 168 => 2402989041276510196678982625939774469115631514723426016217444406414982050090724375834451369587899045570166620419341747792695844197379604742246375460705647821912315956705149166930262580068902203487
  | 169 => 2423521486410452458946511379640069207351643888558450092431313771570042985176999016059145758165301940630086153632914241889520771864857723962605278810749503950445532383959031616833492490024163225720
  | 170 => 2436070217317124717920120679623931428296258630669597377614817866248340625619913244848842494014399076232380777629920417998060214185302517045802706412336867250631525193046971180390716536477537366165
  | 171 => 2452040360881110790554664142710164316196054730356575133183508761748038399217134795019924246274700485906172955499816776725346885611033476311698309076570275216503474920304322434389195851951771054249
  | 172 => 2465728936100698713820496341740607745935370017239169729450870222241709417444146575641452973629358027503190993494436655988238945690667079128807430429894529825056484579003777092611670939808376107203
  | 173 => 2474856393261758065110067721281680436256354349140217208103955915847885291248478476876941727232502982861300790659263769488769348392292231040282622827102264003020439002051234382677149687881666212054
  | 174 => 2494248645928200920790304358971787901681366513690685030119274003963564866992316710371733698498399930202583982404752051058916882046633151831209694692480165698782812993607033466537146687446088200442
  | 175 => 2507936872993212355561870973433500289999655967020237146547285230462572836706193290455543313743154929334892805463960576504614965151293516958054797017590872293280797363310416662284481881412793921813
  | 176 => 2521626631231315242354663110181270894212599809330743382406760813099626001185624174220089778585356457392372597115579809416704863106073651305487452405605778306582098134823484027423540218825468571945
  | 177 => 2536455399241317873271666406581897494759351512625061786380668423257081882369190805771599787408380394902899618387053306326680760893076076881589397273586666327167897568705655914192438308357131514176
  | 178 => 2549004756686860520818865111663862226107879635229117448763022591115343481207281972518371602227606553294901655469978500086787587622925558156632476484417394729715673526911387008905729565248170226006
  | 179 => 2562693679925053604898102382255280283116495146089286788142576680517736282559776763123407497296619732021624082844668118453588583858645206109483427166571815739884600003419277608700722528509011882361
  | 180 => 2578664241226953737094229296896884964660282616524133627351430926992084480513706710914101496053383649625351335581688387377895588652598122967800295963350025986745724099986746382423667358680067289487
  | 181 => 2588930498509123271508138681259405049069288194779665717547677621397962479762546848654228468911471713291675049369800501130852498837750969417327227867963793049766191991340252716856888968559816077741
  | 182 => 2608322959942550365906216931654786974303487973004456217421263986509570184607370135996848476930984297367151035186776011027780373214640496431616298906713365149833086278789275545215370576504613794246
  | 183 => 2623153119925010704619946000105162276368242333045283055342586599532981126101782072882436216397344942504501547072220364340035290167870359814151384697797334980709186179121377480419767269590296097247
  | 184 => 2623154373206742700967019164901806639939913316777405010606789169818236524624239212240377157105215136946932382394588722512426004610819987378736032079638303083216104517920244546800506619590843658732
  | 185 => 2651671715824427010970357645486060422030645623300100102417713684538320030355467012831933886904669596155893706334993779697690627716929618996676025943024334741759756719118432466654820934066026689034
  | 186 => 2657376646485045912852240294416758379897830179410284260402510689824327567889624514881588587613707318153946646331741138589988973250576955089735926714867331272495859938360465223117204986608228823585
  | 187 => 2680190729359766439286902469694430943087142828598028055406851608798704388850093027492654430354917971542279457398182055734520604480767698987197739289580413235771214589651681273624667626596129567297
  | 188 => 2693879513482298514490943626782883571282200497497800444633185904680154528467618457720342306634034014086368221817845756559542389751921095164624393199339324071610539854803594259842839334370635625052
  | 189 => 2704146884505589226790135666465077512349900923332495774374239822682968602063042868370400491110775200691665607603229524111149051073508139950467763628494575446378095007188874200845624838665150575219
  | 190 => 2722398178897054289146081968086682509990599078774665608389884354930809017738747440103509447845212672014083490640049119307569837784840128190605781536480389061649882465261373472425517663682848436858
  | 191 => 2728103179073011612836257615168887229522399530380660227957455638867682228393487893890994606784186337094171146941439859743015575341517190077360762724304030616471017478494846118968797105204325757603
  | 192 => 2749776025424425549780680692786659639717406606882132070835122590743098123546572636611363768412384046929638582430540015877138327511611363041198903117148787488664809774494722275656040310091927761595
  | 193 => 2765746934914903298003411694910725478714747954465235504675307043696962648240989066500495027874023633359558517414324213783835201020652924721825504956463532444526583841463979774500818418803636941505
  | 194 => 2778295108747048124199418903116924524406787108462923238966758211763166444568330711470011391532924928509757306736357316471074960205725477506273608260743783688557487718495145115164361851060109390578
  | 195 => 2784000039135724376545278342154454119126411702542834481451204091607885036280541688880084394285003182505289267332683865089548054696576381662233721626308291992327174205029616026852777915778880074507
  | 196 => 2802251333527185288372451348965017606547989248551275241605807585606612712066262153887660854121323236489548027618048981285249405551305307755694622754175801528202368620732012950556153360666469774104
  | 197 => 2798831452688855778178803769672670215770560398579946744601547522960849886993270790531752711648089640903237662965837552946259522179363146966872390796890728313069338437290247355070750161741164098365
  | 198 => 2835332509465827541798709438878494846155114669756068117931796312441899153056055542510784049462689996515176573288917855705854709141133301486121614029299012818279897661518034357563677285583539385172
  | 199 => 2850161485936868557074605801760335828888436090902751399559659178671285993867389917538624822387101701738580388036541257314933676051425588010437260767179403815504449412173563099361626179185265947503
  | _ => 0

private theorem blocks (j : Fin 200) : block (50 * j.val) (packed j.val) := by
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
  · exact block_20
  · exact block_21
  · exact block_22
  · exact block_23
  · exact block_24
  · exact block_25
  · exact block_26
  · exact block_27
  · exact block_28
  · exact block_29
  · exact block_30
  · exact block_31
  · exact block_32
  · exact block_33
  · exact block_34
  · exact block_35
  · exact block_36
  · exact block_37
  · exact block_38
  · exact block_39
  · exact block_40
  · exact block_41
  · exact block_42
  · exact block_43
  · exact block_44
  · exact block_45
  · exact block_46
  · exact block_47
  · exact block_48
  · exact block_49
  · exact block_50
  · exact block_51
  · exact block_52
  · exact block_53
  · exact block_54
  · exact block_55
  · exact block_56
  · exact block_57
  · exact block_58
  · exact block_59
  · exact block_60
  · exact block_61
  · exact block_62
  · exact block_63
  · exact block_64
  · exact block_65
  · exact block_66
  · exact block_67
  · exact block_68
  · exact block_69
  · exact block_70
  · exact block_71
  · exact block_72
  · exact block_73
  · exact block_74
  · exact block_75
  · exact block_76
  · exact block_77
  · exact block_78
  · exact block_79
  · exact block_80
  · exact block_81
  · exact block_82
  · exact block_83
  · exact block_84
  · exact block_85
  · exact block_86
  · exact block_87
  · exact block_88
  · exact block_89
  · exact block_90
  · exact block_91
  · exact block_92
  · exact block_93
  · exact block_94
  · exact block_95
  · exact block_96
  · exact block_97
  · exact block_98
  · exact block_99
  · exact block_100
  · exact block_101
  · exact block_102
  · exact block_103
  · exact block_104
  · exact block_105
  · exact block_106
  · exact block_107
  · exact block_108
  · exact block_109
  · exact block_110
  · exact block_111
  · exact block_112
  · exact block_113
  · exact block_114
  · exact block_115
  · exact block_116
  · exact block_117
  · exact block_118
  · exact block_119
  · exact block_120
  · exact block_121
  · exact block_122
  · exact block_123
  · exact block_124
  · exact block_125
  · exact block_126
  · exact block_127
  · exact block_128
  · exact block_129
  · exact block_130
  · exact block_131
  · exact block_132
  · exact block_133
  · exact block_134
  · exact block_135
  · exact block_136
  · exact block_137
  · exact block_138
  · exact block_139
  · exact block_140
  · exact block_141
  · exact block_142
  · exact block_143
  · exact block_144
  · exact block_145
  · exact block_146
  · exact block_147
  · exact block_148
  · exact block_149
  · exact block_150
  · exact block_151
  · exact block_152
  · exact block_153
  · exact block_154
  · exact block_155
  · exact block_156
  · exact block_157
  · exact block_158
  · exact block_159
  · exact block_160
  · exact block_161
  · exact block_162
  · exact block_163
  · exact block_164
  · exact block_165
  · exact block_166
  · exact block_167
  · exact block_168
  · exact block_169
  · exact block_170
  · exact block_171
  · exact block_172
  · exact block_173
  · exact block_174
  · exact block_175
  · exact block_176
  · exact block_177
  · exact block_178
  · exact block_179
  · exact block_180
  · exact block_181
  · exact block_182
  · exact block_183
  · exact block_184
  · exact block_185
  · exact block_186
  · exact block_187
  · exact block_188
  · exact block_189
  · exact block_190
  · exact block_191
  · exact block_192
  · exact block_193
  · exact block_194
  · exact block_195
  · exact block_196
  · exact block_197
  · exact block_198
  · exact block_199

theorem OMA.solution : OMA.R_oeis_a281543_R1.H1 := by
  intro n hn ht
  let j : Fin 200 := ⟨(n - 1) / 50, by omega⟩
  let i : Fin 50 := ⟨(n - 1) % 50, Nat.mod_lt _ (by decide)⟩
  have e : 50 * j.val + i.val + 1 = n := by dsimp [i, j]; omega
  have h := block_at (blocks j) i
  rw [e] at h
  exact represented n _ (h hn)
