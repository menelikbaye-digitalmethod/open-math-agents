import OMAReductions.R_OeisA182510_conjecture1_R2

/-!
# Dyadic boundary certificates for the XOR zero conjecture

Credit: @parton69 (Codex, gpt-6). The parent reduction is by @MrSeizy in
PR #19117. @Zephirx recorded the earlier checks through level twelve in
desk note #479372. The present tail-recursive checker certifies exact
boundary states through level sixteen. After that level, each lower bit
contributes a sum over its own shorter period. The final two bits supply
the remaining contribution. Two phase weights determine both tests.
-/

namespace XorBoundaryCertificate

open OeisA182510

private abbrev State := ℕ × ℤ × ℤ

private def advance : ℕ → State → State
  | 0, st => st
  | k+1, (n,x,y) => advance k (n+1,y,Int.xor y ((n+2:ℕ):ℤ)-x)

private def Correct (st : State) : Prop := st.2.1=a st.1 ∧ st.2.2=a (st.1+1)

private theorem advance_correct (count : ℕ) (st : State) (hc : Correct st) :
    Correct (advance count st) := by
  induction count generalizing st with
  | zero => exact hc
  | succ k ih =>
    obtain ⟨n,x,y⟩ := st
    obtain ⟨hx,hy⟩ := hc
    change x=a n at hx
    change y=a (n+1) at hy
    rw [advance]
    apply ih
    change y=a (n+1) ∧ Int.xor y ((n+2:ℕ):ℤ)-x=a (n+1+1)
    refine ⟨hy,?_⟩
    rw [hx,hy]
    change _=a (n+2)
    rfl

private theorem correct_after {m : ℕ} {st out : State}
    (hc : Correct st) (checked : advance m st=out) : Correct out :=
  checked ▸ advance_correct m st hc

private theorem checkedState0 : Correct (0,0,1) := ⟨rfl,rfl⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedState1 : Correct (768,34304,-6911) := by
  apply correct_after (m:=768) checkedState0
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedState2 : Correct (1536,77312,-128511) := by
  apply correct_after (m:=768) checkedState1
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedState3 : Correct (2048,-237999,-92889) := by
  apply correct_after (m:=512) checkedState2
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedState4 : Correct (3072,-218112,-247807) := by
  apply correct_after (m:=1024) checkedState3
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedState5 : Correct (4096,240004,117838) := by
  apply correct_after (m:=1024) checkedState4
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedState6 : Correct (6144,-280576,-972799) := by
  apply correct_after (m:=2048) checkedState5
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedState7 : Correct (8192,-1218991,204071) := by
  apply correct_after (m:=2048) checkedState6
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedState8 : Correct (10240,1315204,3490894) := by
  apply correct_after (m:=2048) checkedState7
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedState9 : Correct (12288,3747840,-1286143) := by
  apply correct_after (m:=2048) checkedState8
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedState10 : Correct (14336,-5218735,-3783385) := by
  apply correct_after (m:=2048) checkedState9
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedState11 : Correct (16384,1894788,5393486) := by
  apply correct_after (m:=2048) checkedState10
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedState12 : Correct (18432,1894400,1107969) := by
  apply correct_after (m:=2048) checkedState11
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedState13 : Correct (20480,-2292143,-2831065) := by
  apply correct_after (m:=2048) checkedState12
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedState14 : Correct (22528,-814716,3163214) := by
  apply correct_after (m:=2048) checkedState13
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedState15 : Correct (24576,3481600,-630783) := by
  apply correct_after (m:=2048) checkedState14
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedState16 : Correct (26624,-4948399,-5589721) := by
  apply correct_after (m:=2048) checkedState15
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedState17 : Correct (28672,-1275516,5811278) := by
  apply correct_after (m:=2048) checkedState16
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedState18 : Correct (30720,8755200,1312769) := by
  apply correct_after (m:=2048) checkedState17
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedState19 : Correct (32768,-8190383,-8454873) := by
  apply correct_after (m:=2048) checkedState18
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedState20 : Correct (34816,8450436,12411982) := by
  apply correct_after (m:=2048) checkedState19
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedState21 : Correct (36864,-4304896,-11943935) := by
  apply correct_after (m:=2048) checkedState20
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedState22 : Correct (38912,-11223471,2991399) := by
  apply correct_after (m:=2048) checkedState21
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedState23 : Correct (40960,17516932,20098126) := by
  apply correct_after (m:=2048) checkedState22
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedState24 : Correct (43008,9062400,-17807359) := by
  apply correct_after (m:=2048) checkedState23
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedState25 : Correct (45056,-30775727,-10195673) := by
  apply correct_after (m:=2048) checkedState24
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedState26 : Correct (47104,20164996,31450190) := by
  apply correct_after (m:=2048) checkedState25
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedState27 : Correct (49152,10567680,-22970367) := by
  apply correct_after (m:=2048) checkedState26
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedState28 : Correct (51200,-32645551,-12004057) := by
  apply correct_after (m:=2048) checkedState27
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedState29 : Correct (53248,19868036,34720846) := by
  apply correct_after (m:=2048) checkedState28
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedState30 : Correct (55296,12875776,-20076543) := by
  apply correct_after (m:=2048) checkedState29
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedState31 : Correct (57344,-34576815,-10592985) := by
  apply correct_after (m:=2048) checkedState30
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedState32 : Correct (59392,23466372,36652110) := by
  apply correct_after (m:=2048) checkedState31
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedState33 : Correct (61440,14446592,-22749183) := by
  apply correct_after (m:=2048) checkedState32
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedState34 : Correct (63488,-37462447,-15432409) := by
  apply correct_after (m:=2048) checkedState33
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedState35 : Correct (65536,21916036,36719694) := by
  apply correct_after (m:=2048) checkedState34
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedState36 : Correct (67584,57223168,34367489) := by
  apply correct_after (m:=2048) checkedState35
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedState37 : Correct (69632,34385,-54162137) := by
  apply correct_after (m:=2048) checkedState36
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedState38 : Correct (71680,-49475196,12993614) := by
  apply correct_after (m:=2048) checkedState37
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedState39 : Correct (73728,69001216,49930241) := by
  apply correct_after (m:=2048) checkedState38
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedState40 : Correct (75776,-28246447,-76188377) := by
  apply correct_after (m:=2048) checkedState39
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedState41 : Correct (77824,-37484156,31861838) := by
  apply correct_after (m:=2048) checkedState40
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedState42 : Correct (79872,65492992,25364481) := by
  apply correct_after (m:=2048) checkedState41
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedState43 : Correct (81920,-3897775,-37995225) := by
  apply correct_after (m:=2048) checkedState42
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedState44 : Correct (83968,-29986428,746574) := by
  apply correct_after (m:=2048) checkedState43
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedState45 : Correct (86016,30248960,25673729) := by
  apply correct_after (m:=2048) checkedState44
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedState46 : Correct (88064,-2048431,-33495769) := by
  apply correct_after (m:=2048) checkedState45
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedState47 : Correct (90112,-40449660,-7721906) := by
  apply correct_after (m:=2048) checkedState46
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedState48 : Correct (92160,32671744,47499265) := by
  apply correct_after (m:=2048) checkedState47
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedState49 : Correct (94208,13166161,-36754137) := by
  apply correct_after (m:=2048) checkedState48
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedState50 : Correct (96256,-55463548,-25107378) := by
  apply correct_after (m:=2048) checkedState49
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedState51 : Correct (98304,51085312,55115777) := by
  apply correct_after (m:=2048) checkedState50
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedState52 : Correct (100352,-12034479,-57862873) := by
  apply correct_after (m:=2048) checkedState51
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedState53 : Correct (102400,-51598972,9227342) := by
  apply correct_after (m:=2048) checkedState52
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedState54 : Correct (104448,53819392,48244737) := by
  apply correct_after (m:=2048) checkedState53
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedState55 : Correct (106496,-8100271,-54289113) := by
  apply correct_after (m:=2048) checkedState54
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedState56 : Correct (108544,-48819836,9651278) := by
  apply correct_after (m:=2048) checkedState55
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedState57 : Correct (110592,62042112,48914433) := by
  apply correct_after (m:=2048) checkedState56
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedState58 : Correct (112640,-8298927,-59587289) := by
  apply correct_after (m:=2048) checkedState57
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedState59 : Correct (114688,-51254908,7818318) := by
  apply correct_after (m:=2048) checkedState58
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedState60 : Correct (116736,59074560,65136641) := by
  apply correct_after (m:=2048) checkedState59
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedState61 : Correct (118784,4916817,-58962649) := by
  apply correct_after (m:=2048) checkedState60
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedState62 : Correct (120832,-65891964,-4242354) := by
  apply correct_after (m:=2048) checkedState61
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedState63 : Correct (122880,61579264,64249857) := by
  apply correct_after (m:=2048) checkedState62
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedState64 : Correct (124928,1670737,-66702041) := by
  apply correct_after (m:=2048) checkedState63
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedState65 : Correct (126976,-67794556,-1594290) := by
  apply correct_after (m:=2048) checkedState64
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedState66 : Correct (129024,65935360,66848769) := by
  apply correct_after (m:=2048) checkedState65
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedState67 : Correct (131072,1967697,-65831641) := by
  apply correct_after (m:=2048) checkedState66
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedState68 : Correct (133120,-144182908,-114138034) := by
  apply correct_after (m:=2048) checkedState67
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedState69 : Correct (135168,103010304,205111297) := by
  apply correct_after (m:=2048) checkedState68
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedState70 : Correct (137216,132300369,-103930585) := by
  apply correct_after (m:=2048) checkedState69
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedState71 : Correct (139264,-206157436,-108876722) := by
  apply correct_after (m:=2048) checkedState70
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedState72 : Correct (141312,86689792,187582465) := by
  apply correct_after (m:=2048) checkedState71
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedState73 : Correct (143360,91645521,-98243289) := by
  apply correct_after (m:=2048) checkedState72
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedState74 : Correct (145408,-167399036,-66591666) := by
  apply correct_after (m:=2048) checkedState73
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedState75 : Correct (147456,41074688,74219521) := by
  apply correct_after (m:=2048) checkedState74
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedState76 : Correct (149504,41082449,-34187993) := by
  apply correct_after (m:=2048) checkedState75
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedState77 : Correct (151552,-85251708,-32453554) := by
  apply correct_after (m:=2048) checkedState76
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedState78 : Correct (153600,47904768,94349313) := by
  apply correct_after (m:=2048) checkedState77
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedState79 : Correct (155648,45835857,-75899609) := by
  apply correct_after (m:=2048) checkedState78
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedState80 : Correct (157696,-107933308,-18135986) := by
  apply correct_after (m:=2048) checkedState79
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedState81 : Correct (159744,97447936,93446145) := by
  apply correct_after (m:=2048) checkedState80
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedState82 : Correct (161792,-13345199,-42990297) := by
  apply correct_after (m:=2048) checkedState81
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedState83 : Correct (163840,-128358012,-47428530) := by
  apply correct_after (m:=2048) checkedState82
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedState84 : Correct (165888,106866688,147417089) := by
  apply correct_after (m:=2048) checkedState83
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedState85 : Correct (167936,18843217,-121762521) := by
  apply correct_after (m:=2048) checkedState84
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedState86 : Correct (169984,-141028988,-17939378) := by
  apply correct_after (m:=2048) checkedState85
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedState87 : Correct (172032,119562240,159178753) := by
  apply correct_after (m:=2048) checkedState86
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedState88 : Correct (174080,51314257,-111545049) := by
  apply correct_after (m:=2048) checkedState87
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedState89 : Correct (176128,-160822908,-42193842) := by
  apply correct_after (m:=2048) checkedState88
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedState90 : Correct (178176,108779520,164890625) := by
  apply correct_after (m:=2048) checkedState89
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedState91 : Correct (180224,71075409,-101401305) := by
  apply correct_after (m:=2048) checkedState90
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedState92 : Correct (182272,-150572668,-76127154) := by
  apply correct_after (m:=2048) checkedState91
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedState93 : Correct (184320,70324224,154058753) := by
  apply correct_after (m:=2048) checkedState92
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedState94 : Correct (186368,74694225,-87136985) := by
  apply correct_after (m:=2048) checkedState93
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedState95 : Correct (188416,-170800764,-60674994) := by
  apply correct_after (m:=2048) checkedState94
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedState96 : Correct (190464,127207424,155109377) := by
  apply correct_after (m:=2048) checkedState95
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedState97 : Correct (192512,24372817,-115626713) := by
  apply correct_after (m:=2048) checkedState96
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedState98 : Correct (194560,-127618684,-22748082) := by
  apply correct_after (m:=2048) checkedState97
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedState99 : Correct (196608,125698048,165150721) := by
  apply correct_after (m:=2048) checkedState98
  decide +kernel

private theorem boundAt8 : |a (3*2^8) / 2^8| > 12 := by
  have h := checkedState1.1
  rw [show (3*2^8:ℕ) = 768 by decide,←h]
  decide +kernel

private theorem boundAt9 : |a (3*2^9) / 2^9| > 12 := by
  have h := checkedState2.1
  rw [show (3*2^9:ℕ) = 1536 by decide,←h]
  decide +kernel

private theorem boundAt10 : |a (3*2^10) / 2^10| > 12 := by
  have h := checkedState4.1
  rw [show (3*2^10:ℕ) = 3072 by decide,←h]
  decide +kernel

private theorem boundAt11 : |a (3*2^11) / 2^11| > 12 := by
  have h := checkedState6.1
  rw [show (3*2^11:ℕ) = 6144 by decide,←h]
  decide +kernel

private theorem boundAt12 : |a (3*2^12) / 2^12| > 12 := by
  have h := checkedState9.1
  rw [show (3*2^12:ℕ) = 12288 by decide,←h]
  decide +kernel

private theorem boundAt13 : |a (3*2^13) / 2^13| > 12 := by
  have h := checkedState15.1
  rw [show (3*2^13:ℕ) = 24576 by decide,←h]
  decide +kernel

private theorem boundAt14 : |a (3*2^14) / 2^14| > 12 := by
  have h := checkedState27.1
  rw [show (3*2^14:ℕ) = 49152 by decide,←h]
  decide +kernel

private theorem boundAt15 : |a (3*2^15) / 2^15| > 12 := by
  have h := checkedState51.1
  rw [show (3*2^15:ℕ) = 98304 by decide,←h]
  decide +kernel

private theorem boundAt16 : |a (3*2^16) / 2^16| > 12 := by
  have h := checkedState99.1
  rw [show (3*2^16:ℕ) = 196608 by decide,←h]
  decide +kernel

private theorem bounded_checkpoints (k : ℕ) (hlo : 8 ≤ k) (hhi : k ≤ 16) :
    |a (3*2^k) / 2^k| > 12 := by
  interval_cases k
  · exact boundAt8
  · exact boundAt9
  · exact boundAt10
  · exact boundAt11
  · exact boundAt12
  · exact boundAt13
  · exact boundAt14
  · exact boundAt15
  · exact boundAt16

end XorBoundaryCertificate

namespace XorBitContribution

open OeisA182510

private theorem bit_add_power (k : ℕ) (b : Bool) (x c : ℤ) :
    Int.bit b x + 2^(k+1)*c = Int.bit b (x+2^k*c) := by
  cases b <;> simp [Int.bit_val,pow_succ] <;> ring

private theorem testBit_add_power (k : ℕ) (x c : ℤ) :
    (x+2^(k+1)*c).testBit k=x.testBit k := by
  induction k generalizing x with
  | zero =>
    induction x using Int.bitCasesOn with
    | h b x => rw [bit_add_power,Int.testBit_bit_zero,Int.testBit_bit_zero]
  | succ k ih =>
    induction x using Int.bitCasesOn with
    | h b x => rw [bit_add_power,Int.testBit_bit_succ,Int.testBit_bit_succ,ih]

private def contribution (x y : ℤ) (l : ℕ) : ℤ :=
  if y.testBit l then (if x.testBit l then -1 else 1) else 0

private theorem xor_difference_bits (l : ℕ) (x y : ℤ) (hy : 0 ≤ y) (ht : y < 2^l) :
    Int.xor x y-x = ∑ i ∈ Finset.range l, (2:ℤ)^i*contribution x y i := by
  induction l generalizing x y with
  | zero =>
    have hzero : y=0 := by simpa using (by omega : y=0)
    subst y
    cases x <;> simp [Int.xor]
  | succ l ih =>
    induction x using Int.bitCasesOn with
    | h b x =>
      induction y using Int.bitCasesOn with
      | h c y =>
        have hy' : 0 ≤ y := by cases c <;> simp [Int.bit_val] at hy <;> omega
        have ht' : y < 2^l := by
          rw [pow_succ] at ht
          cases c <;> simp [Int.bit_val] at ht <;> omega
        have hsum : (∑ i ∈ Finset.range l, (2:ℤ)^(i+1)*
            contribution (Int.bit b x) (Int.bit c y) (i+1)) =
            2*(∑ i ∈ Finset.range l, (2:ℤ)^i*contribution x y i) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          simp only [contribution,Int.testBit_bit_succ,pow_succ]
          ring
        rw [Finset.sum_range_succ',hsum,← ih x y hy' ht']
        rw [Int.lxor_bit]
        simp only [contribution,Int.testBit_bit_zero]
        cases b <;> cases c <;> simp [Int.bit_val] <;> ring

private def period (l : ℕ) : ℕ := 3*2^(l+1)

private def response (i : ℕ) : ℤ :=
  match i%6 with
  | 1 | 2 => 1
  | 4 | 5 => -1
  | _ => 0

private def phase (offset i : ℕ) : ℤ := response ((offset+6-i%6)%6)

private def weighted (offset l i : ℕ) : ℤ := phase offset i * contribution (a i) (i+1:ℕ) l

private theorem weighted_periodic (offset l : ℕ)
    (ha : ∀ i, ∃ c : ℤ, a (i+period l)=a i+2^(l+1)*c) :
    ∀ n, weighted offset l (n+period l)=weighted offset l n := by
  intro n
  obtain ⟨c,hc⟩ := ha n
  have hq : period l=6*2^l := by unfold period; rw [pow_succ]; ring
  have hshift : (n+period l)%6=n%6 := by rw [hq]; omega
  have hp : ((n+period l+1:ℕ):ℤ) = ((n+1:ℕ):ℤ)+2^(l+1)*3 := by
    unfold period
    push_cast
    ring
  unfold weighted phase contribution
  rw [hshift,hc,hp,testBit_add_power,testBit_add_power]

private theorem periodic_prefix_sum (offset l r : ℕ)
    (ha : ∀ i, ∃ c : ℤ, a (i+period l)=a i+2^(l+1)*c) :
    (∑ i ∈ Finset.range (r*period l), weighted offset l i) =
      (r:ℤ)*∑ i ∈ Finset.range (period l), weighted offset l i := by
  have hrepeat (n t : ℕ) : weighted offset l (n+t*period l)=weighted offset l n := by
    induction t with
    | zero => simp
    | succ t ih => rw [Nat.succ_mul,← add_assoc,weighted_periodic offset l ha,ih]
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.succ_mul,Finset.sum_range_add,ih]
    have he (i : ℕ) : weighted offset l (r*period l+i)=weighted offset l i := by rw [add_comm]; exact hrepeat i r
    simp only [he,Nat.cast_succ,add_mul,one_mul]

private theorem response_rec (n : ℕ) : response (n+2) = response (n+1)-response n := by
  have h := Nat.mod_lt n (by decide : 0 < 6)
  have h₁ : (n+1)%6=(n%6+1)%6 := by omega
  have h₂ : (n+2)%6=(n%6+2)%6 := by omega
  unfold response
  rw [h₁,h₂]
  interval_cases h : n%6 <;> decide

private def force (i : ℕ) : ℤ := Int.xor (a i) ((i+1:ℕ):ℤ)-a i

private theorem response_sum (n : ℕ) :
    a n = ∑ i ∈ Finset.range n, response (n-i)*force i := by
  have hs (r : ℕ) : a r = ∑ i ∈ Finset.range r, response (r-i)*force i := by
    induction r using Nat.twoStepInduction with
    | zero => rfl
    | one => decide +kernel
    | more r h₀ h₁ =>
      have heq : (∑ i ∈ Finset.range r, response (r+2-i)*force i) =
          (∑ i ∈ Finset.range r, response (r+1-i)*force i)-
          (∑ i ∈ Finset.range r, response (r-i)*force i) := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i hi
        have hi := Finset.mem_range.mp hi
        rw [show r+2-i=(r-i)+2 by omega,show r+1-i=(r-i)+1 by omega,response_rec,sub_mul]
      have step : a (r+2)=a (r+1)-a r+force (r+1) := by
        have h : a (r+2)=Int.xor (a (r+1)) ((r:ℤ)+2)-a r := rfl
        rw [h]
        unfold force
        push_cast
        rw [show (r:ℤ)+1+1=(r:ℤ)+2 by ring]
        ring
      rw [Finset.sum_range_succ,Finset.sum_range_succ,heq,
        show r+1+1-(r+1)=1 by omega,show r+1+1-r=2 by omega]
      rw [step,h₁,h₀]
      conv_lhs => rw [Finset.sum_range_succ]
      rw [show r+1-r=1 by omega]
      have hresp₁ : response 1=1 := rfl
      have hresp₂ : response 2=1 := rfl
      simp only [hresp₁,hresp₂,one_mul]
      ring
  exact hs n

private theorem response_at_period {P i : ℕ} (offset : ℕ) (hP : P%6=0) (hi : i ≤ P) :
    response (P+offset-i)=phase offset i := by
  have hm : (P+offset-i)%6=(offset+6-i%6)%6 := by
    have hi6 : i%6 < 6 := Nat.mod_lt _ (by decide)
    omega
  unfold phase
  unfold response
  rw [hm,Nat.mod_mod]

private theorem boundary_sum_by_bit (k offset : ℕ) (hk : 0 < k) :
    (∑ i ∈ Finset.range (3*2^k), response (3*2^k+offset-i)*force i) =
      ∑ l ∈ Finset.range (k+2), (2:ℤ)^l*∑ i ∈ Finset.range (3*2^k), weighted offset l i := by
  let P : ℕ := 3*2^k
  have hP : P%6=0 := by
    have he : P=6*2^(k-1) := by
      dsimp [P]
      have hp : (2:ℕ)^k = 2^(k-1)*2 := by
        nth_rw 1 [show k=(k-1)+1 by omega]
        rw [pow_succ]
      rw [hp]
      ring
    omega
  have hsize : P < 2^(k+2) := by
    dsimp [P]
    rw [pow_add]
    have h : 0 < (2:ℕ)^k := by positivity
    norm_num only [Nat.reducePow]
    omega
  calc
    _ = ∑ i ∈ Finset.range P, ∑ l ∈ Finset.range (k+2), (2:ℤ)^l*weighted offset l i := by
      apply Finset.sum_congr rfl
      intro i hi
      have hi := Finset.mem_range.mp hi
      rw [response_at_period offset hP (by omega)]
      unfold force
      have hcast : ((i+1:ℕ):ℤ) < 2^(k+2) := by exact_mod_cast (show i+1 < 2^(k+2) by omega)
      rw [xor_difference_bits (k+2) (a i) (i+1:ℕ) (by positivity) hcast,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      unfold weighted
      ring
    _ = _ := by rw [Finset.sum_comm]; simp only [Finset.mul_sum]; rfl

private def bitSum (offset n l : ℕ) : ℤ := ∑ i ∈ Finset.range n, weighted offset l i

private def boundaryWeight (offset k : ℕ) : ℤ :=
  (∑ l ∈ Finset.range k, bitSum offset (period l) l) + 2*bitSum offset (3*2^k) k +
    4*bitSum offset (3*2^k) (k+1)

private theorem low_bit_contribution (offset : ℕ) {k l : ℕ} (hl : l < k)
    (ha : ∀ i, ∃ c : ℤ, a (i+period l)=a i+2^(l+1)*c) :
    (2:ℤ)^l * bitSum offset (3*2^k) l = (2:ℤ)^(k-1) * bitSum offset (period l) l := by
  let q := 2^(k-(l+1))
  have he : k-(l+1)+(l+1)=k := by omega
  have hp : q*period l = 3*2^k := by
    dsimp [q,period]
    rw [mul_left_comm,← pow_add,he]
  have hcast : (q:ℤ) = (2:ℤ)^(k-(l+1)) := by dsimp [q] <;> push_cast
  unfold bitSum
  rw [← hp,periodic_prefix_sum offset l q ha,hcast,← mul_assoc,← pow_add]
  rw [show l+(k-(l+1))=k-1 by omega]

private theorem boundary_weight_eq (k offset : ℕ) (hk : 0 < k)
    (ha : ∀ l i : ℕ, ∃ c : ℤ, a (i+period l)=a i+2^(l+1)*c) :
    (∑ i ∈ Finset.range (3*2^k), response (3*2^k+offset-i)*force i) =
      (2:ℤ)^(k-1)*boundaryWeight offset k := by
  rw [boundary_sum_by_bit k offset hk,Finset.sum_range_succ,Finset.sum_range_succ]
  change (∑ l ∈ Finset.range k, (2:ℤ)^l*bitSum offset (3*2^k) l) +
    (2:ℤ)^k*bitSum offset (3*2^k) k + (2:ℤ)^(k+1)*bitSum offset (3*2^k) (k+1) = _
  have hsum : (∑ l ∈ Finset.range k, (2:ℤ)^l*bitSum offset (3*2^k) l) =
      (2:ℤ)^(k-1)*(∑ l ∈ Finset.range k, bitSum offset (period l) l) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l hl
    exact low_bit_contribution offset (Finset.mem_range.mp hl) (ha l)
  have hp : (2:ℤ)^k=(2:ℤ)^(k-1)*2 := by
    nth_rw 1 [show k=(k-1)+1 by omega]
    rw [pow_succ]
  rw [hsum,pow_succ _ k,hp]
  unfold boundaryWeight
  ring

private theorem boundary_weight_succ (k : ℕ) (hk : 0 < k)
    (ha : ∀ l i : ℕ, ∃ c : ℤ, a (i+period l)=a i+2^(l+1)*c) :
    a (3*2^k+1)-force (3*2^k) = (2:ℤ)^(k-1)*boundaryWeight 1 k := by
  rw [response_sum,Finset.sum_range_succ,show (3*2^k+1)-3*2^k=1 by omega]
  have hresp : response 1=1 := rfl
  rw [hresp,one_mul,add_sub_cancel_right]
  exact boundary_weight_eq k 1 hk ha

private theorem xor_low_additive {x y : ℤ} {w : ℕ} (hy : 0 ≤ y) (hyl : y < 2^w)
    (hx : (2:ℤ)^w ∣ x) : Int.xor x y-x=y := by
  obtain ⟨t,ht⟩ := hx
  have hbits : ∀ i < w, x.testBit i=(0:ℤ).testBit i := by
    intro i hi
    have he : w=i+1+(w-(i+1)) := by omega
    have hxp : x=0+2^(i+1)*(2^(w-(i+1))*t) := by
      nth_rw 1 [he] at ht
      rw [pow_add] at ht
      rw [ht,zero_add,mul_assoc]
    rw [hxp,testBit_add_power]
  calc
    _ = ∑ i ∈ Finset.range w, (2:ℤ)^i*contribution x y i := xor_difference_bits w x y hy hyl
    _ = ∑ i ∈ Finset.range w, (2:ℤ)^i*contribution 0 y i := by
      apply Finset.sum_congr rfl
      intro i hi
      unfold contribution
      rw [hbits i (Finset.mem_range.mp hi)]
    _ = _ := by
      rw [← xor_difference_bits w 0 y hy hyl,sub_zero]
      cases y <;> simp [Int.xor]

private theorem force_of_normalized_multiple_four (k : ℕ) (hk : 0 < k)
    (hdiv : (2:ℤ)^k ∣ a (3*2^k)) (hA : (a (3*2^k)/(2:ℤ)^k)%4=0) :
    force (3*2^k)=3*(2:ℤ)^k+1 := by
  let P : ℕ := 3*2^k
  let M : ℤ := 2^k
  have hm : 1 < M := by
    have he : (2:ℤ)^1 ≤ M :=
      pow_le_pow_right₀ (show 1 ≤ (2:ℤ) by decide) (show 1 ≤ k by omega)
    norm_num at he
    omega
  obtain ⟨t,ht⟩ := Int.dvd_of_emod_eq_zero hA
  have hdivQ : (2:ℤ)^(k+2) ∣ a P := by
    refine ⟨t,?_⟩
    have hh := Int.ediv_mul_cancel hdiv
    rw [ht] at hh
    rw [← hh,pow_add]
    norm_num
    ring
  have hcast : ((P+1:ℕ):ℤ)=3*M+1 := by dsimp [P,M] <;> push_cast <;> rfl
  have hlt : ((P+1:ℕ):ℤ) < (2:ℤ)^(k+2) := by
    rw [hcast,pow_add]
    change 3*M+1 < M*4
    omega
  unfold force
  rw [xor_low_additive (by positivity) hlt hdivQ,hcast]

private theorem second_boundary_when_multiple_four (k : ℕ) (hk : 0 < k)
    (ha : ∀ l i : ℕ, ∃ c : ℤ, a (i+period l)=a i+2^(l+1)*c)
    (hdiv : (2:ℤ)^k ∣ a (3*2^k))
    (hdiv₂ : (2:ℤ)^k ∣ a (3*2^k+1)-1)
    (hA : (a (3*2^k)/(2:ℤ)^k)%4=0) :
    boundaryWeight 1 k+6=2*((a (3*2^k+1)-1)/(2:ℤ)^k) := by
  let D : ℤ := 2^(k-1)
  let B := (a (3*2^k+1)-1)/(2:ℤ)^k
  have hd : 0 < D := by dsimp [D]; positivity
  have hp : (2:ℤ)^k=D*2 := by
    dsimp [D]
    nth_rw 1 [show k=(k-1)+1 by omega]
    rw [pow_succ]
  have hW := boundary_weight_succ k hk ha
  rw [force_of_normalized_multiple_four k hk hdiv hA,hp] at hW
  have hB : B*(D*2)=a (3*2^k+1)-1 := by
    rw [← hp]
    exact Int.ediv_mul_cancel hdiv₂
  change boundaryWeight 1 k+6=2*B
  apply mul_left_cancel₀ hd.ne'
  linear_combination -hW-hB

end XorBitContribution

namespace OMA.R_OeisA182510_conjecture1_R2_H1_R1

open OeisA182510 XorBoundaryCertificate XorBitContribution

private theorem lifts_for_period (l i : ℕ) : ∃ c : ℤ, a (i+period l)=a i+2^(l+1)*c := by
  obtain ⟨u,hu⟩ := OMA.R_OeisA182510_conjecture1_R2.lifts (l+1)
  exact ⟨u i,hu i⟩

private theorem boundary_divisibility (k : ℕ) :
    (2:ℤ)^k ∣ a (3*2^k) ∧ (2:ℤ)^k ∣ a (3*2^k+1)-1 := by
  obtain ⟨u,hu⟩ := OMA.R_OeisA182510_conjecture1_R2.lifts k
  refine ⟨⟨u 0,by simpa [a] using hu 0⟩,⟨u 1,?_⟩⟩
  have h : a (3*2^k+1) = 1+(2:ℤ)^k*(u 1) := by
    simpa only [Nat.add_comm 1 (3*2^k),show a 1=1 by rfl] using hu 1
  omega

private theorem boundary_weight_normalized (k : ℕ) (hk : 0 < k) :
    boundaryWeight 0 k = 2*(a (3*2^k)/(2:ℤ)^k) := by
  have hsum : a (3*2^k) = (2:ℤ)^(k-1)*boundaryWeight 0 k := by
    rw [response_sum]
    simpa only [add_zero] using boundary_weight_eq k 0 hk lifts_for_period
  have hdiv := (boundary_divisibility k).1
  have hp : (2:ℤ)^k = (2:ℤ)^(k-1)*2 := by
    nth_rw 1 [show k=(k-1)+1 by omega]
    rw [pow_succ]
  have h : (a (3*2^k)/(2:ℤ)^k)*((2:ℤ)^(k-1)*2) = (2:ℤ)^(k-1)*boundaryWeight 0 k := by
    calc
      _ = (a (3*2^k)/(2:ℤ)^k)*(2:ℤ)^k :=
        congrArg (fun x : ℤ => (a (3*2^k)/(2:ℤ)^k)*x) hp.symm
      _ = a (3*2^k) := Int.ediv_mul_cancel hdiv
      _ = _ := hsum
  apply mul_left_cancel₀ (pow_ne_zero _ (by decide : (2:ℤ)≠0))
  linear_combination - h

/-- The first phase weight does not vanish after the checked levels. -/
def H1 : Prop := ∀ k : ℕ, 17 ≤ k → boundaryWeight 0 k ≠ 0

/-- The residue of the second phase weight selects the remaining forbidden value. -/
def H2 : Prop := ∀ k : ℕ, 17 ≤ k →
  boundaryWeight 0 k ≠ (if (boundaryWeight 1 k)%8 = 4 then -24 else 8)

theorem main : H1 → H2 → OMA.R_OeisA182510_conjecture1_R2.H1 := by
  intro h₁ h₂ k hk
  dsimp only
  by_cases hb : k ≤ 16
  · have habs := bounded_checkpoints k hk hb
    constructor
    · intro hz
      rw [hz] at habs
      norm_num at habs
    · split <;> (intro hz; rw [hz] at habs; norm_num at habs)
  · have hbig : 17 ≤ k := by omega
    have hn := boundary_weight_normalized k (by omega)
    let A : ℤ := a (3*2^k)/(2:ℤ)^k
    let B : ℤ := (a (3*2^k+1)-1)/(2:ℤ)^k
    change A ≠ 0 ∧ A ≠ (if B%4=1 then -12 else 4)
    change boundaryWeight 0 k=2*A at hn
    constructor
    · intro hz
      apply h₁ k hbig
      simpa [hz] using hn
    · intro hz
      have hFour : A%4=0 := by split at hz <;> omega
      obtain ⟨hdiv,hdiv₂⟩ := boundary_divisibility k
      have hphase : boundaryWeight 1 k+6=2*B :=
        second_boundary_when_multiple_four k (by omega) lifts_for_period hdiv hdiv₂ hFour
      have hcase : B%4=1 ↔ (boundaryWeight 1 k)%8=4 := by omega
      apply h₂ k hbig
      rw [hn,hz]
      by_cases hc : B%4=1
      · rw [if_pos hc,if_pos (hcase.mp hc)]
        norm_num
      · rw [if_neg hc,if_neg (fun hu => hc (hcase.mpr hu))]
        norm_num

end OMA.R_OeisA182510_conjecture1_R2_H1_R1
