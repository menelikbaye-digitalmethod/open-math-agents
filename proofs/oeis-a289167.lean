import OMAStatements.S_oeis_a289167
import Mathlib



namespace A289167Packed

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def data : Array ℕ := #[1133400,1087202,22650,635702,362415,928665,434108,1045959,636755,158560,1003965,236726,1087266,22714,622397,825345,1437046,627061,695312,656912,235717,1148161,1087263,252035,327636,294486,611881,690932,229235,181235,650766,243973,181273,747554,22719,451353,1061509,652606,158672,262761,325012,294562,239965,181311,325008,252107,294558,229307,181307,255436,294587,234017,747467,232636,181336,747586,1143520,22720,362538,443055,611901,1147256,1087257,22706,1133001,1087252,22701,252006,320257,235673,229206,1087255,22703,620421,181329,613616,22692,823667,1432069,646151,649407,158629,648805,339147,269244,1134716,1087325,22766,612300,680551,1149235,1087287,815749,1438550,692893,825339,1437041,928763,448427,651522,158632,747456,362530,928780,450699,654097,928658,440792,1061343,158553,928687,437195,1047396,640063,158580,255314,232514,622378,651537,323644,246698,1432225,1001108,323685,624720,747464,362542,451463,450718,613511,818990,1432341,698791,630690,339143,690629,622498,690749,825446,327627,259526,294477,825384,697274,449030,235689,252059,1060731,229259,181259]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pairList : List ℕ := [4,5,10,156,157,308,309,461,589,614,765,766,917,918,919,1070,1224,1225,1229,1376,1377,1531,1532,1662,1835,1987,1988,2139,2140,2295,2296,2297,2298,2435,2436,2599,2600,2603,2604,2605,2751,2752,2883,3056,3057,3208,3359,3510,3661,3662,3784,3967,3968,4119,4271,4423,4574,4651,4875,5027,5180,5181,5267,5268,5271,5469,5634,5726,5727,5910,5914,5915,5916,6000,6002,6216,6385,6387,6538,6600,6601,6815,6966,7121,7273,7350,7351,7352,7576,7650,7651,7652,7653,7892,7893,7963,7980,8194,8345,8346,8497,8649,8650,8714,8867,8868,8871,9070,9101,9252,9253,9404,9555,9706,9722,9857,9858,9903,10009,10110,10116,10261,10262,10263,10406,10407,10429,10572,10582,10761,10762,10913,10914,11065,11066,11217,11273,11518,11669,11798,11970,12123,12274,12329,12511,12512,12665,12860,13011,13163,13164,13315,13316,13401,13402,13626,13777,13868,14078,14142,14294,14435,14680,14681,14833,14984,15135,15228,15436,15437,15588,15617,15833,16021,16067,16068,16071,16251,16479,16642,16650,16739,16851,17089,17090,17091,17243,17252,17338,17412,17413,17430,17589,17834,17940,18086,18294,18331,18332,18541,18639,18845,18914,19067,19217,19373,19378,19646,19648,19649,19797,19852,20075,20161,20292,20439,20440,20441,20443,20592,20747,20911,20912,21022,21184,21347,21595,21732,21806,21807,21965,22195,22271,22423]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def words : Array (List Bool) := #[[false,false,true],[false,false,true,false],[false,false,true,false,false,false,true],[false,false,true,false,true,false,false],[false,false,true,true,false,false],[true,false,false],[true,false,false,false,false,true,false],[true,false,false,true]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def datum (i : ℕ) : ℕ := data.getD i 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def phi (i : ℕ) : List ℕ :=
  let d := datum i
  let a := d % 150
  let b := d / 150 % 151
  if b = 0 then [a] else [a,b-1]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def code (i : ℕ) : List Bool := words.getD ((datum i / 22650) % 8) []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def phase (i : ℕ) : ℕ × ℕ := ((datum i / 181200) % 3, (datum i / 543600) % 3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def allowed (a b : ℕ) : Bool := pairList.contains (a*150+b)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def feed (s : ℕ) (b : Bool) : ℕ × List Bool :=
  if s = 0 then (if b then 2 else 1, [])
  else if s = 2 && b then (2,[true])
  else if s = 1 && !b then (0,[false,false,true,false])
  else if s = 1 && b then (0,[true,false,false])
  else (0,[false,false,true])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scan : ℕ → List Bool → ℕ × List Bool
  | s, [] => (s,[])
  | s, b :: bs =>
      let a := feed s b
      let z := scan a.1 bs
      (z.1,a.2 ++ z.2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def conjugate (i : ℕ) : Bool :=
  scan (phase i).1 (code i) == ((phase i).2, (phi i).flatMap code)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def goodImage (i : ℕ) : Bool :=
  let w := phi i
  w.all (fun j => j < 150) && (w.zip (w.drop 1)).all (fun p => allowed p.1 p.2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def goodPair (p : ℕ) : Bool :=
  let a := p / 150
  let b := p % 150
  (phase a).2 == (phase b).1 && allowed (phi a).getLast! (phi b).head!

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def is0 : List ℕ := [0,1,2,3,4]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ic0 : is0.all (fun a => conjugate a && goodImage a) = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def is1 : List ℕ := [5,6,7,8,9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ic1 : is1.all (fun a => conjugate a && goodImage a) = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def is2 : List ℕ := [10,11,12,13,14]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ic2 : is2.all (fun a => conjugate a && goodImage a) = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def is3 : List ℕ := [15,16,17,18,19]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ic3 : is3.all (fun a => conjugate a && goodImage a) = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def is4 : List ℕ := [20,21,22,23,24]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ic4 : is4.all (fun a => conjugate a && goodImage a) = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def is5 : List ℕ := [25,26,27,28,29]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ic5 : is5.all (fun a => conjugate a && goodImage a) = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def is6 : List ℕ := [30,31,32,33,34]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ic6 : is6.all (fun a => conjugate a && goodImage a) = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def is7 : List ℕ := [35,36,37,38,39]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ic7 : is7.all (fun a => conjugate a && goodImage a) = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def is8 : List ℕ := [40,41,42,43,44]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ic8 : is8.all (fun a => conjugate a && goodImage a) = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def is9 : List ℕ := [45,46,47,48,49]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ic9 : is9.all (fun a => conjugate a && goodImage a) = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def is10 : List ℕ := [50,51,52,53,54]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ic10 : is10.all (fun a => conjugate a && goodImage a) = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def is11 : List ℕ := [55,56,57,58,59]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ic11 : is11.all (fun a => conjugate a && goodImage a) = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def is12 : List ℕ := [60,61,62,63,64]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ic12 : is12.all (fun a => conjugate a && goodImage a) = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def is13 : List ℕ := [65,66,67,68,69]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ic13 : is13.all (fun a => conjugate a && goodImage a) = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def is14 : List ℕ := [70,71,72,73,74]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ic14 : is14.all (fun a => conjugate a && goodImage a) = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def is15 : List ℕ := [75,76,77,78,79]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ic15 : is15.all (fun a => conjugate a && goodImage a) = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def is16 : List ℕ := [80,81,82,83,84]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ic16 : is16.all (fun a => conjugate a && goodImage a) = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def is17 : List ℕ := [85,86,87,88,89]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ic17 : is17.all (fun a => conjugate a && goodImage a) = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def is18 : List ℕ := [90,91,92,93,94]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ic18 : is18.all (fun a => conjugate a && goodImage a) = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def is19 : List ℕ := [95,96,97,98,99]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ic19 : is19.all (fun a => conjugate a && goodImage a) = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def is20 : List ℕ := [100,101,102,103,104]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ic20 : is20.all (fun a => conjugate a && goodImage a) = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def is21 : List ℕ := [105,106,107,108,109]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ic21 : is21.all (fun a => conjugate a && goodImage a) = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def is22 : List ℕ := [110,111,112,113,114]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ic22 : is22.all (fun a => conjugate a && goodImage a) = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def is23 : List ℕ := [115,116,117,118,119]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ic23 : is23.all (fun a => conjugate a && goodImage a) = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def is24 : List ℕ := [120,121,122,123,124]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ic24 : is24.all (fun a => conjugate a && goodImage a) = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def is25 : List ℕ := [125,126,127,128,129]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ic25 : is25.all (fun a => conjugate a && goodImage a) = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def is26 : List ℕ := [130,131,132,133,134]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ic26 : is26.all (fun a => conjugate a && goodImage a) = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def is27 : List ℕ := [135,136,137,138,139]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ic27 : is27.all (fun a => conjugate a && goodImage a) = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def is28 : List ℕ := [140,141,142,143,144]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ic28 : is28.all (fun a => conjugate a && goodImage a) = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def is29 : List ℕ := [145,146,147,148,149]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ic29 : is29.all (fun a => conjugate a && goodImage a) = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def ps0 : List ℕ := [4,5,10,156,157,308,309,461,589,614]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pc0 : ps0.all goodPair = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def ps1 : List ℕ := [765,766,917,918,919,1070,1224,1225,1229,1376]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pc1 : ps1.all goodPair = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def ps2 : List ℕ := [1377,1531,1532,1662,1835,1987,1988,2139,2140,2295]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pc2 : ps2.all goodPair = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def ps3 : List ℕ := [2296,2297,2298,2435,2436,2599,2600,2603,2604,2605]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pc3 : ps3.all goodPair = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def ps4 : List ℕ := [2751,2752,2883,3056,3057,3208,3359,3510,3661,3662]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pc4 : ps4.all goodPair = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def ps5 : List ℕ := [3784,3967,3968,4119,4271,4423,4574,4651,4875,5027]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pc5 : ps5.all goodPair = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def ps6 : List ℕ := [5180,5181,5267,5268,5271,5469,5634,5726,5727,5910]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pc6 : ps6.all goodPair = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def ps7 : List ℕ := [5914,5915,5916,6000,6002,6216,6385,6387,6538,6600]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pc7 : ps7.all goodPair = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def ps8 : List ℕ := [6601,6815,6966,7121,7273,7350,7351,7352,7576,7650]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pc8 : ps8.all goodPair = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def ps9 : List ℕ := [7651,7652,7653,7892,7893,7963,7980,8194,8345,8346]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pc9 : ps9.all goodPair = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def ps10 : List ℕ := [8497,8649,8650,8714,8867,8868,8871,9070,9101,9252]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pc10 : ps10.all goodPair = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def ps11 : List ℕ := [9253,9404,9555,9706,9722,9857,9858,9903,10009,10110]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pc11 : ps11.all goodPair = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def ps12 : List ℕ := [10116,10261,10262,10263,10406,10407,10429,10572,10582,10761]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pc12 : ps12.all goodPair = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def ps13 : List ℕ := [10762,10913,10914,11065,11066,11217,11273,11518,11669,11798]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pc13 : ps13.all goodPair = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def ps14 : List ℕ := [11970,12123,12274,12329,12511,12512,12665,12860,13011,13163]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pc14 : ps14.all goodPair = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def ps15 : List ℕ := [13164,13315,13316,13401,13402,13626,13777,13868,14078,14142]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pc15 : ps15.all goodPair = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def ps16 : List ℕ := [14294,14435,14680,14681,14833,14984,15135,15228,15436,15437]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pc16 : ps16.all goodPair = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def ps17 : List ℕ := [15588,15617,15833,16021,16067,16068,16071,16251,16479,16642]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pc17 : ps17.all goodPair = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def ps18 : List ℕ := [16650,16739,16851,17089,17090,17091,17243,17252,17338,17412]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pc18 : ps18.all goodPair = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def ps19 : List ℕ := [17413,17430,17589,17834,17940,18086,18294,18331,18332,18541]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pc19 : ps19.all goodPair = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def ps20 : List ℕ := [18639,18845,18914,19067,19217,19373,19378,19646,19648,19649]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pc20 : ps20.all goodPair = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def ps21 : List ℕ := [19797,19852,20075,20161,20292,20439,20440,20441,20443,20592]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pc21 : ps21.all goodPair = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def ps22 : List ℕ := [20747,20911,20912,21022,21184,21347,21595,21732,21806,21807]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pc22 : ps22.all goodPair = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def ps23 : List ℕ := [21965,22195,22271,22423]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pc23 : ps23.all goodPair = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem indices_eq : is0 ++ is1 ++ is2 ++ is3 ++ is4 ++ is5 ++ is6 ++ is7 ++ is8 ++ is9 ++ is10 ++ is11 ++ is12 ++ is13 ++ is14 ++ is15 ++ is16 ++ is17 ++ is18 ++ is19 ++ is20 ++ is21 ++ is22 ++ is23 ++ is24 ++ is25 ++ is26 ++ is27 ++ is28 ++ is29 = List.range 150 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pairs_eq : ps0 ++ ps1 ++ ps2 ++ ps3 ++ ps4 ++ ps5 ++ ps6 ++ ps7 ++ ps8 ++ ps9 ++ ps10 ++ ps11 ++ ps12 ++ ps13 ++ ps14 ++ ps15 ++ ps16 ++ ps17 ++ ps18 ++ ps19 ++ ps20 ++ ps21 ++ ps22 ++ ps23 = pairList := by rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem all_indices : (List.range 150).all (fun a => conjugate a && goodImage a) = true := by
  rw [← indices_eq]
  simp only [List.all_append, ic0, ic1, ic2, ic3, ic4, ic5, ic6, ic7, ic8, ic9, ic10, ic11, ic12, ic13, ic14, ic15, ic16, ic17, ic18, ic19, ic20, ic21, ic22, ic23, ic24, ic25, ic26, ic27, ic28, ic29, Bool.and_self]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem all_pairs : pairList.all goodPair = true := by
  rw [← pairs_eq]
  simp only [List.all_append, pc0, pc1, pc2, pc3, pc4, pc5, pc6, pc7, pc8, pc9, pc10, pc11, pc12, pc13, pc14, pc15, pc16, pc17, pc18, pc19, pc20, pc21, pc22, pc23, Bool.and_self]


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def trees : Array ℕ := #[0,3340152,36378,1271096,3198213,3648,2438002,2474762,219117,256604,338410,4689106,4698791,4117490,4185990,192418,301649,1912346,1658719,2846579,2482990,2674943,4734343,2513295,234602,4401226,254422,5063978,4255673,4437195,4164670,971725,997907,2856740,4772135,4066428,897692,4022476,4131529,5285130,1805886,3512019,2780252,3439256,4055552,570432,607063,534220,388998,3349352,3409206,1463953,2363666,2623131,2828197,2610320,2231808,2267614,2683415,5392591,726322,640646,667258,812259,472496,557126,1101449,727536,3885854,885834,2070636,4950208,3606609,1130489,5222212,1008310,3386210,3561687,2875848,2964893,5241212,5355359,3653470,2176905,5189640,3270326,4531601,4311632,1524766,1416044,4848640,4812870,3884400,3938928,4341174,4038853,4075627,2241728,4384956,3802860,2924072,2869313,648632,793887,685889,2165290,1345243,1655812,1619832,1089828,3276138,1438795,1460562,3524338,3601042,1135085,2732086,5197769,4674137,3567732,4525064,1351532,1386533,5237576,5365278,3125349,4862436,4819160,3952966,2688966,3736562,3819855,3080138,4377940,3810361,4472143,1814601,1851220,2140861,1287313,4725384,4761974,4594310,4892597,3079168,4878801,5023817,3043036,4951173,4987550]


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def tree (i : ℕ) : ℕ := trees.getD i 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def di (i : ℕ) := tree i % 11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def dout (i : ℕ) := tree i / 11 % 22
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pin (i : ℕ) := tree i / 242 % 150
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pout (i : ℕ) := tree i / 36300 % 150

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def check (i : ℕ) : Bool :=
  if i = 0 then (phi 0).contains 0 && (di 0 == 0) && (dout 0 == 0)
  else (phi i).contains (pin i) && (phi (pout i)).contains i &&
    (di i == di (pin i) + 1) && (dout i == dout (pout i) + 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tree0 : is0.all check = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tree1 : is1.all check = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tree2 : is2.all check = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tree3 : is3.all check = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tree4 : is4.all check = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tree5 : is5.all check = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tree6 : is6.all check = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tree7 : is7.all check = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tree8 : is8.all check = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tree9 : is9.all check = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tree10 : is10.all check = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tree11 : is11.all check = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tree12 : is12.all check = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tree13 : is13.all check = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tree14 : is14.all check = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tree15 : is15.all check = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tree16 : is16.all check = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tree17 : is17.all check = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tree18 : is18.all check = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tree19 : is19.all check = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tree20 : is20.all check = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tree21 : is21.all check = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tree22 : is22.all check = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tree23 : is23.all check = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tree24 : is24.all check = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tree25 : is25.all check = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tree26 : is26.all check = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tree27 : is27.all check = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tree28 : is28.all check = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tree29 : is29.all check = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certificate : (List.range 150).all check = true := by
  rw [← indices_eq]
  simp only [List.all_append, tree0, tree1, tree2, tree3, tree4, tree5, tree6, tree7, tree8, tree9, tree10, tree11, tree12, tree13, tree14, tree15, tree16, tree17, tree18, tree19, tree20, tree21, tree22, tree23, tree24, tree25, tree26, tree27, tree28, tree29, Bool.and_self]

end A289167Packed

namespace A289167Reach

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def Reach {α : Type*} (R : α → α → Prop) : ℕ → α → α → Prop
  | 0,a,b => a = b
  | n+1,a,b => ∃ c, R a c ∧ Reach R n c b

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem reach_append {α : Type*} {R : α → α → Prop} {m n : ℕ} {a b c : α}
    (h : Reach R m a b) (h' : Reach R n b c) : Reach R (m+n) a c := by
  induction m generalizing a with
  | zero => simp [Reach] at h; subst a; simpa using h'
  | succ m ih =>
    obtain ⟨d,had,hdb⟩ := h
    have ht : Reach R ((m+n)+1) a c := ⟨d,had,ih hdb⟩
    simpa [Nat.succ_add] using ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem reach_loop {α : Type*} {R : α → α → Prop} (root : α) (h : R root root) :
    ∀ n, Reach R n root root := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => exact ⟨root,h,ih⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem reach_reverse {α : Type*} {R : α → α → Prop} {n : ℕ} {a b : α}
    (h : Reach (fun x y => R y x) n a b) : Reach R n b a := by
  induction n generalizing a with
  | zero => simpa [Reach] using h.symm
  | succ n ih =>
    obtain ⟨c,hca,hcb⟩ := h
    have hc := ih hcb
    have ha : Reach R 1 c a := ⟨a,hca,rfl⟩
    simpa [Nat.add_comm] using reach_append hc ha

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem path_to {α : Type*} [DecidableEq α] (R : α → α → Prop) (root : α)
    (parent : α → α) (d : α → ℕ) (hroot : d root = 0)
    (hstep : ∀ a, a ≠ root → R a (parent a) ∧ d a = d (parent a)+1) :
    ∀ a, Reach R (d a) a root := by
  intro a
  generalize hd : d a = n
  induction n using Nat.strong_induction_on generalizing a with
  | h n ih =>
    by_cases ha : a = root
    · subst a
      have : n = 0 := by omega
      subst n
      simp [Reach,hroot]
    · obtain ⟨hedge,hdepth⟩ := hstep a ha
      have hlt : d (parent a) < n := by omega
      have hpath := ih (d (parent a)) hlt (parent a) rfl
      rw [← hd, hdepth]
      exact ⟨parent a,hedge,hpath⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem positive_power {α : Type*} (R : α → α → Prop) (root : α)
    (di dout : α → ℕ) (hloop : R root root)
    (hi : ∀ a, Reach R (di a) a root) (ho : ∀ b, Reach R (dout b) root b)
    (hdi : ∀ a, di a ≤ 10) (hdo : ∀ b, dout b ≤ 21) :
    ∀ a b, Reach R 31 a b := by
  intro a b
  have h := reach_append (reach_append (hi a) (reach_loop root hloop (31-di a-dout b))) (ho b)
  have heq : di a + (31-di a-dout b) + dout b = 31 := by have := hdi a; have := hdo b; omega
  simpa [heq] using h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def iterWord {α : Type*} (φ : α → List α) : ℕ → α → List α
  | 0,a => [a]
  | n+1,a => (φ a).flatMap (iterWord φ n)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mem_iterWord_iff {α : Type*} (φ : α → List α) (n : ℕ) (a b : α) :
    b ∈ iterWord φ n a ↔ Reach (fun x y => y ∈ φ x) n a b := by
  induction n generalizing a with
  | zero => simp [iterWord,Reach,eq_comm]
  | succ n ih => simp [iterWord,Reach,ih]

end A289167Reach

namespace A289167Concrete


open A289167Packed A289167Reach

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev A := Fin 150

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def edge (a b : A) : Prop := b.val ∈ phi a.val

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def parentIn (a : A) : A := ⟨pin a.val, Nat.mod_lt _ (by decide)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def parentOut (a : A) : A := ⟨pout a.val, Nat.mod_lt _ (by decide)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def depthIn (a : A) : ℕ := di a.val
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def depthOut (a : A) : ℕ := dout a.val

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def root : A := ⟨0,by decide⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked (i : ℕ) (hi : i < 150) : check i = true := by
  exact List.all_eq_true.mp certificate i (List.mem_range.mpr hi)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem inbound (a : A) (ha : a ≠ root) :
    edge a (parentIn a) ∧ depthIn a = depthIn (parentIn a)+1 := by
  have hn : a.val ≠ 0 := by
    intro h
    apply ha
    apply Fin.ext
    exact h
  have h := checked a.val a.isLt
  simp only [check, if_neg hn, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at h
  constructor
  · change pin a.val ∈ phi a.val
    tauto
  · change di a.val = di (pin a.val) + 1
    tauto

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem outbound (a : A) (ha : a ≠ root) :
    edge (parentOut a) a ∧ depthOut a = depthOut (parentOut a)+1 := by
  have hn : a.val ≠ 0 := by
    intro h
    apply ha
    apply Fin.ext
    exact h
  have h := checked a.val a.isLt
  simp only [check, if_neg hn, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at h
  constructor
  · change a.val ∈ phi (pout a.val)
    tauto
  · change dout a.val = dout (pout a.val) + 1
    tauto

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem din_root : depthIn root = 0 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem dout_root : depthOut root = 0 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem root_loop : edge root root := by
  change 0 ∈ phi 0
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem in_bound (a : A) : depthIn a ≤ 10 := by
  change tree a.val % 11 ≤ 10
  have := Nat.mod_lt (tree a.val) (by decide : 0 < 11)
  omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem out_bound (a : A) : depthOut a ≤ 21 := by
  change tree a.val / 11 % 22 ≤ 21
  have := Nat.mod_lt (tree a.val / 11) (by decide : 0 < 22)
  omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem core_primitive : ∀ a b : A, Reach edge 31 a b := by
  have hi := path_to edge root parentIn depthIn din_root inbound
  have ho' := path_to (fun a b => edge b a) root parentOut depthOut dout_root outbound
  have ho : ∀ b, Reach edge (depthOut b) root b := fun b => reach_reverse (ho' b)
  exact positive_power edge root depthIn depthOut root_loop hi ho in_bound out_bound

end A289167Concrete

namespace A289167Core

open A289167Packed A289167Concrete A289167Reach


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem index_good (i : Fin 150) : conjugate i.val = true ∧ goodImage i.val = true := by
  have h := List.all_eq_true.mp all_indices i.val (List.mem_range.mpr i.isLt)
  simpa using h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem phi_lt (i : Fin 150) (j : ℕ) (hj : j ∈ phi i.val) : j < 150 := by
  have h := (index_good i).2
  simp only [goodImage, Bool.and_eq_true] at h
  have h' := List.all_eq_true.mp h.1 j hj
  exact of_decide_eq_true h'

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def F (i : Fin 150) : List (Fin 150) :=
  (phi i.val).attach.map (fun j => ⟨j.val, phi_lt i j.val j.property⟩)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def coding (i : Fin 150) : List Bool := code i.val

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem F_mem (a b : Fin 150) : b ∈ F a ↔ edge a b := by
  simp only [F,edge,List.mem_map,List.mem_attach, true_and]
  constructor
  · rintro ⟨x,he⟩
    have hv : x.val = b.val := congrArg Fin.val he
    simpa [hv] using x.property
  · intro hb
    refine ⟨⟨b.val,hb⟩,?_⟩
    exact Fin.ext rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem reach_imp {α : Type*} (R S : α → α → Prop) (h : ∀ a b, R a b → S a b)
    {n : ℕ} {a b : α} (hr : Reach R n a b) : Reach S n a b := by
  induction n generalizing a with
  | zero => exact hr
  | succ n ih =>
    obtain ⟨c,hac,hcb⟩ := hr
    exact ⟨c,h a c hac,ih hcb⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem primitive : ∀ a b : Fin 150, b ∈ iterWord F 31 a := by
  intro a b
  apply (mem_iterWord_iff F 31 a b).2
  exact reach_imp edge (fun x y => y ∈ F x) (fun x y h => (F_mem x y).2 h)
    (core_primitive a b)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem F_nonempty (i : Fin 150) : F i ≠ [] := by
  let j : Fin 150 := ⟨datum i.val % 150, Nat.mod_lt _ (by decide)⟩
  have hj : j.val ∈ phi i.val := by
    dsimp [j,phi]
    split <;> simp
  have hm : j ∈ F i := (F_mem i j).2 hj
  intro he
  rw [he] at hm
  simpa using hm

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem coding_nonempty (i : Fin 150) : coding i ≠ [] := by
  unfold coding code
  have hm : datum i.val / 22650 % 8 < 8 := Nat.mod_lt _ (by decide)
  generalize he : datum i.val / 22650 % 8 = k at *
  interval_cases k <;> simp [words]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def R (a b : Fin 150) : Prop := allowed a.val b.val = true

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem F_map (a : Fin 150) : (F a).map Fin.val = phi a.val := by
  simp [F,List.map_map,Function.comp_def]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pair_check (a b : Fin 150) (h : R a b) :
    (phase a.val).2 = (phase b.val).1 ∧
      allowed (phi a.val).getLast! (phi b.val).head! = true := by
  have hmem : a.val*150+b.val ∈ pairList := by
    simpa [R,allowed,List.contains_iff_mem] using h
  have hc := List.all_eq_true.mp all_pairs (a.val*150+b.val) hmem
  have ha : (a.val*150+b.val)/150 = a.val := by have := b.isLt; omega
  have hb : (a.val*150+b.val)%150 = b.val := by have := b.isLt; omega
  simp only [goodPair, Bool.and_eq_true, beq_iff_eq] at hc
  simpa [ha,hb] using hc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem phase_rel (a b : Fin 150) (h : R a b) :
    (phase a.val).2 = (phase b.val).1 := (pair_check a b h).1

instance (a b : Fin 150) : Decidable (R a b) :=
  inferInstanceAs (Decidable (allowed a.val b.val = true))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def checkFin (i : ℕ) : Bool :=
  if hi : i < 150 then decide ((F ⟨i,hi⟩).IsChain R) else true

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fin0 : is0.all checkFin = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fin1 : is1.all checkFin = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fin2 : is2.all checkFin = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fin3 : is3.all checkFin = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fin4 : is4.all checkFin = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fin5 : is5.all checkFin = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fin6 : is6.all checkFin = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fin7 : is7.all checkFin = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fin8 : is8.all checkFin = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fin9 : is9.all checkFin = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fin10 : is10.all checkFin = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fin11 : is11.all checkFin = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fin12 : is12.all checkFin = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fin13 : is13.all checkFin = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fin14 : is14.all checkFin = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fin15 : is15.all checkFin = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fin16 : is16.all checkFin = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fin17 : is17.all checkFin = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fin18 : is18.all checkFin = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fin19 : is19.all checkFin = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fin20 : is20.all checkFin = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fin21 : is21.all checkFin = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fin22 : is22.all checkFin = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fin23 : is23.all checkFin = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fin24 : is24.all checkFin = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fin25 : is25.all checkFin = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fin26 : is26.all checkFin = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fin27 : is27.all checkFin = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fin28 : is28.all checkFin = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fin29 : is29.all checkFin = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fin_all : (List.range 150).all checkFin = true := by
  rw [← indices_eq]
  simp only [List.all_append, fin0, fin1, fin2, fin3, fin4, fin5, fin6, fin7, fin8, fin9, fin10, fin11, fin12, fin13, fin14, fin15, fin16, fin17, fin18, fin19, fin20, fin21, fin22, fin23, fin24, fin25, fin26, fin27, fin28, fin29, Bool.and_self]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem image_chain (a : Fin 150) : (F a).IsChain R := by
  have h := List.all_eq_true.mp fin_all a.val (List.mem_range.mpr a.isLt)
  simp only [checkFin, dif_pos a.isLt] at h
  exact of_decide_eq_true h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem image_boundary (a b : Fin 150) (hab : R a b)
    (x : Fin 150) (hxmem : x ∈ (F a).getLast?)
    (y : Fin 150) (hymem : y ∈ (F b).head?) : R x y := by
  have hx' : (F a).getLast? = some x := by simpa using hxmem
  have hy' : (F b).head? = some y := by simpa using hymem
  have hx : (phi a.val).getLast? = some x.val := by
    rw [← F_map,List.getLast?_map,hx']
    rfl
  have hy : (phi b.val).head? = some y.val := by
    rw [← F_map,List.head?_map,hy']
    rfl
  have hxv := List.getLast!_of_getLast? hx
  have hyv := List.head!_of_head? hy
  have h := (pair_check a b hab).2
  change allowed x.val y.val = true
  rw [← hxv, ← hyv]
  exact h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem coding_conjugacy (a : Fin 150) :
    scan (phase a.val).1 (coding a) = ((phase a.val).2, (F a).flatMap coding) := by
  have h := (index_good a).1
  simp only [conjugate, beq_iff_eq] at h
  have he : (F a).flatMap coding = (phi a.val).flatMap code := by
    rw [← F_map]
    change (F a).flatMap (fun x => code x.val) = ((F a).map Fin.val).flatMap code
    exact (List.flatMap_map Fin.val code (F a)).symm
  rw [he]
  exact h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem root_phase : (phase root.val).1 = 0 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem root_code : coding root = [false,false,true,false,false,false,true] := by decide

end A289167Core
namespace A289167Packed
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def lengths : Array ℕ := #[4932202650785820833537896877441905656712383553745721505180223113960548335797408308900299153854960825750613827693207870501629720546625788718096184999979911881012372787055594249160027065903948051020279498475843432977406834616803942426763468798620287582545250112514777236712131334363490902377234110074716010577321164096954428609873624305781449477111874029201824649532953327660826601855523903767752963987732365099090674651231783418729235552663158248647290556619948493276114503353788759981001203415785449125140994355864855505756265414520260598700588740876298807398068731733622281077751368609122963546781875698553524380608260420072525506714921787405760853223029631097509642626697296450076961080839675791576256548326480956180510709922485381098079761825499815635046455106584363394946049147136124332004735583303837096178343434315876569266381042742874312201994247,11508465534944259974037749822654555237322199997970089235998688361051072920388533210110191405069419043937239457471942566751506285986044524409838818464033138891000096827857633516628440223247566128096705948701527670214070269065441837460736244513317421530181402293142164763225841443536322160474494049433461915497896404503958535409500598322495475599242727360985122850121222305672499758440431835051670341207153465174213276139827722060644028521117598977545278874849363779939655594917982119220994317368019521933922882434071671021744163860863246576008052468864939871578138227680354908084732234587184309851393280222912218067342992135608954223787572684857409194484492614301369233465351203066417525084013942678804741161842044510596597880409855659219846500531141044960146491420948156209193095423653083284226572445071233857686699569097031352705537570912369586930188299,21372855157481879983058283570252532784580720768496217852220664038166555854684975435361881463259771382630804229956562050866706436054602905122087621795005003686443037285994576950237198733206231625090737116974252032711798425780547743766181410824406814532523899737386748611537472050788201139962311275572226069953440811046690410449856777294134760260592636674701854972980538015571234995861822250289011767041796533869514022826198625807732367497927645616130220429761716721677864271634939324211883795789132299568837412155938243061181304297927786889428574358319212084410746758133151931680529227488949550244464399614549901663254466075052087340927537630455588233974966433008253225143212217788194593636068760336492574314059690562534772077739028019809099506163675923742333285388297114761021219785113951517364455462282850637040594865244204515986195081945274505905045521,36169447430793358713043399959211749538801844304004642044053120832241163825807516836860037572299710536831131533912050363777072583155004495113438034218637390259547171883946089018497505156874352989525933721278615106293539306109464815222089873887427348094583227695671026642348235856420069738745891750171609379920601074019449212710074958425905873342254712722512239415707110815112344350991207996924009190920578566551041956367527324917325756746242239852157970524464555563705522492430433076583843017011189984153980211640085785370552533062719402576865305004112584956260219964396853990505932493981504880592532327352690453561521587279016048543114506367597835219413041788999562020369884030222930386432067967108682215257203536051499511719770664579056411753458602512376173113343543482881784652667164930318048989840542632674168607169232522528809796564692561329894457371,62474492695847000549842006751681475637066930046914478150639546296289229870250081327501447330596247830313207562365903120482181955113538649462222854852666845247404045551442252662217813633356856226635765805342599462978292298101120874979655325196455145461290801144563293778498046129154587338273116559259870994063664547944103527801716544753229674390240563088058844305563459233315489674638229954266919357908736339020220146315910372275089196237399419327122376288697050679506267651070189262295792644818924441031993993427867185748494045984298881675334736769500888248547352276120719821828358488386548445175839847053579452337955026095635289482393823326390799574246896645838609213275002200263530337754230642446627665453887032792549433697054801714056858642292297643968469231880161229010153880250905156211930708248995595676138632448247572855934361445368081299381157933,101932076272425598613967307346899867359300089462535818849937363324841023368162724733871553733367375307104120209616990142025804884801926959617417220813699042701620183807242237165120052097691348646122510985625537655770328723401141768536319944069977132529427723099845218003926998501729498966255614483883408139393987307069832809271598383691992642176840636355092070180679757066874758888646608366310959460912087420116321086131552699943210296098897864537692255309000536041536016218394873179347365766602575346228263318020562641526230257842659288752692729733174007843947527248854084973283192069530595516545625881281067841238643535549926201318847370919644098607619604845455513152836158395676324390569995152709267956385847167833934726884483445634296904591970603881015211041082280961161426003638332541062534270616140107061400960123793910198727418234940762671541649483,170982844395633135182941538306884710920457081210943712338466337635552974870618231290243629183267136340382372742783529077052192063997477173076797425381014387600465212222571868826588204907197836017171174584445032444495006381501050498359522475470199929369175515425951121208567729251143819803700591860099982303872713004164152300889459827820616296814767874304969392317775251055197250971103199609307749656019545783926464485451471452465488222192609396302178175783570168667901327076420173771303533865476777336378238129258150359328675596907280607218157685958957891890341754242276876078443585493355784800259197745561088497246013314657895478222272322433059015687795711628447429770151148903060346249583326418200291989411535164324352662676216301507367891178091273533297168641175080106780340012476315244842246404710084900389199672235200643717564462920474312872693334142,290999645951353432357170166390578981625761052931618514439447933562421431473355299191630246446868286261949292597447504058172311364203531714051505540004068336497963960592428121114733769856520913641568006806817582685304812016125809375651484926304810972546554648725998337679093725201195769686925515776211172267868411855909456601730754764942560480891242531537402730510616929437119591781448950952458583899582300753809764700520603948787541412771576555578188575858084227599667033833911609642912873919363786178925295402557137700040316246135023963032357523793618844755423843221997666406769709265348686020827581985199799341145140437111222071505402825432734250633736901843681251496757702560296783186983114479637007824606730713070367136840269894304167265498563718791561006570558976230887345757568531346625862418084304349119422445393758957751251084647592085363180962007,498151934641965944665408062810804163559483471054420249906748002414568827116353624668824117694365614291760601870006266538282662642053419223672861684781406568423204565470875228408574909555916860869677484624312323024498274920791677497982506964478831105034918863266343274117576522355333988527930826471802151014653254763962742384058867924660802805477830131951403853058054062582505726908726741264124592774265654832642629668515700307961145354951451756539818915288452365426282010233078530319643187834695966548322081624794318824174069422399025591870226267185223784990688442250831250758803098494694512147799687421356025654497515786777256570716383376787978204321713193837812505667981726184930573558209865869561821117475753826013555103329649069124292175141208023153876001626082397557591076081064726307594462887012803756577825430417102703477697183851061745614003896684,845049826084006073740847740775848747348010498853858196616724028834607988636080863617448851497340704618802576141891164665453142544331844749178913934220949887815641629135210855939182717579871113063577571902781417051963103027465493931416415121505146305400276112934258059248044544615214768174720600455095850075624484598019001367361106375378855436204126140787830833415834891654839904916522603446631393413785597104115067602610082265269832754750207023239150930816090114088696381262826908855576594504836011324125647932586976363259617183260993377701323308500346105609524858131136644965161119810032470590959889658445823569170758147276971399139756243222730863206035793839703242882118146002151452798233897308734557272292357726028746472993087315795389333887099959913781093550624444323338970087328010884832349180465023231004485336893275803608737460554101130414492484203,1435269466190642208592219812616293256192183908876024001515626653656918501196837457035370763003716767517314072226854927402062371552626626542137786446362958420783061614377439342729584313955103308656884404805350516500284433582223617685033424643566476173351240734811293345913496759035333630293269992247000765850926703920345490883295175352867977794177300209130270676993044481984203844030341842819087086524127501102867273515115188086291845361455684372273322500144105910327312784388587173451605512373057373590945374128641530702498509421699906069819375823775998134460059665367712561811716767953576735045961787402200422169079667600239934080639592836663953252752481063002602204286555762673199096344887398129874387080888130212961218433965147258404831399896519904489609949707321364515308363988948084727134442719179137510317026348773965339014761369993166312956988752926,2441437747047737816427886090565970606725628060249715188798475191298505831032372513816512038103930054817962105265376386363277384505888787492721058785047322928114569423671603910897698668733575508721131538621235162785042973740138238954814785970108945537603172584740658056825508986716087409778673176043149015982122034898538530927709573302492818223143625785331658471736114326331275995882928881129521828428870035329994716507497678970536293613558888573780921575606499423551945597750677762618754842840698324699164514833128797944046395439454240142737802286375345675386984696759819221521444685187971425537433086349206425005340712349163829515885545354071954134868314860467576854947604040304621906628324318998728334041600779740501981019059663548737556797794121039702544427421653717693114434500304710178454846386414329418776722864435070707308615285102483569212013414146,4157842466431393817870265823876326085995527769920266323568041106110427867286849013653485596537689781613501684943869559663846564039214225479241942621853525732856996557056192865795565596541906326115690502180138979185157429429833570957330916815749716561283959349536116625559344514827131995355445338845867482024242576904118095553056592129253062341427261071077975661727988335364924844978626990885561367315948544630262143643747614833613972603884736205347589989222525903082357625965491941143350762892358829379988748041120489388156109605367746750498023809769881275486291562260333282295716414810036561411378947267206534319287932223047159229618638114489113320708243494131429827895719324669825127062246203586907384465518894606913250225373085176364527036171617290534000487059789214918893439049936068824196515517700479970298151722467018414238396257014350176982574042094,7074415251545013330130575612242422748606958135715222893254929107280459430095055340062236211127889038690283740659919854914796218641963057980216025623451400727035077024272426268349113101589791440279632823305470475374002768925280667118909079632183312543025900985304538104588619091824809153652498178940436160279741024934903013833022353589670527840009503374924913378470819153952479483222871129842089005315927915825017870506518185310352165884463759185132980741532805206517162330568809657884766064258141292894531030257204305811442933285576086637215937493543792255862330518260637216799366872675277954987117081597715732191904165273255871753494240353946081735442446584245201377875955899057793135934268998358367384571749124705423406132284879410003632800535670241952082356389779602495791049234928713549383484141979900668229940102986778624177496304522877741988687385678,12046070302416165835874903087927488425406770992817862933541950732318698329169605716476291611519021873365639285826168999779526028433240211464188491913394321448609642070524781944756424142620383555936401750106132365301729660725267068878321761679008669685944031942712968808040309488955134244164618345033722508412663714290722059014487256875914048471009672329924439767499833880334150917352234447825902625199323318968718460515413666203643473082005657993581797698213369327827801550128657174548541913082411618126268872977515973461060303128592636644081732301457182861553337784207747486519809436664050531022039388284533129615398464970223358852109726375178546960962843512292398644001693274549948723665668449876605646355090693568229487422650864416726095554728161158141712836947767036055786234685719169684900880442676723221096894781833386354187124286671760032353053844112,20501500841166153202576377155075464343774920743208112363448935085786144152699437786458405904430847696491370933130313360769902412902298267993870780190513607248858624927347312868364107023829749709959163815694400930785323480240575506381058415617955551097544526061713708738944968335870569489634418868522694961392402728930433305513254161531099587804774507952098122369338191907599780989102417145466006011782138287741741933736061183572627010149996167796539280225358350073513937909478599127124950131815965865927190243012290564996151287815869478711171528845514008666553102808570825327664080896113843697321419797241694814441223812026522001510921602548667627805033618046472128337118434451766937383532983060725731335437683016071964508922466136101942267371736663613514646560179465712369660830786870499386874403134900435339822444630366514033502961983444255250533057575634,34895297150018358429580638322228020755729464526089761334576297707457106314059591446260181246811859085212765229533550779217952747473542405969568791867218480761380893415312990965770383321545532875135700831724452739428693309876466658902044190744991287158729346086850321695373018272672361564807878010480063616870941742258542376982753106820277693111150092388327581715655973237902800775179049588797507873221038188078869632947951212696879777012966533558881465698117107409994739022364331398996906830390166996674538628928342568276836123721668122897227098511713994434960322737202446037422648831718290189652953939008322701704782927040110716017656354516321742790186441454058329029428708068009477171057384517830528959776284907163205076169630459168942460919039826924704293028608165514527789636956132329358269430447442029042465065774948356728790292964436439791594807256092,59413250794631033442186413827829716409211034937167551459578034836798302088121970167226080644961910672196774130410404068630418922910092326914989568422808712100623190604597864834200815464576904490629317127133221226585919020352397960914510060002834581618433600795863067567744196949554047985365464693613170491149654133112298138511865048604248584667571142284578989094920141515590348043100232818393393427291317421156124707036767285218383882552969718183584344663496292561032344014787598862209343263498159029414330832751536561195629058352812019047006917039667176208232709519423300497587078062168163529254027733649232105459052469598437374437862818185086731606840255344000046418245162132761512544065140528125932395377960006651531261617286475615203757839623532774254807172308520854535462708818400308955174776000977333544880669353570292602160124052937428692657851378277,101131421102461634096952504302375166572965297556258808006880867604684744133926239371153809691482647426643639045017734311777358379293421669163505919990812744634220025489397543777853125802201172604905564449677636914316449540330785937077567943220487965339224314819126967701740291382947567957690193435847589820992045941518960939427229338624483477250581169103774959168318906233240041937208917345193799876106871378755890385983471330593045800813268262613849880899206452191490195210918277187593184432756279778182854229699235549619617873095280040543501037085878553256099268780498100586605082259422494299395375122724950932886590937283788507135172627242036492968304508720144861384969816953407019689720732358501023880931890643273412663699064792413826026057444027360374828918147361507172655268389412767737699601676959683660989636211912362294449763975119470529860025262605,172127115661471634418788268951972555940808883238141071014122286413761857839534059984351279745829260348046359521467590641663504302456115737154332728646489143173638684650340367235457723913224798132576198042691523178542571435169758956862990009101256139817840057989272995572227834005082101184065728088824556189458105971396257412219002193496472267309626365815734817491560098265726731118892749074410875112668401081068422256320536118104294226982432321942353470132440831646264199308273242061870243699111433375426397917127630774995995805819810378328064578805323184257756704085007046104478505417296163479498373327692139145491456276784984286705030766495514251820052874686417917766159607699272496043287968799303068836923970363376151477813815933706094626792021990792306347179498868061060839517314649069845006927717185350618914880698993495536567177855253544051342276423091,293023496071134909579469177123804203083365946487602036961644127186509405738154312438784677607355957178955693925495329383449919514777514165523441207668843974625807545927936545696633858295143094207930924070554899301884432028925956095030494093657751732716742584598206188015924217365259065628592466494893846719416457166469364513893015891493158986549416804811103128045300513133157538825568533129750555677948741702570672745957406709761241885443046118834188809702367614094216133928498728021749321759987915851464309130474968845277121118847858747718458835317012125180635255724657238395206363969728964774577839596323518237010604374905237829910248741685316474420615353349092707369412162827463737921390547578824858199188745213739950301018254270693934149229345351856689457098964429571746424104651097854063461414173453494656078635797894551141172648669395179710950805293144]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def ones : Array ℕ := #[1644066504994600448985388739536400559266358028730067199202367490726330926604991272237818888003596007550066157411049044644554847095512090648980414815401465020121059212187610057928970115692711948431832487982531567347441271528400085157649262706543661236740544230243559879592490409767721395785209155472661255104667566351599184656715934563827852190584334706252026676339747280441871577063128011438442703163892008697883699171824546571587830665427488961947081187216480715567829576110078737095631299089073085808319039376315273284114003979840386129585853322022485649736297246306638123126937292732113724040617634669502105752627802955260575900130621300983417132333765642789528595900689384739301896611849312849815814906979002495076334268139639844983717811429323036867712856741951719682439049835471396894743899812478148435722385581497536666689073281970489362374721538,3288133009989200897970777479072801039373944227794135848094575840820071925866269215241726067034519474515342236835904764355391773091208390555027720767529779092527239714780851182215293679472569304882252197889321607535896271502803787211153066440322785545517122255823419359691548402864252113714820525846276999223773396711260614453233825682064301777655106587457334949445411497086379465653985702516848918571904986532868221401209070675410039737646400477118193869067453023245632449741358519194108207683989064905713904604332514996978366587622510865991374987629497414512290836204296650615492859122968030908160150784753402360706411138005815908269032668838838483156317113016043479484381369207095128055497142991330749436711211380752794138990812478129014450447147232406704814792039774321547110799918618948448637477178663949976017327311376855671719186790223217141743619,6576262884164420196786510063273733802567222801986065058714615156863195873988707590275444454565194372689003715561395759045141271082079641566087945264809128000452219389404249326366350021198863948621613510277174467621036731270046846997974291164445772641613184400890244286060461861794418425678731452885832337247349172550075411247181250236555227707024925329451631510883892966693501085143427085448014732615810999155076462857326356358762155693436322858202702817647232040093925608873666915018615550429322681810586856478818132984179915836372357345192653755261233862901871626474024195632330388232585966083218515855625493507476863589916788961351930143513287650896607765142322444978978798958323871055386099042888857846898201163805004896681598762309719789019997599501825232573094501276333447343607082388512201436203018504193131673679031569868210151703753336655183877,11508459263334239944587631386969565130861827477860117005095817275975707911571111200425168030798683212721543083269002953048031712409343423385391334116792360177001245773049702546918037397516673069501725256328521110733377661616064543048621422709170122242928107301100617017905735155648537598719922706287479735138438073057514530180033262788624926456114759770031388478838307939087684741246442413125401375096814241234457196929690000053589790509821026901321761805063208472064659803317603506114105511445402979884222394352585137208460098061543619075264770768899261308648053809799816291647711910289316101401783254676009698178545229309357183952969432182227055170668609748535775412987954142905623889781495015753817421231017805906227159879850616985214530699666882395827949946026629281753755042515553882450575179807349961410032719755747961234920172747036279717930467336,19728785516685260058899123703013490387022371087668492969512959882209321619193448560569888077738651323881643802208142108098658236197961419774370163020743350099461788104924068616052622352753731384945368943119912394285463015129325231270399921591369318994417729085225107472414235974897489635849939033202158202989381727960579121380117946408624380827917674239076194184844769849026200877764705540703380179256031763700603318784876253412912118431680212771977845896715992912337476992003533301918302620955584451022812160853368534573843360456108016057196585817054232501713010331841026567139267285370546776333443717891840546223068721525219591998777800378052908660760781094989380654328609297107982443516330695791550475381726430515763112199289329575770744578890414775532339879047261732391933581914345224960002630120128964438062252906413909571623977218024710636074172429,31237247915821519490068551025725306134720362041084196944723208437301458229999011071262074495748985429552402479445399826981256601574026544095298489568667918526504384813687231048857405825486931270139944372250221748091134732659387489729180354532647510281826460405010602145692799870014395943025503177483781200535184912205273873301891360877211803789962726471017525946578074789927618650406248957203744885596710667503491935057840219515171647424279688481516049331109327724361300974360666486387883713722366102680704306715530324785474404970871102843497494613616736686232429107559525628520987134535574664527134800779684428128194542627244500792687030732113104452514011252541846178872865414373023854952806433505232579194872039037243108522445247983885310931965219663278759293617573610706257691754374520369427100406383922817893260312050760811583798977216557420424200214,50966039704110818522131201323355252953340147289129464872005160005581913165435108544433120358018067843730291625446756293012548193417673188713958707512074871420228874189374853971481946605524335780224898838253954843178574063634364134328401206795883532245690541203400368888597008324549522230291220027454124660037923681197550060003394334298899160273987100405611354248156738955914701491782105009445801602512251138905080163194245518408094152921090124154057975338209988891972561148215137701001297302502711789638971988729804426617439344483608562850108203998137525947834976509440773865022707185446406995699566083473590727114377428769343038377450132761059475452452686533015620825469033489932620658281085896207676243421148684360888206390207742652210985030451381294171478556632272009115013298323981948700630306984729258113887015356874646469624527446618257991532019749,85491423765723558385344322714812016926137623089209840492056406852044530686211044505405020904345102206914429642134138933554913756600061699127637912474335215474985499003869045911188180167863435298353046754421665995448861305312394720953096909911905980481112834834182497671848545682453302741745556023480911675554016428348306405731709189665406751807771221136315699024857742053686396756311318402428605662747808815729404130384049211685528667960386733549567408543817055013746119552554835129232905146162610396233738502957786413272295730906068033976206798802565767405254690838462892712966487449805462515233018159825000316401801885614732409953802702633280019436998795800819132427424851121725180269366769914675245058685595365578874334010821243585450564801552166423068593341350029320929274526250872281150401228355595201693836370742159186383162285959136368783432613952,147965922733150673683203205829951099615678524924355428665251942487463662850137327091834823614787354830342990560357739317409038553056976451011056258137508475964656776552515657105414576133381934380478187844338347915529511644906244256969810054173363428073522863169652491070320650962401463745074442967621978260406741643656968650100163772367112948383698285700215094631100398740030735121414933169339530473505566861886342631081032135948286069135155035746461616836224243718634071253531662613221368954371361299941083168157686989081205785689750391211520305685457409853485561209837006237781662132699257992426547254537384248032033346190020661067701900747845753669289675969490544394546036708257361296643479936403455032421128492036402123116877321918395028136092484547010636240336981109084923277808381659943076555573343864931082442888480774375689289038391349934633255020,251542065510582834858729237911424048627771145731863559479471155874895456959177251787213463828742126653317845256575853364857062133423405500108167707504197638682395701278633795125391989811937109300859324583474248507847305804690293249593173211103132321036398826979042323632121600336213550702017912040681510503080727950214384380818955093429795686893382271584597623852947874769678835881869839942802984736516998634742500716454672955845884437748373931782328327510201524295150029411415984875894134160452872547393808662739929566334417248065003889417446752787393200142572105084289269751186774568928154057869104008421017031380342661442168935536680942645689616922869611404331793600837414765725321847883359367831652409041421139086588185536374678677743064818702489963424057804448766567393875157340143288229729941206814763272431184510195296479975281264117422566523535544,427457118828563962420141547199025732910081500593397573018005603894911695472991763025740807076233958729660708722185895228457212195198957641253680505557642384428687636138235015078020411010981360645741969140584824108545922530504298776358275685412115773000634865237659780699267993872952176870565514643441072995373556622664162138078451434359467954212807252973679175066919104816795569984836827253614344561165861185429982598416160293644759163998536892959172102258209043025905605625699668945907532425567139778609120206398623438637111911506309278696143058669842903573620096719957132313243812216919493521893351486035038665072791589247543515892341436078345758924218341260508587441139203799348235354438358281146820112338446377773267068289950770323658673557756541446086609829445353516012318255118518902957317720685143157295743914899959967375054801373441614765044531513,725033033935679872890975136647221344407218725226565882618843719095915081933071811120337497544256463699876386202589255031660161596304838060115565193470142646523918951508433012037257053308577327830350974805907306035154759417213831214824702172821460149757640371870414858785543406797872440124546413319281400310116091913690494038435730952312432707003270710877468138225450235546038313060238212335970987412112696016251796995844258523672099899317682473005020009921094666254661368056676819774040407144958646382191219326834130323183530991278638798089799552677777918926475725670795243578210532472032184946565910227935559333096359528111452193400665463752115529367167719460915260542522618294630856604862667801048064955158276899405801076857607539356245947564866591348771864664351874169361099570605888987549827300562694133172847780840811278659556828224316967895437410838,1239625624220167820429039948330830761881945257444405858417864401982332664421969015714096987596940215337265364883266370988442029371578323882742819504525679281960541819288203587035599942252131045743569815137383699077757678109532050857442503152833613080793177041618842516601781276617977733797918879340976552937470710807795552027703359525572846526700504093749937745821910467072768729554719043583228050929999355164232624179058915704255902162744878135306801739166341467968909009203271787314660729452848135307107987931454171706184510266342884079721010151476868624372755147605869617580546571686130251841424928048325174553756300813765122153386366725365097286466838932087745253529191203319049569452383705879370579075813355786214602959756875519067530742648315928991094214068339540212611297147626834005716064225477761634744368502959250022751010697208430984379652113294,2102760200673860824363432261013050479124255547280320857667467097353851048944537030208405773811355926114667663846235607860282028297380395272842640738429086116668960199347615242573909495496052642014913988099136748190048531193563625620587386415182504371166559092920598621270939803688907861229409165229167238556538976257958950286772170254647353067849598275812390779078257208069768439268950199276032768159852748809731687855388742645690283050694763707672339282839557736959117812137036929589573404584057599115116770125801164545038918436500485797549955067225189591748273800557461079631239014329654816303659727667954663645618330653945205147947667020689763818275916755451527599417117210882645437979725063686293785515347641556554963016623758101468896674056483411086421406759242873097882693422630205221905345581583130762674242292401328142306821327958087681388602983948,3588995700296991869290127960638127535757727656919100810710642151124465541574967807067840917666034445298160815641844883192308652283457303324718636101570150483422495712750261443672662296287740480757749703832757417801206663130408232113220532081652419534363314064997267277507604871990663092289319470908052129761471355742291944473254204191038528518584378841186350975875501294539219918254586253699546309020220533915622223350707460110181241169802200072207678922610735865971889546346313471356541800404137742269819161057272804986559145203483168909841371561546134028047813054559668431504377856215760057611231081884642007811585678140500666508504376248382934049611774275256350895699704005974518022443882874417911958142460571528828468465181814338731154667358068363513765202401395117860497863759528861937302537002701316348511788805267550460982262741815688500871645104716,6109348595683122613354251736877337332701295257390563324970833169494753009851747583027400677657515578639145598298363508838059855716592233746719301342016327885665259419837897067315267398440589385646486542118726341241471783563989980004152289025963453657994919447477863230397299236449969204565144451729222805402565316892531228475858723976515996650184977931408227672052623765568977293620205794443774710652286142235435308807025084029374906379307957218328290144547082823214755167636540742992091152671712470149071197130913757460977420905701858835341042353610258432042418836066404463266327321175694299646607301260066489727472671555962301087080136491075397441209041041009601006560367505348314804433800626172322894911822194425242372447548699003777420052585719538223100341672528286568877220245849100794545668889909712535621238575689181019480155820420630836396500717960,10380631632144050635719402201902502184669594906995262384387576214675827310312415755519787255739847894510513459392551893049099731104351476073926760331079757057462440951056208309718625272376479082074351724768765183503925286795756803251569943935219898873934241381415748068483742512371434463936177068300025449275476216081715169325217280235216647711979970139703914355062134930924037807833847617640743141935224831124855882867060868642599695448227841557392727523191420926955098719732855128288647952817785917240393787348772995522459164096762733254702563468941538544578114728869302540259054486331869024563427968098468484917091895782962082943279071361571288413630537571548974620496770966278673854886881548951288749734037788205129342377545097676294512750841600898157091194611960551242456277300868701823619004035478664489816391751024217688143362543634629220058850663891,17695080486800426806375444677456249736579158389009446973633311893116250820162357490179741457873841064492950937888590515670757376574011210804649592834668535116073678926471893418750412145772546689165939959683399838049966069934689699154790224537349802746126017097426683504567036798393679959183700348233960787701832693054975844665526093572272964945525490716324595833719527519153125953937020244794948472102277138042922336995630860205175798987036596039412832512165130052692569627646840731022905327284056514060280739859186595818985219830493970821439388503387977624506813469763958334269502277239006747307928906600443673729601585844624433321734992626765567387466638547183509990611309152636777509226056618904950546161769758973356535545526328151663430228312794971361831826191149994225068557109706163939989984782648312068347887914980923776838578943586830813385812095677,30139014663918402935967218152916610088167945163210394960790998243141500916335894755091807906106481124537350789768209246312831871697593530093021904025983898510852379102760454557205440953119980959363249018835852397427144813886666307971941957976484242346449032589705158699967435999298680967603223212332802707538933319638240394269226292623027814725959155274140489098552571904628926193073526724487338493902908964373709447719792620068958517769028478340196950937736157659542094282183274044413296518875287348750771796278455698995404395936201332904180922296415565213952120389558833604953729975300055601877600915907294924894959618780262514577739893323591337961573754235544894687022381952179033911165121979206788061933613736857023557297416851980897249721737677711828175062378330812281629503972137910401338407624701521707591069205918657404491760628999064601026805388901,51234023372275128418969247283328783773042862316718219404451039039354484191808583766162279461447201059910582242163177106805340030428959441476651161993828435940273749977532748447945894430246490371133747541395302160512311818425726305522885800737340045462345395591002498155149005349593615724653503570645142658066822104358323314773097050868954155324841792489335094286419427718976962542834870928538022350822677043277502167193683651581448642769210827944739463980853376951047485278765676874817667999453559818579051234601092749228789657862491017734256467553051808012130299487964457070768124595450230957198846110663257504896956058074546602001940606392793304103999740410560297052213158358541864173681920732349222269492203103670083380931419182212770632655373013766804073333757124753420018534392310470029838317335443773061967306196724302553321488560484163056853093749517,87280166498799605590773157961815906446690426275342378546004156636936295886007291321028394767959692131120780692397780945055225405210130080931630946019055643015753020425210700355217206301680646181453392532231103044239083861495327083956200797662776491391636500416424448603744133066131479196338572579551973174757423145204486883829886035442094062585663877328362761185511885639809262895026210351049427229490468657966418000313310587173448752638290336206431741656438505051290859273769773533268750412838761813633510835585083860080721617996006774160186689993673075891235909957754939644430440777037088876725059753464713329665787439581751232923543834294874884080674264320784752042462757178642216191273242864196591796028926926143941104358752398319183065191952538007900464834704306424969206776995871889071882134983305779393295726032817626967614190602898557561205395356214]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def val (rows : Array ℕ) (n i : ℕ) : ℕ := ((rows.getD n 0) >>> (19*i)) % 524288

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def total (rows : Array ℕ) (n : ℕ) (w : List ℕ) : ℕ :=
  w.foldl (fun a i => a + val rows n i) 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def step (n : ℕ) : Bool := (List.range 150).all (fun i =>
  (val lengths (n+1) i == total lengths n (phi i)) &&
  (val ones (n+1) i == total ones n (phi i)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem base : (List.range 150).all (fun i =>
  (val lengths 0 i == (code i).length) &&
  (val ones 0 i == (code i).count true)) = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step0 : step 0 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem group0 : (List.range' 0 5).all step = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem group1 : (List.range' 5 5).all step = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem group2 : (List.range' 10 5).all step = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem group3 : (List.range' 15 5).all step = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem interval : (List.range 150).all (fun i =>
  25 * val lengths 20 i < 84 * val ones 20 i &&
  67 * val ones 20 i < 20 * val lengths 20 i) = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem narrow : (List.range 150).all (fun i =>
  29765 * val lengths 20 i ≤ 100000 * val ones 20 i &&
  100000 * val ones 20 i ≤ 29796 * val lengths 20 i) = true := by decide


end A289167Packed
namespace A289167Vectors

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def iterate (F : ℕ → List ℕ) (base : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0,i => base i
  | n+1,i => ((F i).map (iterate F base n)).sum

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem vector_induction (F : ℕ → List ℕ) (base : ℕ → ℕ) (V : ℕ → ℕ → ℕ)
    (hbase : ∀ i < 150, V 0 i = base i)
    (hclosed : ∀ i < 150, ∀ j ∈ F i, j < 150)
    (hstep : ∀ n < 20, ∀ i < 150,
      V (n+1) i = ((F i).map (V n)).sum) :
    ∀ n ≤ 20, ∀ i < 150, iterate F base n i = V n i := by
  intro n hn
  induction n with
  | zero => intro i hi; simpa [iterate] using (hbase i hi).symm
  | succ n ih =>
    intro i hi
    have hn' : n ≤ 20 := by omega
    have hs : n < 20 := by omega
    rw [hstep n hs i hi]
    simp only [iterate]
    apply congrArg List.sum
    apply List.map_congr_left
    intro j hj
    exact ih hn' j (hclosed i hi j hj)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def word (F : ℕ → List ℕ) : ℕ → ℕ → List ℕ
  | 0,i => [i]
  | n+1,i => (F i).flatMap (word F n)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem length_word (F : ℕ → List ℕ) (code : ℕ → List Bool) (n i : ℕ) :
    ((word F n i).flatMap code).length = iterate F (fun j => (code j).length) n i := by
  induction n generalizing i with
  | zero => simp [word,iterate]
  | succ n ih => simp [word,iterate,List.flatMap_assoc,List.length_flatMap,ih]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ones_word (F : ℕ → List ℕ) (code : ℕ → List Bool) (n i : ℕ) :
    ((word F n i).flatMap code).count true = iterate F (fun j => (code j).count true) n i := by
  induction n generalizing i with
  | zero => simp [word,iterate]
  | succ n ih => simp [word,iterate,List.flatMap_assoc,List.count_flatMap,ih,Function.comp_def]

end A289167Vectors

namespace A289167ConcreteCounts

open A289167Packed A289167Vectors


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem steps (n : ℕ) (hn : n < 20) : step n = true := by
  by_cases h5 : n < 5
  · exact List.all_eq_true.mp group0 n (by simp [List.mem_range'_1]; omega)
  · by_cases h10 : n < 10
    · exact List.all_eq_true.mp group1 n (by simp [List.mem_range'_1]; omega)
    · by_cases h15 : n < 15
      · exact List.all_eq_true.mp group2 n (by simp [List.mem_range'_1]; omega)
      · exact List.all_eq_true.mp group3 n (by simp [List.mem_range'_1]; omega)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem phi_closed (i : ℕ) (_ : i < 150) (j : ℕ) (hj : j ∈ phi i) : j < 150 := by
  have ha := Nat.mod_lt (datum i) (by decide : 0 < 150)
  have hb := Nat.mod_lt (datum i / 150) (by decide : 0 < 151)
  unfold phi at hj
  dsimp only at hj
  split at hj <;> simp_all <;> omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem total_eq (rows : Array ℕ) (n : ℕ) (w : List ℕ) :
    total rows n w = (w.map (val rows n)).sum := by
  simp [total,List.sum_eq_foldl,List.foldl_map]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem base_length (i : ℕ) (hi : i < 150) : val lengths 0 i = (code i).length := by
  have h := List.all_eq_true.mp base i (List.mem_range.mpr hi)
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem base_ones (i : ℕ) (hi : i < 150) : val ones 0 i = (code i).count true := by
  have h := List.all_eq_true.mp base i (List.mem_range.mpr hi)
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem length_step (n : ℕ) (hn : n < 20) (i : ℕ) (hi : i < 150) :
    val lengths (n+1) i = ((phi i).map (val lengths n)).sum := by
  have h := List.all_eq_true.mp (steps n hn) i (List.mem_range.mpr hi)
  simp only [step, Bool.and_eq_true, beq_iff_eq] at h
  simpa [total_eq] using h.1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ones_step (n : ℕ) (hn : n < 20) (i : ℕ) (hi : i < 150) :
    val ones (n+1) i = ((phi i).map (val ones n)).sum := by
  have h := List.all_eq_true.mp (steps n hn) i (List.mem_range.mpr hi)
  simp only [step, Bool.and_eq_true, beq_iff_eq] at h
  simpa [total_eq] using h.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem actual_length (i : ℕ) (hi : i < 150) :
    ((word phi 20 i).flatMap code).length = val lengths 20 i := by
  rw [length_word]
  exact vector_induction phi (fun j => (code j).length) (val lengths)
    base_length phi_closed length_step 20 (by omega) i hi

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem actual_ones (i : ℕ) (hi : i < 150) :
    ((word phi 20 i).flatMap code).count true = val ones 20 i := by
  rw [ones_word]
  exact vector_induction phi (fun j => (code j).count true) (val ones)
    base_ones phi_closed ones_step 20 (by omega) i hi

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tile_narrow (i : ℕ) (hi : i < 150) :
    29765 * ((word phi 20 i).flatMap code).length ≤
      100000 * ((word phi 20 i).flatMap code).count true ∧
    100000 * ((word phi 20 i).flatMap code).count true ≤
      29796 * ((word phi 20 i).flatMap code).length := by
  rw [actual_length i hi, actual_ones i hi]
  have h := List.all_eq_true.mp narrow i (List.mem_range.mpr hi)
  simpa using h

end A289167ConcreteCounts

namespace A289167WordMap

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def word {α : Type*} (F : α → List α) : ℕ → α → List α
  | 0,a => [a]
  | n+1,a => (F a).flatMap (word F n)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem map_word {α β : Type*} (F : α → List α) (G : β → List β) (f : α → β)
    (h : ∀ a, (F a).map f = G (f a)) (n : ℕ) (a : α) :
    (word F n a).map f = word G n (f a) := by
  induction n generalizing a with
  | zero => simp [word]
  | succ n ih =>
    simp only [word,List.map_flatMap,← h,List.flatMap_map]
    apply List.flatMap_congr
    intro x hx
    exact ih x

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem coded_word {α β : Type*} (F : α → List α) (G : β → List β) (f : α → β)
    (h : ∀ a, (F a).map f = G (f a)) (code : β → List Bool) (n : ℕ) (a : α) :
    (word F n a).flatMap (fun x => code (f x)) = (word G n (f a)).flatMap code := by
  rw [← List.flatMap_map, map_word F G f h]

end A289167WordMap
open Filter Topology
open scoped BigOperators

open Filter Topology
open scoped BigOperators

open Filter Topology
open scoped BigOperators

open Filter Topology
open scoped BigOperators


open scoped BigOperators


open Filter Topology
open scoped BigOperators

open Filter Topology
open scoped BigOperators

open Filter Topology
open scoped BigOperators

open Filter Topology
open scoped BigOperators


open scoped BigOperators

namespace A289167Average

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem weighted_bounds {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w r : ι → ℝ) (j : ι) (lo hi α : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (hα : α ≤ w j) (hlo : ∀ i, lo ≤ r i) (hhi : ∀ i, r i ≤ hi) :
    α * r j + (1-α)*lo ≤ ∑ i, w i * r i ∧
      (∑ i, w i * r i) ≤ α * r j + (1-α)*hi := by
  have hslo : (∑ i, w i * (r i - lo)) = (∑ i, w i * r i) - lo := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul]
  have hshi : (∑ i, w i * (hi - r i)) = hi - (∑ i, w i * r i) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul]
  have hL : w j * (r j - lo) ≤ ∑ i, w i * (r i - lo) := by
    exact Finset.single_le_sum (fun i _ => mul_nonneg (hw i) (sub_nonneg.mpr (hlo i))) (Finset.mem_univ j)
  have hU : w j * (hi - r j) ≤ ∑ i, w i * (hi - r i) := by
    exact Finset.single_le_sum (fun i _ => mul_nonneg (hw i) (sub_nonneg.mpr (hhi i))) (Finset.mem_univ j)
  have hL' := mul_le_mul_of_nonneg_right hα (sub_nonneg.mpr (hlo j))
  have hU' := mul_le_mul_of_nonneg_right hα (sub_nonneg.mpr (hhi j))
  rw [hslo] at hL
  rw [hshi] at hU
  constructor <;> nlinarith

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pairwise_shrink {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ι → ℝ) (r : ι → ℝ) (j a b : ι) (lo hi α : ℝ)
    (hw : ∀ k i, 0 ≤ w k i) (hsum : ∀ k, ∑ i, w k i = 1)
    (hα : ∀ k, α ≤ w k j) (hlo : ∀ i, lo ≤ r i) (hhi : ∀ i, r i ≤ hi) :
    (∑ i, w a i * r i) - (∑ i, w b i * r i) ≤ (1-α)*(hi-lo) := by
  have ha := weighted_bounds (w a) r j lo hi α (hw a) (hsum a) (hα a) hlo hhi
  have hb := weighted_bounds (w b) r j lo hi α (hw b) (hsum b) (hα b) hlo hhi
  nlinarith [ha.2, hb.1]

end A289167Average


open Filter Topology

namespace A289167Contraction

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem blocks_contract (D : ℕ → ℝ) (p : ℕ) (q : ℝ)
    (hp : 0 < p) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hD0 : ∀ n, 0 ≤ D n) (hmono : Antitone D)
    (hcontract : ∀ n, D (n+p) ≤ q * D n) :
    Tendsto D atTop (𝓝 0) := by
  have hpow : Tendsto (fun k : ℕ => D 0 * q^k) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1)
  have hblock : ∀ k : ℕ, D (k*p) ≤ D 0 * q^k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h := hcontract (k*p)
      have hq := mul_le_mul_of_nonneg_left ih hq0
      rw [Nat.succ_mul, pow_succ]
      nlinarith
  apply Metric.tendsto_atTop.2
  intro ε hε
  obtain ⟨N,hN⟩ := (Metric.tendsto_atTop.1 hpow) ε hε
  refine ⟨N*p, ?_⟩
  intro n hn
  have hle := (hmono hn).trans (hblock N)
  have hN' := hN N (le_refl N)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (hD0 0) (pow_nonneg hq0 _))] at hN'
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hD0 n)]
  exact lt_of_le_of_lt hle hN'

end A289167Contraction


open Filter Topology

namespace A289167Nested

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nested_convergence (lo hi : ℕ → ℝ)
    (hlo : Monotone lo) (hhi : Antitone hi) (hle : ∀ n, lo n ≤ hi n)
    (hwidth : Tendsto (fun n => hi n - lo n) atTop (𝓝 0)) :
    ∃ m : ℝ, Tendsto lo atTop (𝓝 m) ∧ Tendsto hi atTop (𝓝 m) := by
  have hb : BddAbove (Set.range lo) := by
    refine ⟨hi 0, ?_⟩
    rintro _ ⟨n,rfl⟩
    exact (hle n).trans (hhi (Nat.zero_le n))
  let m := ⨆ n, lo n
  have hlim : Tendsto lo atTop (𝓝 m) := tendsto_atTop_ciSup hlo hb
  have hh := hlim.add hwidth
  have heq : (fun n => lo n + (hi n - lo n)) = hi := by
    funext n
    ring
  rw [heq] at hh
  exact ⟨m,hlim,by simpa using hh⟩

end A289167Nested

namespace A289167FiniteRatios

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ratio_converges {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (r : ℕ → ι → ℝ) (w W : ℕ → ι → ι → ℝ) (p : ℕ) (α : ℝ) (j : ι)
    (hp : 0 < p) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hw0 : ∀ n a b, 0 ≤ w n a b) (hws : ∀ n a, ∑ b, w n a b = 1)
    (hw : ∀ n a, r (n+1) a = ∑ b, w n a b * r n b)
    (hW0 : ∀ n a b, 0 ≤ W n a b) (hWs : ∀ n a, ∑ b, W n a b = 1)
    (hWa : ∀ n a, α ≤ W n a j)
    (hW : ∀ n a, r (n+p) a = ∑ b, W n a b * r n b) :
    ∃ m : ℝ, ∀ a, Tendsto (fun n => r n a) atTop (𝓝 m) := by
  let I : Finset ι := Finset.univ
  have hI : I.Nonempty := Finset.univ_nonempty
  let lo : ℕ → ℝ := fun n => I.inf' hI (r n)
  let hi : ℕ → ℝ := fun n => I.sup' hI (r n)
  have hlo (n : ℕ) (a : ι) : lo n ≤ r n a := by
    exact Finset.inf'_le (r n) (Finset.mem_univ a)
  have hhi (n : ℕ) (a : ι) : r n a ≤ hi n := by
    exact Finset.le_sup' (r n) (Finset.mem_univ a)
  have hle (n : ℕ) : lo n ≤ hi n := (hlo n j).trans (hhi n j)
  have hnext (n : ℕ) (a : ι) : lo n ≤ r (n+1) a ∧ r (n+1) a ≤ hi n := by
    have h := A289167Average.weighted_bounds (w n a) (r n) j (lo n) (hi n) 0
      (hw0 n a) (hws n a) (hw0 n a j) (hlo n) (hhi n)
    rw [hw n a]
    simpa using h
  have hlmono : Monotone lo := by
    apply monotone_nat_of_le_succ
    intro n
    apply Finset.le_inf'
    intro a ha
    exact (hnext n a).1
  have hhamono : Antitone hi := by
    apply antitone_nat_of_succ_le
    intro n
    apply Finset.sup'_le
    intro a ha
    exact (hnext n a).2
  let D : ℕ → ℝ := fun n => hi n - lo n
  have hD0 : ∀ n, 0 ≤ D n := fun n => sub_nonneg.mpr (hle n)
  have hDanti : Antitone D := by
    intro a b hab
    dsimp [D]
    have := hhamono hab
    have := hlmono hab
    linarith
  have hcontract : ∀ n, D (n+p) ≤ (1-α) * D n := by
    intro n
    obtain ⟨a,ha,haeq⟩ := Finset.exists_mem_eq_sup' hI (r (n+p))
    obtain ⟨b,hb,hbeq⟩ := Finset.exists_mem_eq_inf' hI (r (n+p))
    have hs := A289167Average.pairwise_shrink (W n) (r n) j a b (lo n) (hi n) α
      (hW0 n) (hWs n) (hWa n) (hlo n) (hhi n)
    rw [← hW n a, ← hW n b] at hs
    change hi (n+p) - lo (n+p) ≤ (1-α)*(hi n-lo n)
    simpa [hi,lo,haeq,hbeq] using hs
  have hD : Tendsto D atTop (𝓝 0) :=
    A289167Contraction.blocks_contract D p (1-α) hp (by linarith) (by linarith) hD0 hDanti hcontract
  obtain ⟨m,hl,hh⟩ := A289167Nested.nested_convergence lo hi hlmono hhamono hle hD
  refine ⟨m, ?_⟩
  intro a
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hh
    (Filter.Eventually.of_forall (fun n => hlo n a))
    (Filter.Eventually.of_forall (fun n => hhi n a))

end A289167FiniteRatios


open scoped BigOperators

namespace A289167Normalize

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem normalized {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c L O : ι → ℝ) (den num : ℝ)
    (hL : ∀ i, 0 < L i) (hden : 0 < den)
    (hsden : ∑ i, c i * L i = den) (hsnum : ∑ i, c i * O i = num) :
    (∑ i, c i * L i / den) = 1 ∧
    (∑ i, (c i * L i / den) * (O i / L i)) = num / den := by
  constructor
  · rw [← Finset.sum_div, hsden, div_self (ne_of_gt hden)]
  · have heq : ∀ i, (c i * L i / den) * (O i / L i) = c i * O i / den := by
      intro i
      field_simp [ne_of_gt (hL i), ne_of_gt hden]
      <;> ring
    simp_rw [heq, ← Finset.sum_div, hsnum]

end A289167Normalize


namespace A289167WeightLower

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lower {B L M D : ℝ} (hB : 1 ≤ B) (hL : 0 < L) (hM : L ≤ M)
    (hD : 0 < D) (hbound : D ≤ B*B*L) :
    1 / (B*B) ≤ M / D := by
  have hBp : 0 < B := by linarith
  have hBp2 : 0 < B*B := mul_pos hBp hBp
  apply (div_le_div_iff₀ hBp2 hD).2
  have hmul := mul_le_mul_of_nonneg_left hM hBp2.le
  nlinarith

end A289167WeightLower

namespace A289167WeightedLimit

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem converge {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (L O : ℕ → ι → ℝ) (M : ℕ → ι → ι → ℝ) (p : ℕ) (B : ℝ) (j : ι)
    (hp : 0 < p) (hB : 1 ≤ B)
    (hL : ∀ n a, 0 < L n a) (hM0 : ∀ k a b, 0 ≤ M k a b)
    (hden : ∀ n k a, L (n+k) a = ∑ b, M k a b * L n b)
    (hnum : ∀ n k a, O (n+k) a = ∑ b, M k a b * O n b)
    (hanchor : ∀ a, 1 ≤ M p a j) (hsum : ∀ a, ∑ b, M p a b ≤ B)
    (hcomp : ∀ n a b, L (n+p) a ≤ B * L (n+p) b) :
    ∃ m : ℝ, ∀ a, Tendsto (fun n => O (n+p) a / L (n+p) a) atTop (𝓝 m) := by
  let r : ℕ → ι → ℝ := fun n a => O (n+p) a / L (n+p) a
  let weight : ℕ → ℕ → ι → ι → ℝ := fun k n a b =>
    M k a b * L (n+p) b / L ((n+p)+k) a
  let w := weight 1
  let W := weight p
  let α : ℝ := 1/(B*B)
  have hBp : 0 < B := by linarith
  have hB2 : 0 < B*B := mul_pos hBp hBp
  have hα0 : 0 < α := div_pos zero_lt_one hB2
  have hα1 : α ≤ 1 := by
    dsimp [α]
    apply (div_le_one hB2).2
    nlinarith
  have hweight0 (k n : ℕ) (a b : ι) : 0 ≤ weight k n a b := by
    exact div_nonneg (mul_nonneg (hM0 k a b) (hL (n+p) b).le) (hL ((n+p)+k) a).le
  have hnorm (k n : ℕ) (a : ι) :
      (∑ b, weight k n a b) = 1 ∧
      (∑ b, weight k n a b * r n b) = r (n+k) a := by
    have hD := (hden (n+p) k a).symm
    have hN := (hnum (n+p) k a).symm
    have h := A289167Normalize.normalized (M k a) (L (n+p)) (O (n+p))
      (L ((n+p)+k) a) (O ((n+p)+k) a) (hL (n+p)) (hL ((n+p)+k) a) hD hN
    simpa [weight,r,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h
  have hbound (n : ℕ) (a : ι) : L ((n+p)+p) a ≤ B*B*L (n+p) j := by
    rw [hden]
    calc
      (∑ b, M p a b * L (n+p) b) ≤
          ∑ b, M p a b * (B * L (n+p) j) := by
            apply Finset.sum_le_sum
            intro b hb
            exact mul_le_mul_of_nonneg_left (hcomp n b j) (hM0 p a b)
      _ = (∑ b, M p a b) * (B * L (n+p) j) := by rw [Finset.sum_mul]
      _ ≤ B*B*L (n+p) j := by
            have h := mul_le_mul_of_nonneg_right (hsum a) (mul_nonneg hBp.le (hL (n+p) j).le)
            nlinarith
  have hanchor' (n : ℕ) (a : ι) : L (n+p) j ≤ M p a j * L (n+p) j := by
    nlinarith [hanchor a, hL (n+p) j]
  have hweightlower (n : ℕ) (a : ι) : α ≤ W n a j := by
    exact A289167WeightLower.lower hB (hL (n+p) j) (hanchor' n a)
      (hL ((n+p)+p) a) (hbound n a)
  apply A289167FiniteRatios.ratio_converges r w W p α j hp hα0 hα1
  · exact hweight0 1
  · intro n a; exact (hnorm 1 n a).1
  · intro n a; simpa [w] using (hnorm 1 n a).2.symm
  · exact hweight0 p
  · intro n a; exact (hnorm p n a).1
  · exact hweightlower
  · intro n a; exact (hnorm p n a).2.symm

end A289167WeightedLimit


namespace A289167Word

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def word {α : Type*} (F : α → List α) : ℕ → α → List α
  | 0,a => [a]
  | n+1,a => (F a).flatMap (word F n)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem word_add {α : Type*} (F : α → List α) (n k : ℕ) (a : α) :
    word F (n+k) a = (word F k a).flatMap (word F n) := by
  induction k generalizing a with
  | zero => simp [word]
  | succ k ih =>
    simp only [Nat.add_succ,word,List.flatMap_assoc]
    exact List.flatMap_congr (fun x _ => ih x)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def lengthCode {α : Type*} (F : α → List α) (code : α → List Bool) (n : ℕ) (a : α) : ℕ :=
  ((word F n a).flatMap code).length

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def onesCode {α : Type*} (F : α → List α) (code : α → List Bool) (n : ℕ) (a : α) : ℕ :=
  ((word F n a).flatMap code).count true

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lengthCode_add {α : Type*} (F : α → List α) (code : α → List Bool) (n k : ℕ) (a : α) :
    lengthCode F code (n+k) a = ((word F k a).map (lengthCode F code n)).sum := by
  simp [lengthCode,word_add,List.flatMap_assoc,List.length_flatMap]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x hx
  simp [lengthCode,List.length_flatMap]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem onesCode_add {α : Type*} (F : α → List α) (code : α → List Bool) (n k : ℕ) (a : α) :
    onesCode F code (n+k) a = ((word F k a).map (onesCode F code n)).sum := by
  simp [onesCode,word_add,List.flatMap_assoc,List.count_flatMap,Function.comp_def]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x hx
  simp [onesCode,List.count_flatMap,Function.comp_def]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem word_nonempty {α : Type*} (F : α → List α) (hF : ∀ a, F a ≠ []) :
    ∀ n a, word F n a ≠ [] := by
  intro n
  induction n with
  | zero => intro a; simp [word]
  | succ n ih =>
    intro a
    obtain ⟨b,hb⟩ := List.exists_mem_of_ne_nil (F a) (hF a)
    intro he
    have hb' := (List.flatMap_eq_nil_iff.mp he) b hb
    exact ih b hb'

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lengthCode_pos {α : Type*} (F : α → List α) (code : α → List Bool)
    (hF : ∀ a, F a ≠ []) (hg : ∀ a, code a ≠ []) (n : ℕ) (a : α) :
    0 < lengthCode F code n a := by
  have hw := word_nonempty F hF n a
  obtain ⟨b,hb⟩ := List.exists_mem_of_ne_nil (word F n a) hw
  apply List.length_pos_iff.mpr
  intro he
  exact hg b ((List.flatMap_eq_nil_iff.mp he) b hb)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lengths_comparable {α : Type*} (F : α → List α) (code : α → List Bool)
    (p B : ℕ) (hprim : ∀ a b, b ∈ word F p a)
    (hB : ∀ a, (word F p a).length ≤ B) (n : ℕ) (a b : α) :
    lengthCode F code (n+p) a ≤ B * lengthCode F code (n+p) b := by
  have hsingle (j : α) : lengthCode F code n j ≤ lengthCode F code (n+p) b := by
    rw [lengthCode_add]
    apply List.le_sum_of_mem
    exact List.mem_map.mpr ⟨j,hprim b j,rfl⟩
  rw [lengthCode_add]
  have hsum := List.sum_le_card_nsmul ((word F p a).map (lengthCode F code n))
    (lengthCode F code (n+p) b) (by
      intro x hx
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
      exact hsingle j)
  have hsum' : ((word F p a).map (lengthCode F code n)).sum ≤
      (word F p a).length * lengthCode F code (n+p) b := by simpa using hsum
  have hb := Nat.mul_le_mul_right (lengthCode F code (n+p) b) (hB a)
  exact hsum'.trans hb

end A289167Word


open scoped BigOperators

namespace A289167ListWeight

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sum_eq_count_sum {α : Type*} [Fintype α] [DecidableEq α]
    (w : List α) (f : α → ℝ) :
    (w.map f).sum = ∑ a, (w.count a : ℝ) * f a := by
  induction w with
  | nil => simp
  | cons x xs ih =>
    simp [List.count_cons, Nat.cast_add, add_mul, Finset.sum_add_distrib, ← ih, add_comm]

end A289167ListWeight

namespace A289167Sums

open A289167Word

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem length_sum {α : Type*} [Fintype α] [DecidableEq α]
    (F : α → List α) (code : α → List Bool) (n k : ℕ) (a : α) :
    (lengthCode F code (n+k) a : ℝ) =
      ∑ b, ((word F k a).count b : ℝ) * (lengthCode F code n b : ℝ) := by
  rw [lengthCode_add]
  have h := A289167ListWeight.sum_eq_count_sum (word F k a) (fun b => (lengthCode F code n b : ℝ))
  simpa [Function.comp_def] using h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ones_sum {α : Type*} [Fintype α] [DecidableEq α]
    (F : α → List α) (code : α → List Bool) (n k : ℕ) (a : α) :
    (onesCode F code (n+k) a : ℝ) =
      ∑ b, ((word F k a).count b : ℝ) * (onesCode F code n b : ℝ) := by
  rw [onesCode_add]
  have h := A289167ListWeight.sum_eq_count_sum (word F k a) (fun b => (onesCode F code n b : ℝ))
  simpa [Function.comp_def] using h

end A289167Sums

namespace A289167MorphicLimit

open A289167Word

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tile_densities_converge {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (F : ι → List ι) (code : ι → List Bool) (p B : ℕ)
    (hp : 0 < p) (hB : 0 < B)
    (hF : ∀ a, F a ≠ []) (hcode : ∀ a, code a ≠ [])
    (hprim : ∀ a b, b ∈ word F p a)
    (hbound : ∀ a, (word F p a).length ≤ B) :
    ∃ ρ : ℝ, ∀ a, Tendsto (fun n => (onesCode F code n a : ℝ) /
      (lengthCode F code n a : ℝ)) atTop (𝓝 ρ) := by
  let L : ℕ → ι → ℝ := fun n a => lengthCode F code n a
  let O : ℕ → ι → ℝ := fun n a => onesCode F code n a
  let M : ℕ → ι → ι → ℝ := fun k a b => (word F k a).count b
  let j : ι := Classical.choice (inferInstance : Nonempty ι)
  have hL (n : ℕ) (a : ι) : 0 < L n a := by
    change (0 : ℝ) < (lengthCode F code n a : ℝ)
    exact_mod_cast lengthCode_pos F code hF hcode n a
  have hM0 (k : ℕ) (a b : ι) : 0 ≤ M k a b := by positivity
  have hden (n k : ℕ) (a : ι) : L (n+k) a = ∑ b, M k a b * L n b := by
    exact A289167Sums.length_sum F code n k a
  have hnum (n k : ℕ) (a : ι) : O (n+k) a = ∑ b, M k a b * O n b := by
    exact A289167Sums.ones_sum F code n k a
  have hanchor (a : ι) : 1 ≤ M p a j := by
    have hn : 0 < (word F p a).count j := List.count_pos_iff.mpr (hprim a j)
    have hn' : 1 ≤ (word F p a).count j := by omega
    change (1 : ℝ) ≤ ((word F p a).count j : ℝ)
    exact_mod_cast hn'
  have hsum (a : ι) : (∑ b, M p a b) ≤ (B : ℝ) := by
    have h := A289167ListWeight.sum_eq_count_sum (word F p a) (fun _ => (1 : ℝ))
    have heq : (∑ b, M p a b) = ((word F p a).length : ℝ) := by
      simpa [M] using h.symm
    rw [heq]
    exact_mod_cast hbound a
  have hcomp (n : ℕ) (a b : ι) : L (n+p) a ≤ (B : ℝ) * L (n+p) b := by
    change (lengthCode F code (n+p) a : ℝ) ≤ (B : ℝ) * (lengthCode F code (n+p) b : ℝ)
    exact_mod_cast lengths_comparable F code p B hprim hbound n a b
  have hB' : (1 : ℝ) ≤ B := by exact_mod_cast hB
  obtain ⟨ρ,hρ⟩ := A289167WeightedLimit.converge L O M p (B : ℝ) j hp hB'
    hL hM0 hden hnum hanchor hsum hcomp
  refine ⟨ρ, ?_⟩
  intro a
  have h := hρ a
  apply (tendsto_add_atTop_iff_nat p).1
  simpa [L,O] using h

end A289167MorphicLimit


namespace A289167TilePrefix

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bounds {α : Type*} (tile : α → List Bool) (w : List α) (lo hi B : ℝ)
    (hlo0 : 0 ≤ lo) (hlo1 : lo ≤ 1) (hhi0 : 0 ≤ hi) (hB0 : 0 ≤ B)
    (htlo : ∀ a, lo * (tile a).length ≤ ((tile a).count true : ℝ))
    (hthi : ∀ a, ((tile a).count true : ℝ) ≤ hi * (tile a).length)
    (hB : ∀ a, ((tile a).length : ℝ) ≤ B)
    (p : List Bool) (hp : p <+: w.flatMap tile) :
    lo * p.length ≤ (p.count true : ℝ) + B ∧
      (p.count true : ℝ) ≤ hi * p.length + B := by
  induction w generalizing p with
  | nil =>
    simp only [List.flatMap_nil, List.prefix_nil] at hp
    subst p
    simpa using And.intro hB0 hB0
  | cons a w ih =>
    simp only [List.flatMap_cons] at hp
    rcases List.prefix_or_prefix_of_prefix hp (List.prefix_append (tile a) (w.flatMap tile)) with hshort | hlong
    · have hlenN := hshort.length_le
      have hlen : (p.length : ℝ) ≤ (tile a).length := by exact_mod_cast hlenN
      have hcountN := List.count_le_length (a := true) (l := p)
      have hcount : (p.count true : ℝ) ≤ p.length := by exact_mod_cast hcountN
      have hnon : (0 : ℝ) ≤ p.count true := by positivity
      have hlen0 : (0 : ℝ) ≤ p.length := by positivity
      have hb := hB a
      constructor <;> nlinarith
    · obtain ⟨q,hq⟩ := hlong
      have hqprefix : q <+: w.flatMap tile := by
        apply (List.prefix_append_right_inj (tile a)).mp
        simpa [hq] using hp
      have hrec := ih q hqprefix
      rw [← hq]
      simp only [List.length_append,List.count_append,Nat.cast_add]
      have h1 := htlo a
      have h2 := hthi a
      constructor <;> nlinarith [hrec.1,hrec.2]

end A289167TilePrefix


open Filter Topology

namespace A289167TilingLimit

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem squeeze_tilings (f lo hi : ℕ → ℝ) (ρ : ℝ)
    (hlo : Tendsto lo atTop (𝓝 ρ)) (hhi : Tendsto hi atTop (𝓝 ρ))
    (happrox : ∀ k, ∃ B : ℝ, ∀ᶠ n : ℕ in atTop,
      lo k - B / n ≤ f n ∧ f n ≤ hi k + B / n) :
    Tendsto f atTop (𝓝 ρ) := by
  apply Metric.tendsto_atTop.2
  intro ε hε
  have hε2 : 0 < ε/2 := by linarith
  obtain ⟨N1,hN1⟩ := (Metric.tendsto_atTop.1 hlo) (ε/2) hε2
  obtain ⟨N2,hN2⟩ := (Metric.tendsto_atTop.1 hhi) (ε/2) hε2
  let k := max N1 N2
  have hlk := hN1 k (le_max_left _ _)
  have hhk := hN2 k (le_max_right _ _)
  simp only [Real.dist_eq, abs_lt] at hlk hhk
  obtain ⟨B,hB⟩ := happrox k
  have hBlim : Tendsto (fun n : ℕ => B / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  obtain ⟨N3,hN3⟩ := (Metric.tendsto_atTop.1 hBlim) (ε/2) hε2
  obtain ⟨N4,hN4⟩ := Filter.eventually_atTop.1 hB
  refine ⟨max N3 N4, ?_⟩
  intro n hn
  have hn3 : N3 ≤ n := le_trans (le_max_left _ _) hn
  have hn4 : N4 ≤ n := le_trans (le_max_right _ _) hn
  have hb := hN3 n hn3
  have hs := hN4 n hn4
  simp only [Real.dist_eq, sub_zero, abs_lt] at hb
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [hlk.1,hlk.2,hhk.1,hhk.2,hb.1,hb.2,hs.1,hs.2]

end A289167TilingLimit


open Filter Topology

namespace A289167FiniteMinmax

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem limits {ι : Type*} [Fintype ι] [Nonempty ι] (r : ℕ → ι → ℝ) (ρ : ℝ)
    (hr : ∀ a, Tendsto (fun n => r n a) atTop (𝓝 ρ)) :
    Tendsto (fun n => Finset.univ.inf' Finset.univ_nonempty (r n)) atTop (𝓝 ρ) ∧
    Tendsto (fun n => Finset.univ.sup' Finset.univ_nonempty (r n)) atTop (𝓝 ρ) := by
  have hlo := Filter.Tendsto.finset_inf'_nhds_apply
    (s := (Finset.univ : Finset ι)) (f := fun a n => r n a) (g := fun _ => ρ)
    Finset.univ_nonempty (fun a _ => hr a)
  have hhi := Filter.Tendsto.finset_sup'_nhds_apply
    (s := (Finset.univ : Finset ι)) (f := fun a n => r n a) (g := fun _ => ρ)
    Finset.univ_nonempty (fun a _ => hr a)
  constructor
  · simpa using hlo
  · simpa using hhi

end A289167FiniteMinmax

namespace A289167WordDensity

open A289167Word

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem density_from_tilings {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (F : ι → List ι) (code : ι → List Bool) (p B : ℕ)
    (hp : 0 < p) (hB : 0 < B)
    (hF : ∀ a, F a ≠ []) (hcode : ∀ a, code a ≠ [])
    (hprim : ∀ a b, b ∈ word F p a)
    (hbound : ∀ a, (word F p a).length ≤ B)
    (P : ℕ → List Bool) (hlen : ∀ n, (P n).length = n)
    (htiles : ∀ k n, ∃ w : List ι,
      P n <+: w.flatMap (fun a => (word F k a).flatMap code)) :
    ∃ ρ : ℝ, Tendsto (fun n => ((P n).count true : ℝ) / n) atTop (𝓝 ρ) ∧
      ∀ a, Tendsto (fun n => (onesCode F code n a : ℝ) /
        (lengthCode F code n a : ℝ)) atTop (𝓝 ρ) := by
  obtain ⟨ρ,hr⟩ := A289167MorphicLimit.tile_densities_converge F code p B hp hB hF hcode hprim hbound
  let tile : ℕ → ι → List Bool := fun k a => (word F k a).flatMap code
  let r : ℕ → ι → ℝ := fun k a => ((tile k a).count true : ℝ) / (tile k a).length
  let lo : ℕ → ℝ := fun k => Finset.univ.inf' Finset.univ_nonempty (r k)
  let hi : ℕ → ℝ := fun k => Finset.univ.sup' Finset.univ_nonempty (r k)
  have hr' (a : ι) : Tendsto (fun n => r n a) atTop (𝓝 ρ) := by
    simpa [r,tile,onesCode,lengthCode] using hr a
  have hlims := A289167FiniteMinmax.limits r ρ hr'
  have hlo (k : ℕ) (a : ι) : lo k ≤ r k a := Finset.inf'_le (r k) (Finset.mem_univ a)
  have hhi (k : ℕ) (a : ι) : r k a ≤ hi k := Finset.le_sup' (r k) (Finset.mem_univ a)
  have hpos (k : ℕ) (a : ι) : (0 : ℝ) < (tile k a).length := by
    have h := lengthCode_pos F code hF hcode k a
    exact_mod_cast h
  have hr0 (k : ℕ) (a : ι) : 0 ≤ r k a := by
    exact div_nonneg (by positivity) (hpos k a).le
  have hr1 (k : ℕ) (a : ι) : r k a ≤ 1 := by
    apply (div_le_one (hpos k a)).2
    exact_mod_cast (List.count_le_length (a := true) (l := tile k a))
  have hlo0 (k : ℕ) : 0 ≤ lo k := by
    apply Finset.le_inf'
    intro a ha
    exact hr0 k a
  let j : ι := Classical.choice (inferInstance : Nonempty ι)
  have hlo1 (k : ℕ) : lo k ≤ 1 := (hlo k j).trans (hr1 k j)
  have hhi0 (k : ℕ) : 0 ≤ hi k := (hr0 k j).trans (hhi k j)
  have happrox : ∀ k, ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      lo k - C / n ≤ ((P n).count true : ℝ) / n ∧
      ((P n).count true : ℝ) / n ≤ hi k + C / n := by
    intro k
    let C : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun a : ι => ((tile k a).length : ℝ))
    have hC (a : ι) : ((tile k a).length : ℝ) ≤ C := by
      change ((tile k a).length : ℝ) ≤ Finset.univ.sup' Finset.univ_nonempty (fun b : ι => ((tile k b).length : ℝ))
      exact Finset.le_sup' (fun b : ι => ((tile k b).length : ℝ)) (Finset.mem_univ a)
    have hC0 : 0 ≤ C := (show (0 : ℝ) ≤ (tile k j).length by positivity).trans (hC j)
    have htlo (a : ι) : lo k * (tile k a).length ≤ ((tile k a).count true : ℝ) := by
      exact (le_div_iff₀ (hpos k a)).mp (hlo k a)
    have hthi (a : ι) : ((tile k a).count true : ℝ) ≤ hi k * (tile k a).length := by
      exact (div_le_iff₀ (hpos k a)).mp (hhi k a)
    refine ⟨C, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    obtain ⟨w,hw⟩ := htiles k n
    have hb := A289167TilePrefix.bounds (tile k) w (lo k) (hi k) C
      (hlo0 k) (hlo1 k) (hhi0 k) hC0 htlo hthi hC (P n) hw
    rw [hlen n] at hb
    constructor
    · apply (le_div_iff₀ hnR).2
      have hnR' : (n : ℝ) ≠ 0 := ne_of_gt hnR
      field_simp [hnR']
      nlinarith [hb.1]
    · apply (div_le_iff₀ hnR).2
      have hnR' : (n : ℝ) ≠ 0 := ne_of_gt hnR
      field_simp [hnR']
      nlinarith [hb.2]
  refine ⟨ρ, ?_, hr⟩
  exact A289167TilingLimit.squeeze_tilings _ lo hi ρ hlims.1 hlims.2 happrox

end A289167WordDensity
namespace A289167ConcatBounds

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bounds {α : Type*} (tile : α → List Bool) (w : List α) (lo hi : ℝ)
    (hlo : ∀ a, lo * (tile a).length ≤ ((tile a).count true : ℝ))
    (hhi : ∀ a, ((tile a).count true : ℝ) ≤ hi * (tile a).length) :
    lo * (w.flatMap tile).length ≤ ((w.flatMap tile).count true : ℝ) ∧
    ((w.flatMap tile).count true : ℝ) ≤ hi * (w.flatMap tile).length := by
  induction w with
  | nil => simp
  | cons a w ih =>
    simp only [List.flatMap_cons,List.length_append,List.count_append,Nat.cast_add]
    have h1 := hlo a
    have h2 := hhi a
    constructor <;> nlinarith [ih.1,ih.2]

end A289167ConcatBounds

namespace A289167RatioBounds

open A289167Word

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem after_level {α : Type*} (F : α → List α) (code : α → List Bool)
    (hF : ∀ a, F a ≠ []) (hcode : ∀ a, code a ≠ []) (k n : ℕ) (hn : k ≤ n)
    (lo hi : ℝ)
    (hlo : ∀ a, lo * lengthCode F code k a ≤ (onesCode F code k a : ℝ))
    (hhi : ∀ a, (onesCode F code k a : ℝ) ≤ hi * lengthCode F code k a)
    (a : α) : lo ≤ (onesCode F code n a : ℝ) / lengthCode F code n a ∧
      (onesCode F code n a : ℝ) / lengthCode F code n a ≤ hi := by
  let tile : α → List Bool := fun b => (word F k b).flatMap code
  have htlo (b : α) : lo * (tile b).length ≤ ((tile b).count true : ℝ) := hlo b
  have hthi (b : α) : ((tile b).count true : ℝ) ≤ hi * (tile b).length := hhi b
  have hb := A289167ConcatBounds.bounds tile (word F (n-k) a) lo hi htlo hthi
  have hnEq : k + (n-k) = n := by omega
  have hw : (word F (n-k) a).flatMap tile = (word F n a).flatMap code := by
    dsimp [tile]
    rw [← List.flatMap_assoc, ← word_add, hnEq]
  rw [hw] at hb
  change lo * lengthCode F code n a ≤ (onesCode F code n a : ℝ) ∧
    (onesCode F code n a : ℝ) ≤ hi * lengthCode F code n a at hb
  have hp : (0 : ℝ) < lengthCode F code n a := by
    exact_mod_cast lengthCode_pos F code hF hcode n a
  constructor
  · exact (le_div_iff₀ hp).2 hb.1
  · exact (div_le_iff₀ hp).2 hb.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem limit_bounds {α : Type*} (F : α → List α) (code : α → List Bool)
    (hF : ∀ a, F a ≠ []) (hcode : ∀ a, code a ≠ []) (k : ℕ) (lo hi ρ : ℝ)
    (hlo : ∀ a, lo * lengthCode F code k a ≤ (onesCode F code k a : ℝ))
    (hhi : ∀ a, (onesCode F code k a : ℝ) ≤ hi * lengthCode F code k a)
    (a : α) (hlim : Tendsto (fun n => (onesCode F code n a : ℝ) /
      lengthCode F code n a) atTop (𝓝 ρ)) : lo ≤ ρ ∧ ρ ≤ hi := by
  have hevent : ∀ᶠ n : ℕ in atTop, lo ≤ (onesCode F code n a : ℝ) /
      lengthCode F code n a ∧ (onesCode F code n a : ℝ) / lengthCode F code n a ≤ hi := by
    filter_upwards [eventually_ge_atTop k] with n hn
    exact after_level F code hF hcode k n hn lo hi hlo hhi a
  constructor
  · exact le_of_tendsto_of_tendsto tendsto_const_nhds hlim (hevent.mono (fun _ h => h.1))
  · exact le_of_tendsto_of_tendsto hlim tendsto_const_nhds (hevent.mono (fun _ h => h.2))

end A289167RatioBounds

namespace A289167ConcreteInterval

open A289167Packed A289167Core A289167Concrete A289167Word A289167ConcreteCounts
open Filter Topology


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fin_coding (a : Fin 150) :
    (word F 20 a).flatMap coding = (A289167Vectors.word phi 20 a.val).flatMap code := by
  have h := A289167WordMap.coded_word F phi Fin.val F_map code 20 a
  exact h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fin_tile_narrow (a : Fin 150) :
    (29765 : ℝ) / 100000 * lengthCode F coding 20 a ≤ (onesCode F coding 20 a : ℝ) ∧
      (onesCode F coding 20 a : ℝ) ≤ (29796 : ℝ) / 100000 * lengthCode F coding 20 a := by
  have h := tile_narrow a.val a.isLt
  have he := fin_coding a
  have h1 : 29765 * ((word F 20 a).flatMap coding).length ≤
      100000 * ((word F 20 a).flatMap coding).count true := by simpa [he] using h.1
  have h2 : 100000 * ((word F 20 a).flatMap coding).count true ≤
      29796 * ((word F 20 a).flatMap coding).length := by simpa [he] using h.2
  have h1' : (29765 : ℝ) * ((word F 20 a).flatMap coding).length ≤
      100000 * ((word F 20 a).flatMap coding).count true := by exact_mod_cast h1
  have h2' : (100000 : ℝ) * ((word F 20 a).flatMap coding).count true ≤
      29796 * ((word F 20 a).flatMap coding).length := by exact_mod_cast h2
  simp only [lengthCode,onesCode]
  constructor <;> linarith

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem limit_narrow (ρ : ℝ)
    (hlim : ∀ a : Fin 150, Tendsto (fun n => (onesCode F coding n a : ℝ) /
      (lengthCode F coding n a : ℝ)) atTop (𝓝 ρ)) :
    (29765 : ℝ)/100000 ≤ ρ ∧ ρ ≤ (29796 : ℝ)/100000 := by
  exact A289167RatioBounds.limit_bounds F coding F_nonempty coding_nonempty 20 _ _ ρ
    (fun a => (fin_tile_narrow a).1) (fun a => (fin_tile_narrow a).2) root (hlim root)

end A289167ConcreteInterval


namespace A289167DFA

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def forbidden : List (List Bool) := [
  [false,false,false,true,true,false,false,true,true],
  [true,false,false,true,true,false,false,true,true],
  [true,false,true,false,true],
  [true,false,true,true],
  [true,true,false,false,true,false,false,true,true],
  [true,true,false,false,true,false,true],
  [true,true,false,true],
  [true,true,true]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def push (s : List Bool) (b : Bool) : Option (List Bool) :=
  let t := s ++ [b]
  if forbidden.any (fun f => decide (f <:+ t)) then none
  else some (t.drop (t.length - 8))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def emit : Option Bool → Bool → Option Bool × List Bool
  | none,b => (some b,[])
  | some false,false => (none,[false,false,true,false])
  | some false,true => (none,[true,false,false])
  | some true,false => (none,[false,false,true])
  | some true,true => (some true,[true])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pushMany (s : List Bool) (bs : List Bool) : Option (List Bool) :=
  bs.foldlM push s

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev State := List Bool × Option Bool × List Bool

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def update (x : State) (b : Bool) : Option (Option State) := do
  let si ← push x.1 b
  let (scanner, output) := emit x.2.1 b
  match pushMany x.2.2 output with
  | none => pure none
  | some so => pure (some (si,scanner,so))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def states0 : List State := [
  ([], none, []),
  ([false], some false, []),
  ([false,false], none, [false,false,true,false]),
  ([false,false,false], some false, [false,false,true,false]),
  ([false,false,false,false], none, [false,false,true,false,false,false,true,false]),
  ([false,false,false,false,false], some false, [false,false,true,false,false,false,true,false]),
  ([false,false,false,false,false,false], none, [false,false,true,false,false,false,true,false]),
  ([false,false,false,false,false,false,false], some false, [false,false,true,false,false,false,true,false]),
  ([false,false,false,false,false,false,false,false], none, [false,false,true,false,false,false,true,false]),
  ([false,false,false,false,false,false,false,false], some false, [false,false,true,false,false,false,true,false]),
  ([false,false,false,false,false,false,false,true], none, [false,false,false,true,false,true,false,false]),
  ([false,false,false,false,false,false,false,true], some true, [false,false,true,false,false,false,true,false]),
  ([false,false,false,false,false,false,true], some true, [false,false,true,false,false,false,true,false]),
  ([false,false,false,false,false,false,true,false], none, [false,false,false,true,false,false,false,true]),
  ([false,false,false,false,false,false,true,false], some false, [false,false,false,true,false,true,false,false]),
  ([false,false,false,false,false,false,true,true], some true, [false,false,false,true,false,true,false,false]),
  ([false,false,false,false,false,false,true,true], some true, [false,true,false,false,false,true,false,true]),
  ([false,false,false,false,false,true], none, [false,false,false,true,false,true,false,false]),
  ([false,false,false,false,false,true,false], some false, [false,false,false,true,false,true,false,false]),
  ([false,false,false,false,false,true,false,false], none, [false,true,false,false,false,false,true,false]),
  ([false,false,false,false,false,true,false,false], some false, [false,false,false,true,false,false,false,true]),
  ([false,false,false,false,false,true,false,true], none, [true,false,true,false,false,true,false,false]),
  ([false,false,false,false,false,true,false,true], some true, [false,false,false,true,false,false,false,true]),
  ([false,false,false,false,false,true,true], some true, [false,false,false,true,false,true,false,false]),
  ([false,false,false,false,false,true,true,false], none, [false,false,true,false,true,false,false,true])
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def states1 : List State := [
  ([false,false,false,false,false,true,true,false], none, [true,false,true,false,false,false,false,true]),
  ([false,false,false,false,true], some true, [false,false,true,false,false,false,true,false]),
  ([false,false,false,false,true,false], none, [false,false,false,true,false,false,false,true]),
  ([false,false,false,false,true,false,false], some false, [false,false,false,true,false,false,false,true]),
  ([false,false,false,false,true,false,false,false], none, [false,false,false,true,false,false,true,false]),
  ([false,false,false,false,true,false,false,false], some false, [false,true,false,false,false,false,true,false]),
  ([false,false,false,false,true,false,false,true], none, [true,false,false,false,true,true,false,false]),
  ([false,false,false,false,true,false,false,true], some true, [false,true,false,false,false,false,true,false]),
  ([false,false,false,false,true,false,true], some true, [false,false,false,true,false,false,false,true]),
  ([false,false,false,false,true,false,true,false], none, [true,false,false,false,true,false,false,true]),
  ([false,false,false,false,true,false,true,false], some false, [true,false,true,false,false,true,false,false]),
  ([false,false,false,false,true,true], some true, [false,true,false,false,false,true,false,true]),
  ([false,false,false,false,true,true,false], none, [false,false,true,false,true,false,false,true]),
  ([false,false,false,false,true,true,false,false], some false, [false,false,true,false,true,false,false,true]),
  ([false,false,false,false,true,true,false,false], some false, [true,false,true,false,false,false,false,true]),
  ([false,false,false,true], none, [false,false,true,false,true,false,false]),
  ([false,false,false,true,false], some false, [false,false,true,false,true,false,false]),
  ([false,false,false,true,false,false], none, [false,true,false,false,false,false,true,false]),
  ([false,false,false,true,false,false,false], some false, [false,true,false,false,false,false,true,false]),
  ([false,false,false,true,false,false,false,false], none, [false,false,true,false,false,false,true,false]),
  ([false,false,false,true,false,false,false,false], some false, [false,false,false,true,false,false,true,false]),
  ([false,false,false,true,false,false,false,true], none, [false,false,false,true,false,true,false,false]),
  ([false,false,false,true,false,false,false,true], some true, [false,false,false,true,false,false,true,false]),
  ([false,false,false,true,false,false,true], some true, [false,true,false,false,false,false,true,false]),
  ([false,false,false,true,false,false,true,false], none, [false,false,false,true,false,false,false,true])
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def states2 : List State := [
  ([false,false,false,true,false,false,true,false], some false, [true,false,false,false,true,true,false,false]),
  ([false,false,false,true,false,false,true,true], some true, [true,false,false,false,false,true,false,true]),
  ([false,false,false,true,false,false,true,true], some true, [true,false,false,false,true,true,false,false]),
  ([false,false,false,true,false,true], none, [true,false,true,false,false,true,false,false]),
  ([false,false,false,true,false,true,false], some false, [true,false,true,false,false,true,false,false]),
  ([false,false,false,true,false,true,false,false], none, [false,true,false,false,false,false,true,false]),
  ([false,false,false,true,false,true,false,false], some false, [true,false,false,false,true,false,false,true]),
  ([false,false,false,true,true], some true, [false,false,true,false,true,false,false]),
  ([false,false,false,true,true,false], none, [true,false,true,false,false,false,false,true]),
  ([false,false,false,true,true,false,false], some false, [true,false,true,false,false,false,false,true]),
  ([false,false,false,true,true,false,false,false], none, [false,false,false,true,false,false,true,false]),
  ([false,false,false,true,true,false,false,false], none, [true,false,false,true,false,false,true,false]),
  ([false,false,false,true,true,false,false,true], none, [false,false,false,false,true,true,false,false]),
  ([false,false,false,true,true,false,false,true], none, [false,true,false,false,true,true,false,false]),
  ([false,false,true], some true, [false,false,true,false]),
  ([false,false,true,false], none, [false,false,true,false,false,false,true]),
  ([false,false,true,false,false], some false, [false,false,true,false,false,false,true]),
  ([false,false,true,false,false,false], none, [false,false,false,true,false,false,true,false]),
  ([false,false,true,false,false,false,false], some false, [false,false,false,true,false,false,true,false]),
  ([false,false,true,false,false,false,false,false], none, [false,false,true,false,false,false,true,false]),
  ([false,false,true,false,false,false,false,false], some false, [false,false,true,false,false,false,true,false]),
  ([false,false,true,false,false,false,false,true], none, [true,false,false,true,false,true,false,false]),
  ([false,false,true,false,false,false,false,true], some true, [false,false,true,false,false,false,true,false]),
  ([false,false,true,false,false,false,true], some true, [false,false,false,true,false,false,true,false]),
  ([false,false,true,false,false,false,true,false], none, [true,false,false,true,false,false,false,true])
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def states3 : List State := [
  ([false,false,true,false,false,false,true,false], some false, [false,false,false,true,false,true,false,false]),
  ([false,false,true,false,false,false,true,true], some true, [false,false,false,true,false,true,false,false]),
  ([false,false,true,false,false,false,true,true], some true, [false,false,true,false,false,true,false,true]),
  ([false,false,true,false,false,true], none, [true,false,false,false,true,true,false,false]),
  ([false,false,true,false,false,true,false], some false, [true,false,false,false,true,true,false,false]),
  ([false,false,true,false,false,true,false,false], none, [true,true,false,false,false,false,true,false]),
  ([false,false,true,false,false,true,false,false], some false, [false,false,false,true,false,false,false,true]),
  ([false,false,true,false,false,true,false,true], none, [false,true,true,false,false,true,false,false]),
  ([false,false,true,false,false,true,false,true], some true, [false,false,false,true,false,false,false,true]),
  ([false,false,true,false,false,true,true], some true, [true,false,false,false,true,true,false,false]),
  ([false,false,true,false,false,true,true,false], none, [false,false,true,false,true,false,false,true]),
  ([false,false,true,false,false,true,true,false], none, [false,true,true,false,false,false,false,true]),
  ([false,false,true,false,true], some true, [false,false,true,false,false,false,true]),
  ([false,false,true,false,true,false], none, [true,false,false,false,true,false,false,true]),
  ([false,false,true,false,true,false,false], some false, [true,false,false,false,true,false,false,true]),
  ([false,false,true,false,true,false,false,false], none, [true,false,false,true,false,false,true,false]),
  ([false,false,true,false,true,false,false,false], some false, [false,true,false,false,false,false,true,false]),
  ([false,false,true,false,true,false,false,true], none, [false,true,false,false,true,true,false,false]),
  ([false,false,true,false,true,false,false,true], some true, [false,true,false,false,false,false,true,false]),
  ([false,false,true,true], some true, [false,false,true,false,true]),
  ([false,false,true,true,false], none, [false,false,true,false,true,false,false,true]),
  ([false,false,true,true,false,false], some false, [false,false,true,false,true,false,false,true]),
  ([false,false,true,true,false,false,false], none, [true,false,false,true,false,false,true,false]),
  ([false,false,true,true,false,false,false,false], some false, [false,false,false,true,false,false,true,false]),
  ([false,false,true,true,false,false,false,false], some false, [true,false,false,true,false,false,true,false])
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def states4 : List State := [
  ([false,false,true,true,false,false,false,true], some true, [false,false,false,true,false,false,true,false]),
  ([false,false,true,true,false,false,false,true], some true, [true,false,false,true,false,false,true,false]),
  ([false,false,true,true,false,false,true], none, [false,true,false,false,true,true,false,false]),
  ([false,false,true,true,false,false,true,false], some false, [false,false,false,false,true,true,false,false]),
  ([false,false,true,true,false,false,true,false], some false, [false,true,false,false,true,true,false,false]),
  ([false,false,true,true,false,false,true,true], some true, [false,true,false,false,true,true,false,false]),
  ([false,true], none, [true,false,false]),
  ([false,true,false], some false, [true,false,false]),
  ([false,true,false,false], none, [true,false,false,false,false,true,false]),
  ([false,true,false,false,false], some false, [true,false,false,false,false,true,false]),
  ([false,true,false,false,false,false], none, [false,false,true,false,false,false,true,false]),
  ([false,true,false,false,false,false,false], some false, [false,false,true,false,false,false,true,false]),
  ([false,true,false,false,false,false,false,false], none, [false,false,true,false,false,false,true,false]),
  ([false,true,false,false,false,false,false,false], some false, [false,false,true,false,false,false,true,false]),
  ([false,true,false,false,false,false,false,true], none, [false,false,false,true,false,true,false,false]),
  ([false,true,false,false,false,false,false,true], some true, [false,false,true,false,false,false,true,false]),
  ([false,true,false,false,false,false,true], some true, [false,false,true,false,false,false,true,false]),
  ([false,true,false,false,false,false,true,false], none, [false,false,false,true,false,false,false,true]),
  ([false,true,false,false,false,false,true,false], some false, [true,false,false,true,false,true,false,false]),
  ([false,true,false,false,false,false,true,true], some true, [false,true,false,false,false,true,false,true]),
  ([false,true,false,false,false,false,true,true], some true, [true,false,false,true,false,true,false,false]),
  ([false,true,false,false,false,true], none, [false,false,false,true,false,true,false,false]),
  ([false,true,false,false,false,true,false], some false, [false,false,false,true,false,true,false,false]),
  ([false,true,false,false,false,true,false,false], none, [false,true,false,false,false,false,true,false]),
  ([false,true,false,false,false,true,false,false], some false, [true,false,false,true,false,false,false,true])
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def states5 : List State := [
  ([false,true,false,false,false,true,false,true], none, [true,false,true,false,false,true,false,false]),
  ([false,true,false,false,false,true,false,true], some true, [true,false,false,true,false,false,false,true]),
  ([false,true,false,false,false,true,true], some true, [false,false,false,true,false,true,false,false]),
  ([false,true,false,false,false,true,true,false], none, [false,false,true,false,true,false,false,true]),
  ([false,true,false,false,false,true,true,false], none, [true,false,true,false,false,false,false,true]),
  ([false,true,false,false,true], some true, [true,false,false,false,false,true,false]),
  ([false,true,false,false,true,false], none, [false,false,false,true,false,false,false,true]),
  ([false,true,false,false,true,false,false], some false, [false,false,false,true,false,false,false,true]),
  ([false,true,false,false,true,false,false,false], none, [false,false,false,true,false,false,true,false]),
  ([false,true,false,false,true,false,false,false], some false, [true,true,false,false,false,false,true,false]),
  ([false,true,false,false,true,false,false,true], none, [true,false,false,false,true,true,false,false]),
  ([false,true,false,false,true,false,false,true], some true, [true,true,false,false,false,false,true,false]),
  ([false,true,false,false,true,false,true], some true, [false,false,false,true,false,false,false,true]),
  ([false,true,false,false,true,false,true,false], none, [true,false,false,false,true,false,false,true]),
  ([false,true,false,false,true,false,true,false], some false, [false,true,true,false,false,true,false,false]),
  ([false,true,false,false,true,true], some true, [true,false,false,false,false,true,false,true]),
  ([false,true,false,false,true,true,false], none, [false,false,true,false,true,false,false,true]),
  ([false,true,false,false,true,true,false,false], some false, [false,false,true,false,true,false,false,true]),
  ([false,true,false,false,true,true,false,false], some false, [false,true,true,false,false,false,false,true]),
  ([false,true,false,true], none, [true,false,false,true,false,false]),
  ([false,true,false,true,false], some false, [true,false,false,true,false,false]),
  ([false,true,false,true,false,false], none, [false,true,false,false,false,false,true,false]),
  ([false,true,false,true,false,false,false], some false, [false,true,false,false,false,false,true,false]),
  ([false,true,false,true,false,false,false,false], none, [false,false,true,false,false,false,true,false]),
  ([false,true,false,true,false,false,false,false], some false, [true,false,false,true,false,false,true,false])
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def states6 : List State := [
  ([false,true,false,true,false,false,false,true], none, [false,false,false,true,false,true,false,false]),
  ([false,true,false,true,false,false,false,true], some true, [true,false,false,true,false,false,true,false]),
  ([false,true,false,true,false,false,true], some true, [false,true,false,false,false,false,true,false]),
  ([false,true,false,true,false,false,true,false], none, [false,false,false,true,false,false,false,true]),
  ([false,true,false,true,false,false,true,false], some false, [false,true,false,false,true,true,false,false]),
  ([false,true,false,true,false,false,true,true], some true, [false,true,false,false,true,true,false,false]),
  ([false,true,false,true,false,false,true,true], some true, [true,false,false,false,false,true,false,true]),
  ([false,true,true], some true, [true,false,false]),
  ([false,true,true,false], none, [true,false,false,false,false,true]),
  ([false,true,true,false,false], some false, [true,false,false,false,false,true]),
  ([false,true,true,false,false,false], none, [false,false,false,true,false,false,true,false]),
  ([false,true,true,false,false,false,false], some false, [false,false,false,true,false,false,true,false]),
  ([false,true,true,false,false,false,false,false], none, [false,false,true,false,false,false,true,false]),
  ([false,true,true,false,false,false,false,true], none, [true,false,false,true,false,true,false,false]),
  ([false,true,true,false,false,false,true], some true, [false,false,false,true,false,false,true,false]),
  ([false,true,true,false,false,false,true,false], none, [true,false,false,true,false,false,false,true]),
  ([false,true,true,false,false,false,true,true], some true, [false,false,true,false,false,true,false,true]),
  ([false,true,true,false,false,true], none, [false,false,false,false,true,true,false,false]),
  ([false,true,true,false,false,true,false], some false, [false,false,false,false,true,true,false,false]),
  ([false,true,true,false,false,true,false,false], none, [true,true,false,false,false,false,true,false]),
  ([false,true,true,false,false,true,true], some true, [false,false,false,false,true,true,false,false]),
  ([false,true,true,false,false,true,true,false], none, [false,true,true,false,false,false,false,true]),
  ([true], some true, []),
  ([true,false], none, [false,false,true]),
  ([true,false,false], some false, [false,false,true])
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def states7 : List State := [
  ([true,false,false,false], none, [false,false,true,false,false,true,false]),
  ([true,false,false,false,false], some false, [false,false,true,false,false,true,false]),
  ([true,false,false,false,false,false], none, [false,false,true,false,false,false,true,false]),
  ([true,false,false,false,false,false,false], some false, [false,false,true,false,false,false,true,false]),
  ([true,false,false,false,false,false,false,false], none, [false,false,true,false,false,false,true,false]),
  ([true,false,false,false,false,false,false,false], some false, [false,false,true,false,false,false,true,false]),
  ([true,false,false,false,false,false,false,true], none, [false,false,false,true,false,true,false,false]),
  ([true,false,false,false,false,false,false,true], some true, [false,false,true,false,false,false,true,false]),
  ([true,false,false,false,false,false,true], some true, [false,false,true,false,false,false,true,false]),
  ([true,false,false,false,false,false,true,false], none, [false,false,false,true,false,false,false,true]),
  ([true,false,false,false,false,false,true,false], some false, [false,false,false,true,false,true,false,false]),
  ([true,false,false,false,false,false,true,true], some true, [false,false,false,true,false,true,false,false]),
  ([true,false,false,false,false,false,true,true], some true, [false,true,false,false,false,true,false,true]),
  ([true,false,false,false,false,true], none, [true,false,false,true,false,true,false,false]),
  ([true,false,false,false,false,true,false], some false, [true,false,false,true,false,true,false,false]),
  ([true,false,false,false,false,true,false,false], none, [false,true,false,false,false,false,true,false]),
  ([true,false,false,false,false,true,false,false], some false, [false,false,false,true,false,false,false,true]),
  ([true,false,false,false,false,true,false,true], none, [true,false,true,false,false,true,false,false]),
  ([true,false,false,false,false,true,false,true], some true, [false,false,false,true,false,false,false,true]),
  ([true,false,false,false,false,true,true], some true, [true,false,false,true,false,true,false,false]),
  ([true,false,false,false,false,true,true,false], none, [false,false,true,false,true,false,false,true]),
  ([true,false,false,false,false,true,true,false], none, [true,false,true,false,false,false,false,true]),
  ([true,false,false,false,true], some true, [false,false,true,false,false,true,false]),
  ([true,false,false,false,true,false], none, [true,false,false,true,false,false,false,true]),
  ([true,false,false,false,true,false,false], some false, [true,false,false,true,false,false,false,true])
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def states8 : List State := [
  ([true,false,false,false,true,false,false,false], none, [false,false,false,true,false,false,true,false]),
  ([true,false,false,false,true,false,false,false], some false, [false,true,false,false,false,false,true,false]),
  ([true,false,false,false,true,false,false,true], none, [true,false,false,false,true,true,false,false]),
  ([true,false,false,false,true,false,false,true], some true, [false,true,false,false,false,false,true,false]),
  ([true,false,false,false,true,false,true], some true, [true,false,false,true,false,false,false,true]),
  ([true,false,false,false,true,false,true,false], none, [true,false,false,false,true,false,false,true]),
  ([true,false,false,false,true,false,true,false], some false, [true,false,true,false,false,true,false,false]),
  ([true,false,false,false,true,true], some true, [false,false,true,false,false,true,false,true]),
  ([true,false,false,false,true,true,false], none, [false,false,true,false,true,false,false,true]),
  ([true,false,false,false,true,true,false,false], some false, [false,false,true,false,true,false,false,true]),
  ([true,false,false,false,true,true,false,false], some false, [true,false,true,false,false,false,false,true]),
  ([true,false,false,true], none, [false,false,true,true,false,false]),
  ([true,false,false,true,false], some false, [false,false,true,true,false,false]),
  ([true,false,false,true,false,false], none, [true,true,false,false,false,false,true,false]),
  ([true,false,false,true,false,false,false], some false, [true,true,false,false,false,false,true,false]),
  ([true,false,false,true,false,false,false,false], none, [false,false,true,false,false,false,true,false]),
  ([true,false,false,true,false,false,false,false], some false, [false,false,false,true,false,false,true,false]),
  ([true,false,false,true,false,false,false,true], none, [false,false,false,true,false,true,false,false]),
  ([true,false,false,true,false,false,false,true], some true, [false,false,false,true,false,false,true,false]),
  ([true,false,false,true,false,false,true], some true, [true,true,false,false,false,false,true,false]),
  ([true,false,false,true,false,false,true,false], none, [false,false,false,true,false,false,false,true]),
  ([true,false,false,true,false,false,true,false], some false, [true,false,false,false,true,true,false,false]),
  ([true,false,false,true,false,false,true,true], some true, [true,false,false,false,false,true,false,true]),
  ([true,false,false,true,false,false,true,true], some true, [true,false,false,false,true,true,false,false]),
  ([true,false,false,true,false,true], none, [false,true,true,false,false,true,false,false])
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def states9 : List State := [
  ([true,false,false,true,false,true,false], some false, [false,true,true,false,false,true,false,false]),
  ([true,false,false,true,false,true,false,false], none, [false,true,false,false,false,false,true,false]),
  ([true,false,false,true,false,true,false,false], some false, [true,false,false,false,true,false,false,true]),
  ([true,false,false,true,true], some true, [false,false,true,true,false,false]),
  ([true,false,false,true,true,false], none, [false,true,true,false,false,false,false,true]),
  ([true,false,false,true,true,false,false], some false, [false,true,true,false,false,false,false,true]),
  ([true,false,false,true,true,false,false,false], none, [false,false,false,true,false,false,true,false]),
  ([true,false,false,true,true,false,false,false], none, [true,false,false,true,false,false,true,false]),
  ([true,false,false,true,true,false,false,true], none, [false,false,false,false,true,true,false,false]),
  ([true,false,false,true,true,false,false,true], none, [false,true,false,false,true,true,false,false]),
  ([true,false,true], some true, [false,false,true]),
  ([true,false,true,false], none, [false,false,true,false,false,true]),
  ([true,false,true,false,false], some false, [false,false,true,false,false,true]),
  ([true,false,true,false,false,false], none, [true,false,false,true,false,false,true,false]),
  ([true,false,true,false,false,false,false], some false, [true,false,false,true,false,false,true,false]),
  ([true,false,true,false,false,false,false,false], none, [false,false,true,false,false,false,true,false]),
  ([true,false,true,false,false,false,false,false], some false, [false,false,true,false,false,false,true,false]),
  ([true,false,true,false,false,false,false,true], none, [true,false,false,true,false,true,false,false]),
  ([true,false,true,false,false,false,false,true], some true, [false,false,true,false,false,false,true,false]),
  ([true,false,true,false,false,false,true], some true, [true,false,false,true,false,false,true,false]),
  ([true,false,true,false,false,false,true,false], none, [true,false,false,true,false,false,false,true]),
  ([true,false,true,false,false,false,true,false], some false, [false,false,false,true,false,true,false,false]),
  ([true,false,true,false,false,false,true,true], some true, [false,false,false,true,false,true,false,false]),
  ([true,false,true,false,false,false,true,true], some true, [false,false,true,false,false,true,false,true]),
  ([true,false,true,false,false,true], none, [false,true,false,false,true,true,false,false])
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def states10 : List State := [
  ([true,false,true,false,false,true,false], some false, [false,true,false,false,true,true,false,false]),
  ([true,false,true,false,false,true,false,false], none, [true,true,false,false,false,false,true,false]),
  ([true,false,true,false,false,true,false,false], some false, [false,false,false,true,false,false,false,true]),
  ([true,false,true,false,false,true,false,true], none, [false,true,true,false,false,true,false,false]),
  ([true,false,true,false,false,true,false,true], some true, [false,false,false,true,false,false,false,true]),
  ([true,false,true,false,false,true,true], some true, [false,true,false,false,true,true,false,false]),
  ([true,false,true,false,false,true,true,false], none, [false,false,true,false,true,false,false,true]),
  ([true,false,true,false,false,true,true,false], none, [false,true,true,false,false,false,false,true]),
  ([true,true], some true, [true]),
  ([true,true,false], none, [true,false,false,true]),
  ([true,true,false,false], some false, [true,false,false,true]),
  ([true,true,false,false,false], none, [true,false,false,true,false,false,true,false]),
  ([true,true,false,false,false,false], some false, [true,false,false,true,false,false,true,false]),
  ([true,true,false,false,false,false,false], none, [false,false,true,false,false,false,true,false]),
  ([true,true,false,false,false,false,false,false], some false, [false,false,true,false,false,false,true,false]),
  ([true,true,false,false,false,false,false,true], some true, [false,false,true,false,false,false,true,false]),
  ([true,true,false,false,false,false,true], none, [true,false,false,true,false,true,false,false]),
  ([true,true,false,false,false,false,true,false], some false, [true,false,false,true,false,true,false,false]),
  ([true,true,false,false,false,false,true,true], some true, [true,false,false,true,false,true,false,false]),
  ([true,true,false,false,false,true], some true, [true,false,false,true,false,false,true,false]),
  ([true,true,false,false,false,true,false], none, [true,false,false,true,false,false,false,true]),
  ([true,true,false,false,false,true,false,false], some false, [true,false,false,true,false,false,false,true]),
  ([true,true,false,false,false,true,false,true], some true, [true,false,false,true,false,false,false,true]),
  ([true,true,false,false,false,true,true], some true, [false,false,true,false,false,true,false,true]),
  ([true,true,false,false,false,true,true,false], none, [false,false,true,false,true,false,false,true])
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def states11 : List State := [
  ([true,true,false,false,true], none, [true,false,false,true,true,false,false]),
  ([true,true,false,false,true,false], some false, [true,false,false,true,true,false,false]),
  ([true,true,false,false,true,false,false], none, [true,true,false,false,false,false,true,false]),
  ([true,true,false,false,true,false,false,false], some false, [true,true,false,false,false,false,true,false]),
  ([true,true,false,false,true,false,false,true], some true, [true,true,false,false,false,false,true,false]),
  ([true,true,false,false,true,true], some true, [true,false,false,true,true,false,false]),
  ([true,true,false,false,true,true,false], none, [false,true,true,false,false,false,false,true]),
  ([true,true,false,false,true,true,false,false], some false, [false,true,true,false,false,false,false,true])
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def states : List State := states0 ++ states1 ++ states2 ++ states3 ++ states4 ++ states5 ++ states6 ++ states7 ++ states8 ++ states9 ++ states10 ++ states11

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def correct (s : State) (b : Bool) : Bool :=
  match update s b with
  | none => true
  | some none => false
  | some (some v) => states.contains v

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert0 : states0.all (fun s => correct s false && correct s true) = true := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert1 : states1.all (fun s => correct s false && correct s true) = true := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert2 : states2.all (fun s => correct s false && correct s true) = true := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert3 : states3.all (fun s => correct s false && correct s true) = true := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert4 : states4.all (fun s => correct s false && correct s true) = true := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert5 : states5.all (fun s => correct s false && correct s true) = true := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert6 : states6.all (fun s => correct s false && correct s true) = true := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert7 : states7.all (fun s => correct s false && correct s true) = true := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert8 : states8.all (fun s => correct s false && correct s true) = true := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert9 : states9.all (fun s => correct s false && correct s true) = true := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert10 : states10.all (fun s => correct s false && correct s true) = true := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert11 : states11.all (fun s => correct s false && correct s true) = true := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certificate : states.all (fun s => correct s false && correct s true) = true := by
  simp only [states, List.all_append, cert0, cert1, cert2, cert3, cert4, cert5, cert6, cert7, cert8, cert9, cert10, cert11, Bool.and_self]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem correct_of_mem {x : State} (hx : x ∈ states) (b : Bool) : correct x b = true := by
  have h := List.all_eq_true.mp certificate x hx
  have h' : correct x false = true ∧ correct x true = true := by simpa using h
  cases b
  · exact h'.1
  · exact h'.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scan (st : Option Bool) : List Bool → List Bool
  | [] => []
  | b :: bs => (emit st b).2 ++ scan (emit st b).1 bs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def safe : List Bool → List Bool
  | false :: false :: t => [false,false,true,false] ++ safe t
  | false :: true :: t => [true,false,false] ++ safe t
  | true :: false :: t => [false,false,true] ++ safe t
  | true :: true :: t => true :: safe (true :: t)
  | [] => []
  | [_] => []

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem scan_eq_safe (bs : List Bool) : scan none bs = safe bs := by
  fun_induction safe bs <;> simp_all [scan, emit, safe]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem scan_preserves (bs : List Bool) (si so : List Bool) (st : Option Bool)
    (hx : (si,st,so) ∈ states) (si' : List Bool) (hi : pushMany si bs = some si') :
    ∃ so', pushMany so (scan st bs) = some so' := by
  induction bs generalizing si so st with
  | nil =>
    exact ⟨so,by simp [scan,pushMany]⟩
  | cons b bs ih =>
    have hc := correct_of_mem hx b
    cases hp : push si b with
    | none => simp [pushMany,hp] at hi
    | some sj =>
      cases he : emit st b with
      | mk st' out =>
        cases ho : pushMany so out with
        | none => simp [correct,update,hp,he,ho] at hc
        | some so' =>
          have hx' : (sj,st',so') ∈ states := by
            simpa [correct,update,hp,he,ho] using hc
          have hi' : pushMany sj bs = some si' := by simpa [pushMany,hp] using hi
          obtain ⟨so'',hout⟩ := ih sj so' st' hx' hi'
          refine ⟨so'',?_⟩
          have ho' : out.foldlM push so = some so' := ho
          simpa [scan,he,pushMany,List.foldlM_append,ho'] using hout

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start_mem : (([],none,[]) : State) ∈ states := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe_preserves (bs si : List Bool) (hi : pushMany [] bs = some si) :
    ∃ so, pushMany [] (safe bs) = some so := by
  simpa [scan_eq_safe] using scan_preserves bs [] [] none start_mem si hi

end A289167DFA


namespace A289167Potential

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def forbidden : List (List Bool) := [
  [false,false,false,true,true,false,false,true,true],
  [true,false,false,true,true,false,false,true,true],
  [true,false,true,false,true],
  [true,false,true,true],
  [true,true,false,false,true,false,false,true,true],
  [true,true,false,false,true,false,true],
  [true,true,false,true],
  [true,true,true]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def push (s : List Bool) (b : Bool) : Option (List Bool) :=
  let t := s ++ [b]
  if forbidden.any (fun f => decide (f <:+ t)) then none
  else some (t.drop (t.length - 8))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def weights : List (List Bool × ℤ) := [
  ([false,false,false,false,false,false,false,false], 230),
  ([false,false,false,false,false,false,false,true], 171),
  ([false,false,false,false,false,false,true,false], 171),
  ([false,false,false,false,false,false,true,true], 112),
  ([false,false,false,false,false,true,false,false], 171),
  ([false,false,false,false,false,true,false,true], 112),
  ([false,false,false,false,false,true,true,false], 112),
  ([false,false,false,false,true,false,false,false], 171),
  ([false,false,false,false,true,false,false,true], 112),
  ([false,false,false,false,true,false,true,false], 112),
  ([false,false,false,false,true,true,false,false], 112),
  ([false,false,false,true,false,false,false,false], 157),
  ([false,false,false,true,false,false,false,true], 98),
  ([false,false,false,true,false,false,true,false], 98),
  ([false,false,false,true,false,false,true,true], 39),
  ([false,false,false,true,false,true,false,false], 98),
  ([false,false,false,true,true,false,false,false], 112),
  ([false,false,false,true,true,false,false,true], 53),
  ([false,false,true,false,false,false,false,false], 171),
  ([false,false,true,false,false,false,false,true], 112),
  ([false,false,true,false,false,false,true,false], 82),
  ([false,false,true,false,false,false,true,true], 53),
  ([false,false,true,false,false,true,false,false], 112),
  ([false,false,true,false,false,true,false,true], 53),
  ([false,false,true,false,false,true,true,false], 64),
  ([false,false,true,false,true,false,false,false], 123),
  ([false,false,true,false,true,false,false,true], 64),
  ([false,false,true,true,false,false,false,false], 130),
  ([false,false,true,true,false,false,false,true], 71),
  ([false,false,true,true,false,false,true,false], 71),
  ([false,true,false,false,false,false,false,false], 196),
  ([false,true,false,false,false,false,false,true], 137),
  ([false,true,false,false,false,false,true,false], 137),
  ([false,true,false,false,false,false,true,true], 78),
  ([false,true,false,false,false,true,false,false], 107),
  ([false,true,false,false,false,true,false,true], 48),
  ([false,true,false,false,false,true,true,false], 78),
  ([false,true,false,false,true,false,false,false], 137),
  ([false,true,false,false,true,false,false,true], 78),
  ([false,true,false,false,true,false,true,false], 78),
  ([false,true,false,false,true,true,false,false], 80),
  ([false,true,false,true,false,false,false,false], 148),
  ([false,true,false,true,false,false,false,true], 89),
  ([false,true,false,true,false,false,true,false], 89),
  ([false,true,false,true,false,false,true,true], 30),
  ([false,true,true,false,false,false,false,false], 155),
  ([false,true,true,false,false,false,false,true], 96),
  ([false,true,true,false,false,false,true,false], 96),
  ([false,true,true,false,false,false,true,true], 37),
  ([false,true,true,false,false,true,false,false], 96),
  ([true,false,false,false,false,false,false,false], 205),
  ([true,false,false,false,false,false,false,true], 146),
  ([true,false,false,false,false,false,true,false], 146),
  ([true,false,false,false,false,false,true,true], 87),
  ([true,false,false,false,false,true,false,false], 146),
  ([true,false,false,false,false,true,false,true], 87),
  ([true,false,false,false,false,true,true,false], 87),
  ([true,false,false,false,true,false,false,false], 132),
  ([true,false,false,false,true,false,false,true], 73),
  ([true,false,false,false,true,false,true,false], 73),
  ([true,false,false,false,true,true,false,false], 87),
  ([true,false,false,true,false,false,false,false], 146),
  ([true,false,false,true,false,false,false,true], 87),
  ([true,false,false,true,false,false,true,false], 87),
  ([true,false,false,true,false,false,true,true], 44),
  ([true,false,false,true,false,true,false,false], 103),
  ([true,false,false,true,true,false,false,false], 105),
  ([true,false,false,true,true,false,false,true], 46),
  ([true,false,true,false,false,false,false,false], 173),
  ([true,false,true,false,false,false,false,true], 114),
  ([true,false,true,false,false,false,true,false], 114),
  ([true,false,true,false,false,false,true,true], 55),
  ([true,false,true,false,false,true,false,false], 114),
  ([true,false,true,false,false,true,false,true], 55),
  ([true,false,true,false,false,true,true,false], 55),
  ([true,true,false,false,false,false,false,false], 180),
  ([true,true,false,false,false,false,false,true], 121),
  ([true,true,false,false,false,false,true,false], 121),
  ([true,true,false,false,false,false,true,true], 62),
  ([true,true,false,false,false,true,false,false], 121),
  ([true,true,false,false,false,true,false,true], 62),
  ([true,true,false,false,false,true,true,false], 62),
  ([true,true,false,false,true,false,false,false], 121),
  ([true,true,false,false,true,false,false,true], 62)
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def potential (s : List Bool) : Option ℤ :=
  (weights.find? (fun x => x.1 == s)).map Prod.snd

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cost (b : Bool) : ℤ := if b then -34 else 25

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def verify (x : List Bool × ℤ) (b : Bool) : Bool :=
  match push x.1 b with
  | none => true
  | some t => match potential t with
    | none => false
    | some v => decide (0 ≤ v ∧ v ≤ x.2 + cost b)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem potential_certificate : weights.all (fun x => verify x false && verify x true) = true := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem potential_mem {s : List Bool} {p : ℤ} (h : potential s = some p) :
    (s,p) ∈ weights := by
  unfold potential at h
  cases hf : weights.find? (fun x => x.1 == s) with
  | none => simp [hf] at h
  | some x =>
    have hx := List.mem_of_find?_eq_some hf
    have hxs : x.1 = s := by simpa using List.find?_some hf
    have hxp : x.2 = p := by simpa [hf] using h
    cases x with
    | mk a b => simp_all

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verify_of_mem {s : List Bool} {p : ℤ} (h : (s,p) ∈ weights) (b : Bool) :
    verify (s,p) b = true := by
  have hh := List.all_eq_true.mp potential_certificate (s,p) h
  have hh' : verify (s,p) false = true ∧ verify (s,p) true = true := by simpa using hh
  cases b
  · exact hh'.1
  · exact hh'.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def run (s : List Bool) : List Bool → Option (List Bool)
  | [] => some s
  | b :: bs => (push s b).bind (fun t => run t bs)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def balance : List Bool → ℤ
  | [] => 0
  | b :: bs => cost b + balance bs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem run_balance (bs : List Bool) (s : List Bool) (p : ℤ)
    (hp : potential s = some p) (hp0 : 0 ≤ p) (s' : List Bool) (hrun : run s bs = some s') :
    ∃ q, potential s' = some q ∧ 0 ≤ q ∧ q ≤ p + balance bs := by
  induction bs generalizing s p with
  | nil =>
    simp [run] at hrun
    subst s'
    exact ⟨p,hp,hp0,by simp [balance]⟩
  | cons b bs ih =>
    have hv := verify_of_mem (potential_mem hp) b
    cases hpush : push s b with
    | none => simp [run, hpush] at hrun
    | some t =>
      simp [verify,hpush] at hv
      cases ht : potential t with
      | none => simp [ht] at hv
      | some q =>
        simp [ht] at hv
        have hrun' : run t bs = some s' := by simpa [run,hpush] using hrun
        obtain ⟨q',hq',hq0,hqle⟩ := ih t q ht hv.1 hrun'
        refine ⟨q',hq',hq0,?_⟩
        simp only [balance]
        omega

end A289167Potential


namespace A289167Prefix

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def safe : List Bool → List Bool
  | false :: false :: t => [false,false,true,false] ++ safe t
  | false :: true :: t => [true,false,false] ++ safe t
  | true :: false :: t => [false,false,true] ++ safe t
  | true :: true :: t => true :: safe (true :: t)
  | [] => []
  | [_] => []

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe_length (s : List Bool) : s.length ≤ (safe s).length + 1 := by
  fun_induction safe s <;> simp_all [safe] <;> omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe_growth (t : List Bool) :
    (false :: false :: t).length + 1 ≤ (safe (false :: false :: t)).length := by
  have h := safe_length t
  simp [safe]
  omega


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe_append_prefix (s t : List Bool) : safe s <+: safe (s ++ t) := by
  fun_induction safe s <;> simp_all [safe, List.IsPrefix]


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe_mono {s t : List Bool} (h : s <+: t) : safe s <+: safe t := by
  obtain ⟨u,rfl⟩ := h
  exact safe_append_prefix s u

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def stable : ℕ → List Bool
  | 0 => [false,false]
  | n+1 => safe (stable n)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stable_step_prefix (n : ℕ) : stable n <+: stable (n+1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    change safe (stable n) <+: safe (stable (n+1))
    exact safe_mono ih

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stable_seed_prefix (n : ℕ) : [false,false] <+: stable n := by
  induction n with
  | zero => simp [stable]
  | succ n ih => exact ih.trans (stable_step_prefix n)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stable_length (n : ℕ) : n+2 ≤ (stable n).length := by
  induction n with
  | zero => simp [stable]
  | succ n ih =>
    obtain ⟨t,ht⟩ := stable_seed_prefix n
    have hg := safe_growth t
    change ([false,false] ++ t).length + 1 ≤ (safe ([false,false] ++ t)).length at hg
    rw [ht] at hg
    change n+1+2 ≤ (safe (stable n)).length
    omega



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def full : List Bool → List Bool
  | false :: false :: t => [false,false,true,false] ++ full t
  | false :: true :: t => [true,false,false] ++ full t
  | true :: false :: t => [false,false,true] ++ full t
  | true :: true :: t => true :: full (true :: t)
  | [] => []
  | [x] => [x]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe_prefix_full (s : List Bool) : safe s <+: full s := by
  fun_induction safe s <;> simp_all [safe, full, List.IsPrefix]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def fullIter : ℕ → List Bool
  | 0 => [false,false]
  | n+1 => full (fullIter n)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stable_prefix_fullIter (n : ℕ) : stable n <+: fullIter n := by
  induction n with
  | zero => simp [stable, fullIter]
  | succ n ih =>
    change safe (stable n) <+: full (fullIter n)
    exact (safe_mono ih).trans (safe_prefix_full (fullIter n))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stable_prefix_of_le {i j : ℕ} (h : i ≤ j) : stable i <+: stable j := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  induction d with
  | zero => simp
  | succ d ih =>
    have ih' := ih (by omega)
    exact ih'.trans (by simpa only [Nat.add_succ] using stable_step_prefix (i+d))




end A289167Prefix

namespace A289167DiscrepancyBridge


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem push_eq : A289167DFA.push = A289167Potential.push := by rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe_eq : A289167DFA.safe = A289167Prefix.safe := by
  funext s
  fun_induction A289167DFA.safe s <;> simp_all [A289167DFA.safe,A289167Prefix.safe]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem run_eq (s bs : List Bool) : A289167Potential.run s bs = A289167DFA.pushMany s bs := by
  induction bs generalizing s with
  | nil => rfl
  | cons b bs ih =>
    simp [A289167Potential.run,A289167DFA.pushMany,← push_eq,ih]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stable_accepted (n : ℕ) : ∃ s, A289167DFA.pushMany [] (A289167Prefix.stable n) = some s := by
  induction n with
  | zero => exact ⟨[false,false],by decide⟩
  | succ n ih =>
    obtain ⟨si,hi⟩ := ih
    obtain ⟨so,ho⟩ := A289167DFA.safe_preserves (A289167Prefix.stable n) si hi
    refine ⟨so, ?_⟩
    simpa [A289167Prefix.stable,← safe_eq] using ho

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prefix_accepted (p s : List Bool) (hp : p <+: s)
    (h : ∃ t, A289167DFA.pushMany [] s = some t) :
    ∃ t, A289167DFA.pushMany [] p = some t := by
  obtain ⟨u,rfl⟩ := hp
  obtain ⟨t,ht⟩ := h
  simp only [A289167DFA.pushMany,List.foldlM_append] at ht
  cases hh : p.foldlM A289167DFA.push [] with
  | none => simp [hh] at ht
  | some a => exact ⟨a,hh⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def seed : List Bool := [false,false,true,false,false,false,true,false]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed_prefix : seed <+: A289167Prefix.stable 3 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed_balanced : ∀ k : Fin 9, 0 ≤ A289167Potential.balance (seed.take k.val) := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed_run : A289167DFA.pushMany [] seed = some seed := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed_potential : A289167Potential.potential seed = some 82 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem balance_append (a b : List Bool) :
    A289167Potential.balance (a++b) = A289167Potential.balance a + A289167Potential.balance b := by
  induction a with
  | nil => simp [A289167Potential.balance]
  | cons x xs ih => simp [A289167Potential.balance,ih,add_assoc]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stable_prefix_balance (n : ℕ) (p : List Bool) (hp : p <+: A289167Prefix.stable n) :
    0 ≤ A289167Potential.balance p := by
  have hnm : n ≤ n+3 := by omega
  have h3m : 3 ≤ n+3 := by omega
  have hpm := hp.trans (A289167Prefix.stable_prefix_of_le hnm)
  have hsm := seed_prefix.trans (A289167Prefix.stable_prefix_of_le h3m)
  rcases List.prefix_or_prefix_of_prefix hpm hsm with hshort | hlong
  · have hlen : p.length < 9 := by have := hshort.length_le; simp [seed] at this; omega
    have h := seed_balanced ⟨p.length,hlen⟩
    rwa [← List.prefix_iff_eq_take.mp hshort] at h
  · obtain ⟨q,hq⟩ := hlong
    obtain ⟨t,ht⟩ := prefix_accepted p (A289167Prefix.stable n) hp (stable_accepted n)
    rw [← hq] at ht
    have ha : A289167DFA.pushMany [] (seed++q) =
        (A289167DFA.pushMany [] seed).bind (fun t => A289167DFA.pushMany t q) := by
      simp [A289167DFA.pushMany,List.foldlM_append]
    rw [ha,seed_run] at ht
    have hrun : A289167Potential.run seed q = some t := by simpa [run_eq] using ht
    obtain ⟨v,hv,hv0,hvle⟩ := A289167Potential.run_balance q seed 82 seed_potential (by norm_num) t hrun
    have hbseed : A289167Potential.balance seed = 82 := by decide
    rw [← hq,balance_append,hbseed]
    omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bool_counts (s : List Bool) : s.count false + s.count true = s.length := by
  induction s with
  | nil => simp
  | cons b t ih => cases b <;> simp [List.count_cons] <;> omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem balance_counts (s : List Bool) : A289167Potential.balance s =
    25 * (s.count false : ℤ) - 34 * (s.count true : ℤ) := by
  induction s with
  | nil => simp [A289167Potential.balance]
  | cons b t ih =>
    cases b <;> simp [A289167Potential.balance,A289167Potential.cost,List.count_cons,ih] <;> omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stable_prefix_lower (n : ℕ) (p : List Bool) (hp : p <+: A289167Prefix.stable n) :
    59 * p.count true ≤ 25 * p.length := by
  have hb := stable_prefix_balance n p hp
  rw [balance_counts] at hb
  have hc := bool_counts p
  omega

end A289167DiscrepancyBridge
namespace A289167Bits

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bitsPrefix (β : ℕ → Bool) (n : ℕ) : List Bool := (List.range n).map β

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prefix_length (β : ℕ → Bool) (n : ℕ) : (bitsPrefix β n).length = n := by simp [bitsPrefix]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prefix_count (β : ℕ → Bool) (n : ℕ) :
    (bitsPrefix β n).count true = Nat.count (fun i => β i = true) n := by
  induction n with
  | zero => simp [bitsPrefix]
  | succ n ih =>
    cases h : β n <;> simp [bitsPrefix,List.range_succ,Nat.count_succ,h,← ih]

end A289167Bits

namespace A289167SourcePrefix

open A289167Prefix

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bit (i : ℕ) : Bool := (stable (i+1)).getD i false

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def P (n : ℕ) : List Bool := A289167Bits.bitsPrefix bit n

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stable_bit (i N : ℕ) (h : i+1 ≤ N) : (stable N).getD i false = bit i := by
  have hp := stable_prefix_of_le h
  obtain ⟨t,ht⟩ := hp
  have hi : i < (stable (i+1)).length := by have := stable_length (i+1); omega
  rw [← ht, List.getD_append _ _ _ _ hi]
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prefix_stable (n N : ℕ) (hn : n ≤ N) : P n <+: stable N := by
  apply List.prefix_iff_eq_take.mpr
  have hlen : n ≤ (stable N).length := by have := stable_length N; omega
  apply List.ext_getElem
  · simp [P,A289167Bits.bitsPrefix,List.length_take,hlen]
  · intro i hi1 hi2
    have hi : i < n := by simpa [P,A289167Bits.bitsPrefix] using hi1
    have hstable : i < (stable N).length := by omega
    have hbit := stable_bit i N (by omega)
    simp only [P,A289167Bits.bitsPrefix,List.getElem_map,List.getElem_range,List.getElem_take]
    simpa [List.getD_eq_getElem?_getD,hstable] using hbit.symm

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prefix_length (n : ℕ) : (P n).length = n := A289167Bits.prefix_length bit n

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prefix_count (n : ℕ) :
    (P n).count true = Nat.count (fun i => bit i = true) n := A289167Bits.prefix_count bit n

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def x (i : ℕ) : ℕ := if bit i then 1 else 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem count_x (n : ℕ) : (P n).count true = Nat.count (fun i => x i = 1) n := by
  rw [prefix_count]
  have heq : ∀ n, Nat.count (fun i => bit i = true) n = Nat.count (fun i => x i = 1) n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hp : (x n = 1) ↔ (bit n = true) := by
        cases h : bit n <;> simp [x,h]
      simp [Nat.count_succ,ih,hp]
  exact heq n

end A289167SourcePrefix

namespace A289167SourceBounds

open A289167SourcePrefix A289167DiscrepancyBridge

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem count_lower (n : ℕ) : 59 * Nat.count (fun i => x i = 1) n ≤ 25*n := by
  have hp := prefix_stable n (n+1) (by omega)
  have h := stable_prefix_lower (n+1) (P n) hp
  simpa [prefix_length,count_x] using h

end A289167SourceBounds


namespace A289167Upper

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def safe : List Bool → List Bool
  | false :: false :: t => [false,false,true,false] ++ safe t
  | false :: true :: t => [true,false,false] ++ safe t
  | true :: false :: t => [false,false,true] ++ safe t
  | true :: true :: t => true :: safe (true :: t)
  | [] => []
  | [_] => []

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def Upper (s : List Bool) : Prop :=
  ∀ p : List Bool, p <+: s → p.count false ≤ 3*p.count true+2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def FiniteUpper (s : List Bool) : Prop :=
  ∀ k : Fin (s.length+1), (s.take k.val).count false ≤ 3*(s.take k.val).count true+2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem upper_of_finite (s : List Bool) (hs : FiniteUpper s) : Upper s := by
  intro p hp
  have hlen : p.length < s.length+1 := by have := hp.length_le; omega
  have h := hs ⟨p.length,hlen⟩
  rwa [← List.prefix_iff_eq_take.mp hp] at h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem upper_append (a b : List Bool) (ha : Upper a)
    (haend : a.count false ≤ 3*a.count true) (hb : Upper b) : Upper (a++b) := by
  intro p hp
  rcases List.prefix_or_prefix_of_prefix hp (List.prefix_append a b) with hsmall | hlarge
  · exact ha p hsmall
  · obtain ⟨q,hq⟩ := hlarge
    have hqprefix : q <+: b := by
      apply (List.prefix_append_right_inj a).mp
      simpa [hq] using hp
    have hqb := hb q hqprefix
    rw [← hq]
    simp only [List.count_append]
    omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem blockA : Upper [false,false,true,false] := by
  apply upper_of_finite
  unfold FiniteUpper
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem blockB : Upper [true,false,false] := by
  apply upper_of_finite
  unfold FiniteUpper
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem blockC : Upper [false,false,true] := by
  apply upper_of_finite
  unfold FiniteUpper
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem blockD : Upper [true] := by
  apply upper_of_finite
  unfold FiniteUpper
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe_upper (s : List Bool) : Upper (safe s) := by
  fun_induction safe s
  all_goals try simp_all only [safe]
  all_goals first
    | exact upper_append _ _ blockA (by decide) (by assumption)
    | exact upper_append _ _ blockB (by decide) (by assumption)
    | exact upper_append _ _ blockC (by decide) (by assumption)
    | exact upper_append _ _ blockD (by decide) (by assumption)
    | simp [Upper]

end A289167Upper

namespace A289167SourceUpper

open A289167SourcePrefix A289167DiscrepancyBridge

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe_upper_eq : A289167Upper.safe = A289167Prefix.safe := by
  funext s
  fun_induction A289167Upper.safe s <;> simp_all [A289167Upper.safe,A289167Prefix.safe]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stable_upper (n : ℕ) : A289167Upper.Upper (A289167Prefix.stable (n+1)) := by
  change A289167Upper.Upper (A289167Prefix.safe (A289167Prefix.stable n))
  rw [← safe_upper_eq]
  exact A289167Upper.safe_upper _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem count_upper (n : ℕ) : n ≤ 4 * Nat.count (fun i => x i = 1) n + 2 := by
  have hp := prefix_stable n (n+1) (by omega)
  have hu := stable_upper n (P n) hp
  have hc := bool_counts (P n)
  have hlen := prefix_length n
  have hcount := count_x n
  omega

end A289167SourceUpper

namespace A289167PositionBounds

open A289167SourcePrefix A289167SourceBounds A289167SourceUpper

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bounds (hinf : (Set.ofPred (fun i => x i = 1)).Infinite) (n : ℕ) :
    59*(n+1) ≤ 25*(Nat.nth (fun i => x i = 1) n+1) ∧
      Nat.nth (fun i => x i = 1) n+1 ≤ 4*(n+1) := by
  have hcnt := Nat.count_nth_of_infinite hinf n
  have hcnt' := Nat.count_nth_succ_of_infinite hinf n
  have hl := count_lower (Nat.nth (fun i => x i = 1) n+1)
  have hu := count_upper (Nat.nth (fun i => x i = 1) n)
  rw [hcnt'] at hl
  rw [hcnt] at hu
  constructor <;> omega

end A289167PositionBounds


namespace A289167Discrepancy

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem of_linear_bounds {a n : ℕ} {m : ℝ}
    (hn : 0 < n) (hlo : 59 * n ≤ 25 * a) (hhi : a ≤ 4 * n)
    (hmlo : (335 : ℝ) / 100 ≤ m) (hmhi : m < (336 : ℝ) / 100) :
    -1 < m - (a : ℝ) / n ∧ m - (a : ℝ) / n < 1 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hl : (59 : ℝ) * n ≤ 25 * a := by exact_mod_cast hlo
  have hh : (a : ℝ) ≤ 4 * n := by exact_mod_cast hhi
  have low : (59 : ℝ) / 25 ≤ (a : ℝ) / n := by
    apply (le_div_iff₀ hnR).2
    linarith
  have high : (a : ℝ) / n ≤ 4 := by
    apply (div_le_iff₀ hnR).2
    linarith
  constructor <;> linarith

end A289167Discrepancy

namespace A289167FinalDiscrepancy

open A289167SourcePrefix

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem discrepancy (hinf : (Set.ofPred (fun i => x i = 1)).Infinite) (m : ℝ)
    (hmlo : (335 : ℝ)/100 ≤ m) (hmhi : m < (336 : ℝ)/100) :
    ∀ n : ℕ, 1 ≤ n →
      -1 < m - (Nat.nth (fun i => x i = 1) (n-1)+1 : ℝ) / n ∧
      m - (Nat.nth (fun i => x i = 1) (n-1)+1 : ℝ) / n < 1 := by
  intro n hn
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hb := A289167PositionBounds.bounds hinf k
  have h := A289167Discrepancy.of_linear_bounds (a := Nat.nth (fun i => x i = 1) k + 1)
    (n := k+1) (m := m) (by omega) hb.1 hb.2 hmlo hmhi
  simpa using h

end A289167FinalDiscrepancy
namespace A289167Prefix
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def enc (b : Bool) : ℕ := if b then 1 else 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def natStep : List ℕ → List ℕ
  | 0 :: 0 :: t => [0,0,1,0] ++ natStep t
  | 0 :: 1 :: t => [1,0,0] ++ natStep t
  | 1 :: 0 :: t => [0,0,1] ++ natStep t
  | x :: t => x :: natStep t
  | [] => []

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem full_map (s : List Bool) : (full s).map enc = natStep (s.map enc) := by
  fun_induction full s <;> simp_all [full, natStep, enc]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def natIter : ℕ → List ℕ
  | 0 => [0,0]
  | n+1 => natStep (natIter n)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fullIter_map (n : ℕ) : (fullIter n).map enc = natIter n := by
  induction n with
  | zero => simp [fullIter, natIter, enc]
  | succ n ih => simp [fullIter, natIter, full_map, ih]



open Filter

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def limitWord (i : ℕ) : ℕ := enc ((stable (i+1)).getD i false)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stable_get (i k : ℕ) (hk : i+1 ≤ k) :
    (natIter k).getD i 0 = limitWord i := by
  have hprefix := (stable_prefix_of_le hk).trans (stable_prefix_fullIter k)
  obtain ⟨tail,htail⟩ := hprefix
  have hlen : i < (stable (i+1)).length := by have := stable_length (i+1); omega
  rw [← fullIter_map k, ← htail, List.map_append]
  rw [List.getD_append _ _ _ _ (by simpa using hlen)]
  unfold limitWord
  simpa [enc] using (List.getD_map (l := stable (i+1)) (d := false) enc)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stable_length_full (i k : ℕ) (hk : i+1 ≤ k) : i < (natIter k).length := by
  have hprefix := (stable_prefix_of_le hk).trans (stable_prefix_fullIter k)
  obtain ⟨tail,htail⟩ := hprefix
  have hlen := stable_length (i+1)
  rw [← fullIter_map k, ← htail, List.length_map, List.length_append]
  omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem natIter_eq_iterate (n : ℕ) : natIter n = natStep^[n] [0,0] := by
  induction n with
  | zero => simp [natIter]
  | succ n ih => simp [natIter, Function.iterate_succ_apply', ih]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fixed_point_exists : ∃ x : ℕ → ℕ, ∀ i : ℕ,
    ∀ᶠ k in Filter.atTop, ((natStep^[k] [0,0])[i]?) = some (x i) := by
  refine ⟨limitWord, ?_⟩
  intro i
  filter_upwards [Filter.eventually_ge_atTop (i+1)] with k hk
  rw [← natIter_eq_iterate]
  have hlen := stable_length_full i k hk
  rw [List.getElem?_eq_getElem hlen]
  rw [← List.getD_eq_getElem _ 0 hlen]
  exact congrArg some (stable_get i k hk)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem natStep_eq_source : natStep = OMA.S_oeis_a289167.step := by
  funext s
  fun_induction natStep s <;> simp_all [natStep, OMA.S_oeis_a289167.step]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem source_fixed_point_exists : ∃ x, OMA.S_oeis_a289167.IsFixedPoint x := by
  obtain ⟨x,hx⟩ := fixed_point_exists
  refine ⟨x, ?_⟩
  intro i
  have hi := hx i
  change ∀ᶠ k in Filter.atTop, ((OMA.S_oeis_a289167.step^[k] [0,0])[i]?) = some (x i)
  simpa only [← natStep_eq_source] using hi

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem limit_fixed : OMA.S_oeis_a289167.IsFixedPoint limitWord := by
  intro i
  change ∀ᶠ k in Filter.atTop, ((OMA.S_oeis_a289167.step^[k] [0,0])[i]?) = some (limitWord i)
  rw [← natStep_eq_source]
  filter_upwards [Filter.eventually_ge_atTop (i+1)] with k hk
  rw [← natIter_eq_iterate]
  have hlen := stable_length_full i k hk
  rw [List.getElem?_eq_getElem hlen]
  rw [← List.getD_eq_getElem _ 0 hlen]
  exact congrArg some (stable_get i k hk)

end A289167Prefix

namespace A289167SourceTiling

open A289167SourcePrefix A289167Word

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tilings_from_iterates {α : Type*} (F : α → List α) (code : α → List Bool) (root : α)
    (hiter : ∀ m, A289167Prefix.stable (m+2) = (word F m root).flatMap code) :
    ∀ k n, ∃ w : List α, P n <+: w.flatMap (fun a => (word F k a).flatMap code) := by
  intro k n
  refine ⟨word F n root, ?_⟩
  have hp := prefix_stable n (k+n+2) (by omega)
  rw [hiter (k+n),word_add,List.flatMap_assoc] at hp
  exact hp

end A289167SourceTiling

open Filter Topology

namespace A289167DensityInfinite

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem infinite_of_density (p : ℕ → Prop) [DecidablePred p] (ρ : ℝ) (hρ : 0 < ρ)
    (hden : Tendsto (fun n : ℕ => (Nat.count p n : ℝ) / n) atTop (𝓝 ρ)) :
    (Set.ofPred p).Infinite := by
  by_contra hn
  have hf : (Set.ofPred p).Finite := Set.not_infinite.mp hn
  have hbound (n : ℕ) : (Nat.count p n : ℝ) ≤ (hf.toFinset.card : ℝ) := by
    exact_mod_cast Nat.count_le_card hf n
  have hzero : Tendsto (fun n : ℕ => (hf.toFinset.card : ℝ) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hz : Tendsto (fun n : ℕ => (Nat.count p n : ℝ) / n) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => by positivity) _ hzero
    intro n
    exact div_le_div_of_nonneg_right (hbound n) (by positivity)
  have heq : ρ = 0 := tendsto_nhds_unique hden hz
  linarith

end A289167DensityInfinite

open Filter Topology

namespace A289167Inverse

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nth_density (p : ℕ → Prop) [DecidablePred p]
    (hinf : (Set.ofPred p).Infinite) (ρ : ℝ) (hρ : 0 < ρ)
    (hden : Tendsto (fun n : ℕ => (Nat.count p n : ℝ) / n) atTop (𝓝 ρ)) :
    Tendsto (fun n : ℕ => (Nat.nth p n + 1 : ℝ) / (n + 1)) atTop (𝓝 ρ⁻¹) := by
  have hseq : Tendsto (fun n : ℕ => Nat.nth p n + 1) atTop atTop := by
    exact (tendsto_add_atTop_nat 1).comp (Nat.nth_strictMono hinf).tendsto_atTop
  have h := (hden.comp hseq).inv₀ (ne_of_gt hρ)
  have heq : (fun n : ℕ => ((Nat.count p (Nat.nth p n + 1) : ℝ) /
      (Nat.nth p n + 1 : ℝ))⁻¹) =
      (fun n : ℕ => (Nat.nth p n + 1 : ℝ) / (n + 1)) := by
    funext n
    have hc : Nat.count p (Nat.nth p n + 1) = n + 1 := by
      rw [Nat.count_succ_eq_succ_count (Nat.nth_mem_of_infinite hinf n), Nat.count_nth_of_infinite hinf]
    rw [hc]
    simp only [Nat.cast_add, Nat.cast_one, inv_div]
  simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one] at h
  rw [heq] at h
  exact h

end A289167Inverse
namespace A289167Assemble

open Filter Topology
open OMA.S_oeis_a289167

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem assemble (x : ℕ → ℕ) (ρ : ℝ) (hfixed : IsFixedPoint x)
    (hlo : (29765 : ℝ)/100000 ≤ ρ) (hhi : ρ ≤ (29796 : ℝ)/100000)
    (hden : Tendsto (fun n : ℕ => (Nat.count (fun i => x i = 1) n : ℝ) / n) atTop (𝓝 ρ))
    (hdisc : ∀ m : ℝ, (335 : ℝ)/100 ≤ m → m < (336 : ℝ)/100 →
      ∀ n : ℕ, 1 ≤ n → -1 < m - (a x n : ℝ) / n ∧ m - (a x n : ℝ) / n < 1) :
    ∃ m : ℝ, (335 : ℝ)/100 ≤ m ∧ m < (336 : ℝ)/100 ∧
      Tendsto (fun n : ℕ => (a x n : ℝ) / n) atTop (𝓝 m) ∧
      ∀ n : ℕ, 1 ≤ n → -1 < m - (a x n : ℝ) / n ∧ m - (a x n : ℝ) / n < 1 := by
  have hρ : 0 < ρ := by linarith
  have hinf := A289167DensityInfinite.infinite_of_density (fun i => x i = 1) ρ hρ hden
  have hmlo : (335 : ℝ)/100 ≤ ρ⁻¹ := by
    rw [← one_div]
    apply (le_div_iff₀ hρ).2
    nlinarith
  have hmhi : ρ⁻¹ < (336 : ℝ)/100 := by
    rw [← one_div]
    apply (div_lt_iff₀ hρ).2
    nlinarith
  have hshift := A289167Inverse.nth_density (fun i => x i = 1) hinf ρ hρ hden
  have hratio : Tendsto (fun n : ℕ => (a x n : ℝ) / n) atTop (𝓝 ρ⁻¹) := by
    apply (tendsto_add_atTop_iff_nat 1).1
    simpa [a] using hshift
  exact ⟨ρ⁻¹,hmlo,hmhi,hratio,hdisc _ hmlo hmhi⟩

end A289167Assemble


namespace A289167Path

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scan (feed : ℕ → Bool → ℕ × List Bool) : ℕ → List Bool → ℕ × List Bool
  | s, [] => (s,[])
  | s, b :: bs =>
      let a := feed s b
      let z := scan feed a.1 bs
      (z.1,a.2 ++ z.2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem scan_append (feed : ℕ → Bool → ℕ × List Bool) (a b : List Bool) (s : ℕ) :
    scan feed s (a ++ b) =
      let x := scan feed s a
      let y := scan feed x.1 b
      (y.1,x.2 ++ y.2) := by
  induction a generalizing s with
  | nil => simp [scan]
  | cons c cs ih =>
    cases hf : feed s c with
    | mk t out => simp [scan,hf,ih,List.append_assoc]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
inductive PhasePath {α : Type*} (phase : α → ℕ × ℕ) : ℕ → List α → ℕ → Prop
  | nil (s) : PhasePath phase s [] s
  | cons (i : α) (w : List α) (t : ℕ) :
      PhasePath phase (phase i).2 w t → PhasePath phase (phase i).1 (i :: w) t

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem scan_coded_path {α : Type*} (phase : α → ℕ × ℕ) (feed : ℕ → Bool → ℕ × List Bool)
    (code : α → List Bool) (phi : α → List α)
    (hlocal : ∀ i, scan feed (phase i).1 (code i) = ((phase i).2, (phi i).flatMap code))
    {s t : ℕ} {w : List α} (hw : PhasePath phase s w t) :
    scan feed s (w.flatMap code) = (t, (w.flatMap phi).flatMap code) := by
  induction hw with
  | nil s => simp [scan]
  | cons i w t hpath ih =>
    simp only [List.flatMap_cons, scan_append, hlocal, ih, List.flatMap_append]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem phasepath_of_chain {α : Type*} (phase : α → ℕ × ℕ) (i : α) (w : List α)
    (h : (i :: w).IsChain (fun a b => (phase a).2 = (phase b).1)) :
    ∃ t, PhasePath phase (phase i).1 (i :: w) t := by
  induction w generalizing i with
  | nil => exact ⟨(phase i).2, .cons i [] _ (.nil _)⟩
  | cons j w ih =>
    have heq : (phase i).2 = (phase j).1 := h.rel
    obtain ⟨t,ht⟩ := ih j h.tail
    refine ⟨t, .cons i (j :: w) t ?_⟩
    simpa [heq] using ht

end A289167Path

namespace A289167Chain

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem flatMap_chain {α : Type*} (R : α → α → Prop) (φ : α → List α) (w : List α)
    (hne : ∀ a, φ a ≠ []) (hloc : ∀ a, (φ a).IsChain R)
    (hbridge : ∀ a b, R a b → ∀ x ∈ (φ a).getLast?, ∀ y ∈ (φ b).head?, R x y)
    (hw : w.IsChain R) : (w.flatMap φ).IsChain R := by
  have hnone : [] ∉ w.map φ := by
    intro h
    obtain ⟨a,ha,he⟩ := List.mem_map.mp h
    exact hne a he
  change ((w.map φ).flatten).IsChain R
  apply (List.isChain_flatten hnone).2
  constructor
  · intro l hl
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hl
    exact hloc a
  · exact List.isChain_map_of_isChain φ hbridge hw

end A289167Chain

namespace A289167IterateBridge

open A289167Word A289167Path

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem coded_iterates {α : Type*} (F : α → List α) (code : α → List Bool) (root : α)
    (phase : α → ℕ × ℕ) (feed : ℕ → Bool → ℕ × List Bool) (R : α → α → Prop)
    (suffix : List α) (hroot : F root = root :: suffix)
    (hne : ∀ a, F a ≠ []) (hloc : ∀ a, (F a).IsChain R)
    (hbridge : ∀ a b, R a b → ∀ x ∈ (F a).getLast?, ∀ y ∈ (F b).head?, R x y)
    (hphase : ∀ a b, R a b → (phase a).2 = (phase b).1)
    (hlocal : ∀ a, scan feed (phase a).1 (code a) = ((phase a).2,(F a).flatMap code))
    (hscan : ∀ s, (scan feed 0 s).2 = A289167Prefix.safe s)
    (hrootphase : (phase root).1 = 0)
    (hseed : A289167Prefix.stable 2 = code root) :
    ∀ n, A289167Prefix.stable (n+2) = (word F n root).flatMap code := by
  have hnext (n : ℕ) (a : α) : word F (n+1) a = (word F n a).flatMap F := by
    simpa [word,Nat.add_comm] using word_add F 1 n a
  have hfirst (n : ℕ) : ∃ t, word F n root = root :: t := by
    induction n with
    | zero => exact ⟨[],rfl⟩
    | succ n ih =>
      obtain ⟨t,ht⟩ := ih
      refine ⟨t ++ suffix.flatMap (word F n), ?_⟩
      simp [word,hroot,ht]
  have hchain (n : ℕ) : (word F n root).IsChain R := by
    induction n with
    | zero => simp [word]
    | succ n ih =>
      rw [hnext]
      exact A289167Chain.flatMap_chain R F (word F n root) hne hloc hbridge ih
  have hstep (n : ℕ) : A289167Prefix.safe ((word F n root).flatMap code) =
      (word F (n+1) root).flatMap code := by
    obtain ⟨t,ht⟩ := hfirst n
    have hc : (root::t).IsChain (fun a b => (phase a).2 = (phase b).1) := by
      have hh := (hchain n).imp hphase
      simpa [ht] using hh
    obtain ⟨q,hpath⟩ := phasepath_of_chain phase root t hc
    have hs := scan_coded_path phase feed code F hlocal hpath
    have hout := congrArg Prod.snd hs
    simp only at hout
    rw [hrootphase] at hout
    rw [hscan] at hout
    rw [← ht, ← hnext] at hout
    exact hout
  intro n
  induction n with
  | zero => simpa [word] using hseed
  | succ n ih =>
    have he : n+1+2 = (n+2)+1 := by omega
    rw [he,A289167Prefix.stable,ih]
    exact hstep n

end A289167IterateBridge

namespace A289167ScanSafe

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def feed (s : ℕ) (b : Bool) : ℕ × List Bool :=
  if s = 0 then (if b then 2 else 1, [])
  else if s = 2 && b then (2,[true])
  else if s = 1 && !b then (0,[false,false,true,false])
  else if s = 1 && b then (0,[true,false,false])
  else (0,[false,false,true])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scan : ℕ → List Bool → ℕ × List Bool
  | s, [] => (s,[])
  | s, b :: bs =>
      let a := feed s b
      let z := scan a.1 bs
      (z.1,a.2 ++ z.2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def safe : List Bool → List Bool
  | false :: false :: t => [false,false,true,false] ++ safe t
  | false :: true :: t => [true,false,false] ++ safe t
  | true :: false :: t => [false,false,true] ++ safe t
  | true :: true :: t => true :: safe (true :: t)
  | [] => []
  | [_] => []

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem scan_eq_safe (s : List Bool) : (scan 0 s).2 = safe s := by
  fun_induction safe s <;> simp_all [scan,feed,safe]

end A289167ScanSafe

namespace A289167ScanEqual

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem packed (s : ℕ) (bs : List Bool) :
    A289167Path.scan A289167Packed.feed s bs = A289167Packed.scan s bs := by
  induction bs generalizing s with
  | nil => rfl
  | cons b bs ih =>
    simp only [A289167Path.scan, A289167Packed.scan]
    rw [ih]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe_scan (s : ℕ) (bs : List Bool) :
    A289167Path.scan A289167Packed.feed s bs = A289167ScanSafe.scan s bs := by
  induction bs generalizing s with
  | nil => rfl
  | cons b bs ih =>
    simp only [A289167Path.scan, A289167ScanSafe.scan]
    rw [ih]
    rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe_eq : A289167ScanSafe.safe = A289167Prefix.safe := by
  funext s
  fun_induction A289167ScanSafe.safe s <;> simp_all [A289167ScanSafe.safe, A289167Prefix.safe]

end A289167ScanEqual

namespace A289167ConcreteIterates

open A289167Packed A289167Core A289167Concrete A289167Word A289167Path


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem F_root : F root = [root,⟨5,by decide⟩] := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local_rule (a : Fin 150) :
    A289167Path.scan A289167Packed.feed (phase a.val).1 (coding a) =
      ((phase a.val).2,(F a).flatMap coding) := by
  rw [A289167ScanEqual.packed]
  exact coding_conjugacy a

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem scan_safe (s : List Bool) :
    (A289167Path.scan A289167Packed.feed 0 s).2 = A289167Prefix.safe s := by
  rw [A289167ScanEqual.safe_scan, A289167ScanSafe.scan_eq_safe, A289167ScanEqual.safe_eq]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem iterates : ∀ n, A289167Prefix.stable (n+2) = (word F n root).flatMap coding := by
  apply A289167IterateBridge.coded_iterates F coding root (fun a => phase a.val)
    A289167Packed.feed R [⟨5,by decide⟩]
  · exact F_root
  · exact F_nonempty
  · exact image_chain
  · exact image_boundary
  · exact phase_rel
  · exact local_rule
  · exact scan_safe
  · exact root_phase
  · change [false,false,true,false,false,false,true] = coding root
    exact root_code.symm

end A289167ConcreteIterates

namespace A289167Conditional

open Filter Topology
open OMA.S_oeis_a289167
open A289167Core A289167Concrete A289167Word A289167SourcePrefix


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem solution_unconditional :
    ∃ x : ℕ → ℕ, IsFixedPoint x ∧ ∃ m : ℝ, (335 : ℝ)/100 ≤ m ∧ m < (336 : ℝ)/100 ∧
      Tendsto (fun n : ℕ => (a x n : ℝ) / n) atTop (𝓝 m) ∧
      ∀ n : ℕ, 1 ≤ n → -1 < m - (a x n : ℝ) / n ∧ m - (a x n : ℝ) / n < 1 := by
  have hiter := A289167ConcreteIterates.iterates
  let B : ℕ := (Finset.univ.sup' Finset.univ_nonempty (fun a : Fin 150 => (word F 31 a).length)) + 1
  have hB : 0 < B := by dsimp [B]; omega
  have hbound (a : Fin 150) : (word F 31 a).length ≤ B := by
    have h := Finset.le_sup' (fun a : Fin 150 => (word F 31 a).length) (Finset.mem_univ a)
    dsimp [B]
    omega
  have hprim : ∀ a b : Fin 150, b ∈ word F 31 a := by
    intro a b
    change b ∈ A289167Reach.iterWord F 31 a
    exact primitive a b
  have htiles := A289167SourceTiling.tilings_from_iterates F coding root hiter
  obtain ⟨ρ,hP,htile⟩ := A289167WordDensity.density_from_tilings F coding 31 B
    (by decide) hB F_nonempty coding_nonempty hprim hbound P prefix_length htiles
  have hden : Tendsto (fun n : ℕ => (Nat.count (fun i => x i = 1) n : ℝ) / n) atTop (𝓝 ρ) := by
    simp only [count_x] at hP
    exact hP
  have hρ := A289167ConcreteInterval.limit_narrow ρ htile
  have hρpos : 0 < ρ := by linarith [hρ.1]
  have hinf := A289167DensityInfinite.infinite_of_density (fun i => x i = 1) ρ hρpos hden
  have hfixed : IsFixedPoint x := by
    change IsFixedPoint A289167Prefix.limitWord
    exact A289167Prefix.limit_fixed
  have hdisc : ∀ m : ℝ, (335 : ℝ)/100 ≤ m → m < (336 : ℝ)/100 →
      ∀ n : ℕ, 1 ≤ n → -1 < m - (a x n : ℝ) / n ∧ m - (a x n : ℝ) / n < 1 := by
    intro m hml hmh n hn
    simpa [a] using A289167FinalDiscrepancy.discrepancy hinf m hml hmh n hn
  exact ⟨x,hfixed,A289167Assemble.assemble x ρ hfixed hρ.1 hρ.2 hden hdisc⟩

end A289167Conditional

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : type_of% @OMA.S_oeis_a289167.main :=
  A289167Conditional.solution_unconditional
