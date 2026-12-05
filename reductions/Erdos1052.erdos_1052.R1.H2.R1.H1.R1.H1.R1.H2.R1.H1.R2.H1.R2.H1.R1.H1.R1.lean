import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R2_H1_R1
import Mathlib.NumberTheory.LucasPrimality

/-! Certified odd-exponent exclusions from conflicting prime suppliers. -/

/- Primality certificates for 2487 distinct suppliers from 1606 rows.
Source data SHA-256 ca322e5adfaba948026b54dda102e867efd2c5b821db62ea30da9220dd169117. -/
namespace E1052SupplierPrimes

private def bucket0 : List ℕ :=
  [769, 30977, 159233, 1652737, 2414849, 3505409, 6460673, 8793857, 9064193, 9254657]

set_option maxRecDepth 20000 in
private theorem prime0 {p : ℕ} (h : p ∈ bucket0) : p.Prime := by
  simp only [bucket0, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private def bucket1 : List ℕ :=
  [4099, 14851, 18947, 26627, 28163, 32003, 42499, 51203, 72707, 80387, 87299, 91139, 106243,
   108803, 118787, 120067, 166147, 170243, 176899, 207619, 226819, 228611, 240899, 355331, 375043,
   578819, 612611, 882179, 955139, 1036291, 1124867, 1241347, 1316099, 1547779, 1773571, 2963971,
   4497923, 4945411, 5224963, 8455427]

set_option maxRecDepth 20000 in
private theorem prime1 {p : ℕ} (h : p ∈ bucket1) : p.Prime := by
  simp only [bucket1, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private def bucket2 : List ℕ :=
  [5, 2309, 12037, 54277, 100357, 121349, 3401221]

set_option maxRecDepth 20000 in
private theorem prime2 {p : ℕ} (h : p ∈ bucket2) : p.Prime := by
  simp only [bucket2, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private def bucket3 : List ℕ :=
  [7, 263, 1031, 1543, 2311, 3079, 3847, 7687, 10247, 11783, 13831, 16903, 45319]

set_option maxRecDepth 20000 in
private theorem prime3 {p : ℕ} (h : p ∈ bucket3) : p.Prime := by
  simp only [bucket3, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num

private def bucket4 : List ℕ :=
  [521, 1289, 1801, 3593, 78857, 200713, 281609, 308489, 309769, 318473, 324617, 363017, 438281,
   557321, 592393, 597769, 640777, 1096969, 1237513, 1827593, 2070793, 2119433, 2124041, 2316553,
   2569481, 3058697, 3317257, 6395657, 6732041, 6802441]

set_option maxRecDepth 20000 in
private theorem prime4 {p : ℕ} (h : p ∈ bucket4) : p.Prime := by
  simp only [bucket4, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl <;> norm_num

private def bucket5 : List ℕ :=
  [11, 16139, 35339, 36107, 43787, 69899, 74507, 86027, 86539, 120587, 122891, 124427, 125963,
   129803, 186379, 237067, 268043, 301579, 321547, 352267, 437771, 774667, 804619, 1114891,
   1155851, 1191691, 1254667, 1753867, 1925387, 2088971, 2286091, 2949643, 3798539, 4997899,
   5304331, 5864459, 5917963, 6620171, 9647371, 19832843]

set_option maxRecDepth 20000 in
private theorem prime5 {p : ℕ} (h : p ∈ bucket5) : p.Prime := by
  simp only [bucket5, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private def bucket6 : List ℕ :=
  [13, 269, 1549]

set_option maxRecDepth 20000 in
private theorem prime6 {p : ℕ} (h : p ∈ bucket6) : p.Prime := by
  simp only [bucket6, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> norm_num

private def bucket7 : List ℕ :=
  [271, 1039, 42767, 72719, 79631, 214031]

set_option maxRecDepth 20000 in
private theorem prime7 {p : ℕ} (h : p ∈ bucket7) : p.Prime := by
  simp only [bucket7, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private def bucket8 : List ℕ :=
  [17, 1553, 2833, 191249, 201233, 254993, 302609, 329489, 518417, 619537, 629009, 638993, 642833,
   688657, 854033, 857873, 1017617, 1021457, 1463569, 2091281, 2272273, 3461137, 4492049, 7896593,
   9350161, 10724881, 10785809, 13229329, 14165521]

set_option maxRecDepth 20000 in
private theorem prime8 {p : ℕ} (h : p ∈ bucket8) : p.Prime := by
  simp only [bucket8, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num

private def bucket9 : List ℕ :=
  [19, 1811, 7187, 9491, 11027, 14867, 17939, 44819, 47123, 54547, 64019, 70163, 83219, 88339,
   117779, 123923, 126227, 132371, 158227, 182803, 311827, 331027, 380179, 435731, 531731, 751123,
   887059, 1007891, 1337363, 1733651, 2197523, 2234899, 2598163, 3270419, 4261651, 7852307,
   10008083, 12848659]

set_option maxRecDepth 20000 in
private theorem prime9 {p : ℕ} (h : p ∈ bucket9) : p.Prime := by
  simp only [bucket9, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private def bucket10 : List ℕ :=
  [277, 1301, 2069]

set_option maxRecDepth 20000 in
private theorem prime10 {p : ℕ} (h : p ∈ bucket10) : p.Prime := by
  simp only [bucket10, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> norm_num

private def bucket11 : List ℕ :=
  [23, 1303, 1559, 6679, 12823, 34583]

set_option maxRecDepth 20000 in
private theorem prime11 {p : ℕ} (h : p ∈ bucket11) : p.Prime := by
  simp only [bucket11, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private def bucket12 : List ℕ :=
  [1049, 4889, 5657, 15641, 133657, 135449, 145433, 153113, 182297, 397337, 477209, 573977,
   619033, 656153, 822553, 1185817, 1198361, 1366297, 1866521, 2397209, 2534681, 2608409, 2973721,
   3180313, 4333081, 8641817]

set_option maxRecDepth 20000 in
private theorem prime12 {p : ℕ} (h : p ∈ bucket12) : p.Prime := by
  simp only [bucket12, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private def bucket13 : List ℕ :=
  [1051, 1307, 19739, 20507, 31259, 31771, 45083, 50459, 77339, 92699, 95003, 100379, 133403,
   134171, 147739, 181787, 200731, 209179, 316699, 351259, 444187, 499483, 550427, 560411, 656923,
   695323, 1096219, 1305371, 1872667, 2367259, 2783771, 3132443, 5444891, 5894683, 6754331,
   7667483, 8585243, 10108699, 14371867]

set_option maxRecDepth 20000 in
private theorem prime13 {p : ℕ} (h : p ∈ bucket13) : p.Prime := by
  simp only [bucket13, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private def bucket14 : List ℕ :=
  [29, 541, 797, 6173, 31517, 48157, 285469]

set_option maxRecDepth 20000 in
private theorem prime14 {p : ℕ} (h : p ∈ bucket14) : p.Prime := by
  simp only [bucket14, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private def bucket15 : List ℕ :=
  [31, 1567, 1823, 3359, 4639, 5407, 11551, 72223, 162847]

set_option maxRecDepth 20000 in
private theorem prime15 {p : ℕ} (h : p ∈ bucket15) : p.Prime := by
  simp only [bucket15, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private def bucket16 : List ℕ :=
  [3617, 4129, 6689, 8737, 280097, 382241, 406817, 565793, 608033, 865057, 1058593, 1172257,
   1306913, 1328417, 1473569, 3111457, 3278113, 4076833, 4166689, 4708129, 12418337, 16269089]

set_option maxRecDepth 20000 in
private theorem prime16 {p : ℕ} (h : p ∈ bucket16) : p.Prime := by
  simp only [bucket16, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private def bucket17 : List ℕ :=
  [2339, 15907, 16931, 32803, 40739, 41507, 58403, 67619, 79139, 87587, 90659, 112163, 121379,
   205603, 253987, 351779, 376099, 447011, 572963, 651043, 671779, 1273891, 1469731, 1478179,
   1990691, 2831651, 2899747, 3373091, 4488739, 4664867]

set_option maxRecDepth 20000 in
private theorem prime17 {p : ℕ} (h : p ∈ bucket17) : p.Prime := by
  simp only [bucket17, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl <;> norm_num

private def bucket18 : List ℕ :=
  [37, 293, 3109, 6949, 7717, 170021, 333349, 648997]

set_option maxRecDepth 20000 in
private theorem prime18 {p : ℕ} (h : p ∈ bucket18) : p.Prime := by
  simp only [bucket18, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private def bucket19 : List ℕ :=
  [1319, 7207, 760871]

set_option maxRecDepth 20000 in
private theorem prime19 {p : ℕ} (h : p ∈ bucket19) : p.Prime := by
  simp only [bucket19, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> norm_num

private def bucket20 : List ℕ :=
  [41, 809, 1321, 2089, 4649, 9769, 15913, 43049, 57641, 95273, 97577, 99881, 170537, 216617,
   242729, 342569, 347177, 390953, 444713, 829993, 878377, 906793, 1157929, 1255721, 1475113,
   1536553, 2154281, 2167849, 2386217, 3011369, 3606569, 4901417, 4946729, 5890601]

set_option maxRecDepth 20000 in
private theorem prime20 {p : ℕ} (h : p ∈ bucket20) : p.Prime := by
  simp only [bucket20, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl <;> norm_num

private def bucket21 : List ℕ :=
  [43, 811, 1579, 2347, 4139, 18731, 29483, 57899, 58411, 62507, 65579, 67883, 73259, 74027,
   77867, 83243, 87083, 92459, 93739, 108587, 111659, 124459, 144427, 162859, 211499, 289067,
   340267, 573739, 1463339, 1465643, 5353259, 7710251, 8807723, 11239979]

set_option maxRecDepth 20000 in
private theorem prime21 {p : ℕ} (h : p ∈ bucket21) : p.Prime := by
  simp only [bucket21, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl <;> norm_num

private def bucket22 : List ℕ :=
  [1069, 4909, 15149, 40493, 45869, 11547181]

set_option maxRecDepth 20000 in
private theorem prime22 {p : ℕ} (h : p ∈ bucket22) : p.Prime := by
  simp only [bucket22, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private def bucket23 : List ℕ :=
  [47, 1327, 3119, 6703, 10799, 15919, 23087, 26927, 29231, 1432111]

set_option maxRecDepth 20000 in
private theorem prime23 {p : ℕ} (h : p ∈ bucket23) : p.Prime := by
  simp only [bucket23, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private def bucket24 : List ℕ :=
  [3121, 6961, 11057, 26417, 52529, 54833, 107057, 126257, 431153, 438833, 444209, 619313, 782129,
   862769, 951089, 1313329, 1463857, 1626673, 2073649, 2135857, 2732593, 2832433, 2982193,
   4147249, 5562929]

set_option maxRecDepth 20000 in
private theorem prime24 {p : ℕ} (h : p ∈ bucket24) : p.Prime := by
  simp only [bucket24, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private def bucket25 : List ℕ :=
  [307, 2099, 7219, 14387, 23603, 28979, 40499, 46643, 48947, 71987, 93491, 95539, 98867, 101939,
   104243, 107827, 115763, 129587, 132403, 141619, 280883, 299059, 325939, 362291, 404531, 491059,
   560179, 650291, 677683, 899123, 1070131, 1398323, 1452083, 1768243, 1872691, 2229299, 4161331,
   4334899, 6668083, 8666419, 12206899, 13203251, 15364147]

set_option maxRecDepth 20000 in
private theorem prime25 {p : ℕ} (h : p ∈ bucket25) : p.Prime := by
  simp only [bucket25, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private def bucket26 : List ℕ :=
  [53, 33589, 63541, 264757, 449077, 473141, 617269, 697397, 900917, 1662517]

set_option maxRecDepth 20000 in
private theorem prime26 {p : ℕ} (h : p ∈ bucket26) : p.Prime := by
  simp only [bucket26, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private def bucket27 : List ℕ :=
  [311, 823, 60727, 95287, 193847, 1719863]

set_option maxRecDepth 20000 in
private theorem prime27 {p : ℕ} (h : p ∈ bucket27) : p.Prime := by
  simp only [bucket27, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private def bucket28 : List ℕ :=
  [313, 569, 2617, 5689, 7481, 11833, 18233, 78137, 137273, 166457, 220217, 284729, 349241,
   357689, 371513, 376889, 411449, 527929, 570937, 597049, 1115449, 1175353, 1441849, 2220089,
   2920249, 5097017, 7320121, 7415609]

set_option maxRecDepth 20000 in
private theorem prime28 {p : ℕ} (h : p ∈ bucket28) : p.Prime := by
  simp only [bucket28, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num

private def bucket29 : List ℕ :=
  [59, 571, 3643, 9787, 12347, 21563, 23099, 36923, 42299, 70459, 86587, 88379, 96059, 96827,
   99643, 109883, 113467, 113723, 116027, 130363, 130619, 132667, 155707, 177979, 182587, 187963,
   199483, 206651, 297019, 318523, 325691, 326203, 383291, 461627, 520763, 621883, 651323, 781883,
   1048123, 1263931, 1809979, 1854011, 5196859, 6733627, 7809083, 8475451, 11766331]

set_option maxRecDepth 20000 in
private theorem prime29 {p : ℕ} (h : p ∈ bucket29) : p.Prime := by
  simp only [bucket29, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl <;> norm_num

private def bucket30 : List ℕ :=
  [61, 829, 4157, 5693, 9277, 9533, 27197, 113213, 144701, 423229]

set_option maxRecDepth 20000 in
private theorem prime30 {p : ℕ} (h : p ∈ bucket30) : p.Prime := by
  simp only [bucket30, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private def bucket31 : List ℕ :=
  [1087, 4159, 6719, 11071, 14143, 44351]

set_option maxRecDepth 20000 in
private theorem prime31 {p : ℕ} (h : p ∈ bucket31) : p.Prime := by
  simp only [bucket31, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private def bucket32 : List ℕ :=
  [577, 1601, 2113, 5441, 5953, 19009, 93761, 2435393, 2738753, 3114817, 3340097, 7716161]

set_option maxRecDepth 20000 in
private theorem prime32 {p : ℕ} (h : p ∈ bucket32) : p.Prime := by
  simp only [bucket32, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private def bucket33 : List ℕ :=
  [67, 2371, 3907, 6211, 16963, 21059, 33347, 44867, 55619, 57923, 63299, 67139, 80963, 109379,
   120899, 126019, 149827, 155203, 191299, 219971, 225859, 237379, 260419, 301123, 348739, 352579,
   404291, 460099, 715843, 758339, 782659, 948547, 1155907, 1914691, 1930307, 2307139, 2704963,
   4915523, 5241667, 5468483, 6035779, 7667267, 9085763, 9268291, 10190659]

set_option maxRecDepth 20000 in
private theorem prime33 {p : ℕ} (h : p ∈ bucket33) : p.Prime := by
  simp only [bucket33, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    <;> norm_num

private def bucket34 : List ℕ :=
  [1861, 5189, 6469, 14149, 82757, 649541]

set_option maxRecDepth 20000 in
private theorem prime34 {p : ℕ} (h : p ∈ bucket34) : p.Prime := by
  simp only [bucket34, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private def bucket35 : List ℕ :=
  [71, 839, 1607]

set_option maxRecDepth 20000 in
private theorem prime35 {p : ℕ} (h : p ∈ bucket35) : p.Prime := by
  simp only [bucket35, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> norm_num

private def bucket36 : List ℕ :=
  [73, 1609, 2633, 5449, 8009, 20297, 52553, 66377, 77641, 138569, 175433, 184649, 187721, 213833,
   332617, 375113, 423497, 476233, 571721, 666697, 761161, 1019209, 1163081, 1297993, 1415497,
   1464649, 2082889, 2604617, 3822409, 4708681, 5656649, 8581193, 10016329, 12665929, 21086281]

set_option maxRecDepth 20000 in
private theorem prime36 {p : ℕ} (h : p ∈ bucket36) : p.Prime := by
  simp only [bucket36, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private def bucket37 : List ℕ :=
  [331, 587, 1867, 7499, 9547, 11083, 12107, 30539, 32843, 36683, 38219, 65099, 65867, 77899,
   82763, 147787, 206923, 209227, 220747, 229963, 251467, 289099, 302411, 317003, 526667, 536651,
   586571, 714827, 819787, 971339, 1044299, 1067083, 2568523, 2864203, 3064651, 5101643, 6453067,
   10104139, 11327051, 13724747, 14436427]

set_option maxRecDepth 20000 in
private theorem prime37 {p : ℕ} (h : p ∈ bucket37) : p.Prime := by
  simp only [bucket37, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private def bucket38 : List ℕ :=
  [52301, 73037, 515149, 5741389]

set_option maxRecDepth 20000 in
private theorem prime38 {p : ℕ} (h : p ∈ bucket38) : p.Prime := by
  simp only [bucket38, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> norm_num

private def bucket39 : List ℕ :=
  [79, 1871, 2383, 13903, 23887, 50767, 110927]

set_option maxRecDepth 20000 in
private theorem prime39 {p : ℕ} (h : p ∈ bucket39) : p.Prime := by
  simp only [bucket39, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private def bucket40 : List ℕ :=
  [337, 593, 1873, 4177, 17489, 115793, 121169, 237137, 411473, 429137, 492113, 517457, 567377,
   799313, 972113, 1144657, 1348177, 1749329, 2670673, 2733649, 2821969, 3304529, 5310289,
   20214097]

set_option maxRecDepth 20000 in
private theorem prime40 {p : ℕ} (h : p ∈ bucket40) : p.Prime := by
  simp only [bucket40, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private def bucket41 : List ℕ :=
  [83, 1619, 2131, 28499, 30803, 33107, 36947, 40787, 42323, 84307, 92243, 111443, 112979, 122963,
   150611, 278867, 354643, 358483, 370003, 376147, 377171, 515923, 629843, 800083, 1615699,
   1786451, 2287699, 2946131, 3455827, 3810899, 4274003, 4492627, 5710163, 6369619, 6756179]

set_option maxRecDepth 20000 in
private theorem prime41 {p : ℕ} (h : p ∈ bucket41) : p.Prime := by
  simp only [bucket41, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private def bucket42 : List ℕ :=
  [853, 1109, 1621, 2389, 7253, 54869, 88661, 125269, 134741, 765781, 966997, 1050197]

set_option maxRecDepth 20000 in
private theorem prime42 {p : ℕ} (h : p ∈ bucket42) : p.Prime := by
  simp only [bucket42, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private def bucket43 : List ℕ :=
  [599, 1367, 2903, 28759, 29527, 216919, 509783]

set_option maxRecDepth 20000 in
private theorem prime43 {p : ℕ} (h : p ∈ bucket43) : p.Prime := by
  simp only [bucket43, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private def bucket44 : List ℕ :=
  [89, 601, 857, 2137, 5209, 9049, 9817, 18521, 75353, 87641, 129113, 132953, 146009, 159833,
   188249, 223577, 244313, 262489, 280409, 347993, 382553, 434009, 436313, 1071193, 1082969,
   1220953, 1237849, 1444697, 1693273, 1850969, 3711833, 4208473, 8282201, 8488537, 9402457,
   10932569, 11118169, 11204953, 15919961, 23094361]

set_option maxRecDepth 20000 in
private theorem prime44 {p : ℕ} (h : p ∈ bucket44) : p.Prime := by
  simp only [bucket44, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private def bucket45 : List ℕ :=
  [347, 859, 6491, 13147, 26459, 32603, 38747, 47963, 49499, 64091, 67931, 76379, 107099, 109147,
   110939, 128347, 128603, 150107, 356443, 434267, 486491, 1070939, 1266779, 1297243, 1481819,
   1774939, 2307419, 2523739, 2787931, 4688219, 5306459, 6531419, 8578651, 16657499]

set_option maxRecDepth 20000 in
private theorem prime45 {p : ℕ} (h : p ∈ bucket45) : p.Prime := by
  simp only [bucket45, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl <;> norm_num

private def bucket46 : List ℕ :=
  [349, 2141, 3677, 27997, 38237, 2864221]

set_option maxRecDepth 20000 in
private theorem prime46 {p : ℕ} (h : p ∈ bucket46) : p.Prime := by
  simp only [bucket46, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private def bucket47 : List ℕ :=
  [607, 2143, 27743, 58207, 356959]

set_option maxRecDepth 20000 in
private theorem prime47 {p : ℕ} (h : p ∈ bucket47) : p.Prime := by
  simp only [bucket47, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> norm_num

private def bucket48 : List ℕ :=
  [97, 353, 770657, 946273, 954209, 1058657, 1589089, 1774177, 1782113, 2946913, 5542753, 5974369,
   17955937]

set_option maxRecDepth 20000 in
private theorem prime48 {p : ℕ} (h : p ∈ bucket48) : p.Prime := by
  simp only [bucket48, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num

private def bucket49 : List ℕ :=
  [12899, 39779, 62563, 63587, 65123, 67427, 78179, 86627, 101987, 104803, 129379, 136547, 150883,
   240739, 269923, 316003, 325987, 350563, 400739, 406883, 581731, 634211, 666467, 1127011,
   1601123, 1618531, 1835363, 2544739, 4920163, 7830371, 12693859]

set_option maxRecDepth 20000 in
private theorem prime49 {p : ℕ} (h : p ∈ bucket49) : p.Prime := by
  simp only [bucket49, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl <;> norm_num

private def bucket50 : List ℕ :=
  [101, 613, 1381, 1637, 2917, 8293, 10853, 13669, 17509, 28517, 47717, 480101, 6940261]

set_option maxRecDepth 20000 in
private theorem prime50 {p : ℕ} (h : p ∈ bucket50) : p.Prime := by
  simp only [bucket50, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num

private def bucket51 : List ℕ :=
  [103, 359, 3943, 8039, 9319, 12647, 25447, 27239]

set_option maxRecDepth 20000 in
private theorem prime51 {p : ℕ} (h : p ∈ bucket51) : p.Prime := by
  simp only [bucket51, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private def bucket52 : List ℕ :=
  [617, 4969, 47977, 77417, 104297, 127081, 249449, 366953, 429673, 430697, 497257, 529513,
   775273, 898153, 1234537, 1484137, 1918313, 2364521, 2403689, 3325033, 3466601, 4283753,
   4659049, 5015657, 6674281, 11319401]

set_option maxRecDepth 20000 in
private theorem prime52 {p : ℕ} (h : p ∈ bucket52) : p.Prime := by
  simp only [bucket52, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private def bucket53 : List ℕ :=
  [2411, 3691, 9067, 14699, 19051, 26987, 41579, 60779, 61547, 66923, 72043, 76907, 79979, 103787,
   111467, 132971, 143467, 230507, 256363, 265579, 328043, 374123, 376171, 379499, 401771, 610667,
   902507, 931691, 974443, 1377643, 1470059, 1866859, 2218091, 2252651, 2314603, 2690923, 2964331,
   4048747, 5844331, 11876203]

set_option maxRecDepth 20000 in
private theorem prime53 {p : ℕ} (h : p ∈ bucket53) : p.Prime := by
  simp only [bucket53, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private def bucket54 : List ℕ :=
  [109, 877, 3181, 11117, 163181, 487021, 679277, 4416877]

set_option maxRecDepth 20000 in
private theorem prime54 {p : ℕ} (h : p ∈ bucket54) : p.Prime := by
  simp only [bucket54, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private def bucket55 : List ℕ :=
  [367, 13679]

set_option maxRecDepth 20000 in
private theorem prime55 {p : ℕ} (h : p ∈ bucket55) : p.Prime := by
  simp only [bucket55, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> norm_num

private def bucket56 : List ℕ :=
  [113, 881, 2417, 43889, 109937, 176753, 620657, 629873, 984689, 1007729, 1432177, 2015089,
   2477681, 2664049, 3059569, 3741809, 4014449, 4317553, 5322353, 7317617, 14377073, 15492721]

set_option maxRecDepth 20000 in
private theorem prime56 {p : ℕ} (h : p ∈ bucket56) : p.Prime := by
  simp only [bucket56, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private def bucket57 : List ℕ :=
  [883, 3187, 4211, 8563, 19571, 22643, 28019, 30323, 36467, 36979, 40819, 51827, 62323, 74099,
   76403, 78707, 89459, 101747, 117619, 125299, 126067, 127859, 152947, 193139, 236659, 255859,
   260467, 275827, 296563, 299891, 429683, 504947, 533363, 642419, 807539, 1320307, 1372531,
   1433203, 1553011, 1841779, 1910131, 2436979, 3047027, 4121203, 4546163, 6727027]

set_option maxRecDepth 20000 in
private theorem prime57 {p : ℕ} (h : p ∈ bucket57) : p.Prime := by
  simp only [bucket57, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl <;> norm_num

private def bucket58 : List ℕ :=
  [373, 161141, 441461]

set_option maxRecDepth 20000 in
private theorem prime58 {p : ℕ} (h : p ∈ bucket58) : p.Prime := by
  simp only [bucket58, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> norm_num

private def bucket59 : List ℕ :=
  [631, 887, 1399, 3191]

set_option maxRecDepth 20000 in
private theorem prime59 {p : ℕ} (h : p ∈ bucket59) : p.Prime := by
  simp only [bucket59, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> norm_num

private def bucket60 : List ℕ :=
  [1913, 3449, 4729, 9337, 11897, 24697, 84857, 103289, 134777, 151673, 175993, 215417, 423289,
   488057, 489337, 799609, 1063033, 1302137, 1309817, 1411961, 1586041, 2380921, 2430073, 3464057,
   5413241, 10505849, 11457401, 16139897]

set_option maxRecDepth 20000 in
private theorem prime60 {p : ℕ} (h : p ∈ bucket60) : p.Prime := by
  simp only [bucket60, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num

private def bucket61 : List ℕ :=
  [379, 7547, 33403, 49019, 55163, 60539, 64123, 99707, 104827, 106619, 110459, 114299, 185467,
   240763, 259451, 276347, 302459, 352123, 362107, 410747, 440443, 824699, 850043, 909691, 912763,
   924283, 941179, 1906043, 2011003, 2172283, 5878139, 7571323, 9222523, 19744891]

set_option maxRecDepth 20000 in
private theorem prime61 {p : ℕ} (h : p ∈ bucket61) : p.Prime := by
  simp only [bucket61, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl <;> norm_num

private def bucket62 : List ℕ :=
  [3709, 5501, 41597, 625789, 787069]

set_option maxRecDepth 20000 in
private theorem prime62 {p : ℕ} (h : p ∈ bucket62) : p.Prime := by
  simp only [bucket62, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> norm_num

private def bucket63 : List ℕ :=
  [6271, 25471, 63103]

set_option maxRecDepth 20000 in
private theorem prime63 {p : ℕ} (h : p ∈ bucket63) : p.Prime := by
  simp only [bucket63, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> norm_num

private def bucket64 : List ℕ :=
  [1153, 1409, 10369, 1306241, 1968257, 6054017, 6610817, 7946369]

set_option maxRecDepth 20000 in
private theorem prime64 {p : ℕ} (h : p ∈ bucket64) : p.Prime := by
  simp only [bucket64, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private def bucket65 : List ℕ :=
  [131, 2179, 3203, 17027, 28547, 50051, 73859, 78467, 78979, 90499, 103043, 104323, 104579,
   116099, 127363, 132739, 142979, 181123, 190339, 307843, 348547, 439171, 477571, 483971, 737411,
   1228163, 1903747, 2817667, 3627139, 6192259, 11689859]

set_option maxRecDepth 20000 in
private theorem prime65 {p : ℕ} (h : p ∈ bucket65) : p.Prime := by
  simp only [bucket65, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl <;> norm_num

private def bucket66 : List ℕ :=
  [389, 1669, 8069, 8581, 9349, 12421, 19333, 43397, 79493, 154501, 320389]

set_option maxRecDepth 20000 in
private theorem prime66 {p : ℕ} (h : p ∈ bucket66) : p.Prime := by
  simp only [bucket66, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private def bucket67 : List ℕ :=
  [3463, 4999, 8839, 34439, 164231, 1473671]

set_option maxRecDepth 20000 in
private theorem prime67 {p : ℕ} (h : p ∈ bucket67) : p.Prime := by
  simp only [bucket67, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private def bucket68 : List ℕ :=
  [137, 26249, 53897, 101513, 110729, 203657, 266633, 268937, 333449, 362633, 508297, 510089,
   644489, 648841, 778633, 1118857, 1177481, 1188233, 1461641, 1481353, 1645961, 3949961, 3997577,
   6011017, 9212809, 10643849]

set_option maxRecDepth 20000 in
private theorem prime68 {p : ℕ} (h : p ∈ bucket68) : p.Prime := by
  simp only [bucket68, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private def bucket69 : List ℕ :=
  [139, 907, 1163, 1931, 18059, 24203, 43403, 44939, 45707, 46219, 48523, 62347, 65419, 67723,
   81547, 83339, 94603, 114827, 152203, 205963, 215179, 227467, 242059, 255371, 308107, 820619,
   856459, 1520011, 1665931, 2429579, 2665867, 3195019, 3387019, 8757131, 15795851]

set_option maxRecDepth 20000 in
private theorem prime69 {p : ℕ} (h : p ∈ bucket69) : p.Prime := by
  simp only [bucket69, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private def bucket70 : List ℕ :=
  [397, 683149]

set_option maxRecDepth 20000 in
private theorem prime70 {p : ℕ} (h : p ∈ bucket70) : p.Prime := by
  simp only [bucket70, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> norm_num

private def bucket71 : List ℕ :=
  [911, 2447, 3727, 21647, 22159, 27791, 81551, 89231, 2653327]

set_option maxRecDepth 20000 in
private theorem prime71 {p : ℕ} (h : p ∈ bucket71) : p.Prime := by
  simp only [bucket71, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private def bucket72 : List ℕ :=
  [401, 3217, 4241, 8849, 13457, 81553, 391057, 556177, 586129, 656273, 676241, 704657, 746129,
   756881, 869777, 903569, 945809, 1191313, 1632913, 1778321, 1905041, 2038417, 2410897, 2960273,
   3383441, 3850129, 6960017, 7564177, 9417361, 11060113, 12846481]

set_option maxRecDepth 20000 in
private theorem prime72 {p : ℕ} (h : p ∈ bucket72) : p.Prime := by
  simp only [bucket72, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl <;> norm_num

private def bucket73 : List ℕ :=
  [659, 1171, 5011, 11923, 26003, 28307, 51347, 73363, 87443, 98963, 105107, 112019, 112787,
   193939, 204947, 214163, 221587, 266899, 347539, 408979, 449171, 543379, 560531, 680083, 728723,
   812179, 813203, 914579, 920467, 1192339, 1783699, 2459027, 2833811, 3176851, 4230803, 5565331,
   18867091, 19301267]

set_option maxRecDepth 20000 in
private theorem prime73 {p : ℕ} (h : p ∈ bucket73) : p.Prime := by
  simp only [bucket73, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private def bucket74 : List ℕ :=
  [149, 661, 3733, 19861, 30869, 72341]

set_option maxRecDepth 20000 in
private theorem prime74 {p : ℕ} (h : p ∈ bucket74) : p.Prime := by
  simp only [bucket74, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private def bucket75 : List ℕ :=
  [151, 919, 15511, 17047, 196247, 658327]

set_option maxRecDepth 20000 in
private theorem prime75 {p : ℕ} (h : p ∈ bucket75) : p.Prime := by
  simp only [bucket75, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private def bucket76 : List ℕ :=
  [409, 1433, 5273, 8089, 67481, 82073, 106649, 118169, 197273, 300953, 337817, 385433, 403097,
   438937, 662681, 1030297, 1083289, 1278617, 1491097, 1721497, 1900441, 2363033, 2396057,
   2399641, 3984793, 5421209, 9099161, 9543577, 11482777]

set_option maxRecDepth 20000 in
private theorem prime76 {p : ℕ} (h : p ∈ bucket76) : p.Prime := by
  simp only [bucket76, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num

private def bucket77 : List ℕ :=
  [3739, 4507, 5531, 6043, 18587, 20123, 27803, 29339, 39323, 44699, 50587, 52379, 53147, 77723,
   102043, 106907, 113819, 115099, 128923, 153499, 238747, 280219, 294043, 296347, 335771, 364699,
   382363, 389531, 424091, 574619, 627611, 670619, 790171, 876443, 997019, 1009819, 1093531,
   1121947, 1262491, 1496987, 2168731, 2260891, 2675867, 2704027, 2853787, 3043483, 3249563,
   3496859, 3688859, 4037531, 4130459]

set_option maxRecDepth 20000 in
private theorem prime77 {p : ℕ} (h : p ∈ bucket77) : p.Prime := by
  simp only [bucket77, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private def bucket78 : List ℕ :=
  [157, 1949, 3229, 101533, 358301, 388253, 587677]

set_option maxRecDepth 20000 in
private theorem prime78 {p : ℕ} (h : p ∈ bucket78) : p.Prime := by
  simp only [bucket78, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private def bucket79 : List ℕ :=
  [6047, 11423, 27551, 40351, 90527]

set_option maxRecDepth 20000 in
private theorem prime79 {p : ℕ} (h : p ∈ bucket79) : p.Prime := by
  simp only [bucket79, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> norm_num

private def bucket80 : List ℕ :=
  [673, 929, 7841, 8353, 13729, 40609, 76961, 100769, 258977, 481697, 503969, 523169, 729761,
   753569, 800417, 1043873, 1202849, 1262753, 1266593, 1610657, 1902497, 2035361, 3981473,
   4162721, 4345249, 4512161, 5507233, 6577313, 15062689, 19272353]

set_option maxRecDepth 20000 in
private theorem prime80 {p : ℕ} (h : p ∈ bucket80) : p.Prime := by
  simp only [bucket80, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl <;> norm_num

private def bucket81 : List ℕ :=
  [163, 419, 1699, 4259, 7331, 16547, 27299, 31139, 43427, 44963, 47779, 90787, 97187, 136099,
   188579, 215459, 230563, 299171, 318883, 340387, 486307, 682147, 784547, 970147, 1081763,
   1574563, 1638563, 1955491, 2505379, 2719139, 3627683, 5345699, 9807779, 11298467]

set_option maxRecDepth 20000 in
private theorem prime81 {p : ℕ} (h : p ∈ bucket81) : p.Prime := by
  simp only [bucket81, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl <;> norm_num

private def bucket82 : List ℕ :=
  [677, 4261, 7333, 8101, 11173, 18341, 38821]

set_option maxRecDepth 20000 in
private theorem prime82 {p : ℕ} (h : p ∈ bucket82) : p.Prime := by
  simp only [bucket82, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private def bucket83 : List ℕ :=
  [167, 1447, 7079, 7591, 20903, 30119, 33191, 36263, 280487, 676007, 943783]

set_option maxRecDepth 20000 in
private theorem prime83 {p : ℕ} (h : p ∈ bucket83) : p.Prime := by
  simp only [bucket83, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private def bucket84 : List ℕ :=
  [937, 2729, 22697, 160169, 262313, 422057, 438953, 452009, 471209, 486569, 500393, 572329,
   1132969, 1328297, 1421737, 1531561, 1933993, 1962409, 2378921, 4350121, 4742057, 14278057]

set_option maxRecDepth 20000 in
private theorem prime84 {p : ℕ} (h : p ∈ bucket84) : p.Prime := by
  simp only [bucket84, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private def bucket85 : List ℕ :=
  [683, 1451, 3499, 10667, 21419, 26539, 29611, 37547, 41387, 58027, 67499, 73643, 74923, 88747,
   89003, 94379, 104107, 129707, 134059, 138923, 266411, 303019, 483499, 528811, 670379, 746411,
   919979, 2374571, 2442667, 2567083, 3255979, 3726763, 4315819]

set_option maxRecDepth 20000 in
private theorem prime85 {p : ℕ} (h : p ∈ bucket85) : p.Prime := by
  simp only [bucket85, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl <;> norm_num

private def bucket86 : List ℕ :=
  [173, 1453, 1709, 2477, 19373, 59053]

set_option maxRecDepth 20000 in
private theorem prime86 {p : ℕ} (h : p ∈ bucket86) : p.Prime := by
  simp only [bucket86, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private def bucket87 : List ℕ :=
  [8111, 13999, 24239, 43951, 121007]

set_option maxRecDepth 20000 in
private theorem prime87 {p : ℕ} (h : p ∈ bucket87) : p.Prime := by
  simp only [bucket87, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> norm_num

private def bucket88 : List ℕ :=
  [433, 1201, 4273, 6577, 296369, 354737, 373937, 496817, 502961, 511409, 914609, 992689, 1491377,
   2043313, 2279857, 2347441, 2377393, 2725553, 3200177, 3272369, 4781489, 5783473, 6338993,
   8435377, 18804913]

set_option maxRecDepth 20000 in
private theorem prime88 {p : ℕ} (h : p ∈ bucket88) : p.Prime := by
  simp only [bucket88, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private def bucket89 : List ℕ :=
  [179, 691, 1459, 4019, 10163, 11699, 19379, 37811, 61363, 88499, 107699, 121267, 121523, 132019,
   133811, 144307, 148147, 161971, 219059, 226483, 239027, 244147, 268211, 333491, 353459, 552883,
   583859, 590771, 604339, 606899, 652723, 715699, 729779, 898483, 1153459, 1331123, 1679539,
   1701299, 2717107, 3084979, 3492019, 3855539, 4185523, 5948851, 6051763, 6213043, 6740659,
   9616819, 14782387]

set_option maxRecDepth 20000 in
private theorem prime89 {p : ℕ} (h : p ∈ bucket89) : p.Prime := by
  simp only [bucket89, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl <;> norm_num

private def bucket90 : List ℕ :=
  [181, 1973, 4021, 5813, 18869, 742069]

set_option maxRecDepth 20000 in
private theorem prime90 {p : ℕ} (h : p ∈ bucket90) : p.Prime := by
  simp only [bucket90, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private def bucket91 : List ℕ :=
  [439, 2999, 5303, 12983, 15287, 36791, 57527, 70583, 2208439]

set_option maxRecDepth 20000 in
private theorem prime91 {p : ℕ} (h : p ∈ bucket91) : p.Prime := by
  simp only [bucket91, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private def bucket92 : List ℕ :=
  [1721, 21433, 102329, 114617, 159673, 173497, 190649, 333497, 386489, 421049, 433337, 444089,
   448697, 456377, 757433, 772537, 1279417, 1347769, 1500857, 1861817, 2237369, 2757049, 2868409,
   5728441, 6799033, 7061689, 8781497, 11343289]

set_option maxRecDepth 20000 in
private theorem prime92 {p : ℕ} (h : p ∈ bucket92) : p.Prime := by
  simp only [bucket92, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num

private def bucket93 : List ℕ :=
  [1979, 3259, 14011, 21179, 51131, 58043, 61627, 75707, 92347, 103099, 121019, 148667, 151483,
   234683, 251323, 280507, 342203, 345019, 410299, 454331, 514747, 975803, 1040059, 1269179,
   1403323, 1430971, 1980859, 2158523, 2951867, 3593659, 3869627, 3907003, 4953787, 6413243]

set_option maxRecDepth 20000 in
private theorem prime93 {p : ℕ} (h : p ∈ bucket93) : p.Prime := by
  simp only [bucket93, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl <;> norm_num

private def bucket94 : List ℕ :=
  [701, 2749, 10429, 11197, 244669, 597437, 713917]

set_option maxRecDepth 20000 in
private theorem prime94 {p : ℕ} (h : p ∈ bucket94) : p.Prime := by
  simp only [bucket94, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private def bucket95 : List ℕ :=
  [191, 4799, 81343]

set_option maxRecDepth 20000 in
private theorem prime95 {p : ℕ} (h : p ∈ bucket95) : p.Prime := by
  simp only [bucket95, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> norm_num

private def bucket96 : List ℕ :=
  [193, 449, 1217, 2753, 5569, 13249, 25793, 26561, 38593, 522689, 703169, 737729, 948929,
   1117889, 1248449, 2243777, 2547137, 2608577, 3351233, 7348417, 10249153, 11220673, 11948737,
   12029377, 17391041]

set_option maxRecDepth 20000 in
private theorem prime96 {p : ℕ} (h : p ∈ bucket96) : p.Prime := by
  simp only [bucket96, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private def bucket97 : List ℕ :=
  [1987, 2243, 12227, 15299, 29123, 39107, 42179, 53699, 56003, 69827, 79043, 100547, 117443,
   122819, 221891, 246979, 282307, 438467, 492227, 505027, 534211, 707011, 905923, 1069507,
   1528259, 1727683, 1813699, 1978051, 5426371, 5965507, 7608259, 7914947, 8149699, 10902211,
   10917827, 13048771, 14504899]

set_option maxRecDepth 20000 in
private theorem prime97 {p : ℕ} (h : p ∈ bucket97) : p.Prime := by
  simp only [bucket97, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private def bucket98 : List ℕ :=
  [197, 709, 1733, 4549, 9157, 11717, 21701, 64709, 212677]

set_option maxRecDepth 20000 in
private theorem prime98 {p : ℕ} (h : p ∈ bucket98) : p.Prime := by
  simp only [bucket98, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private def bucket99 : List ℕ :=
  [199, 967, 1223, 3271, 3527, 83399]

set_option maxRecDepth 20000 in
private theorem prime99 {p : ℕ} (h : p ∈ bucket99) : p.Prime := by
  simp only [bucket99, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private def bucket100 : List ℕ :=
  [457, 1993, 27337, 31177, 75209, 99017, 141257, 142537, 165833, 300233, 348617, 440009, 681673,
   833737, 859081, 1198537, 1309129, 1551049, 1821641, 2270921, 3098057, 3332041, 3838921,
   5173193, 12906697, 13880521, 14036681]

set_option maxRecDepth 20000 in
private theorem prime100 {p : ℕ} (h : p ∈ bucket100) : p.Prime := by
  simp only [bucket100, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private def bucket101 : List ℕ :=
  [1483, 9419, 9931, 36299, 38603, 47819, 92363, 100043, 106187, 106699, 119243, 121547, 187339,
   194507, 214987, 282059, 349387, 373963, 383179, 408011, 411083, 558539, 710603, 755147, 771019,
   891851, 956107, 985291, 1265867, 1755851, 1852363, 2209483, 2598091, 3276491, 10516171,
   13864139]

set_option maxRecDepth 20000 in
private theorem prime101 {p : ℕ} (h : p ∈ bucket101) : p.Prime := by
  simp only [bucket101, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private def bucket102 : List ℕ :=
  [461, 1741, 4813, 16333, 270797, 442061, 468173, 950221]

set_option maxRecDepth 20000 in
private theorem prime102 {p : ℕ} (h : p ∈ bucket102) : p.Prime := by
  simp only [bucket102, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private def bucket103 : List ℕ :=
  [463, 719, 1231, 2767, 6863, 12239, 19919, 49871, 151247]

set_option maxRecDepth 20000 in
private theorem prime103 {p : ℕ} (h : p ∈ bucket103) : p.Prime := by
  simp only [bucket103, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private def bucket104 : List ℕ :=
  [977, 3793, 6353, 10193, 62929, 173777, 196817, 265169, 344273, 353489, 414929, 527057, 697553,
   953297, 1046993, 1119697, 1310417, 1562833, 1638097, 2004433, 2078929, 4498129, 9134033,
   10503377, 14880721]

set_option maxRecDepth 20000 in
private theorem prime104 {p : ℕ} (h : p ∈ bucket104) : p.Prime := by
  simp only [bucket104, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private def bucket105 : List ℕ :=
  [467, 2003, 4051, 13267, 13523, 22739, 38867, 63443, 84947, 95443, 106963, 113363, 118739,
   130259, 154579, 205267, 210131, 549331, 587987, 644563, 766163, 1438163, 1765843, 1861331,
   1892563, 2114771, 2572243, 2789587, 2864339, 3603667, 6883027, 8318419, 10483411, 10624979,
   11600339, 14802899]

set_option maxRecDepth 20000 in
private theorem prime105 {p : ℕ} (h : p ∈ bucket105) : p.Prime := by
  simp only [bucket105, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private def bucket106 : List ℕ :=
  [1493, 20693, 22229, 31189, 31957, 33749, 117973, 128981, 248789]

set_option maxRecDepth 20000 in
private theorem prime106 {p : ℕ} (h : p ∈ bucket106) : p.Prime := by
  simp only [bucket106, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private def bucket107 : List ℕ :=
  [727, 983, 49367, 354007, 834007]

set_option maxRecDepth 20000 in
private theorem prime107 {p : ℕ} (h : p ∈ bucket107) : p.Prime := by
  simp only [bucket107, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> norm_num

private def bucket108 : List ℕ :=
  [1753, 2521, 5081, 41177, 82393, 83417, 98009, 117977, 182489, 240089, 388313, 392153, 430553,
   457433, 477913, 478169, 489689, 499673, 613849, 798937, 974041, 1339097, 1364953, 1648601,
   2059481, 2321369, 2442457, 2723033, 2762713, 2778329, 2891737, 3239641, 5186521, 5572313,
   7184857, 7544281, 8833753, 8847577, 11961049, 16927961, 16976857]

set_option maxRecDepth 20000 in
private theorem prime108 {p : ℕ} (h : p ∈ bucket108) : p.Prime := by
  simp only [bucket108, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private def bucket109 : List ℕ :=
  [2011, 2267, 3547, 5851, 10459, 21467, 25307, 32987, 61403, 62939, 67547, 82139, 89819, 111323,
   112603, 147163, 167899, 210139, 221659, 230107, 267739, 302299, 377563, 382939, 493531, 625627,
   1408219, 2069723, 2868443, 3748571, 4826587, 5078747, 5397979, 6879451, 8567003, 13432283]

set_option maxRecDepth 20000 in
private theorem prime109 {p : ℕ} (h : p ∈ bucket109) : p.Prime := by
  simp only [bucket109, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private def bucket110 : List ℕ :=
  [733, 14813, 15581, 39133, 43997, 301789, 1506269]

set_option maxRecDepth 20000 in
private theorem prime110 {p : ℕ} (h : p ∈ bucket110) : p.Prime := by
  simp only [bucket110, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private def bucket111 : List ℕ :=
  [223, 6367, 14303, 77023, 253919]

set_option maxRecDepth 20000 in
private theorem prime111 {p : ℕ} (h : p ∈ bucket111) : p.Prime := by
  simp only [bucket111, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> norm_num

private def bucket112 : List ℕ :=
  [1249, 2017, 7649, 9697, 17377, 42209, 45281, 59617, 109793, 614113, 1086433, 1316321, 1413089,
   1575137, 1969889, 2042849, 2509537, 3436513, 4309729, 6249697, 8245217, 14399713, 17765857]

set_option maxRecDepth 20000 in
private theorem prime112 {p : ℕ} (h : p ∈ bucket112) : p.Prime := by
  simp only [bucket112, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private def bucket113 : List ℕ :=
  [227, 739, 11491, 19427, 27107, 28643, 44771, 50147, 51683, 53987, 60899, 67043, 83939, 86243,
   114659, 130787, 144611, 163811, 179939, 234979, 236771, 318179, 333283, 350179, 377827, 562147,
   582371, 705763, 817123, 818659, 1142243, 1396963, 1588451, 2129891, 2293219, 4043491, 4403939,
   5647843, 6578659, 9258467]

set_option maxRecDepth 20000 in
private theorem prime113 {p : ℕ} (h : p ∈ bucket113) : p.Prime := by
  simp only [bucket113, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private def bucket114 : List ℕ :=
  [229, 997, 3301, 6373, 8677, 31973, 37861, 40933, 230117, 245989, 1919461]

set_option maxRecDepth 20000 in
private theorem prime114 {p : ℕ} (h : p ∈ bucket114) : p.Prime := by
  simp only [bucket114, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private def bucket115 : List ℕ :=
  [1511, 2791, 4327, 8167, 17383, 235751, 542183]

set_option maxRecDepth 20000 in
private theorem prime115 {p : ℕ} (h : p ∈ bucket115) : p.Prime := by
  simp only [bucket115, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private def bucket116 : List ℕ :=
  [233, 2281, 3049, 10729, 42473, 121577, 145897, 189929, 202729, 217577, 316649, 326633, 355049,
   422377, 446441, 559849, 721129, 729577, 798697, 1043177, 1070569, 1168361, 1263337, 2058473,
   2616553, 3088873, 3621353, 3918569, 5662697, 5741033, 8270057, 15949033, 16819177]

set_option maxRecDepth 20000 in
private theorem prime116 {p : ℕ} (h : p ∈ bucket116) : p.Prime := by
  simp only [bucket116, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl <;> norm_num

private def bucket117 : List ℕ :=
  [491, 2027, 15083, 44267, 55787, 71147, 81899, 97259, 109547, 120299, 128747, 138731, 158443,
   217579, 252139, 293099, 317419, 435947, 473579, 488171, 516587, 594667, 634091, 826603, 980459,
   1066987, 1101803, 1150187, 1176811, 1288939, 1533163, 1725419, 1741291, 2406379, 2472683,
   2967787, 3768299, 4077547, 7416043, 9635819, 10979819]

set_option maxRecDepth 20000 in
private theorem prime117 {p : ℕ} (h : p ∈ bucket117) : p.Prime := by
  simp only [bucket117, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private def bucket118 : List ℕ :=
  [6637, 10477, 112877, 3772141]

set_option maxRecDepth 20000 in
private theorem prime118 {p : ℕ} (h : p ∈ bucket118) : p.Prime := by
  simp only [bucket118, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> norm_num

private def bucket119 : List ℕ :=
  [239, 2287, 4079, 9199, 30703, 37871, 50159]

set_option maxRecDepth 20000 in
private theorem prime119 {p : ℕ} (h : p ∈ bucket119) : p.Prime := by
  simp only [bucket119, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private def bucket120 : List ℕ :=
  [241, 1009, 1777, 8689, 22769, 31729, 90353, 210929, 319729, 365809, 369137, 543217, 553457,
   562417, 810737, 890609, 892657, 894449, 1020913, 1750513, 1954289, 2289649, 2481137, 2642929,
   3761393, 7185137, 10751729, 12758513, 13252081, 17037809, 17704177, 18053617]

set_option maxRecDepth 20000 in
private theorem prime120 {p : ℕ} (h : p ∈ bucket120) : p.Prime := by
  simp only [bucket120, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl <;> norm_num

private def bucket121 : List ℕ :=
  [499, 4339, 7411, 13043, 14323, 26099, 35059, 36083, 57587, 59123, 65267, 82163, 86771, 95219,
   97523, 101107, 102643, 119027, 198899, 220147, 375283, 620531, 721139, 1174259, 1251571,
   2406643, 3135731, 8956403, 12820723, 14868979, 16189939]

set_option maxRecDepth 20000 in
private theorem prime121 {p : ℕ} (h : p ∈ bucket121) : p.Prime := by
  simp only [bucket121, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl <;> norm_num

private def bucket122 : List ℕ :=
  [757, 1013, 4597, 6133, 23029, 58613, 72949, 385013, 643061, 1544437]

set_option maxRecDepth 20000 in
private theorem prime122 {p : ℕ} (h : p ∈ bucket122) : p.Prime := by
  simp only [bucket122, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private def bucket123 : List ℕ :=
  [503, 3319, 5623, 10487, 28151]

set_option maxRecDepth 20000 in
private theorem prime123 {p : ℕ} (h : p ∈ bucket123) : p.Prime := by
  simp only [bucket123, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> norm_num

private def bucket124 : List ℕ :=
  [5881, 7417, 18169, 62201, 161017, 197369, 248569, 282617, 370169, 372473, 510457, 680441,
   736249, 941561, 953593, 1251577, 1352441, 1452281, 1506553, 1574137, 2555897, 3756793, 4329209,
   5336057, 5762041, 5841401, 6925561, 8499193, 13127929, 18470393]

set_option maxRecDepth 20000 in
private theorem prime124 {p : ℕ} (h : p ∈ bucket124) : p.Prime := by
  simp only [bucket124, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl <;> norm_num

private def bucket125 : List ℕ :=
  [251, 1019, 1787, 3067, 3323, 6907, 8699, 11003, 12539, 30203, 32507, 39419, 41467, 44027,
   55547, 64763, 70139, 93179, 95483, 96763, 105467, 202747, 216571, 232699, 238331, 286459,
   334843, 370427, 378619, 392443, 811259, 881147, 884987, 997627, 1083899, 1239803, 1375739,
   1586939, 1616891, 1943803, 2449147, 3003643, 3299323, 9203707, 12602363, 13005563]

set_option maxRecDepth 20000 in
private theorem prime125 {p : ℕ} (h : p ∈ bucket125) : p.Prime := by
  simp only [bucket125, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl <;> norm_num

private def bucket126 : List ℕ :=
  [509, 1021, 1789, 3581]

set_option maxRecDepth 20000 in
private theorem prime126 {p : ℕ} (h : p ∈ bucket126) : p.Prime := by
  simp only [bucket126, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> norm_num

private def bucket127 : List ℕ :=
  [120319, 2300927]

set_option maxRecDepth 20000 in
private theorem prime127 {p : ℕ} (h : p ∈ bucket127) : p.Prime := by
  simp only [bucket127, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> norm_num

private def bucket : ℕ → List ℕ
  | 0 => bucket0
  | 1 => bucket1
  | 2 => bucket2
  | 3 => bucket3
  | 4 => bucket4
  | 5 => bucket5
  | 6 => bucket6
  | 7 => bucket7
  | 8 => bucket8
  | 9 => bucket9
  | 10 => bucket10
  | 11 => bucket11
  | 12 => bucket12
  | 13 => bucket13
  | 14 => bucket14
  | 15 => bucket15
  | 16 => bucket16
  | 17 => bucket17
  | 18 => bucket18
  | 19 => bucket19
  | 20 => bucket20
  | 21 => bucket21
  | 22 => bucket22
  | 23 => bucket23
  | 24 => bucket24
  | 25 => bucket25
  | 26 => bucket26
  | 27 => bucket27
  | 28 => bucket28
  | 29 => bucket29
  | 30 => bucket30
  | 31 => bucket31
  | 32 => bucket32
  | 33 => bucket33
  | 34 => bucket34
  | 35 => bucket35
  | 36 => bucket36
  | 37 => bucket37
  | 38 => bucket38
  | 39 => bucket39
  | 40 => bucket40
  | 41 => bucket41
  | 42 => bucket42
  | 43 => bucket43
  | 44 => bucket44
  | 45 => bucket45
  | 46 => bucket46
  | 47 => bucket47
  | 48 => bucket48
  | 49 => bucket49
  | 50 => bucket50
  | 51 => bucket51
  | 52 => bucket52
  | 53 => bucket53
  | 54 => bucket54
  | 55 => bucket55
  | 56 => bucket56
  | 57 => bucket57
  | 58 => bucket58
  | 59 => bucket59
  | 60 => bucket60
  | 61 => bucket61
  | 62 => bucket62
  | 63 => bucket63
  | 64 => bucket64
  | 65 => bucket65
  | 66 => bucket66
  | 67 => bucket67
  | 68 => bucket68
  | 69 => bucket69
  | 70 => bucket70
  | 71 => bucket71
  | 72 => bucket72
  | 73 => bucket73
  | 74 => bucket74
  | 75 => bucket75
  | 76 => bucket76
  | 77 => bucket77
  | 78 => bucket78
  | 79 => bucket79
  | 80 => bucket80
  | 81 => bucket81
  | 82 => bucket82
  | 83 => bucket83
  | 84 => bucket84
  | 85 => bucket85
  | 86 => bucket86
  | 87 => bucket87
  | 88 => bucket88
  | 89 => bucket89
  | 90 => bucket90
  | 91 => bucket91
  | 92 => bucket92
  | 93 => bucket93
  | 94 => bucket94
  | 95 => bucket95
  | 96 => bucket96
  | 97 => bucket97
  | 98 => bucket98
  | 99 => bucket99
  | 100 => bucket100
  | 101 => bucket101
  | 102 => bucket102
  | 103 => bucket103
  | 104 => bucket104
  | 105 => bucket105
  | 106 => bucket106
  | 107 => bucket107
  | 108 => bucket108
  | 109 => bucket109
  | 110 => bucket110
  | 111 => bucket111
  | 112 => bucket112
  | 113 => bucket113
  | 114 => bucket114
  | 115 => bucket115
  | 116 => bucket116
  | 117 => bucket117
  | 118 => bucket118
  | 119 => bucket119
  | 120 => bucket120
  | 121 => bucket121
  | 122 => bucket122
  | 123 => bucket123
  | 124 => bucket124
  | 125 => bucket125
  | 126 => bucket126
  | 127 => bucket127
  | _ => []

set_option maxRecDepth 20000 in
private theorem bucket_sound {r p : ℕ} (hr : r < 128) (h : p ∈ bucket r) : p.Prime := by
  interval_cases r
  · exact prime0 h
  · exact prime1 h
  · exact prime2 h
  · exact prime3 h
  · exact prime4 h
  · exact prime5 h
  · exact prime6 h
  · exact prime7 h
  · exact prime8 h
  · exact prime9 h
  · exact prime10 h
  · exact prime11 h
  · exact prime12 h
  · exact prime13 h
  · exact prime14 h
  · exact prime15 h
  · exact prime16 h
  · exact prime17 h
  · exact prime18 h
  · exact prime19 h
  · exact prime20 h
  · exact prime21 h
  · exact prime22 h
  · exact prime23 h
  · exact prime24 h
  · exact prime25 h
  · exact prime26 h
  · exact prime27 h
  · exact prime28 h
  · exact prime29 h
  · exact prime30 h
  · exact prime31 h
  · exact prime32 h
  · exact prime33 h
  · exact prime34 h
  · exact prime35 h
  · exact prime36 h
  · exact prime37 h
  · exact prime38 h
  · exact prime39 h
  · exact prime40 h
  · exact prime41 h
  · exact prime42 h
  · exact prime43 h
  · exact prime44 h
  · exact prime45 h
  · exact prime46 h
  · exact prime47 h
  · exact prime48 h
  · exact prime49 h
  · exact prime50 h
  · exact prime51 h
  · exact prime52 h
  · exact prime53 h
  · exact prime54 h
  · exact prime55 h
  · exact prime56 h
  · exact prime57 h
  · exact prime58 h
  · exact prime59 h
  · exact prime60 h
  · exact prime61 h
  · exact prime62 h
  · exact prime63 h
  · exact prime64 h
  · exact prime65 h
  · exact prime66 h
  · exact prime67 h
  · exact prime68 h
  · exact prime69 h
  · exact prime70 h
  · exact prime71 h
  · exact prime72 h
  · exact prime73 h
  · exact prime74 h
  · exact prime75 h
  · exact prime76 h
  · exact prime77 h
  · exact prime78 h
  · exact prime79 h
  · exact prime80 h
  · exact prime81 h
  · exact prime82 h
  · exact prime83 h
  · exact prime84 h
  · exact prime85 h
  · exact prime86 h
  · exact prime87 h
  · exact prime88 h
  · exact prime89 h
  · exact prime90 h
  · exact prime91 h
  · exact prime92 h
  · exact prime93 h
  · exact prime94 h
  · exact prime95 h
  · exact prime96 h
  · exact prime97 h
  · exact prime98 h
  · exact prime99 h
  · exact prime100 h
  · exact prime101 h
  · exact prime102 h
  · exact prime103 h
  · exact prime104 h
  · exact prime105 h
  · exact prime106 h
  · exact prime107 h
  · exact prime108 h
  · exact prime109 h
  · exact prime110 h
  · exact prime111 h
  · exact prime112 h
  · exact prime113 h
  · exact prime114 h
  · exact prime115 h
  · exact prime116 h
  · exact prime117 h
  · exact prime118 h
  · exact prime119 h
  · exact prime120 h
  · exact prime121 h
  · exact prime122 h
  · exact prime123 h
  · exact prime124 h
  · exact prime125 h
  · exact prime126 h
  · exact prime127 h

private def check (p : ℕ) : Bool := (bucket (p / 2 % 128)).contains p

set_option maxRecDepth 20000 in
private theorem check_sound {p : ℕ} (h : check p = true) : p.Prime :=
  bucket_sound (Nat.mod_lt _ (by decide)) (List.contains_iff_mem.mp h)

end E1052SupplierPrimes

namespace E1052OddSupplierScout

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts kernel_balance_one one_add_pow_dvd_of_odd_mul prime_dvd_prime_pow)

private def modPower (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % m
  | f + 1, a, e => (modPower m f a (e / 16)) ^ 16 * a ^ (e % 16) % m

private theorem modPower_eq (m : ℕ) : ∀ f a e : ℕ, e < 16 ^ f → modPower m f a e = a ^ e % m
  | 0, a, e, h => by
    have he : e = 0 := by simpa using h
    rw [he, pow_zero]
    rfl
  | f + 1, a, e, h => by
    have hlt : e / 16 < 16 ^ f := by rw [pow_succ] at h; omega
    unfold modPower
    rw [modPower_eq m f a (e/16) hlt]
    conv_rhs => rw [← Nat.div_add_mod e 16, pow_add, pow_mul']
    rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod]

-- Lucas certificates use exactly the same modular powering routine.
private theorem prime_of_cert {p a : ℕ} {L : List ℕ} (hp : 1 < p) (hprod : p - 1 = L.prod)
    (depth : p - 1 < 16 ^ 12) (hfull : modPower p 12 a (p - 1) = 1)
    (hall : ∀ q ∈ L, modPower p 12 a ((p - 1) / q) ≠ 1)
    (hprime : ∀ q ∈ L, q.Prime) : p.Prime := by
  have cast_power (n : ℕ) (hn : n < 16 ^ 12) :
      (modPower p 12 a n : ZMod p) = (a : ZMod p) ^ n := by
    rw [modPower_eq _ _ _ _ hn, ZMod.natCast_mod, Nat.cast_pow]
  apply lucas_primality p (a : ZMod p)
  · simpa only [hfull, Nat.cast_one] using (cast_power (p - 1) depth).symm
  · intro q hq hqd h
    rw [hprod] at hqd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hqd
    have eq : q = x := (Nat.prime_dvd_prime_iff_eq hq (hprime x hx)).mp hqx
    subst x
    have small : (p - 1) / q < 16 ^ 12 := (Nat.div_le_self ..).trans_lt depth
    have hc : (modPower p 12 a ((p - 1) / q) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      rw [cast_power _ small, h, Nat.cast_one]
    have hm := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hc
    have small' : modPower p 12 a ((p - 1) / q) < p := by
      rw [modPower_eq _ _ _ _ small]
      exact Nat.mod_lt _ (by omega)
    exact hall q hx (by simpa only [Nat.mod_eq_of_lt small', Nat.mod_eq_of_lt hp] using hm)

private theorem seed49_prime : Nat.Prime 4363953127297 :=
  prime_of_cert (a := 5) (L := [2, 2, 2, 2, 2, 2, 2, 3, 7, 7, 127, 337, 5419])
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)

private theorem modOfDvdOdd {d a : ℕ} (hd : d ∣ a) (odd : a % 2 = 1) : a % (2 * d) = d := by
  obtain ⟨k, ha⟩ := hd
  have hk : k % 2 = 1 := by
    by_contra! invalid
    have even : k % 2 = 0 := by omega
    rw [ha, Nat.mul_mod, even, mul_zero] at odd
    simp at odd
  have he : a = d + (2 * d) * (k / 2) := by
    have hk' : k = 1 + 2 * (k / 2) := by omega
    calc
      a = d * k := ha
      _ = d * (1 + 2 * (k / 2)) := congrArg (d * ·) hk'
      _ = _ := by ring
  have dp : 0 < d := by
    by_contra no
    have hd0 : d = 0 := by omega
    simp [ha, hd0] at odd
  rw [he, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

private theorem twoSeedCorrect {d a c : ℕ} (hsize : d < 16 ^ 4) (ha : d ∣ a) (odd : a % 2 = 1)
    (hv : (modPower c 4 2 d + 1) % c = 0) : c ∣ 2 ^ a + 1 := by
  rw [modPower_eq _ _ _ _ hsize, Nat.mod_add_mod] at hv
  have first : c ∣ 2 ^ d + 1 := Nat.dvd_of_mod_eq_zero hv
  exact first.trans (by simpa only [Nat.add_comm 1] using
    (one_add_pow_dvd_of_odd_mul (z := 2) (modOfDvdOdd ha odd)))

private abbrev Path := Bool × List ℕ

private def pathValid (check : ℕ → Bool) (d : ℕ) (path : Path) : Bool :=
  match path.2 with
  | [] => false
  | r :: rs => decide ((∀ q ∈ r :: rs, check q = true ∧ 3 < q) ∧
      (r :: rs).IsChain (fun p q => q ∣ p + 1) ∧
      (if path.1 then (modPower r 4 2 d + 1) % r = 0 else r ∣ 1 + 3 ^ 11))

private inductive Supplier
  | twoSeed
  | threeSeed
  | successor (path : Path)

private def Supplier.key : Supplier → ℕ
  | .twoSeed => 0
  | .threeSeed => 1
  | .successor path => path.2.getLastD 0

private def Supplier.valid (check : ℕ → Bool) (d c : ℕ) : Supplier → Bool
  | .twoSeed => decide ((modPower c 4 2 d + 1) % c = 0)
  | .threeSeed => decide (c ∣ 1 + 3 ^ 11)
  | .successor path => pathValid check d path && decide (c ∣ path.2.getLastD 0 + 1)

private inductive Witness
  | square (c : ℕ) (path : Path)
  | collision (c : ℕ) (first second : Supplier)

private def Witness.valid (check : ℕ → Bool) (d : ℕ) : Witness → Bool
  | .square c path =>
      decide (check c = true ∧ 3 < c ∧ c * c ∣ path.2.getLastD 0 + 1) && pathValid check d path
  | .collision c first second =>
      decide (check c = true ∧ 3 < c ∧ first.key ≠ second.key ∧ (2 ≤ first.key ∨ 2 ≤ second.key)) &&
        first.valid check d c && second.valid check d c

private def primeSet (n : ℕ) := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({3} : Finset ℕ))

private theorem factual_balance {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (only : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) (eleven : n.factorization 3 = 11) :
    (∀ p ∈ primeSet n, p.Prime ∧ p ≠ 2) ∧
      (2 ^ padicValNat 2 n + 1) * (1 + 3 ^ 11) * ∏ p ∈ primeSet n, (p + 1) =
        2 ^ (padicValNat 2 n + 1) * 3 ^ 11 * ∏ p ∈ primeSet n, p := by
  have hn : n ≠ 0 := h.2.ne'
  have h3 : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_three, Nat.dvd_of_factorization_pos (show n.factorization 3 ≠ 0 by omega), hn⟩
  have simple : ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → n.factorization p = 1 := by
    intro p hp two three
    obtain ⟨pr, pd, _⟩ := Nat.mem_primeFactors.mp hp
    have positive := pr.factorization_pos_of_dvd hn pd
    have limited : ¬ 2 ≤ n.factorization p := fun hl =>
      three ((only p).mp ⟨pr, two, (pr.pow_dvd_iff_le_factorization hn).mpr hl⟩)
    omega
  obtain ⟨primes, eq⟩ := kernel_balance_one h h3 (by decide) simple
  rw [Nat.factorization_def n Nat.prime_two, eleven] at eq
  exact ⟨primes, eq⟩

private theorem endpoint_mem {P : Finset ℕ}
    (closed : ∀ q, q.Prime → 3 < q → ∀ p ∈ P, q ∣ p + 1 → q ∈ P) :
    ∀ {r : ℕ} {rs : List ℕ}, r ∈ P →
      (r :: rs).IsChain (fun p q => q ∣ p + 1) →
      (∀ q ∈ r :: rs, q.Prime ∧ 3 < q) → (r :: rs).getLastD 0 ∈ P
  | _, [], present, _, _ => by simpa using present
  | r, s :: ss, present, chain, primes => by
    obtain ⟨edge, tail⟩ := List.isChain_cons_cons.mp chain
    obtain ⟨prime, large⟩ := primes s (by simp)
    have next := closed s prime large r present edge
    have proof := endpoint_mem closed next tail (fun q hq => primes q (List.mem_cons_of_mem _ hq))
    simpa using proof

private theorem path_in_support {check : ℕ → Bool} (sound : ∀ {q}, check q = true → q.Prime)
    {d a : ℕ} {P : Finset ℕ} (path : Path)
    (hsize : d < 16 ^ 4) (hd : d ∣ a) (odd : a % 2 = 1)
    (hvalid : pathValid check d path = true)
    (closed : ∀ q, q.Prime → 3 < q → ∀ p ∈ P, q ∣ p + 1 → q ∈ P)
    (seedTwo : ∀ q, q.Prime → 3 < q → q ∣ 2 ^ a + 1 → q ∈ P)
    (seedThree : ∀ q, q.Prime → 3 < q → q ∣ 1 + 3 ^ 11 → q ∈ P) :
    path.2.getLastD 0 ∈ P := by
  cases he : path.2 with
  | nil => simp [pathValid, he] at hvalid
  | cons r rs =>
    rw [pathValid, he] at hvalid
    obtain ⟨nodes, chain, root⟩ := of_decide_eq_true hvalid
    have primes : ∀ q ∈ r :: rs, q.Prime ∧ 3 < q := fun q hq =>
      ⟨sound (nodes q hq).1, (nodes q hq).2⟩
    obtain ⟨prime, large⟩ := primes r (by simp)
    have present : r ∈ P := by
      cases side : path.1
      · exact seedThree r prime large (by simpa [side] using root)
      · exact seedTwo r prime large (twoSeedCorrect hsize hd odd (by simpa [side] using root))
    simpa [he] using endpoint_mem closed present chain primes

private theorem witness_excludes {check : ℕ → Bool} (sound : ∀ {q}, check q = true → q.Prime)
    {d n : ℕ} (row : Witness) (hsize : d < 16 ^ 4)
    (valid : row.valid check d = true) (perfect : Erdos1052.IsUnitaryPerfect n)
    (only : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) (eleven : n.factorization 3 = 11)
    (odd : padicValNat 2 n % 2 = 1) : ¬ d ∣ padicValNat 2 n := by
  intro divides
  obtain ⟨primes, eq⟩ := factual_balance perfect only eleven
  have hK : ∀ c, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by decide)
  obtain ⟨closed, seedTwo, unique, noTwo, _, noSquare, seedThree, noThree⟩ := facts primes hK eq
  have notThree (q : ℕ) (large : 3 < q) : q ∉ ({3} : Finset ℕ) := by simp; omega
  have twoNe (q : ℕ) (large : 3 < q) : q ≠ 2 := by omega
  have path (p : Path) (validPath : pathValid check d p = true) : p.2.getLastD 0 ∈ primeSet n :=
    path_in_support sound p hsize divides odd validPath
      (fun q hp hg => closed q hp (twoNe q hg) (notThree q hg))
      (fun q hp hg => seedTwo q hp (twoNe q hg) (notThree q hg))
      (fun q hp hg => seedThree q hp (twoNe q hg) (notThree q hg))
  have successor_valid {c : ℕ} {p : Path} (hp : (Supplier.successor p).valid check d c = true) :
      p.2.getLastD 0 ∈ primeSet n ∧ c ∣ p.2.getLastD 0 + 1 := by
    rw [Supplier.valid, Bool.and_eq_true] at hp
    exact ⟨path p hp.1, of_decide_eq_true hp.2⟩
  have two_valid {c : ℕ} (hc : Supplier.twoSeed.valid check d c = true) : c ∣ 2 ^ padicValNat 2 n + 1 :=
    twoSeedCorrect hsize divides odd (of_decide_eq_true hc)
  have three_valid {c : ℕ} (hc : Supplier.threeSeed.valid check d c = true) : c ∣ 1 + 3 ^ 11 :=
    of_decide_eq_true hc
  cases row with
  | square c p =>
    rw [Witness.valid, Bool.and_eq_true] at valid
    obtain ⟨hp, large, square⟩ := of_decide_eq_true valid.1
    exact noSquare c (sound hp) (twoNe c large) (notThree c large) _ (path p valid.2) square
  | collision c first second =>
    simp only [Witness.valid, Bool.and_eq_true] at valid
    obtain ⟨⟨basic, validFirst⟩, validSecond⟩ := valid
    obtain ⟨checkPrime, large, diff, internal⟩ := of_decide_eq_true basic
    have pr := sound checkPrime
    have two := twoNe c large
    have three := notThree c large
    cases first <;> cases second
    · exact diff rfl
    · simp [Supplier.key] at internal
    · obtain ⟨mem, dvd⟩ := successor_valid validSecond
      exact noTwo c pr two three (two_valid validFirst) _ mem dvd
    · simp [Supplier.key] at internal
    · exact diff rfl
    · obtain ⟨mem, dvd⟩ := successor_valid validSecond
      exact noThree c pr two three (three_valid validFirst) _ mem dvd
    · obtain ⟨mem, dvd⟩ := successor_valid validFirst
      exact noTwo c pr two three (two_valid validSecond) _ mem dvd
    · obtain ⟨mem, dvd⟩ := successor_valid validFirst
      exact noThree c pr two three (three_valid validSecond) _ mem dvd
    · obtain ⟨mem1, dvd1⟩ := successor_valid validFirst
      obtain ⟨mem2, dvd2⟩ := successor_valid validSecond
      exact diff (unique c pr two three _ mem1 _ mem2 dvd1 dvd2)

theorem not_dvd_49 {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (only : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) (eleven : n.factorization 3 = 11)
    (odd : padicValNat 2 n % 2 = 1) : ¬ 49 ∣ padicValNat 2 n := by
  intro divides
  obtain ⟨primes, eq⟩ := factual_balance perfect only eleven
  have hK : ∀ c, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by decide)
  obtain ⟨_, seed, _, _, _, noSquare, _, _⟩ := facts primes hK eq
  have power : 2 ^ 49 + 1 ∣ 2 ^ padicValNat 2 n + 1 := by
    simpa only [Nat.add_comm 1] using
    (one_add_pow_dvd_of_odd_mul (z := 2) (modOfDvdOdd divides odd))
  -- This fixed divisor obstruction already occurs as k_d49 in the accepted alternate split.
  have present := seed 4363953127297 seed49_prime (by decide) (by decide)
    ((by decide : 4363953127297 ∣ 2 ^ 49 + 1).trans power)
  exact noSquare 19 (by decide) (by decide) (by decide) _ present (by decide)

private abbrev Row := ℕ × Witness

private def validChunk (check : ℕ → Bool) (rows : List Row) : Bool :=
  rows.all (fun row => decide (row.1 < 16 ^ 4) && row.2.valid check row.1)

private theorem chunk_excludes {check : ℕ → Bool} (sound : ∀ {q}, check q = true → q.Prime)
    {n : ℕ} {rows : List Row} (checked : validChunk check rows = true)
    (perfect : Erdos1052.IsUnitaryPerfect n)
    (only : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) (eleven : n.factorization 3 = 11)
    (odd : padicValNat 2 n % 2 = 1) :
    ∀ d ∈ rows.map Prod.fst, ¬ d ∣ padicValNat 2 n := by
  intro d member
  obtain ⟨⟨e, witness⟩, rowMem, rfl⟩ := List.mem_map.mp member
  have h := (List.all_eq_true.mp checked) (e, witness) rowMem
  obtain ⟨small, valid⟩ := Bool.and_eq_true_iff.mp h
  exact witness_excludes sound witness (of_decide_eq_true small) valid perfect only eleven odd

/- 1606 odd exponent certificates from independently checked integer data.
SHA-256 of the full data: ca322e5adfaba948026b54dda102e867efd2c5b821db62ea30da9220dd169117. -/
private def chunk0 : List Row := [
  (5011, Witness.square 13 (true, [230507, 337])),
  (5081, Witness.square 11 (true, [10163])),
  (5113, Witness.collision 7 (Supplier.successor (true, [51131, 4261, 2131, 13])) (Supplier.successor (false, [661, 331, 83]))),
  (5147, Witness.collision 7 (Supplier.successor (true, [41177, 6863, 13])) (Supplier.successor (false, [661, 331, 83]))),
  (5167, Witness.collision 7 (Supplier.successor (true, [651043, 3463, 433])) (Supplier.successor (false, [661, 331, 83]))),
  (5189, Witness.collision 17 (Supplier.successor (true, [259451, 7207])) (Supplier.successor (false, [67])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk0Checked : validChunk E1052SupplierPrimes.check chunk0 = true := by decide +kernel

private def chunk1 : List Row := [
  (5279, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [1900441, 950221]))),
  (5303, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [710603, 19739]))),
  (5309, Witness.collision 5 (Supplier.successor (true, [1114891, 1669])) (Supplier.successor (true, [42473, 7079]))),
  (5333, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [10667]))),
  (5381, Witness.square 5 (true, [43049])),
  (5399, Witness.collision 17 (Supplier.successor (true, [161971, 40493])) (Supplier.successor (false, [67])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk1Checked : validChunk E1052SupplierPrimes.check chunk1 = true := by decide +kernel

private def chunk2 : List Row := [
  (5407, Witness.collision 5 (Supplier.successor (true, [648841, 739])) (Supplier.successor (true, [648841, 439]))),
  (5501, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [11003]))),
  (5519, Witness.collision 17 (Supplier.successor (true, [573977, 271])) (Supplier.successor (false, [67]))),
  (5569, Witness.collision 7 (Supplier.successor (true, [133657, 9547])) (Supplier.successor (true, [133657]))),
  (5647, Witness.square 37 (true, [90353])),
  (5669, Witness.square 7 (true, [102043, 97]))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk2Checked : validChunk E1052SupplierPrimes.check chunk2 = true := by decide +kernel

private def chunk3 : List Row := [
  (5737, Witness.square 5 (true, [1067083, 9199])),
  (5779, Witness.collision 17 (Supplier.successor (true, [404531])) (Supplier.successor (false, [67]))),
  (5783, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [80963, 13]))),
  (5813, Witness.collision 67 (Supplier.successor (true, [244147])) Supplier.threeSeed),
  (5827, Witness.collision 7 (Supplier.successor (true, [268043, 3191])) (Supplier.successor (true, [268043]))),
  (5843, Witness.collision 5 (Supplier.successor (true, [35059, 1753, 877, 439])) (Supplier.successor (true, [35059])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk3Checked : validChunk E1052SupplierPrimes.check chunk3 = true := by decide +kernel

private def chunk4 : List Row := [
  (5849, Witness.square 5 (true, [11699])),
  (5867, Witness.square 37 (true, [82139])),
  (5879, Witness.collision 7 (Supplier.successor (true, [423289, 6047])) (Supplier.successor (true, [423289]))),
  (5939, Witness.square 11 (true, [142537])),
  (6053, Witness.collision 17 (Supplier.successor (true, [12107, 1009, 101])) (Supplier.successor (false, [67]))),
  (6067, Witness.square 5 (true, [1783699]))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk4Checked : validChunk E1052SupplierPrimes.check chunk4 = true := by decide +kernel

private def chunk5 : List Row := [
  (6079, Witness.square 5 (true, [145897, 72949])),
  (6113, Witness.collision 17 (Supplier.successor (true, [12227, 1019])) (Supplier.successor (false, [67]))),
  (6163, Witness.square 43 (true, [36979])),
  (6173, Witness.square 7 (true, [12347])),
  (6197, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [644489]))),
  (6199, Witness.square 13 (true, [892657]))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk5Checked : validChunk E1052SupplierPrimes.check chunk5 = true := by decide +kernel

private def chunk6 : List Row := [
  (6269, Witness.collision 5 (Supplier.successor (true, [12539, 19])) (Supplier.successor (true, [12539]))),
  (6287, Witness.collision 17 (Supplier.successor (true, [502961])) (Supplier.successor (false, [67]))),
  (6317, Witness.collision 5 (Supplier.successor (true, [1478179, 6719])) (Supplier.successor (true, [1478179]))),
  (6337, Witness.collision 5 (Supplier.successor (true, [215459, 19])) (Supplier.successor (true, [215459]))),
  (6343, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [761161, 16547]))),
  (6397, Witness.square 5 (true, [614113, 199]))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk6Checked : validChunk E1052SupplierPrimes.check chunk6 = true := by decide +kernel

private def chunk7 : List Row := [
  (6449, Witness.square 5 (true, [12899])),
  (6521, Witness.collision 17 (Supplier.successor (true, [13043, 1087])) (Supplier.successor (false, [67]))),
  (6569, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [52553, 461]))),
  (6653, Witness.collision 5 (Supplier.successor (true, [159673, 29])) (Supplier.successor (true, [971339]))),
  (6661, Witness.square 73 (true, [319729, 31973])),
  (6691, Witness.collision 7 (Supplier.successor (true, [200731])) (Supplier.successor (true, [107057])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk7Checked : validChunk E1052SupplierPrimes.check chunk7 = true := by decide +kernel

private def chunk8 : List Row := [
  (6709, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [161017, 13]))),
  (6737, Witness.collision 7 (Supplier.successor (true, [53897, 13])) (Supplier.successor (true, [121267]))),
  (6761, Witness.square 7 (true, [13523])),
  (6793, Witness.collision 17 (Supplier.successor (true, [67931])) (Supplier.successor (false, [67]))),
  (6803, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [40819, 13]))),
  (6823, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [150107])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk8Checked : validChunk E1052SupplierPrimes.check chunk8 = true := by decide +kernel

private def chunk9 : List Row := [
  (6863, Witness.square 37 (true, [1043177])),
  (6871, Witness.collision 7 (Supplier.successor (true, [1484137, 742069])) (Supplier.successor (true, [109937, 251]))),
  (6911, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [41467]))),
  (6947, Witness.collision 7 (Supplier.successor (true, [97259, 1621, 811])) (Supplier.successor (false, [661, 331, 83]))),
  (6949, Witness.collision 17 (Supplier.successor (true, [1278617, 19373, 3229])) (Supplier.successor (false, [67]))),
  (6961, Witness.square 5 (true, [125299]))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk9Checked : validChunk E1052SupplierPrimes.check chunk9 = true := by decide +kernel

private def chunk10 : List Row := [
  (7001, Witness.collision 5 (Supplier.successor (true, [294043, 19])) (Supplier.successor (true, [126019]))),
  (7159, Witness.square 23 (true, [859081, 61363])),
  (7193, Witness.collision 11 (Supplier.successor (true, [14387, 109])) (Supplier.successor (true, [14387]))),
  (7207, Witness.square 5 (true, [562147, 449])),
  (7219, Witness.collision 5 (Supplier.successor (true, [1328297, 2069])) (Supplier.successor (true, [216571, 29]))),
  (7229, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [173497, 13])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk10Checked : validChunk E1052SupplierPrimes.check chunk10 = true := by decide +kernel

private def chunk11 : List Row := [
  (7253, Witness.square 5 (true, [188579, 449])),
  (7283, Witness.collision 7 (Supplier.successor (true, [757433, 3079])) (Supplier.successor (true, [757433, 41]))),
  (7333, Witness.collision 7 (Supplier.successor (true, [175993, 13])) (Supplier.successor (true, [175993]))),
  (7349, Witness.square 5 (true, [14699])),
  (7433, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [14867]))),
  (7541, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [15083, 419])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk11Checked : validChunk E1052SupplierPrimes.check chunk11 = true := by decide +kernel

private def chunk12 : List Row := [
  (7559, Witness.collision 5 (Supplier.successor (true, [1375739])) (Supplier.successor (true, [771019]))),
  (7561, Witness.square 5 (true, [136099])),
  (7573, Witness.square 17 (true, [121169, 577])),
  (7607, Witness.collision 17 (Supplier.successor (true, [289067])) (Supplier.successor (false, [67]))),
  (7621, Witness.collision 5 (Supplier.successor (true, [365809, 157, 79])) (Supplier.successor (true, [365809]))),
  (7649, Witness.square 5 (true, [15299]))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk12Checked : validChunk E1052SupplierPrimes.check chunk12 = true := by decide +kernel

private def chunk13 : List Row := [
  (7681, Witness.collision 5 (Supplier.successor (true, [629843, 73, 37, 19])) (Supplier.successor (true, [629843, 719]))),
  (7691, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [430697, 3121]))),
  (7703, Witness.square 17 (true, [46219, 2311])),
  (7753, Witness.square 5 (true, [1007891, 27997, 13999])),
  (7817, Witness.collision 83 (Supplier.successor (true, [515923, 128981])) (Supplier.successor (false, [661, 331]))),
  (7829, Witness.collision 5 (Supplier.successor (true, [955139, 15919])) (Supplier.successor (true, [955139])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk13Checked : validChunk E1052SupplierPrimes.check chunk13 = true := by decide +kernel

private def chunk14 : List Row := [
  (7873, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [2598091]))),
  (7933, Witness.collision 17 (Supplier.successor (true, [1665931])) (Supplier.successor (false, [67]))),
  (7949, Witness.square 11 (true, [1144657, 572329])),
  (7963, Witness.collision 5 (Supplier.successor (true, [1082969])) (Supplier.successor (true, [47779]))),
  (8011, Witness.square 7 (true, [817123])),
  (8069, Witness.collision 5 (Supplier.successor (true, [16139, 269])) (Supplier.successor (true, [16139])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk14Checked : validChunk E1052SupplierPrimes.check chunk14 = true := by decide +kernel

private def chunk15 : List Row := [
  (8087, Witness.square 17 (true, [48523, 1733])),
  (8093, Witness.collision 17 (Supplier.successor (true, [258977])) (Supplier.successor (false, [67]))),
  (8117, Witness.collision 17 (Supplier.successor (true, [974041, 487021, 101])) (Supplier.successor (false, [67]))),
  (8123, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [113723, 13]))),
  (8147, Witness.collision 7 (Supplier.successor (true, [391057, 251])) (Supplier.successor (true, [391057, 41]))),
  (8167, Witness.collision 5 (Supplier.successor (true, [522689, 19])) (Supplier.successor (true, [522689])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk15Checked : validChunk E1052SupplierPrimes.check chunk15 = true := by decide +kernel

private def chunk16 : List Row := [
  (8179, Witness.square 5 (true, [179939, 2999])),
  (8221, Witness.square 29 (true, [1463339])),
  (8233, Witness.collision 17 (Supplier.successor (true, [543379, 101])) (Supplier.successor (false, [67]))),
  (8237, Witness.collision 661 (Supplier.successor (true, [214163])) Supplier.threeSeed),
  (8243, Witness.collision 67 (Supplier.successor (true, [1648601])) Supplier.threeSeed),
  (8263, Witness.square 5 (true, [181787, 15149]))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk16Checked : validChunk E1052SupplierPrimes.check chunk16 = true := by decide +kernel

private def chunk17 : List Row := [
  (8273, Witness.collision 11 (Supplier.successor (true, [1191313, 131])) (Supplier.successor (true, [16547, 197]))),
  (8297, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [66377, 13]))),
  (8363, Witness.square 19 (true, [200713, 100357])),
  (8377, Witness.collision 67 (Supplier.successor (true, [552883])) Supplier.threeSeed),
  (8431, Witness.collision 17 (Supplier.successor (true, [50587, 12647])) (Supplier.successor (false, [67]))),
  (8447, Witness.collision 5 (Supplier.successor (true, [202729, 19])) (Supplier.successor (true, [202729])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk17Checked : validChunk E1052SupplierPrimes.check chunk17 = true := by decide +kernel

private def chunk18 : List Row := [
  (8467, Witness.collision 17 (Supplier.successor (true, [2286091])) (Supplier.successor (false, [67]))),
  (8513, Witness.collision 11 (Supplier.successor (true, [17027, 43])) (Supplier.successor (true, [17027]))),
  (8677, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [86771]))),
  (8693, Witness.collision 5 (Supplier.successor (true, [1269179])) (Supplier.successor (true, [573739]))),
  (8719, Witness.collision 11 (Supplier.successor (true, [680083, 170021, 659])) (Supplier.successor (true, [680083, 170021, 43]))),
  (8731, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [1239803, 34439])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk18Checked : validChunk E1052SupplierPrimes.check chunk18 = true := by decide +kernel

private def chunk19 : List Row := [
  (8737, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [1188233, 251]))),
  (8753, Witness.collision 7 (Supplier.successor (true, [280097, 13])) (Supplier.successor (true, [280097]))),
  (8779, Witness.collision 5 (Supplier.successor (true, [193139, 29])) (Supplier.successor (true, [193139]))),
  (8783, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [122963, 10247]))),
  (8969, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [17939, 13]))),
  (8999, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [3239641])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk19Checked : validChunk E1052SupplierPrimes.check chunk19 = true := by decide +kernel

private def chunk20 : List Row := [
  (9011, Witness.collision 7 (Supplier.successor (true, [865057, 7331, 13])) (Supplier.successor (false, [661, 331, 83]))),
  (9029, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [18059]))),
  (9043, Witness.square 5 (true, [850043, 5449])),
  (9091, Witness.square 5 (true, [54547, 1049])),
  (9181, Witness.collision 5 (Supplier.successor (true, [3011369, 100379])) (Supplier.successor (true, [3011369]))),
  (9293, Witness.square 5 (true, [18587, 1549]))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk20Checked : validChunk E1052SupplierPrimes.check chunk20 = true := by decide +kernel

private def chunk21 : List Row := [
  (9419, Witness.collision 661 (Supplier.successor (true, [75353])) Supplier.threeSeed),
  (9433, Witness.square 5 (true, [2414849])),
  (9461, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [756881]))),
  (9463, Witness.collision 7 (Supplier.successor (true, [1192339, 59617, 13])) (Supplier.successor (false, [661, 331, 83]))),
  (9473, Witness.collision 5 (Supplier.successor (true, [18947, 1579, 79])) (Supplier.successor (true, [18947, 1579]))),
  (9587, Witness.square 11 (true, [2070793]))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk21Checked : validChunk E1052SupplierPrimes.check chunk21 = true := by decide +kernel

private def chunk22 : List Row := [
  (9623, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [2367259]))),
  (9631, Witness.square 5 (true, [1309817, 199])),
  (9643, Witness.collision 5 (Supplier.successor (true, [2082889, 6719])) (Supplier.successor (true, [2082889]))),
  (9677, Witness.collision 17 (Supplier.successor (true, [77417])) (Supplier.successor (false, [67]))),
  (9689, Witness.collision 17 (Supplier.successor (true, [19379])) (Supplier.successor (false, [67]))),
  (9769, Witness.square 5 (true, [410299]))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk22Checked : validChunk E1052SupplierPrimes.check chunk22 = true := by decide +kernel

private def chunk23 : List Row := [
  (9781, Witness.collision 17 (Supplier.successor (true, [2347441, 101])) (Supplier.successor (false, [67]))),
  (9787, Witness.collision 5 (Supplier.successor (true, [919979, 19])) (Supplier.successor (true, [919979]))),
  (9857, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [946273]))),
  (9923, Witness.collision 17 (Supplier.successor (true, [138923])) (Supplier.successor (false, [67]))),
  (10061, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [20123, 13]))),
  (10079, Witness.square 11 (true, [1693273]))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk23Checked : validChunk E1052SupplierPrimes.check chunk23 = true := by decide +kernel

private def chunk24 : List Row := [
  (10133, Witness.collision 67 (Supplier.successor (true, [729577, 1607])) Supplier.threeSeed),
  (10169, Witness.collision 13 (Supplier.successor (true, [1403323, 26987])) (Supplier.successor (true, [1403323]))),
  (10247, Witness.collision 67 (Supplier.successor (true, [1721497])) Supplier.threeSeed),
  (10253, Witness.collision 5 (Supplier.successor (true, [20507, 1709, 19])) (Supplier.successor (true, [20507, 1709]))),
  (10259, Witness.collision 5 (Supplier.successor (true, [82073, 13679, 19])) (Supplier.successor (true, [82073, 13679]))),
  (10271, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [61627])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk24Checked : validChunk E1052SupplierPrimes.check chunk24 = true := by decide +kernel

private def chunk25 : List Row := [
  (10301, Witness.collision 7 (Supplier.successor (true, [3461137, 42209])) (Supplier.successor (true, [3461137, 41]))),
  (10357, Witness.collision 67 (Supplier.successor (true, [248569])) Supplier.threeSeed),
  (10391, Witness.collision 11 (Supplier.successor (true, [62347, 109])) (Supplier.successor (true, [62347]))),
  (10427, Witness.collision 11 (Supplier.successor (true, [83417, 13903])) (Supplier.successor (true, [62563, 15641]))),
  (10529, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [21059, 13]))),
  (10589, Witness.collision 5 (Supplier.successor (true, [21179, 353, 59])) (Supplier.successor (true, [21179])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk25Checked : validChunk E1052SupplierPrimes.check chunk25 = true := by decide +kernel

private def chunk26 : List Row := [
  (10607, Witness.collision 17 (Supplier.successor (true, [84857, 14143])) (Supplier.successor (false, [67]))),
  (10651, Witness.collision 7 (Supplier.successor (true, [3387019, 13])) (Supplier.successor (true, [3387019]))),
  (10663, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [746411, 62201]))),
  (10709, Witness.collision 17 (Supplier.successor (true, [21419])) (Supplier.successor (false, [67]))),
  (10733, Witness.collision 5 (Supplier.successor (true, [536651, 4969])) (Supplier.successor (true, [21467, 1789]))),
  (10781, Witness.square 5 (true, [21563, 599]))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk26Checked : validChunk E1052SupplierPrimes.check chunk26 = true := by decide +kernel

private def chunk27 : List Row := [
  (10853, Witness.collision 7 (Supplier.successor (true, [1562833, 13])) (Supplier.successor (true, [1562833]))),
  (10861, Witness.collision 11 (Supplier.successor (true, [173777, 2633, 439])) (Supplier.successor (true, [173777]))),
  (10889, Witness.collision 83 (Supplier.successor (false, [661, 331])) (Supplier.successor (true, [1241347]))),
  (10903, Witness.collision 5 (Supplier.successor (true, [65419, 3271, 409])) (Supplier.successor (true, [65419]))),
  (10937, Witness.square 5 (true, [262489, 26249])),
  (10949, Witness.collision 5 (Supplier.successor (true, [1861331, 239])) (Supplier.successor (true, [1861331, 59])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk27Checked : validChunk E1052SupplierPrimes.check chunk27 = true := by decide +kernel

private def chunk28 : List Row := [
  (10957, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [438281, 13]))),
  (10979, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [2964331]))),
  (10987, Witness.collision 7 (Supplier.successor (true, [703169, 601])) (Supplier.successor (true, [703169, 13]))),
  (11003, Witness.collision 7 (Supplier.successor (true, [2442667, 610667, 16963, 4241])) (Supplier.successor (false, [661, 331, 83]))),
  (11027, Witness.collision 7 (Supplier.successor (true, [1058593, 8677, 4339])) (Supplier.successor (false, [661, 331, 83]))),
  (11087, Witness.collision 17 (Supplier.successor (true, [1396963, 349241, 58207])) (Supplier.successor (false, [67])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk28Checked : validChunk E1052SupplierPrimes.check chunk28 = true := by decide +kernel

private def chunk29 : List Row := [
  (11093, Witness.square 7 (true, [798697, 97])),
  (11159, Witness.collision 7 (Supplier.successor (true, [2209483, 2477])) (Supplier.successor (true, [2209483, 223]))),
  (11161, Witness.collision 7 (Supplier.successor (true, [446441, 2011, 503])) (Supplier.successor (false, [661, 331, 83]))),
  (11273, Witness.square 5 (true, [293099])),
  (11287, Witness.collision 17 (Supplier.successor (true, [67723, 16931])) (Supplier.successor (false, [67]))),
  (11311, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [3981473])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk29Checked : validChunk E1052SupplierPrimes.check chunk29 = true := by decide +kernel

private def chunk30 : List Row := [
  (11317, Witness.collision 17 (Supplier.successor (true, [1086433, 543217])) (Supplier.successor (false, [67]))),
  (11321, Witness.collision 17 (Supplier.successor (true, [22643])) (Supplier.successor (false, [67]))),
  (11369, Witness.collision 5 (Supplier.successor (true, [1841779])) (Supplier.successor (true, [22739]))),
  (11519, Witness.collision 17 (Supplier.successor (true, [898483])) (Supplier.successor (false, [67]))),
  (11527, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [737729]))),
  (11549, Witness.square 5 (true, [23099]))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk30Checked : validChunk E1052SupplierPrimes.check chunk30 = true := by decide +kernel

private def chunk31 : List Row := [
  (11579, Witness.collision 5 (Supplier.successor (true, [3496859, 19427, 1619])) (Supplier.successor (true, [3496859]))),
  (11587, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [556177]))),
  (11621, Witness.collision 5 (Supplier.successor (true, [209179, 10459])) (Supplier.successor (true, [209179]))),
  (11633, Witness.square 71 (true, [302459])),
  (11681, Witness.collision 7 (Supplier.successor (true, [1962409, 311, 13])) (Supplier.successor (false, [661, 331, 83]))),
  (11717, Witness.collision 5 (Supplier.successor (true, [656153, 29])) (Supplier.successor (true, [562417, 179])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk31Checked : validChunk E1052SupplierPrimes.check chunk31 = true := by decide +kernel

private def chunk32 : List Row := [
  (11743, Witness.collision 17 (Supplier.successor (true, [70459, 271])) (Supplier.successor (false, [67]))),
  (11801, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [23603]))),
  (11867, Witness.collision 7 (Supplier.successor (true, [1305371, 601])) (Supplier.successor (true, [1305371, 181]))),
  (11909, Witness.collision 67 (Supplier.successor (true, [95273])) Supplier.threeSeed),
  (11953, Witness.square 5 (true, [191249])),
  (12007, Witness.collision 83 (Supplier.successor (false, [661, 331])) (Supplier.successor (true, [72043])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk32Checked : validChunk E1052SupplierPrimes.check chunk32 = true := by decide +kernel

private def chunk33 : List Row := [
  (12041, Witness.collision 5 (Supplier.successor (true, [3756793, 109])) (Supplier.successor (true, [3756793, 19]))),
  (12101, Witness.collision 17 (Supplier.successor (true, [24203, 2017, 1009, 101])) (Supplier.successor (false, [67]))),
  (12143, Witness.square 5 (true, [1044299])),
  (12149, Witness.collision 5 (Supplier.successor (true, [3304529, 12239])) (Supplier.successor (true, [3304529]))),
  (12197, Witness.collision 7 (Supplier.successor (true, [97577, 139])) (Supplier.successor (true, [97577, 13]))),
  (12211, Witness.collision 5 (Supplier.successor (true, [1172257, 586129, 58613, 9769])) (Supplier.successor (true, [1172257, 586129])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk33Checked : validChunk E1052SupplierPrimes.check chunk33 = true := by decide +kernel

private def chunk34 : List Row := [
  (12227, Witness.collision 17 (Supplier.successor (true, [73363, 18341, 1019])) (Supplier.successor (false, [67]))),
  (12241, Witness.square 17 (true, [2472683])),
  (12251, Witness.square 11 (true, [98009])),
  (12253, Witness.collision 67 (Supplier.successor (true, [4043491, 43951])) Supplier.threeSeed),
  (12289, Witness.square 7 (true, [122891])),
  (12301, Witness.collision 5 (Supplier.successor (true, [196817, 32803, 139])) (Supplier.successor (true, [196817, 32803, 59])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk34Checked : validChunk E1052SupplierPrimes.check chunk34 = true := by decide +kernel

private def chunk35 : List Row := [
  (12343, Witness.square 5 (true, [4147249])),
  (12373, Witness.square 83 (true, [3761393])),
  (12377, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [99017, 5501]))),
  (12421, Witness.collision 7 (Supplier.successor (true, [819787, 204947, 5693, 13])) (Supplier.successor (false, [661, 331, 83]))),
  (12487, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [74923, 18731]))),
  (12539, Witness.square 5 (true, [376171, 599]))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk35Checked : validChunk E1052SupplierPrimes.check chunk35 = true := by decide +kernel

private def chunk36 : List Row := [
  (12577, Witness.square 5 (true, [201233, 3049])),
  (12583, Witness.collision 5 (Supplier.successor (true, [578819, 877, 439])) (Supplier.successor (true, [578819]))),
  (12601, Witness.collision 11 (Supplier.successor (true, [226819, 1031, 43])) (Supplier.successor (true, [226819]))),
  (12611, Witness.square 7 (true, [781883, 587])),
  (12637, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [227467, 41]))),
  (12653, Witness.collision 19 (Supplier.successor (true, [25307, 37])) (Supplier.successor (true, [25307])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk36Checked : validChunk E1052SupplierPrimes.check chunk36 = true := by decide +kernel

private def chunk37 : List Row := [
  (12689, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [101513]))),
  (12713, Witness.square 7 (true, [406817, 97])),
  (12721, Witness.square 7 (true, [2035361])),
  (12763, Witness.collision 17 (Supplier.successor (true, [1531561, 765781])) (Supplier.successor (false, [67]))),
  (12791, Witness.collision 5 (Supplier.successor (true, [102329, 379])) (Supplier.successor (true, [102329]))),
  (12809, Witness.collision 7 (Supplier.successor (true, [230563, 57641, 13])) (Supplier.successor (false, [661, 331, 83])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk37Checked : validChunk E1052SupplierPrimes.check chunk37 = true := by decide +kernel

private def chunk38 : List Row := [
  (12823, Witness.square 5 (true, [1615699])),
  (12907, Witness.collision 7 (Supplier.successor (true, [619537, 309769, 30977, 1721])) (Supplier.successor (false, [661, 331, 83]))),
  (12911, Witness.collision 5 (Supplier.successor (true, [103289, 313, 157, 79])) (Supplier.successor (true, [103289]))),
  (12917, Witness.collision 7 (Supplier.successor (true, [1265867, 3907, 977, 163, 41])) (Supplier.successor (false, [661, 331, 83]))),
  (12983, Witness.square 5 (true, [77899])),
  (13001, Witness.collision 11 (Supplier.successor (true, [26003, 197])) (Supplier.successor (true, [26003])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk38Checked : validChunk E1052SupplierPrimes.check chunk38 = true := by decide +kernel

private def chunk39 : List Row := [
  (13037, Witness.collision 7 (Supplier.successor (true, [104297, 17383, 41])) (Supplier.successor (false, [661, 331, 83]))),
  (13049, Witness.square 5 (true, [26099])),
  (13163, Witness.collision 5 (Supplier.successor (true, [78979, 359])) (Supplier.successor (true, [78979]))),
  (13183, Witness.collision 5 (Supplier.successor (true, [210929, 79])) (Supplier.successor (true, [210929]))),
  (13187, Witness.collision 17 (Supplier.successor (true, [1978051])) (Supplier.successor (false, [67]))),
  (13217, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [1586041, 21433])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk39Checked : validChunk E1052SupplierPrimes.check chunk39 = true := by decide +kernel

private def chunk40 : List Row := [
  (13229, Witness.square 7 (true, [26459])),
  (13241, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [1191691, 1973]))),
  (13297, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [132971]))),
  (13313, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [26627]))),
  (13331, Witness.square 5 (true, [106649])),
  (13381, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [133811])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk40Checked : validChunk E1052SupplierPrimes.check chunk40 = true := by decide +kernel

private def chunk41 : List Row := [
  (13417, Witness.collision 7 (Supplier.successor (true, [134171, 3727, 233, 13])) (Supplier.successor (false, [661, 331, 83]))),
  (13553, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [27107, 251]))),
  (13577, Witness.collision 13 (Supplier.successor (true, [1547779, 5953])) (Supplier.successor (true, [1547779]))),
  (13591, Witness.collision 5 (Supplier.successor (true, [81547, 29])) (Supplier.successor (true, [81547, 19]))),
  (13649, Witness.square 5 (true, [27299])),
  (13693, Witness.collision 17 (Supplier.successor (true, [3505409, 12983, 541, 271])) (Supplier.successor (false, [67])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk41Checked : validChunk E1052SupplierPrimes.check chunk41 = true := by decide +kernel

private def chunk42 : List Row := [
  (13721, Witness.collision 7 (Supplier.successor (true, [246979, 233, 13])) (Supplier.successor (false, [661, 331, 83]))),
  (13789, Witness.square 7 (true, [2316553, 97])),
  (13841, Witness.collision 7 (Supplier.successor (true, [110729, 3691, 13])) (Supplier.successor (false, [661, 331, 83]))),
  (13859, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [332617, 13]))),
  (13873, Witness.collision 11 (Supplier.successor (true, [138731, 1051, 263])) (Supplier.successor (true, [138731]))),
  (13901, Witness.collision 331 (Supplier.successor (true, [27803])) (Supplier.successor (false, [661])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk42Checked : validChunk E1052SupplierPrimes.check chunk42 = true := by decide +kernel

private def chunk43 : List Row := [
  (13933, Witness.collision 5 (Supplier.successor (true, [557321, 3203, 89])) (Supplier.successor (true, [557321, 29]))),
  (14009, Witness.collision 7 (Supplier.successor (true, [28019, 467, 13])) (Supplier.successor (false, [661, 331, 83]))),
  (14051, Witness.collision 7 (Supplier.successor (true, [1433203, 358301])) (Supplier.successor (true, [84307]))),
  (14081, Witness.square 7 (true, [28163, 2347, 587])),
  (14107, Witness.collision 11 (Supplier.successor (true, [3949961, 658327, 7481, 43])) (Supplier.successor (true, [3949961, 658327]))),
  (14153, Witness.square 13 (true, [28307, 337]))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk43Checked : validChunk E1052SupplierPrimes.check chunk43 = true := by decide +kernel

private def chunk44 : List Row := [
  (14207, Witness.square 5 (true, [198899])),
  (14249, Witness.square 5 (true, [28499])),
  (14293, Witness.collision 7 (Supplier.successor (true, [571721, 95287, 277, 139])) (Supplier.successor (false, [661, 331, 83]))),
  (14321, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [28643]))),
  (14327, Witness.collision 7 (Supplier.successor (true, [114617, 2729])) (Supplier.successor (true, [114617]))),
  (14347, Witness.collision 7 (Supplier.successor (true, [688657, 103, 13])) (Supplier.successor (false, [661, 331, 83])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk44Checked : validChunk E1052SupplierPrimes.check chunk44 = true := by decide +kernel

private def chunk45 : List Row := [
  (14369, Witness.collision 5 (Supplier.successor (true, [3132443, 419])) (Supplier.successor (true, [3132443, 89]))),
  (14389, Witness.collision 67 (Supplier.successor (true, [604339])) Supplier.threeSeed),
  (14407, Witness.collision 11 (Supplier.successor (true, [5186521, 235751])) (Supplier.successor (true, [5186521]))),
  (14423, Witness.collision 17 (Supplier.successor (true, [86539, 4327, 541, 271])) (Supplier.successor (false, [67]))),
  (14431, Witness.collision 7 (Supplier.successor (true, [86587, 21647, 41])) (Supplier.successor (false, [661, 331, 83]))),
  (14437, Witness.collision 17 (Supplier.successor (true, [2078929])) (Supplier.successor (false, [67])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk45Checked : validChunk E1052SupplierPrimes.check chunk45 = true := by decide +kernel

private def chunk46 : List Row := [
  (14461, Witness.collision 13 (Supplier.successor (true, [144611, 103])) (Supplier.successor (true, [144611]))),
  (14489, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [28979]))),
  (14639, Witness.collision 5 (Supplier.successor (true, [439171, 109793, 631, 79])) (Supplier.successor (true, [439171, 109793, 29]))),
  (14669, Witness.collision 7 (Supplier.successor (true, [29339, 163, 41])) (Supplier.successor (false, [661, 331, 83]))),
  (14699, Witness.collision 17 (Supplier.successor (true, [1616891, 134741])) (Supplier.successor (false, [67]))),
  (14723, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [88339])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk46Checked : validChunk E1052SupplierPrimes.check chunk46 = true := by decide +kernel

private def chunk47 : List Row := [
  (14741, Witness.collision 7 (Supplier.successor (true, [29483, 13])) (Supplier.successor (true, [29483]))),
  (14747, Witness.square 53 (true, [117977])),
  (14759, Witness.square 5 (true, [4014449])),
  (14771, Witness.collision 17 (Supplier.successor (true, [118169, 101])) (Supplier.successor (false, [67]))),
  (14783, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [2572243, 643061]))),
  (14797, Witness.collision 67 (Supplier.successor (true, [1302137, 72341, 4019])) Supplier.threeSeed)]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk47Checked : validChunk E1052SupplierPrimes.check chunk47 = true := by decide +kernel

private def chunk48 : List Row := [
  (14827, Witness.square 13 (true, [948929, 673, 337])),
  (14869, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [1070569, 107057]))),
  (15031, Witness.square 13 (true, [1533163, 383291])),
  (15053, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [481697]))),
  (15061, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [150611]))),
  (15101, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [30203, 839])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk48Checked : validChunk E1052SupplierPrimes.check chunk48 = true := by decide +kernel

private def chunk49 : List Row := [
  (15107, Witness.square 5 (true, [211499])),
  (15131, Witness.collision 7 (Supplier.successor (true, [90787, 22697, 13])) (Supplier.successor (false, [661, 331, 83]))),
  (15161, Witness.square 19 (true, [30323])),
  (15217, Witness.collision 7 (Supplier.successor (true, [1339097, 4211, 13])) (Supplier.successor (false, [661, 331, 83]))),
  (15269, Witness.collision 5 (Supplier.successor (true, [30539, 509])) (Supplier.successor (true, [30539]))),
  (15313, Witness.square 11 (true, [1990691]))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk49Checked : validChunk E1052SupplierPrimes.check chunk49 = true := by decide +kernel

private def chunk50 : List Row := [
  (15377, Witness.collision 5 (Supplier.successor (true, [1968257, 328043, 27337, 13669, 1367, 19])) (Supplier.successor (true, [1968257, 328043, 27337, 13669]))),
  (15391, Witness.collision 7 (Supplier.successor (true, [92347, 23087, 13])) (Supplier.successor (false, [661, 331, 83]))),
  (15401, Witness.collision 17 (Supplier.successor (true, [30803])) (Supplier.successor (false, [67]))),
  (15413, Witness.collision 5 (Supplier.successor (true, [400739, 6679])) (Supplier.successor (true, [400739]))),
  (15427, Witness.collision 67 (Supplier.successor (true, [1943803])) Supplier.threeSeed),
  (15541, Witness.collision 7 (Supplier.successor (true, [652723, 163181, 27197, 1511])) (Supplier.successor (false, [661, 331, 83])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk50Checked : validChunk E1052SupplierPrimes.check chunk50 = true := by decide +kernel

private def chunk51 : List Row := [
  (15569, Witness.collision 5 (Supplier.successor (true, [31139, 173, 29])) (Supplier.successor (true, [31139]))),
  (15619, Witness.collision 5 (Supplier.successor (true, [1749329, 19])) (Supplier.successor (true, [1749329]))),
  (15629, Witness.collision 5 (Supplier.successor (true, [31259, 521, 29])) (Supplier.successor (true, [31259]))),
  (15641, Witness.collision 7 (Supplier.successor (true, [656923, 164231, 2281])) (Supplier.successor (false, [661, 331, 83]))),
  (15647, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [219059, 1217]))),
  (15727, Witness.collision 59 (Supplier.successor (true, [4497923, 6353, 353])) (Supplier.successor (true, [4497923])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk51Checked : validChunk E1052SupplierPrimes.check chunk51 = true := by decide +kernel

private def chunk52 : List Row := [
  (15749, Witness.collision 5 (Supplier.successor (true, [503969, 157, 79])) (Supplier.successor (true, [503969]))),
  (15767, Witness.collision 67 (Supplier.successor (true, [94603])) Supplier.threeSeed),
  (15877, Witness.square 5 (true, [1809979, 90499])),
  (15907, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [95443, 223]))),
  (15919, Witness.collision 5 (Supplier.successor (true, [477571, 179])) (Supplier.successor (true, [477571, 29]))),
  (15923, Witness.collision 17 (Supplier.successor (true, [95539])) (Supplier.successor (false, [67])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk52Checked : validChunk E1052SupplierPrimes.check chunk52 = true := by decide +kernel

private def chunk53 : List Row := [
  (15937, Witness.square 5 (true, [254993, 42499])),
  (15971, Witness.square 5 (true, [606899])),
  (16001, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [32003]))),
  (16061, Witness.square 5 (true, [289099])),
  (16069, Witness.collision 7 (Supplier.successor (true, [2088971, 58027, 163, 41])) (Supplier.successor (false, [661, 331, 83]))),
  (16127, Witness.collision 17 (Supplier.successor (true, [96763])) (Supplier.successor (false, [67])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk53Checked : validChunk E1052SupplierPrimes.check chunk53 = true := by decide +kernel

private def chunk54 : List Row := [
  (16139, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [129113, 797]))),
  (16189, Witness.collision 5 (Supplier.successor (true, [550427, 45869, 139])) (Supplier.successor (true, [550427, 45869]))),
  (16223, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [3114817]))),
  (16253, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [32507]))),
  (16301, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [32603, 13]))),
  (16333, Witness.square 5 (true, [4997899]))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk54Checked : validChunk E1052SupplierPrimes.check chunk54 = true := by decide +kernel

private def chunk55 : List Row := [
  (16349, Witness.collision 17 (Supplier.successor (true, [523169, 5813])) (Supplier.successor (false, [67]))),
  (16381, Witness.collision 17 (Supplier.successor (true, [163811])) (Supplier.successor (false, [67]))),
  (16411, Witness.square 5 (true, [2757049])),
  (16417, Witness.collision 83 (Supplier.successor (false, [661, 331])) (Supplier.successor (true, [1444697]))),
  (16421, Witness.collision 17 (Supplier.successor (true, [32843])) (Supplier.successor (false, [67]))),
  (16451, Witness.collision 7 (Supplier.successor (true, [493531, 9491])) (Supplier.successor (true, [493531, 13])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk55Checked : validChunk E1052SupplierPrimes.check chunk55 = true := by decide +kernel

private def chunk56 : List Row := [
  (16493, Witness.square 5 (true, [32987, 2749])),
  (16553, Witness.collision 5 (Supplier.successor (true, [33107, 89])) (Supplier.successor (true, [1589089]))),
  (16567, Witness.collision 17 (Supplier.successor (true, [662681, 5813])) (Supplier.successor (false, [67]))),
  (16573, Witness.collision 5 (Supplier.successor (true, [265169, 8839])) (Supplier.successor (true, [265169]))),
  (16607, Witness.collision 5 (Supplier.successor (true, [99643, 859])) (Supplier.successor (true, [99643, 29]))),
  (16619, Witness.collision 5 (Supplier.successor (true, [132953, 22159, 277, 139])) (Supplier.successor (true, [132953, 22159])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk56Checked : validChunk E1052SupplierPrimes.check chunk56 = true := by decide +kernel

private def chunk57 : List Row := [
  (16673, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [33347]))),
  (16729, Witness.collision 83 (Supplier.successor (false, [661, 331])) (Supplier.successor (true, [301123]))),
  (16763, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [234683, 41]))),
  (16889, Witness.collision 7 (Supplier.successor (true, [1520011, 29231])) (Supplier.successor (true, [1520011, 13]))),
  (16903, Witness.collision 17 (Supplier.successor (true, [912763])) (Supplier.successor (false, [67]))),
  (16927, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [1320307, 811])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk57Checked : validChunk E1052SupplierPrimes.check chunk57 = true := by decide +kernel

private def chunk58 : List Row := [
  (16931, Witness.square 5 (true, [135449])),
  (17011, Witness.collision 17 (Supplier.successor (true, [680441])) (Supplier.successor (false, [67]))),
  (17107, Witness.collision 67 (Supplier.successor (true, [102643])) Supplier.threeSeed),
  (17117, Witness.collision 17 (Supplier.successor (true, [308107])) (Supplier.successor (false, [67]))),
  (17159, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [137273, 167]))),
  (17183, Witness.square 5 (true, [103099]))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk58Checked : validChunk E1052SupplierPrimes.check chunk58 = true := by decide +kernel

private def chunk59 : List Row := [
  (17207, Witness.square 5 (true, [240899])),
  (17321, Witness.square 5 (true, [138569, 149])),
  (17333, Witness.square 29 (true, [3466601])),
  (17351, Witness.collision 17 (Supplier.successor (true, [104107])) (Supplier.successor (false, [67]))),
  (17383, Witness.collision 5 (Supplier.successor (true, [1251577, 625789, 5689])) (Supplier.successor (true, [1251577, 625789]))),
  (17387, Witness.collision 11 (Supplier.successor (true, [104323, 2371, 593])) (Supplier.successor (true, [104323])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk59Checked : validChunk E1052SupplierPrimes.check chunk59 = true := by decide +kernel

private def chunk60 : List Row := [
  (17393, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [2817667]))),
  (17443, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [5965507, 1491377]))),
  (17449, Witness.collision 7 (Supplier.successor (true, [1954289, 5011])) (Supplier.successor (true, [1954289, 13]))),
  (17467, Witness.collision 5 (Supplier.successor (true, [104803, 19])) (Supplier.successor (true, [1117889]))),
  (17471, Witness.collision 5 (Supplier.successor (true, [104827, 73, 37, 19])) (Supplier.successor (true, [104827, 359]))),
  (17477, Witness.collision 13 (Supplier.successor (true, [5173193, 2287])) (Supplier.successor (true, [5173193])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk60Checked : validChunk E1052SupplierPrimes.check chunk60 = true := by decide +kernel

private def chunk61 : List Row := [
  (17573, Witness.collision 7 (Supplier.successor (true, [1827593, 101533, 50767, 167])) (Supplier.successor (false, [661, 331, 83]))),
  (17579, Witness.collision 5 (Supplier.successor (true, [4781489, 22769])) (Supplier.successor (true, [4781489]))),
  (17599, Witness.collision 11 (Supplier.successor (true, [422377, 263])) (Supplier.successor (true, [422377]))),
  (17627, Witness.collision 19 (Supplier.successor (true, [528811, 1811, 151])) (Supplier.successor (true, [528811, 73, 37]))),
  (17657, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [141257, 13]))),
  (17669, Witness.collision 5 (Supplier.successor (true, [35339, 19])) (Supplier.successor (true, [35339])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk61Checked : validChunk E1052SupplierPrimes.check chunk61 = true := by decide +kernel

private def chunk62 : List Row := [
  (17681, Witness.square 43 (true, [565793])),
  (17707, Witness.collision 7 (Supplier.successor (true, [106243, 26561, 233, 13])) (Supplier.successor (false, [661, 331, 83]))),
  (17783, Witness.square 5 (true, [106699])),
  (17807, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [534211]))),
  (17827, Witness.square 11 (true, [106963])),
  (17837, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [891851, 13])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk62Checked : validChunk E1052SupplierPrimes.check chunk62 = true := by decide +kernel

private def chunk63 : List Row := [
  (17903, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [429673]))),
  (17971, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [107827]))),
  (18041, Witness.square 7 (true, [36083, 97])),
  (18143, Witness.collision 5 (Supplier.successor (true, [1124867, 93739, 109])) (Supplier.successor (true, [1124867, 93739]))),
  (18149, Witness.square 5 (true, [36299])),
  (18191, Witness.square 5 (true, [109147, 2099]))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk63Checked : validChunk E1052SupplierPrimes.check chunk63 = true := by decide +kernel

private def chunk64 : List Row := [
  (18229, Witness.square 5 (true, [6453067, 499])),
  (18233, Witness.square 13 (true, [36467, 1013])),
  (18251, Witness.collision 5 (Supplier.successor (true, [146009, 157, 79])) (Supplier.successor (true, [146009]))),
  (18289, Witness.square 19 (true, [438937, 11551])),
  (18311, Witness.collision 7 (Supplier.successor (true, [549331, 853])) (Supplier.successor (true, [549331]))),
  (18341, Witness.collision 17 (Supplier.successor (true, [36683, 1019])) (Supplier.successor (false, [67])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk64Checked : validChunk E1052SupplierPrimes.check chunk64 = true := by decide +kernel

private def chunk65 : List Row := [
  (18457, Witness.collision 7 (Supplier.successor (true, [5647843, 1411961, 139])) (Supplier.successor (false, [661, 331, 83]))),
  (18461, Witness.collision 17 (Supplier.successor (true, [36923])) (Supplier.successor (false, [67]))),
  (18481, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [1774177]))),
  (18523, Witness.collision 5 (Supplier.successor (true, [296369, 89])) (Supplier.successor (true, [296369]))),
  (18541, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [3003643]))),
  (18593, Witness.collision 5 (Supplier.successor (true, [3272369, 19])) (Supplier.successor (true, [3272369])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk65Checked : validChunk E1052SupplierPrimes.check chunk65 = true := by decide +kernel

private def chunk66 : List Row := [
  (18719, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [1347769, 134777]))),
  (18773, Witness.square 5 (true, [37547, 149])),
  (18911, Witness.collision 83 (Supplier.successor (true, [113467, 1493])) (Supplier.successor (false, [661, 331]))),
  (18913, Witness.collision 11 (Supplier.successor (true, [302609, 131])) (Supplier.successor (true, [302609]))),
  (18959, Witness.collision 17 (Supplier.successor (true, [151673])) (Supplier.successor (false, [67]))),
  (19001, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [608033])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk66Checked : validChunk E1052SupplierPrimes.check chunk66 = true := by decide +kernel

private def chunk67 : List Row := [
  (19139, Witness.square 13 (true, [153113])),
  (19183, Witness.square 5 (true, [115099])),
  (19301, Witness.collision 7 (Supplier.successor (true, [38603, 3217, 1609])) (Supplier.successor (false, [661, 331, 83]))),
  (19333, Witness.collision 17 (Supplier.successor (true, [5413241])) (Supplier.successor (false, [67]))),
  (19373, Witness.collision 17 (Supplier.successor (true, [38747, 3229])) (Supplier.successor (false, [67]))),
  (19391, Witness.collision 17 (Supplier.successor (true, [581731, 145433, 24239, 101])) (Supplier.successor (false, [67])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk67Checked : validChunk E1052SupplierPrimes.check chunk67 = true := by decide +kernel

private def chunk68 : List Row := [
  (19421, Witness.square 11 (true, [504947, 1451])),
  (19433, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [38867, 41]))),
  (19507, Witness.square 5 (true, [1248449])),
  (19531, Witness.square 7 (true, [429683, 587])),
  (19553, Witness.collision 7 (Supplier.successor (true, [39107, 3259, 163, 41])) (Supplier.successor (false, [661, 331, 83]))),
  (19597, Witness.collision 5 (Supplier.successor (true, [2821969, 59])) (Supplier.successor (true, [2821969])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk68Checked : validChunk E1052SupplierPrimes.check chunk68 = true := by decide +kernel

private def chunk69 : List Row := [
  (19603, Witness.collision 17 (Supplier.successor (true, [117619, 5881])) (Supplier.successor (false, [67]))),
  (19661, Witness.collision 5 (Supplier.successor (true, [39323, 113, 19])) (Supplier.successor (true, [39323, 29]))),
  (19681, Witness.collision 17 (Supplier.successor (true, [826603, 206651])) (Supplier.successor (false, [67]))),
  (19697, Witness.collision 5 (Supplier.successor (true, [1930307, 5189, 173, 29])) (Supplier.successor (true, [1930307, 5189]))),
  (19709, Witness.collision 5 (Supplier.successor (true, [39419, 73, 37, 19])) (Supplier.successor (true, [39419]))),
  (19717, Witness.collision 19 (Supplier.successor (true, [670379, 11173, 151])) (Supplier.successor (true, [670379, 11173, 37])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk69Checked : validChunk E1052SupplierPrimes.check chunk69 = true := by decide +kernel

private def chunk70 : List Row := [
  (19739, Witness.square 7 (true, [276347, 23029])),
  (19759, Witness.square 17 (true, [1066987])),
  (19777, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [6051763, 41]))),
  (19793, Witness.collision 5 (Supplier.successor (true, [2058473, 31189, 3119])) (Supplier.successor (true, [2058473, 31189]))),
  (19841, Witness.collision 661 (Supplier.successor (true, [2380921])) Supplier.threeSeed),
  (19843, Witness.collision 11 (Supplier.successor (true, [476233, 21647])) (Supplier.successor (true, [476233])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk70Checked : validChunk E1052SupplierPrimes.check chunk70 = true := by decide +kernel

private def chunk71 : List Row := [
  (19889, Witness.collision 17 (Supplier.successor (true, [39779])) (Supplier.successor (false, [67]))),
  (19913, Witness.collision 83 (Supplier.successor (false, [661, 331])) (Supplier.successor (true, [477913]))),
  (19919, Witness.collision 17 (Supplier.successor (true, [278867])) (Supplier.successor (false, [67]))),
  (19979, Witness.collision 17 (Supplier.successor (true, [159833])) (Supplier.successor (false, [67]))),
  (19997, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [2399641]))),
  (20011, Witness.collision 7 (Supplier.successor (true, [120067, 2309])) (Supplier.successor (true, [120067, 13])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk71Checked : validChunk E1052SupplierPrimes.check chunk71 = true := by decide +kernel

private def chunk72 : List Row := [
  (20021, Witness.collision 5 (Supplier.successor (true, [160169, 19])) (Supplier.successor (true, [160169]))),
  (20063, Witness.collision 5 (Supplier.successor (true, [280883, 89])) (Supplier.successor (true, [1725419]))),
  (20117, Witness.collision 7 (Supplier.successor (true, [362107, 90527, 41])) (Supplier.successor (false, [661, 331, 83]))),
  (20123, Witness.collision 7 (Supplier.successor (true, [3058697, 509783, 1931])) (Supplier.successor (false, [661, 331, 83]))),
  (20147, Witness.square 7 (true, [282059, 1567])),
  (20173, Witness.collision 331 (Supplier.successor (true, [3711833])) (Supplier.successor (false, [661])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk72Checked : validChunk E1052SupplierPrimes.check chunk72 = true := by decide +kernel

private def chunk73 : List Row := [
  (20249, Witness.square 5 (true, [40499])),
  (20261, Witness.square 5 (true, [364699])),
  (20369, Witness.square 7 (true, [40739, 97])),
  (20389, Witness.collision 5 (Supplier.successor (true, [489337, 244669, 569])) (Supplier.successor (true, [489337, 244669]))),
  (20393, Witness.collision 7 (Supplier.successor (true, [40787, 103, 13])) (Supplier.successor (false, [661, 331, 83]))),
  (20431, Witness.square 7 (true, [3064651, 766163]))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk73Checked : validChunk E1052SupplierPrimes.check chunk73 = true := by decide +kernel

private def chunk74 : List Row := [
  (20593, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [329489]))),
  (20641, Witness.collision 17 (Supplier.successor (true, [4664867])) (Supplier.successor (false, [67]))),
  (20681, Witness.collision 7 (Supplier.successor (true, [992689, 1873, 937])) (Supplier.successor (false, [661, 331, 83]))),
  (20693, Witness.square 5 (true, [41387, 3449])),
  (20719, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [497257, 2281]))),
  (20743, Witness.square 7 (true, [124459]))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk74Checked : validChunk E1052SupplierPrimes.check chunk74 = true := by decide +kernel

private def chunk75 : List Row := [
  (20753, Witness.square 17 (true, [41507, 1153, 577])),
  (20789, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [41579]))),
  (20807, Witness.square 17 (true, [166457, 27743])),
  (20849, Witness.collision 7 (Supplier.successor (true, [375283, 13])) (Supplier.successor (true, [375283]))),
  (20897, Witness.collision 17 (Supplier.successor (true, [376147, 271])) (Supplier.successor (false, [67]))),
  (20939, Witness.square 5 (true, [3810899]))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk75Checked : validChunk E1052SupplierPrimes.check chunk75 = true := by decide +kernel

private def chunk76 : List Row := [
  (20983, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [461627, 12823]))),
  (21011, Witness.collision 17 (Supplier.successor (true, [126067, 31517])) (Supplier.successor (false, [67]))),
  (21013, Witness.square 5 (true, [210131, 449])),
  (21089, Witness.collision 5 (Supplier.successor (true, [42179, 19])) (Supplier.successor (true, [42179]))),
  (21121, Witness.collision 5 (Supplier.successor (true, [380179, 19009])) (Supplier.successor (true, [380179]))),
  (21139, Witness.collision 83 (Supplier.successor (false, [661, 331])) (Supplier.successor (true, [4185523])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk76Checked : validChunk E1052SupplierPrimes.check chunk76 = true := by decide +kernel

private def chunk77 : List Row := [
  (21149, Witness.square 5 (true, [42299])),
  (21157, Witness.square 7 (true, [1861817, 97])),
  (21179, Witness.collision 7 (Supplier.successor (true, [3176851])) (Supplier.successor (true, [508297]))),
  (21227, Witness.collision 17 (Supplier.successor (true, [127363])) (Supplier.successor (false, [67]))),
  (21247, Witness.collision 5 (Supplier.successor (true, [3059569, 19])) (Supplier.successor (true, [3059569]))),
  (21269, Witness.collision 7 (Supplier.successor (true, [1020913, 510457, 13])) (Supplier.successor (false, [661, 331, 83])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk77Checked : validChunk E1052SupplierPrimes.check chunk77 = true := by decide +kernel

private def chunk78 : List Row := [
  (21341, Witness.collision 7 (Supplier.successor (true, [1536553, 103, 13])) (Supplier.successor (false, [661, 331, 83]))),
  (21347, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [2220089, 1721]))),
  (21377, Witness.square 13 (true, [2436979])),
  (21391, Witness.collision 5 (Supplier.successor (true, [128347, 2917, 1459, 73, 37, 19])) (Supplier.successor (true, [128347, 2917, 1459]))),
  (21433, Witness.collision 7 (Supplier.successor (true, [728723, 60727, 7591, 13])) (Supplier.successor (false, [661, 331, 83]))),
  (21487, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [128923, 167])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk78Checked : validChunk E1052SupplierPrimes.check chunk78 = true := by decide +kernel

private def chunk79 : List Row := [
  (21517, Witness.square 7 (true, [344273])),
  (21557, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [7415609, 1637]))),
  (21563, Witness.collision 5 (Supplier.successor (true, [129379, 6469])) (Supplier.successor (true, [129379]))),
  (21587, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [2374571, 433]))),
  (21701, Witness.collision 67 (Supplier.successor (true, [43403, 3617])) Supplier.threeSeed),
  (21713, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [43427])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk79Checked : validChunk E1052SupplierPrimes.check chunk79 = true := by decide +kernel

private def chunk80 : List Row := [
  (21727, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [130363, 13]))),
  (21799, Witness.collision 17 (Supplier.successor (true, [1918313])) (Supplier.successor (false, [67]))),
  (21841, Witness.collision 7 (Supplier.successor (true, [1266779, 491, 41])) (Supplier.successor (false, [661, 331, 83]))),
  (21863, Witness.collision 7 (Supplier.successor (true, [1574137, 787069, 78707])) (Supplier.successor (false, [661, 331, 83]))),
  (21893, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [43787, 41]))),
  (21929, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [175433])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk80Checked : validChunk E1052SupplierPrimes.check chunk80 = true := by decide +kernel

private def chunk81 : List Row := [
  (21943, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [5397979]))),
  (21977, Witness.collision 5 (Supplier.successor (true, [2505379, 125269])) (Supplier.successor (true, [2505379]))),
  (21997, Witness.collision 7 (Supplier.successor (true, [527929, 13])) (Supplier.successor (true, [219971, 797]))),
  (22003, Witness.collision 7 (Supplier.successor (true, [132019, 41])) (Supplier.successor (true, [132019]))),
  (22013, Witness.collision 17 (Supplier.successor (true, [44027, 1223])) (Supplier.successor (false, [67]))),
  (22037, Witness.collision 5 (Supplier.successor (true, [572963, 359])) (Supplier.successor (true, [572963, 19])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk81Checked : validChunk E1052SupplierPrimes.check chunk81 = true := by decide +kernel

private def chunk82 : List Row := [
  (22063, Witness.collision 17 (Supplier.successor (true, [529513, 264757])) (Supplier.successor (false, [67]))),
  (22067, Witness.collision 5 (Supplier.successor (true, [132403, 419])) (Supplier.successor (true, [132403, 79]))),
  (22093, Witness.collision 7 (Supplier.successor (true, [353489, 11783, 491, 41])) (Supplier.successor (false, [661, 331, 83]))),
  (22111, Witness.collision 17 (Supplier.successor (true, [132667])) (Supplier.successor (false, [67]))),
  (22123, Witness.collision 5 (Supplier.successor (true, [132739, 6637, 3319])) (Supplier.successor (true, [132739]))),
  (22133, Witness.collision 17 (Supplier.successor (true, [44267])) (Supplier.successor (false, [67])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk82Checked : validChunk E1052SupplierPrimes.check chunk82 = true := by decide +kernel

private def chunk83 : List Row := [
  (22153, Witness.collision 11 (Supplier.successor (true, [2481137, 4177, 2089])) (Supplier.successor (true, [2481137]))),
  (22157, Witness.square 101 (true, [4121203])),
  (22171, Witness.collision 7 (Supplier.successor (true, [354737, 59123, 13])) (Supplier.successor (false, [661, 331, 83]))),
  (22189, Witness.square 41 (true, [221891])),
  (22229, Witness.collision 7 (Supplier.successor (true, [1778321, 13])) (Supplier.successor (true, [1778321]))),
  (22343, Witness.collision 5 (Supplier.successor (true, [134059, 6703, 419])) (Supplier.successor (true, [134059])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk83Checked : validChunk E1052SupplierPrimes.check chunk83 = true := by decide +kernel

private def chunk84 : List Row := [
  (22349, Witness.square 5 (true, [44699])),
  (22409, Witness.collision 5 (Supplier.successor (true, [941179])) (Supplier.successor (true, [44819]))),
  (22433, Witness.collision 17 (Supplier.successor (true, [44867, 3739])) (Supplier.successor (false, [67]))),
  (22469, Witness.collision 5 (Supplier.successor (true, [5572313, 59])) (Supplier.successor (true, [44939]))),
  (22481, Witness.square 5 (true, [44963, 1249])),
  (22541, Witness.square 17 (true, [45083]))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk84Checked : validChunk E1052SupplierPrimes.check chunk84 = true := by decide +kernel

private def chunk85 : List Row := [
  (22619, Witness.collision 5 (Supplier.successor (true, [2307139, 10487, 19])) (Supplier.successor (true, [2307139]))),
  (22639, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [1765843, 441461]))),
  (22643, Witness.collision 17 (Supplier.successor (true, [317003, 26417])) (Supplier.successor (false, [67]))),
  (22721, Witness.square 11 (true, [408979])),
  (22727, Witness.collision 17 (Supplier.successor (true, [318179, 5303])) (Supplier.successor (false, [67]))),
  (22739, Witness.square 23 (true, [3047027, 253919]))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk85Checked : validChunk E1052SupplierPrimes.check chunk85 = true := by decide +kernel

private def chunk86 : List Row := [
  (22769, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [6011017, 13]))),
  (22787, Witness.collision 661 (Supplier.successor (true, [182297, 1321])) Supplier.threeSeed),
  (22811, Witness.collision 5 (Supplier.successor (true, [182489, 79])) (Supplier.successor (true, [182489]))),
  (22853, Witness.square 7 (true, [45707, 293])),
  (22861, Witness.collision 7 (Supplier.successor (true, [228611, 19051, 433])) (Supplier.successor (false, [661, 331, 83]))),
  (22963, Witness.collision 17 (Supplier.successor (true, [2158523])) (Supplier.successor (false, [67])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk86Checked : validChunk E1052SupplierPrimes.check chunk86 = true := by decide +kernel

private def chunk87 : List Row := [
  (23039, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [2396057]))),
  (23071, Witness.collision 17 (Supplier.successor (true, [369137])) (Supplier.successor (false, [67]))),
  (23081, Witness.square 5 (true, [184649])),
  (23117, Witness.collision 331 (Supplier.successor (true, [1155851])) (Supplier.successor (false, [661]))),
  (23201, Witness.collision 5 (Supplier.successor (true, [974443, 4129])) (Supplier.successor (true, [974443, 59]))),
  (23209, Witness.collision 7 (Supplier.successor (true, [4688219, 78137, 1447, 181])) (Supplier.successor (false, [661, 331, 83])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk87Checked : validChunk E1052SupplierPrimes.check chunk87 = true := by decide +kernel

private def chunk88 : List Row := [
  (23297, Witness.square 7 (true, [5078747, 423229, 42323, 3527])),
  (23311, Witness.square 7 (true, [3869627])),
  (23321, Witness.square 13 (true, [46643])),
  (23327, Witness.square 5 (true, [1119697, 559849])),
  (23371, Witness.square 7 (true, [373937, 62323, 15581])),
  (23417, Witness.collision 17 (Supplier.successor (true, [7914947, 7411])) (Supplier.successor (false, [67])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk88Checked : validChunk E1052SupplierPrimes.check chunk88 = true := by decide +kernel

private def chunk89 : List Row := [
  (23531, Witness.square 5 (true, [188249])),
  (23539, Witness.square 17 (true, [941561])),
  (23549, Witness.square 5 (true, [753569, 2791, 349])),
  (23561, Witness.collision 17 (Supplier.successor (true, [47123])) (Supplier.successor (false, [67]))),
  (23563, Witness.square 5 (true, [1083899])),
  (23567, Witness.collision 331 (Supplier.successor (true, [707011, 176753])) (Supplier.successor (false, [661])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk89Checked : validChunk E1052SupplierPrimes.check chunk89 = true := by decide +kernel

private def chunk90 : List Row := [
  (23603, Witness.square 7 (true, [141619, 97])),
  (23623, Witness.collision 17 (Supplier.successor (true, [6756179, 112603, 28151])) (Supplier.successor (false, [67]))),
  (23671, Witness.collision 67 (Supplier.successor (true, [520763, 43397, 2411])) Supplier.threeSeed),
  (23677, Witness.collision 7 (Supplier.successor (true, [236771, 6577, 13])) (Supplier.successor (false, [661, 331, 83]))),
  (23719, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [3984793, 9533]))),
  (23741, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [189929, 13])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk90Checked : validChunk E1052SupplierPrimes.check chunk90 = true := by decide +kernel

private def chunk91 : List Row := [
  (23753, Witness.square 17 (true, [997627])),
  (23789, Witness.collision 7 (Supplier.successor (true, [570937, 285469, 28547, 13])) (Supplier.successor (false, [661, 331, 83]))),
  (23813, Witness.collision 83 (Supplier.successor (true, [1905041, 829])) (Supplier.successor (false, [661, 331]))),
  (23831, Witness.square 5 (true, [190649])),
  (23833, Witness.collision 7 (Supplier.successor (true, [238331, 19861, 9931, 13])) (Supplier.successor (false, [661, 331, 83]))),
  (23857, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [1574563, 41])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk91Checked : validChunk E1052SupplierPrimes.check chunk91 = true := by decide +kernel

private def chunk92 : List Row := [
  (23909, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [47819, 797]))),
  (23911, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [143467, 13]))),
  (23981, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [47963]))),
  (24001, Witness.collision 5 (Supplier.successor (true, [6192259, 409])) (Supplier.successor (true, [6192259]))),
  (24023, Witness.square 13 (true, [1297243])),
  (24043, Witness.collision 7 (Supplier.successor (true, [6732041, 59053, 29527, 3691, 13])) (Supplier.successor (false, [661, 331, 83])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk92Checked : validChunk E1052SupplierPrimes.check chunk92 = true := by decide +kernel

private def chunk93 : List Row := [
  (24071, Witness.collision 17 (Supplier.successor (true, [144427, 36107])) (Supplier.successor (false, [67]))),
  (24083, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [770657]))),
  (24097, Witness.collision 5 (Supplier.successor (true, [2168731, 542183, 29])) (Supplier.successor (true, [2168731, 542183, 19]))),
  (24109, Witness.collision 7 (Supplier.successor (true, [1398323, 6133, 3067, 13])) (Supplier.successor (false, [661, 331, 83]))),
  (24113, Witness.collision 7 (Supplier.successor (true, [7716161, 9817, 4909, 491, 41])) (Supplier.successor (false, [661, 331, 83]))),
  (24121, Witness.collision 7 (Supplier.successor (true, [3135731, 103, 13])) (Supplier.successor (false, [661, 331, 83])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk93Checked : validChunk E1052SupplierPrimes.check chunk93 = true := by decide +kernel

private def chunk94 : List Row := [
  (24133, Witness.collision 5 (Supplier.successor (true, [4488739, 2179])) (Supplier.successor (true, [4488739]))),
  (24407, Witness.square 7 (true, [1903747])),
  (24443, Witness.square 7 (true, [342203, 28517])),
  (24469, Witness.square 5 (true, [440443, 149])),
  (24473, Witness.collision 17 (Supplier.successor (true, [48947, 4079])) (Supplier.successor (false, [67]))),
  (24509, Witness.collision 5 (Supplier.successor (true, [49019, 19])) (Supplier.successor (true, [49019])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk94Checked : validChunk E1052SupplierPrimes.check chunk94 = true := by decide +kernel

private def chunk95 : List Row := [
  (24527, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [147163, 36791]))),
  (24547, Witness.collision 5 (Supplier.successor (true, [2307419, 4273, 2137, 1069])) (Supplier.successor (true, [2307419]))),
  (24623, Witness.collision 83 (Supplier.successor (false, [661, 331])) (Supplier.successor (true, [147739]))),
  (24631, Witness.collision 7 (Supplier.successor (true, [147787, 36947, 3079])) (Supplier.successor (false, [661, 331, 83]))),
  (24659, Witness.square 7 (true, [197273])),
  (24671, Witness.collision 17 (Supplier.successor (true, [197369])) (Supplier.successor (false, [67])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk95Checked : validChunk E1052SupplierPrimes.check chunk95 = true := by decide +kernel

private def chunk96 : List Row := [
  (24677, Witness.square 7 (true, [444187, 293])),
  (24683, Witness.collision 11 (Supplier.successor (true, [592393, 26927])) (Supplier.successor (true, [592393]))),
  (24691, Witness.collision 7 (Supplier.successor (true, [148147, 13])) (Supplier.successor (true, [148147]))),
  (24749, Witness.square 5 (true, [49499])),
  (24781, Witness.collision 67 (Supplier.successor (true, [2973721, 10853])) Supplier.threeSeed),
  (24877, Witness.square 5 (true, [597049]))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk96Checked : validChunk E1052SupplierPrimes.check chunk96 = true := by decide +kernel

private def chunk97 : List Row := [
  (24907, Witness.square 23 (true, [597769])),
  (24971, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [149827]))),
  (25013, Witness.collision 17 (Supplier.successor (true, [800417, 133403, 11117])) (Supplier.successor (false, [67]))),
  (25073, Witness.square 5 (true, [50147, 199])),
  (25121, Witness.square 13 (true, [2260891, 18233, 1013])),
  (25127, Witness.collision 7 (Supplier.successor (true, [351779, 41])) (Supplier.successor (true, [351779, 13])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk97Checked : validChunk E1052SupplierPrimes.check chunk97 = true := by decide +kernel

private def chunk98 : List Row := [
  (25147, Witness.collision 67 (Supplier.successor (true, [150883])) Supplier.threeSeed),
  (25229, Witness.square 29 (true, [50459])),
  (25237, Witness.square 11 (true, [6460673])),
  (25247, Witness.collision 11 (Supplier.successor (true, [151483, 37871, 263])) (Supplier.successor (true, [353459, 43]))),
  (25307, Witness.collision 5 (Supplier.successor (true, [2783771, 1459, 73, 37, 19])) (Supplier.successor (true, [2783771, 1459]))),
  (25367, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [152203, 13])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk98Checked : validChunk E1052SupplierPrimes.check chunk98 = true := by decide +kernel

private def chunk99 : List Row := [
  (25457, Witness.collision 7 (Supplier.successor (true, [203657, 13])) (Supplier.successor (true, [203657]))),
  (25471, Witness.square 5 (true, [3464057, 499])),
  (25523, Witness.square 5 (true, [4492049])),
  (25537, Witness.collision 7 (Supplier.successor (true, [255371, 1637])) (Supplier.successor (true, [255371, 13]))),
  (25561, Witness.square 5 (true, [460099])),
  (25577, Witness.square 5 (true, [613849]))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk99Checked : validChunk E1052SupplierPrimes.check chunk99 = true := by decide +kernel

private def chunk100 : List Row := [
  (25583, Witness.square 5 (true, [153499])),
  (25601, Witness.collision 17 (Supplier.successor (true, [51203])) (Supplier.successor (false, [67]))),
  (25673, Witness.collision 7 (Supplier.successor (true, [51347, 389, 13])) (Supplier.successor (false, [661, 331, 83]))),
  (25679, Witness.square 5 (true, [975803, 349])),
  (25717, Witness.square 7 (true, [411473, 97])),
  (25747, Witness.collision 17 (Supplier.successor (true, [4274003])) (Supplier.successor (false, [67])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk100Checked : validChunk E1052SupplierPrimes.check chunk100 = true := by decide +kernel

private def chunk101 : List Row := [
  (25763, Witness.collision 5 (Supplier.successor (true, [154579, 59])) (Supplier.successor (true, [154579]))),
  (25793, Witness.collision 5 (Supplier.successor (true, [619033, 29])) (Supplier.successor (true, [670619]))),
  (25841, Witness.collision 5 (Supplier.successor (true, [51683, 73, 37, 19])) (Supplier.successor (true, [51683, 59]))),
  (25867, Witness.square 11 (true, [155203, 241])),
  (25913, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [51827]))),
  (25933, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [414929, 13831])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk101Checked : validChunk E1052SupplierPrimes.check chunk101 = true := by decide +kernel

private def chunk102 : List Row := [
  (25951, Witness.collision 67 (Supplier.successor (true, [155707])) Supplier.threeSeed),
  (26017, Witness.collision 17 (Supplier.successor (true, [4162721])) (Supplier.successor (false, [67]))),
  (26029, Witness.collision 31 (Supplier.successor (true, [884987, 61])) (Supplier.successor (true, [884987]))),
  (26041, Witness.square 7 (true, [3593659])),
  (26119, Witness.collision 5 (Supplier.successor (true, [574619, 157, 79])) (Supplier.successor (true, [574619]))),
  (26141, Witness.collision 5 (Supplier.successor (true, [2509537, 173, 29])) (Supplier.successor (true, [2091281, 348547, 79])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk102Checked : validChunk E1052SupplierPrimes.check chunk102 = true := by decide +kernel

private def chunk103 : List Row := [
  (26177, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [1727683]))),
  (26183, Witness.collision 7 (Supplier.successor (true, [2723033, 8563, 2141])) (Supplier.successor (false, [661, 331, 83]))),
  (26189, Witness.square 7 (true, [52379, 97])),
  (26339, Witness.collision 19 (Supplier.successor (true, [790171, 37])) (Supplier.successor (true, [790171]))),
  (26347, Witness.square 7 (true, [8641817, 480101])),
  (26371, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [158227])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk103Checked : validChunk E1052SupplierPrimes.check chunk103 = true := by decide +kernel

private def chunk104 : List Row := [
  (26407, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [158443, 13]))),
  (26431, Witness.square 5 (true, [2960273, 6949])),
  (26459, Witness.square 7 (true, [370427, 30869])),
  (26501, Witness.collision 83 (Supplier.successor (false, [661, 331])) (Supplier.successor (true, [6413243]))),
  (26539, Witness.collision 5 (Supplier.successor (true, [583859, 37, 19])) (Supplier.successor (true, [583859]))),
  (26573, Witness.collision 7 (Supplier.successor (true, [53147, 103, 13])) (Supplier.successor (false, [661, 331, 83])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk104Checked : validChunk E1052SupplierPrimes.check chunk104 = true := by decide +kernel

private def chunk105 : List Row := [
  (26633, Witness.square 5 (true, [8149699])),
  (26641, Witness.square 149 (true, [266411])),
  (26683, Witness.collision 17 (Supplier.successor (true, [5710163])) (Supplier.successor (false, [67]))),
  (26699, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [640777, 320389]))),
  (26713, Witness.collision 7 (Supplier.successor (true, [1121947, 280487, 13])) (Supplier.successor (false, [661, 331, 83]))),
  (26723, Witness.collision 17 (Supplier.successor (true, [374123, 31177])) (Supplier.successor (false, [67])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk105Checked : validChunk E1052SupplierPrimes.check chunk105 = true := by decide +kernel

private def chunk106 : List Row := [
  (26729, Witness.collision 5 (Supplier.successor (true, [213833, 227, 19])) (Supplier.successor (true, [213833, 157, 79]))),
  (26737, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [3850129, 385013]))),
  (26783, Witness.collision 7 (Supplier.successor (true, [2946131, 433])) (Supplier.successor (true, [2946131]))),
  (26801, Witness.square 5 (true, [1500857, 199])),
  (26821, Witness.collision 13 (Supplier.successor (true, [429137, 883])) (Supplier.successor (true, [268211, 103]))),
  (26849, Witness.square 5 (true, [53699]))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk106Checked : validChunk E1052SupplierPrimes.check chunk106 = true := by decide +kernel

private def chunk107 : List Row := [
  (26861, Witness.square 5 (true, [1933993, 966997, 483499])),
  (26893, Witness.collision 5 (Supplier.successor (true, [1774939, 88747, 2017, 1009])) (Supplier.successor (true, [1774939]))),
  (26903, Witness.square 13 (true, [7317617, 337])),
  (26927, Witness.collision 7 (Supplier.successor (true, [215417, 223])) (Supplier.successor (true, [215417]))),
  (26947, Witness.collision 17 (Supplier.successor (true, [431153])) (Supplier.successor (false, [67]))),
  (26993, Witness.collision 7 (Supplier.successor (true, [53987, 409, 41])) (Supplier.successor (false, [661, 331, 83])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk107Checked : validChunk E1052SupplierPrimes.check chunk107 = true := by decide +kernel

private def chunk108 : List Row := [
  (27017, Witness.square 7 (true, [486307, 121577, 881])),
  (27077, Witness.collision 5 (Supplier.successor (true, [216617, 457, 229])) (Supplier.successor (true, [216617, 79]))),
  (27107, Witness.square 5 (true, [379499])),
  (27143, Witness.collision 17 (Supplier.successor (true, [162859])) (Supplier.successor (false, [67]))),
  (27197, Witness.collision 7 (Supplier.successor (true, [217577, 36263, 1511])) (Supplier.successor (false, [661, 331, 83]))),
  (27241, Witness.collision 5 (Supplier.successor (true, [8499193, 19])) (Supplier.successor (true, [2397209])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk108Checked : validChunk E1052SupplierPrimes.check chunk108 = true := by decide +kernel

private def chunk109 : List Row := [
  (27259, Witness.collision 19 (Supplier.successor (true, [5015657, 43997, 7333])) (Supplier.successor (true, [5015657]))),
  (27281, Witness.collision 11 (Supplier.successor (true, [491059, 571])) (Supplier.successor (true, [491059, 43]))),
  (27361, Witness.collision 5 (Supplier.successor (true, [1586939])) (Supplier.successor (true, [1313329]))),
  (27427, Witness.collision 11 (Supplier.successor (true, [438833, 109])) (Supplier.successor (true, [438833]))),
  (27527, Witness.square 17 (true, [220217])),
  (27581, Witness.square 11 (true, [55163, 4597]))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk109Checked : validChunk E1052SupplierPrimes.check chunk109 = true := by decide +kernel

private def chunk110 : List Row := [
  (27691, Witness.collision 19 (Supplier.successor (true, [166147, 73, 37])) (Supplier.successor (true, [166147, 569]))),
  (27739, Witness.collision 17 (Supplier.successor (true, [4826587, 101])) (Supplier.successor (false, [67]))),
  (27749, Witness.square 7 (true, [499483, 193, 97])),
  (27763, Witness.collision 17 (Supplier.successor (true, [444209])) (Supplier.successor (false, [67]))),
  (27767, Witness.square 29 (true, [3332041])),
  (27773, Witness.square 7 (true, [55547, 1543, 193, 97]))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk110Checked : validChunk E1052SupplierPrimes.check chunk110 = true := by decide +kernel

private def chunk111 : List Row := [
  (27779, Witness.square 5 (true, [666697, 333349])),
  (27809, Witness.collision 7 (Supplier.successor (true, [55619, 103, 13])) (Supplier.successor (false, [661, 331, 83]))),
  (27893, Witness.square 5 (true, [55787, 4649])),
  (27947, Witness.collision 7 (Supplier.successor (true, [223577, 12421, 6211, 1553])) (Supplier.successor (false, [661, 331, 83]))),
  (27983, Witness.square 5 (true, [167899])),
  (28001, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [56003, 13])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk111Checked : validChunk E1052SupplierPrimes.check chunk111 = true := by decide +kernel

private def chunk112 : List Row := [
  (28031, Witness.collision 7 (Supplier.successor (true, [5101643, 311, 13])) (Supplier.successor (false, [661, 331, 83]))),
  (28057, Witness.collision 11 (Supplier.successor (true, [505027, 126257, 1913])) (Supplier.successor (true, [505027, 126257]))),
  (28087, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [1348177, 13]))),
  (28181, Witness.collision 5 (Supplier.successor (true, [5241667, 1310417, 8089, 809])) (Supplier.successor (true, [5241667, 1310417, 8089]))),
  (28201, Witness.collision 11 (Supplier.successor (true, [4512161, 17489])) (Supplier.successor (true, [4512161, 43]))),
  (28403, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [681673])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk112Checked : validChunk E1052SupplierPrimes.check chunk112 = true := by decide +kernel

private def chunk113 : List Row := [
  (28411, Witness.square 13 (true, [4261651, 4051, 1013])),
  (28573, Witness.square 13 (true, [3200177, 533363])),
  (28597, Witness.collision 5 (Supplier.successor (true, [514747, 19])) (Supplier.successor (true, [4403939]))),
  (28753, Witness.collision 17 (Supplier.successor (true, [9258467, 101])) (Supplier.successor (false, [67]))),
  (28793, Witness.square 5 (true, [57587, 4799])),
  (28813, Witness.collision 5 (Supplier.successor (true, [3918569, 130619])) (Supplier.successor (true, [3918569])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk113Checked : validChunk E1052SupplierPrimes.check chunk113 = true := by decide +kernel

private def chunk114 : List Row := [
  (28837, Witness.collision 5 (Supplier.successor (true, [980459, 419])) (Supplier.successor (true, [980459]))),
  (28927, Witness.collision 5 (Supplier.successor (true, [2719139, 45319])) (Supplier.successor (true, [2719139]))),
  (28949, Witness.square 5 (true, [57899])),
  (28961, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [57923, 1609]))),
  (29021, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [58043]))),
  (29063, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [406883, 41])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk114Checked : validChunk E1052SupplierPrimes.check chunk114 = true := by decide +kernel

private def chunk115 : List Row := [
  (29077, Witness.collision 7 (Supplier.successor (true, [1163081, 193847, 41])) (Supplier.successor (false, [661, 331, 83]))),
  (29207, Witness.collision 7 (Supplier.successor (true, [5841401, 6047])) (Supplier.successor (true, [5841401]))),
  (29209, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [1168361, 13]))),
  (29339, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [410747, 13]))),
  (29363, Witness.collision 5 (Supplier.successor (true, [6577313, 1096219])) (Supplier.successor (true, [411083, 19]))),
  (29437, Witness.collision 17 (Supplier.successor (true, [1177481, 196247])) (Supplier.successor (false, [67])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk115Checked : validChunk E1052SupplierPrimes.check chunk115 = true := by decide +kernel

private def chunk116 : List Row := [
  (29453, Witness.collision 17 (Supplier.successor (true, [5890601])) (Supplier.successor (false, [67]))),
  (29483, Witness.square 5 (true, [176899])),
  (29629, Witness.collision 17 (Supplier.successor (true, [2429579, 40493])) (Supplier.successor (false, [67]))),
  (29641, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [2608409]))),
  (29663, Witness.collision 5 (Supplier.successor (true, [177979, 809])) (Supplier.successor (true, [177979]))),
  (29789, Witness.collision 83 (Supplier.successor (false, [661, 331])) (Supplier.successor (true, [3098057])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk116Checked : validChunk E1052SupplierPrimes.check chunk116 = true := by decide +kernel

private def chunk117 : List Row := [
  (29819, Witness.collision 17 (Supplier.successor (true, [954209])) (Supplier.successor (false, [67]))),
  (29837, Witness.square 5 (true, [1432177, 65099])),
  (29867, Witness.collision 5 (Supplier.successor (true, [5196859, 1319])) (Supplier.successor (true, [5196859]))),
  (29873, Witness.collision 17 (Supplier.successor (true, [1254667])) (Supplier.successor (false, [67]))),
  (29917, Witness.collision 7 (Supplier.successor (true, [299171, 233, 13])) (Supplier.successor (false, [661, 331, 83]))),
  (29959, Witness.collision 67 (Supplier.successor (true, [1198361])) Supplier.threeSeed)]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk117Checked : validChunk E1052SupplierPrimes.check chunk117 = true := by decide +kernel

private def chunk118 : List Row := [
  (29983, Witness.collision 7 (Supplier.successor (true, [4317553, 103, 13])) (Supplier.successor (false, [661, 331, 83]))),
  (29989, Witness.collision 67 (Supplier.successor (true, [299891])) Supplier.threeSeed),
  (30011, Witness.collision 5 (Supplier.successor (true, [240089, 151, 19])) (Supplier.successor (true, [240089]))),
  (30013, Witness.square 5 (true, [1980859, 14149])),
  (30047, Witness.square 5 (true, [721129, 1949])),
  (30059, Witness.collision 5 (Supplier.successor (true, [1142243, 31729, 19])) (Supplier.successor (true, [1142243, 31729])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk118Checked : validChunk E1052SupplierPrimes.check chunk118 = true := by decide +kernel

private def chunk119 : List Row := [
  (30109, Witness.square 5 (true, [2167849])),
  (30187, Witness.collision 17 (Supplier.successor (true, [181123, 45281, 7547])) (Supplier.successor (false, [67]))),
  (30197, Witness.square 7 (true, [8757131, 729761, 11057, 97])),
  (30211, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [2114771, 433]))),
  (30241, Witness.collision 5 (Supplier.successor (true, [302411, 79])) (Supplier.successor (true, [302411, 29]))),
  (30269, Witness.collision 5 (Supplier.successor (true, [60539, 1009])) (Supplier.successor (true, [60539])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk119Checked : validChunk E1052SupplierPrimes.check chunk119 = true := by decide +kernel

private def chunk120 : List Row := [
  (30323, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [909691]))),
  (30341, Witness.collision 5 (Supplier.successor (true, [242729, 29])) (Supplier.successor (true, [242729]))),
  (30389, Witness.square 13 (true, [60779, 1013])),
  (30427, Witness.collision 17 (Supplier.successor (true, [2129891, 7717])) (Supplier.successor (false, [67]))),
  (30431, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [182587]))),
  (30449, Witness.square 5 (true, [60899]))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk120Checked : validChunk E1052SupplierPrimes.check chunk120 = true := by decide +kernel

private def chunk121 : List Row := [
  (30467, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [182803, 1987]))),
  (30491, Witness.collision 5 (Supplier.successor (true, [1463569, 19])) (Supplier.successor (true, [1463569]))),
  (30497, Witness.square 11 (true, [1463857])),
  (30539, Witness.square 7 (true, [244313])),
  (30677, Witness.square 5 (true, [736249])),
  (30689, Witness.square 17 (true, [1288939]))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk121Checked : validChunk E1052SupplierPrimes.check chunk121 = true := by decide +kernel

private def chunk122 : List Row := [
  (30697, Witness.collision 17 (Supplier.successor (true, [2946913, 6491, 541, 271])) (Supplier.successor (false, [67]))),
  (30757, Witness.collision 7 (Supplier.successor (true, [492113, 11717])) (Supplier.successor (true, [492113]))),
  (30773, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [61547, 223]))),
  (30841, Witness.collision 17 (Supplier.successor (true, [7710251, 58411])) (Supplier.successor (false, [67]))),
  (30851, Witness.collision 5 (Supplier.successor (true, [2406379, 120319])) (Supplier.successor (true, [2406379]))),
  (30853, Witness.collision 5 (Supplier.successor (true, [3270419, 18169])) (Supplier.successor (true, [3270419])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk122Checked : validChunk E1052SupplierPrimes.check chunk122 = true := by decide +kernel

private def chunk123 : List Row := [
  (30911, Witness.square 5 (true, [185467, 199])),
  (30971, Witness.collision 17 (Supplier.successor (true, [2477681])) (Supplier.successor (false, [67]))),
  (30977, Witness.collision 17 (Supplier.successor (true, [2787931])) (Supplier.successor (false, [67]))),
  (31019, Witness.collision 7 (Supplier.successor (true, [434267, 4021, 2011, 503])) (Supplier.successor (false, [661, 331, 83]))),
  (31051, Witness.collision 17 (Supplier.successor (true, [496817, 3943])) (Supplier.successor (false, [67]))),
  (31063, Witness.collision 5 (Supplier.successor (true, [186379, 9319])) (Supplier.successor (true, [186379])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk123Checked : validChunk E1052SupplierPrimes.check chunk123 = true := by decide +kernel

private def chunk124 : List Row := [
  (31081, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [10008083, 834007]))),
  (31121, Witness.collision 5 (Supplier.successor (true, [560179, 37, 19])) (Supplier.successor (true, [560179]))),
  (31139, Witness.collision 17 (Supplier.successor (true, [435947])) (Supplier.successor (false, [67]))),
  (31181, Witness.square 5 (true, [249449])),
  (31223, Witness.collision 17 (Supplier.successor (true, [187339])) (Supplier.successor (false, [67]))),
  (31237, Witness.collision 7 (Supplier.successor (true, [4498129, 13])) (Supplier.successor (true, [4498129])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk124Checked : validChunk E1052SupplierPrimes.check chunk124 = true := by decide +kernel

private def chunk125 : List Row := [
  (31253, Witness.collision 5 (Supplier.successor (true, [62507, 5209, 521, 29])) (Supplier.successor (true, [62507, 5209]))),
  (31277, Witness.square 7 (true, [813203])),
  (31327, Witness.square 7 (true, [187963])),
  (31333, Witness.square 5 (true, [8585243, 79493, 13249])),
  (31379, Witness.collision 67 (Supplier.successor (true, [6213043])) Supplier.threeSeed),
  (31393, Witness.collision 17 (Supplier.successor (true, [1255721])) (Supplier.successor (false, [67])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk125Checked : validChunk E1052SupplierPrimes.check chunk125 = true := by decide +kernel

private def chunk126 : List Row := [
  (31469, Witness.square 5 (true, [62939, 1049])),
  (31477, Witness.square 5 (true, [6799033, 199])),
  (31567, Witness.collision 7 (Supplier.successor (true, [1452083, 121007, 2521, 13])) (Supplier.successor (false, [661, 331, 83]))),
  (31649, Witness.square 5 (true, [63299])),
  (31687, Witness.collision 17 (Supplier.successor (true, [2218091])) (Supplier.successor (false, [67]))),
  (31721, Witness.collision 17 (Supplier.successor (true, [63443])) (Supplier.successor (false, [67])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk126Checked : validChunk E1052SupplierPrimes.check chunk126 = true := by decide +kernel

private def chunk127 : List Row := [
  (31723, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [190339, 307]))),
  (31769, Witness.collision 7 (Supplier.successor (true, [1588451, 132371, 3677, 613, 307])) (Supplier.successor (false, [661, 331, 83]))),
  (31793, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [63587]))),
  (31817, Witness.collision 5 (Supplier.successor (true, [5917963, 1559])) (Supplier.successor (true, [3627139]))),
  (31883, Witness.square 5 (true, [191299])),
  (31963, Witness.collision 7 (Supplier.successor (true, [511409, 17047, 2131, 13])) (Supplier.successor (false, [661, 331, 83])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk127Checked : validChunk E1052SupplierPrimes.check chunk127 = true := by decide +kernel

private def chunk128 : List Row := [
  (31991, Witness.collision 19 (Supplier.successor (true, [3838921, 1919461, 73, 37])) (Supplier.successor (true, [3838921, 1919461, 13147]))),
  (32009, Witness.square 7 (true, [64019, 97])),
  (32189, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [772537, 13]))),
  (32191, Witness.square 5 (true, [3798539, 449])),
  (32203, Witness.square 5 (true, [5345699])),
  (32303, Witness.collision 17 (Supplier.successor (true, [775273, 883])) (Supplier.successor (false, [67])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk128Checked : validChunk E1052SupplierPrimes.check chunk128 = true := by decide +kernel

private def chunk129 : List Row := [
  (32323, Witness.collision 7 (Supplier.successor (true, [193939, 9697, 13])) (Supplier.successor (false, [661, 331, 83]))),
  (32341, Witness.square 5 (true, [517457, 86243, 7187, 599])),
  (32363, Witness.square 11 (true, [11327051])),
  (32381, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [64763]))),
  (32401, Witness.collision 83 (Supplier.successor (false, [661, 331])) (Supplier.successor (true, [518417]))),
  (32411, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [3111457])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk129Checked : validChunk E1052SupplierPrimes.check chunk129 = true := by decide +kernel

private def chunk130 : List Row := [
  (32443, Witness.collision 17 (Supplier.successor (true, [778633])) (Supplier.successor (false, [67]))),
  (32479, Witness.square 5 (true, [1753867, 438467, 599])),
  (32497, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [9099161, 167]))),
  (32561, Witness.collision 67 (Supplier.successor (true, [65123])) Supplier.threeSeed),
  (32569, Witness.collision 83 (Supplier.successor (false, [661, 331])) (Supplier.successor (true, [325691]))),
  (32621, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [1043873, 13])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk130Checked : validChunk E1052SupplierPrimes.check chunk130 = true := by decide +kernel

private def chunk131 : List Row := [
  (32633, Witness.square 7 (true, [65267])),
  (32693, Witness.collision 5 (Supplier.successor (true, [7061689, 30703, 19])) (Supplier.successor (true, [7061689]))),
  (32779, Witness.collision 17 (Supplier.successor (true, [721139])) (Supplier.successor (false, [67]))),
  (32789, Witness.collision 5 (Supplier.successor (true, [262313, 19])) (Supplier.successor (true, [65579]))),
  (32801, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [1377643, 1217]))),
  (32843, Witness.square 7 (true, [985291]))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk131Checked : validChunk E1052SupplierPrimes.check chunk131 = true := by decide +kernel

private def chunk132 : List Row := [
  (32917, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [11060113, 13]))),
  (32933, Witness.collision 11 (Supplier.successor (true, [2963971])) (Supplier.successor (true, [65867]))),
  (32941, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [527057]))),
  (33037, Witness.collision 13 (Supplier.successor (true, [10902211, 2725553])) (Supplier.successor (true, [594667, 148667]))),
  (33053, Witness.collision 5 (Supplier.successor (true, [1850969, 79])) (Supplier.successor (true, [1850969]))),
  (33083, Witness.collision 17 (Supplier.successor (true, [1058657])) (Supplier.successor (false, [67])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk132Checked : validChunk E1052SupplierPrimes.check chunk132 = true := by decide +kernel

private def chunk133 : List Row := [
  (33223, Witness.square 5 (true, [1528259, 25471, 199])),
  (33247, Witness.collision 7 (Supplier.successor (true, [199483, 49871, 1039, 13])) (Supplier.successor (false, [661, 331, 83]))),
  (33289, Witness.square 5 (true, [798937, 149])),
  (33317, Witness.collision 7 (Supplier.successor (true, [799609, 11423])) (Supplier.successor (true, [799609]))),
  (33329, Witness.collision 7 (Supplier.successor (true, [266633, 14813, 823, 103, 13])) (Supplier.successor (false, [661, 331, 83]))),
  (33331, Witness.collision 5 (Supplier.successor (true, [10932569, 409])) (Supplier.successor (true, [10932569])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk133Checked : validChunk E1052SupplierPrimes.check chunk133 = true := by decide +kernel

private def chunk134 : List Row := [
  (33347, Witness.collision 17 (Supplier.successor (true, [8270057])) (Supplier.successor (false, [67]))),
  (33349, Witness.square 7 (true, [333491, 27791, 193, 97])),
  (33409, Witness.collision 5 (Supplier.successor (true, [3741809, 37, 19])) (Supplier.successor (true, [3741809]))),
  (33461, Witness.square 13 (true, [66923])),
  (33521, Witness.collision 19 (Supplier.successor (true, [67043, 151])) (Supplier.successor (true, [67043, 37]))),
  (33529, Witness.collision 5 (Supplier.successor (true, [1408219, 37, 19])) (Supplier.successor (true, [1408219])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk134Checked : validChunk E1052SupplierPrimes.check chunk134 = true := by decide +kernel

private def chunk135 : List Row := [
  (33533, Witness.collision 7 (Supplier.successor (true, [5097017, 6689, 223])) (Supplier.successor (false, [661, 331, 83]))),
  (33569, Witness.collision 17 (Supplier.successor (true, [67139, 373])) (Supplier.successor (false, [67]))),
  (33577, Witness.collision 7 (Supplier.successor (true, [335771, 3109, 311, 13])) (Supplier.successor (false, [661, 331, 83]))),
  (33581, Witness.collision 7 (Supplier.successor (true, [9134033, 13])) (Supplier.successor (true, [9134033]))),
  (33587, Witness.square 5 (true, [1813699])),
  (33617, Witness.collision 67 (Supplier.successor (true, [268937])) Supplier.threeSeed)]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk135Checked : validChunk E1052SupplierPrimes.check chunk135 = true := by decide +kernel

private def chunk136 : List Row := [
  (33713, Witness.collision 7 (Supplier.successor (true, [67427, 1873, 937])) (Supplier.successor (false, [661, 331, 83]))),
  (33749, Witness.square 5 (true, [67499])),
  (33751, Witness.collision 83 (Supplier.successor (false, [661, 331])) (Supplier.successor (true, [2430073]))),
  (33773, Witness.collision 7 (Supplier.successor (true, [67547, 433])) (Supplier.successor (true, [67547, 13]))),
  (33791, Witness.collision 7 (Supplier.successor (true, [202747, 13])) (Supplier.successor (true, [202747]))),
  (33809, Witness.square 7 (true, [67619]))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk136Checked : validChunk E1052SupplierPrimes.check chunk136 = true := by decide +kernel

private def chunk137 : List Row := [
  (33811, Witness.collision 7 (Supplier.successor (true, [1352441, 13])) (Supplier.successor (true, [1352441]))),
  (33827, Witness.collision 5 (Supplier.successor (true, [473579, 877, 439])) (Supplier.successor (true, [473579]))),
  (33829, Witness.collision 17 (Supplier.successor (true, [1150187, 101])) (Supplier.successor (false, [67]))),
  (33889, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [1626673]))),
  (33923, Witness.collision 17 (Supplier.successor (true, [2442457])) (Supplier.successor (false, [67]))),
  (33941, Witness.collision 7 (Supplier.successor (true, [67883, 5657, 41])) (Supplier.successor (false, [661, 331, 83])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk137Checked : validChunk E1052SupplierPrimes.check chunk137 = true := by decide +kernel

private def chunk138 : List Row := [
  (34019, Witness.square 13 (true, [1632913, 5407])),
  (34127, Witness.square 11 (true, [1638097])),
  (34147, Witness.collision 7 (Supplier.successor (true, [3278113, 41])) (Supplier.successor (true, [3278113]))),
  (34157, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [9085763, 41]))),
  (34211, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [205267]))),
  (34267, Witness.square 7 (true, [205603]))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk138Checked : validChunk E1052SupplierPrimes.check chunk138 = true := by decide +kernel

private def chunk139 : List Row := [
  (34273, Witness.collision 31 (Supplier.successor (true, [822553, 13267])) (Supplier.successor (true, [822553]))),
  (34303, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [1852363, 167]))),
  (34327, Witness.collision 11 (Supplier.successor (true, [9268291])) (Supplier.successor (true, [205963]))),
  (34351, Witness.collision 7 (Supplier.successor (true, [8793857, 1465643, 3301, 13])) (Supplier.successor (false, [661, 331, 83]))),
  (34487, Witness.square 17 (true, [206923])),
  (34499, Witness.collision 67 (Supplier.successor (true, [2690923, 21701, 3617])) Supplier.threeSeed)]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk139Checked : validChunk E1052SupplierPrimes.check chunk139 = true := by decide +kernel

private def chunk140 : List Row := [
  (34537, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [1174259, 19571]))),
  (34543, Witness.square 5 (true, [1036291, 449])),
  (34549, Witness.collision 7 (Supplier.successor (true, [621883, 1453, 727])) (Supplier.successor (false, [661, 331, 83]))),
  (34583, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [829993, 1217]))),
  (34591, Witness.square 31 (true, [553457, 92243, 7687])),
  (34603, Witness.collision 7 (Supplier.successor (true, [207619, 1483])) (Supplier.successor (true, [207619])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk140Checked : validChunk E1052SupplierPrimes.check chunk140 = true := by decide +kernel

private def chunk141 : List Row := [
  (34667, Witness.collision 7 (Supplier.successor (true, [2704027, 676007, 41])) (Supplier.successor (false, [661, 331, 83]))),
  (34673, Witness.square 11 (true, [1733651, 48157])),
  (34679, Witness.collision 7 (Supplier.successor (true, [2704963, 676241])) (Supplier.successor (true, [1872667]))),
  (34739, Witness.square 13 (true, [833737, 337])),
  (34757, Witness.collision 5 (Supplier.successor (true, [625627, 683, 19])) (Supplier.successor (true, [625627, 229]))),
  (34759, Witness.square 11 (true, [6395657, 241]))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk141Checked : validChunk E1052SupplierPrimes.check chunk141 = true := by decide +kernel

private def chunk142 : List Row := [
  (34807, Witness.square 7 (true, [1601123])),
  (34843, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [6620171, 13]))),
  (34871, Witness.collision 17 (Supplier.successor (true, [209227, 2753])) (Supplier.successor (false, [67]))),
  (34897, Witness.collision 17 (Supplier.successor (true, [9212809])) (Supplier.successor (false, [67]))),
  (34913, Witness.square 23 (true, [69827])),
  (34949, Witness.square 5 (true, [69899]))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk142Checked : validChunk E1052SupplierPrimes.check chunk142 = true := by decide +kernel

private def chunk143 : List Row := [
  (34981, Witness.collision 17 (Supplier.successor (true, [2868443])) (Supplier.successor (false, [67]))),
  (35023, Witness.collision 5 (Supplier.successor (true, [210139, 19])) (Supplier.successor (true, [210139]))),
  (35051, Witness.collision 5 (Supplier.successor (true, [280409, 719])) (Supplier.successor (true, [280409]))),
  (35059, Witness.square 7 (true, [2243777, 373963, 93491])),
  (35069, Witness.collision 7 (Supplier.successor (true, [70139, 167])) (Supplier.successor (true, [70139]))),
  (35081, Witness.square 5 (true, [70163, 1949]))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk143Checked : validChunk E1052SupplierPrimes.check chunk143 = true := by decide +kernel

private def chunk144 : List Row := [
  (35117, Witness.collision 67 (Supplier.successor (true, [1755851, 20903])) Supplier.threeSeed),
  (35159, Witness.square 11 (true, [492227])),
  (35201, Witness.square 5 (true, [281609, 149])),
  (35327, Witness.collision 17 (Supplier.successor (true, [282617, 2243])) (Supplier.successor (false, [67]))),
  (35407, Witness.collision 23 (Supplier.successor (true, [9064193, 11027, 919])) (Supplier.successor (true, [9064193, 137]))),
  (35461, Witness.collision 5 (Supplier.successor (true, [567377, 79])) (Supplier.successor (true, [567377, 19])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk144Checked : validChunk E1052SupplierPrimes.check chunk144 = true := by decide +kernel

private def chunk145 : List Row := [
  (35527, Witness.square 5 (true, [8455427, 8699])),
  (35533, Witness.square 13 (true, [355331, 29611, 673, 337])),
  (35573, Witness.square 7 (true, [71147])),
  (35591, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [284729, 9491]))),
  (35671, Witness.square 7 (true, [1070131, 38219])),
  (35729, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [1786451, 41])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk145Checked : validChunk E1052SupplierPrimes.check chunk145 = true := by decide +kernel

private def chunk146 : List Row := [
  (35731, Witness.square 109 (true, [9647371])),
  (35797, Witness.collision 5 (Supplier.successor (true, [3436513, 29123, 809])) (Supplier.successor (true, [3436513, 59]))),
  (35809, Witness.collision 7 (Supplier.successor (true, [644563, 161141, 251])) (Supplier.successor (false, [661, 331, 83]))),
  (35831, Witness.collision 5 (Supplier.successor (true, [214987, 757, 379, 19])) (Supplier.successor (true, [214987, 757, 379]))),
  (35863, Witness.collision 5 (Supplier.successor (true, [215179, 29])) (Supplier.successor (true, [215179]))),
  (35897, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [4953787])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk146Checked : validChunk E1052SupplierPrimes.check chunk146 = true := by decide +kernel

private def chunk147 : List Row := [
  (35993, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [71987]))),
  (36017, Witness.collision 17 (Supplier.successor (true, [6338993])) (Supplier.successor (false, [67]))),
  (36109, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [4333081, 13]))),
  (36151, Witness.collision 7 (Supplier.successor (true, [9254657, 1231])) (Supplier.successor (true, [9254657]))),
  (36229, Witness.collision 19 (Supplier.successor (true, [362291, 227])) (Supplier.successor (true, [362291]))),
  (36251, Witness.square 7 (true, [4350121]))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk147Checked : validChunk E1052SupplierPrimes.check chunk147 = true := by decide +kernel

private def chunk148 : List Row := [
  (36263, Witness.collision 11 (Supplier.successor (true, [217579, 43])) (Supplier.successor (true, [217579]))),
  (36307, Witness.collision 7 (Supplier.successor (true, [1452281, 433])) (Supplier.successor (true, [1452281, 13]))),
  (36341, Witness.collision 5 (Supplier.successor (true, [2616553, 229])) (Supplier.successor (true, [2616553, 29]))),
  (36353, Witness.collision 83 (Supplier.successor (false, [661, 331])) (Supplier.successor (true, [72707]))),
  (36373, Witness.collision 5 (Supplier.successor (true, [4946729])) (Supplier.successor (true, [3855539]))),
  (36451, Witness.collision 11 (Supplier.successor (true, [1093531, 857])) (Supplier.successor (true, [1093531])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk148Checked : validChunk E1052SupplierPrimes.check chunk148 = true := by decide +kernel

private def chunk149 : List Row := [
  (36469, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [1750513, 307]))),
  (36541, Witness.collision 7 (Supplier.successor (true, [1461641, 13])) (Supplier.successor (true, [1461641]))),
  (36587, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [2853787]))),
  (36599, Witness.collision 17 (Supplier.successor (true, [878377, 1019])) (Supplier.successor (false, [67]))),
  (36607, Witness.collision 5 (Supplier.successor (true, [6369619, 227, 19])) (Supplier.successor (true, [6369619]))),
  (36629, Witness.collision 5 (Supplier.successor (true, [73259, 37, 19])) (Supplier.successor (true, [73259])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk149Checked : validChunk E1052SupplierPrimes.check chunk149 = true := by decide +kernel

private def chunk150 : List Row := [
  (36637, Witness.collision 17 (Supplier.successor (true, [10917827, 1087])) (Supplier.successor (false, [67]))),
  (36683, Witness.collision 5 (Supplier.successor (true, [4915523, 11071, 173, 29])) (Supplier.successor (true, [4915523, 37, 19]))),
  (36691, Witness.square 7 (true, [220147, 1171, 293])),
  (36791, Witness.collision 29 (Supplier.successor (true, [220747, 173])) (Supplier.successor (true, [220747]))),
  (36809, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [8245217, 769]))),
  (36821, Witness.square 19 (true, [73643]))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk150Checked : validChunk E1052SupplierPrimes.check chunk150 = true := by decide +kernel

private def chunk151 : List Row := [
  (36877, Witness.collision 17 (Supplier.successor (true, [5310289])) (Supplier.successor (false, [67]))),
  (36899, Witness.square 5 (true, [516587, 43049])),
  (36929, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [73859, 1231]))),
  (36931, Witness.square 5 (true, [221587, 1787, 149])),
  (36943, Witness.collision 17 (Supplier.successor (true, [221659, 11083])) (Supplier.successor (false, [67]))),
  (37013, Witness.square 5 (true, [74027, 199]))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk151Checked : validChunk E1052SupplierPrimes.check chunk151 = true := by decide +kernel

private def chunk152 : List Row := [
  (37049, Witness.square 5 (true, [74099])),
  (37253, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [74507]))),
  (37321, Witness.collision 5 (Supplier.successor (true, [671779, 33589])) (Supplier.successor (true, [671779]))),
  (37423, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [898153, 449077]))),
  (37529, Witness.square 5 (true, [300233, 4549])),
  (37567, Witness.square 13 (true, [1127011, 2027]))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk152Checked : validChunk E1052SupplierPrimes.check chunk152 = true := by decide +kernel

private def chunk153 : List Row := [
  (37589, Witness.square 5 (true, [1202849])),
  (37619, Witness.collision 5 (Supplier.successor (true, [526667, 43889])) (Supplier.successor (true, [300953, 50159]))),
  (37643, Witness.collision 7 (Supplier.successor (true, [225859, 491, 41])) (Supplier.successor (false, [661, 331, 83]))),
  (37649, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [677683]))),
  (37699, Witness.square 13 (true, [5353259, 8111])),
  (37717, Witness.square 13 (true, [377171, 10477]))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk153Checked : validChunk E1052SupplierPrimes.check chunk153 = true := by decide +kernel

private def chunk154 : List Row := [
  (37747, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [226483, 41]))),
  (37783, Witness.square 7 (true, [906793])),
  (37847, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [2119433, 9547]))),
  (37853, Witness.collision 7 (Supplier.successor (true, [75707, 701, 13])) (Supplier.successor (false, [661, 331, 83]))),
  (37897, Witness.collision 661 (Supplier.successor (true, [682147, 170537])) Supplier.threeSeed),
  (38053, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [2435393, 13])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk154Checked : validChunk E1052SupplierPrimes.check chunk154 = true := by decide +kernel

private def chunk155 : List Row := [
  (38189, Witness.collision 67 (Supplier.successor (true, [76379])) Supplier.threeSeed),
  (38201, Witness.square 5 (true, [76403, 6367, 199])),
  (38239, Witness.collision 17 (Supplier.successor (true, [7571323])) (Supplier.successor (false, [67]))),
  (38273, Witness.collision 11 (Supplier.successor (true, [7348417, 47717])) (Supplier.successor (true, [7348417]))),
  (38327, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [229963]))),
  (38351, Witness.collision 17 (Supplier.successor (true, [230107, 57527])) (Supplier.successor (false, [67])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk155Checked : validChunk E1052SupplierPrimes.check chunk155 = true := by decide +kernel

private def chunk156 : List Row := [
  (38371, Witness.collision 5 (Supplier.successor (true, [2762713, 29])) (Supplier.successor (true, [2762713, 19]))),
  (38453, Witness.collision 17 (Supplier.successor (true, [76907])) (Supplier.successor (false, [67]))),
  (38557, Witness.square 7 (true, [13880521, 6940261])),
  (38561, Witness.collision 7 (Supplier.successor (true, [308489, 13])) (Supplier.successor (true, [308489]))),
  (38629, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [695323]))),
  (38669, Witness.collision 5 (Supplier.successor (true, [77339, 1289])) (Supplier.successor (true, [77339])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk156Checked : validChunk E1052SupplierPrimes.check chunk156 = true := by decide +kernel

private def chunk157 : List Row := [
  (38699, Witness.collision 11 (Supplier.successor (true, [6733627, 43])) (Supplier.successor (true, [6733627]))),
  (38707, Witness.collision 7 (Supplier.successor (true, [619313, 233, 13])) (Supplier.successor (false, [661, 331, 83]))),
  (38783, Witness.square 5 (true, [232699])),
  (38791, Witness.square 29 (true, [620657])),
  (38861, Witness.collision 17 (Supplier.successor (true, [77723])) (Supplier.successor (false, [67]))),
  (38917, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [2568523])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk157Checked : validChunk E1052SupplierPrimes.check chunk157 = true := by decide +kernel

private def chunk158 : List Row := [
  (38933, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [77867]))),
  (38953, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [389531, 13]))),
  (38959, Witness.collision 5 (Supplier.successor (true, [9350161, 52529])) (Supplier.successor (true, [9350161, 89]))),
  (39019, Witness.square 7 (true, [3043483, 760871])),
  (39089, Witness.collision 7 (Supplier.successor (true, [78179, 1303, 163, 41])) (Supplier.successor (false, [661, 331, 83]))),
  (39163, Witness.collision 5 (Supplier.successor (true, [234979, 379])) (Supplier.successor (true, [234979])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk158Checked : validChunk E1052SupplierPrimes.check chunk158 = true := by decide +kernel

private def chunk159 : List Row := [
  (39181, Witness.square 5 (true, [10108699])),
  (39209, Witness.collision 7 (Supplier.successor (true, [705763, 2417, 13])) (Supplier.successor (false, [661, 331, 83]))),
  (39227, Witness.collision 7 (Supplier.successor (true, [1176811, 13])) (Supplier.successor (true, [1176811]))),
  (39233, Witness.collision 7 (Supplier.successor (true, [78467, 503])) (Supplier.successor (true, [78467, 13]))),
  (39239, Witness.square 7 (true, [9417361, 4708681, 214031])),
  (39313, Witness.collision 5 (Supplier.successor (true, [629009, 29])) (Supplier.successor (true, [629009])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk159Checked : validChunk E1052SupplierPrimes.check chunk159 = true := by decide +kernel

private def chunk160 : List Row := [
  (39367, Witness.square 5 (true, [629873, 4999])),
  (39373, Witness.collision 5 (Supplier.successor (true, [13229329, 109])) (Supplier.successor (true, [13229329]))),
  (39409, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [4492627]))),
  (39443, Witness.square 7 (true, [236659, 11833, 97])),
  (39461, Witness.square 31 (true, [1262753])),
  (39511, Witness.square 7 (true, [237067, 97]))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk160Checked : validChunk E1052SupplierPrimes.check chunk160 = true := by decide +kernel

private def chunk161 : List Row := [
  (39521, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [79043]))),
  (39551, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [3084979, 2113]))),
  (39563, Witness.collision 83 (Supplier.successor (false, [661, 331])) (Supplier.successor (true, [237379]))),
  (39569, Witness.collision 5 (Supplier.successor (true, [79139, 1319])) (Supplier.successor (true, [79139]))),
  (39581, Witness.square 5 (true, [316649])),
  (39659, Witness.collision 7 (Supplier.successor (true, [5948851, 13])) (Supplier.successor (true, [5948851])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk161Checked : validChunk E1052SupplierPrimes.check chunk161 = true := by decide +kernel

private def chunk162 : List Row := [
  (39733, Witness.square 5 (true, [953593, 397, 199])),
  (39761, Witness.square 5 (true, [715699])),
  (39769, Witness.collision 5 (Supplier.successor (true, [715843, 9419])) (Supplier.successor (true, [715843, 19]))),
  (39791, Witness.collision 17 (Supplier.successor (true, [238747])) (Supplier.successor (false, [67]))),
  (39799, Witness.collision 7 (Supplier.successor (true, [2547137, 38593, 839])) (Supplier.successor (false, [661, 331, 83]))),
  (39839, Witness.collision 17 (Supplier.successor (true, [2868409])) (Supplier.successor (false, [67])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk162Checked : validChunk E1052SupplierPrimes.check chunk162 = true := by decide +kernel

private def chunk163 : List Row := [
  (39937, Witness.collision 5 (Supplier.successor (true, [638993, 379, 19])) (Supplier.successor (true, [638993, 379]))),
  (39953, Witness.collision 17 (Supplier.successor (true, [2237369])) (Supplier.successor (false, [67]))),
  (39989, Witness.collision 5 (Supplier.successor (true, [1679539])) (Supplier.successor (true, [79979]))),
  (40099, Witness.square 13 (true, [882179])),
  (40123, Witness.collision 7 (Supplier.successor (true, [240739, 12037, 13])) (Supplier.successor (false, [661, 331, 83]))),
  (40127, Witness.collision 17 (Supplier.successor (true, [240763, 2617])) (Supplier.successor (false, [67])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk163Checked : validChunk E1052SupplierPrimes.check chunk163 = true := by decide +kernel

private def chunk164 : List Row := [
  (40163, Witness.collision 2891737 (Supplier.successor (true, [5783473])) Supplier.twoSeed),
  (40177, Witness.collision 7 (Supplier.successor (true, [642833, 503])) (Supplier.successor (true, [401771]))),
  (40193, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [80387]))),
  (40253, Witness.collision 17 (Supplier.successor (true, [7809083, 216919])) (Supplier.successor (false, [67]))),
  (40343, Witness.square 7 (true, [242059])),
  (40429, Witness.collision 83 (Supplier.successor (true, [404291, 4813])) (Supplier.successor (false, [661, 331])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk164Checked : validChunk E1052SupplierPrimes.check chunk164 = true := by decide +kernel

private def chunk165 : List Row := [
  (40483, Witness.collision 5 (Supplier.successor (true, [2833811, 1381, 691, 173, 29])) (Supplier.successor (true, [2833811, 19]))),
  (40559, Witness.square 5 (true, [2920249])),
  (40577, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [324617]))),
  (40609, Witness.collision 17 (Supplier.successor (true, [6578659])) (Supplier.successor (false, [67]))),
  (40759, Witness.collision 67 (Supplier.successor (true, [2608577])) Supplier.threeSeed),
  (40801, Witness.square 11 (true, [408011]))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk165Checked : validChunk E1052SupplierPrimes.check chunk165 = true := by decide +kernel

private def chunk166 : List Row := [
  (40829, Witness.square 7 (true, [326633])),
  (40841, Witness.square 29 (true, [1306913])),
  (40897, Witness.collision 7 (Supplier.successor (true, [8833753, 4416877, 2208439, 13])) (Supplier.successor (false, [661, 331, 83]))),
  (40949, Witness.square 5 (true, [81899])),
  (40961, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [8847577, 1483]))),
  (41017, Witness.collision 5 (Supplier.successor (true, [656273, 109379, 1823, 19])) (Supplier.successor (true, [656273, 109379])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk166Checked : validChunk E1052SupplierPrimes.check chunk166 = true := by decide +kernel

private def chunk167 : List Row := [
  (41023, Witness.collision 5 (Supplier.successor (true, [902507, 75209, 109])) (Supplier.successor (true, [902507, 75209]))),
  (41081, Witness.collision 7 (Supplier.successor (true, [82163, 167])) (Supplier.successor (true, [82163, 41]))),
  (41149, Witness.square 5 (true, [1645961, 397, 199])),
  (41161, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [6668083, 2477]))),
  (41299, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [5864459]))),
  (41381, Witness.square 11 (true, [82763]))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk167Checked : validChunk E1052SupplierPrimes.check chunk167 = true := by decide +kernel

private def chunk168 : List Row := [
  (41387, Witness.square 5 (true, [2234899])),
  (41411, Witness.collision 17 (Supplier.successor (true, [8282201, 101])) (Supplier.successor (false, [67]))),
  (41453, Witness.collision 5 (Supplier.successor (true, [2321369, 25793, 1433, 239])) (Supplier.successor (true, [2321369]))),
  (41513, Witness.collision 7 (Supplier.successor (true, [1328417, 13])) (Supplier.successor (true, [1328417]))),
  (41593, Witness.square 5 (true, [5656649])),
  (41609, Witness.collision 5 (Supplier.successor (true, [6740659])) (Supplier.successor (true, [83219])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk168Checked : validChunk E1052SupplierPrimes.check chunk168 = true := by decide +kernel

private def chunk169 : List Row := [
  (41621, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [83243]))),
  (41627, Witness.collision 5 (Supplier.successor (true, [4329209, 144307, 839])) (Supplier.successor (true, [4329209]))),
  (41669, Witness.collision 5 (Supplier.successor (true, [83339, 463, 29])) (Supplier.successor (true, [83339]))),
  (41681, Witness.square 5 (true, [333449])),
  (41687, Witness.collision 7 (Supplier.successor (true, [333497, 163, 41])) (Supplier.successor (false, [661, 331, 83]))),
  (41719, Witness.square 5 (true, [1251571, 44699]))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk169Checked : validChunk E1052SupplierPrimes.check chunk169 = true := by decide +kernel

private def chunk170 : List Row := [
  (41729, Witness.collision 11 (Supplier.successor (true, [751123, 43])) (Supplier.successor (true, [751123]))),
  (41759, Witness.collision 5 (Supplier.successor (true, [2004433, 73, 37, 19])) (Supplier.successor (true, [2004433, 13729]))),
  (41887, Witness.collision 83 (Supplier.successor (false, [661, 331])) (Supplier.successor (true, [251323]))),
  (41911, Witness.square 7 (true, [251467])),
  (41969, Witness.square 5 (true, [83939, 1399])),
  (41981, Witness.collision 7 (Supplier.successor (true, [2015089, 2617])) (Supplier.successor (true, [2015089])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk170Checked : validChunk E1052SupplierPrimes.check chunk170 = true := by decide +kernel

private def chunk171 : List Row := [
  (41999, Witness.collision 7 (Supplier.successor (true, [587987, 16333, 8167, 1021])) (Supplier.successor (false, [661, 331, 83]))),
  (42023, Witness.collision 7 (Supplier.successor (true, [14371867])) (Supplier.successor (true, [252139]))),
  (42083, Witness.square 5 (true, [1262491, 4099])),
  (42101, Witness.collision 7 (Supplier.successor (true, [1768243, 442061, 41])) (Supplier.successor (false, [661, 331, 83]))),
  (42131, Witness.square 5 (true, [1263931, 10193, 1699])),
  (42197, Witness.collision 17 (Supplier.successor (true, [2363033])) (Supplier.successor (false, [67])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk171Checked : validChunk E1052SupplierPrimes.check chunk171 = true := by decide +kernel

private def chunk172 : List Row := [
  (42227, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [337817, 13]))),
  (42293, Witness.collision 17 (Supplier.successor (true, [3383441])) (Supplier.successor (false, [67]))),
  (42299, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [3299323]))),
  (42331, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [253987]))),
  (42337, Witness.square 5 (true, [11600339, 397, 199])),
  (42397, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [2459027, 13])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk172Checked : validChunk E1052SupplierPrimes.check chunk172 = true := by decide +kernel

private def chunk173 : List Row := [
  (42409, Witness.square 5 (true, [424091, 599])),
  (42443, Witness.collision 11 (Supplier.successor (true, [11204953, 42767])) (Supplier.successor (true, [11204953, 131]))),
  (42463, Witness.collision 7 (Supplier.successor (true, [1273891, 318473, 13])) (Supplier.successor (false, [661, 331, 83]))),
  (42467, Witness.collision 5 (Supplier.successor (true, [4076833, 2038417, 1019209])) (Supplier.successor (true, [2293219]))),
  (42473, Witness.collision 5 (Supplier.successor (true, [84947, 7079, 59])) (Supplier.successor (true, [84947, 7079]))),
  (42499, Witness.square 5 (true, [4334899]))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk173Checked : validChunk E1052SupplierPrimes.check chunk173 = true := by decide +kernel

private def chunk174 : List Row := [
  (42569, Witness.collision 7 (Supplier.successor (true, [2043313, 13])) (Supplier.successor (true, [2043313]))),
  (42611, Witness.square 5 (true, [2386217, 499])),
  (42643, Witness.square 7 (true, [255859, 1163, 97])),
  (42727, Witness.square 7 (true, [256363, 64091])),
  (42767, Witness.collision 7 (Supplier.successor (true, [7184857, 977, 163, 41])) (Supplier.successor (false, [661, 331, 83]))),
  (42793, Witness.collision 67 (Supplier.successor (true, [2738753, 2143])) Supplier.threeSeed)]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk174Checked : validChunk E1052SupplierPrimes.check chunk174 = true := by decide +kernel

private def chunk175 : List Row := [
  (42821, Witness.collision 5 (Supplier.successor (true, [342569, 19])) (Supplier.successor (true, [342569]))),
  (42863, Witness.collision 11 (Supplier.successor (true, [2314603, 13457, 2243])) (Supplier.successor (true, [2314603, 43]))),
  (42901, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [3088873, 1544437]))),
  (42923, Witness.collision 5 (Supplier.successor (true, [2403689, 19])) (Supplier.successor (true, [2403689]))),
  (42929, Witness.square 5 (true, [1030297, 515149])),
  (42967, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [11343289])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk175Checked : validChunk E1052SupplierPrimes.check chunk175 = true := by decide +kernel

private def chunk176 : List Row := [
  (43013, Witness.collision 67 (Supplier.successor (true, [86027])) Supplier.threeSeed),
  (43037, Witness.square 5 (true, [774667, 10193, 1699])),
  (43201, Witness.square 5 (true, [2073649])),
  (43237, Witness.collision 7 (Supplier.successor (true, [1470059, 8167, 1021])) (Supplier.successor (false, [661, 331, 83]))),
  (43313, Witness.square 19 (true, [86627, 7219])),
  (43319, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [9616819, 15511])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk176Checked : validChunk E1052SupplierPrimes.check chunk176 = true := by decide +kernel

private def chunk177 : List Row := [
  (43397, Witness.collision 7 (Supplier.successor (true, [347177, 13])) (Supplier.successor (true, [2864203]))),
  (43403, Witness.collision 5 (Supplier.successor (true, [4166689])) (Supplier.successor (true, [260419]))),
  (43411, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [260467, 13]))),
  (43481, Witness.collision 17 (Supplier.successor (true, [782659, 39133])) (Supplier.successor (false, [67]))),
  (43499, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [347993, 19333]))),
  (43541, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [87083, 41])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk177Checked : validChunk E1052SupplierPrimes.check chunk177 = true := by decide +kernel

private def chunk178 : List Row := [
  (43573, Witness.collision 7 (Supplier.successor (true, [435731, 3301, 13])) (Supplier.successor (false, [661, 331, 83]))),
  (43577, Witness.square 7 (true, [348617, 97])),
  (43579, Witness.collision 7 (Supplier.successor (true, [11766331, 26987, 13])) (Supplier.successor (false, [661, 331, 83]))),
  (43597, Witness.collision 17 (Supplier.successor (true, [697553, 271])) (Supplier.successor (false, [67]))),
  (43649, Witness.square 5 (true, [87299])),
  (43721, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [87443])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk178Checked : validChunk E1052SupplierPrimes.check chunk178 = true := by decide +kernel

private def chunk179 : List Row := [
  (43777, Witness.square 191 (true, [437771])),
  (43793, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [87587, 811]))),
  (43913, Witness.square 11 (true, [3249563, 270797])),
  (44029, Witness.collision 83 (Supplier.successor (false, [661, 331])) (Supplier.successor (true, [1496987]))),
  (44041, Witness.collision 17 (Supplier.successor (true, [704657, 117443, 9787, 2447])) (Supplier.successor (false, [67]))),
  (44159, Witness.collision 17 (Supplier.successor (true, [1413089, 2243])) (Supplier.successor (false, [67])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk179Checked : validChunk E1052SupplierPrimes.check chunk179 = true := by decide +kernel

private def chunk180 : List Row := [
  (44171, Witness.collision 7 (Supplier.successor (true, [3180313, 54833, 13])) (Supplier.successor (false, [661, 331, 83]))),
  (44189, Witness.collision 7 (Supplier.successor (true, [88379, 491, 41])) (Supplier.successor (false, [661, 331, 83]))),
  (44201, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [9635819, 41]))),
  (44249, Witness.square 5 (true, [88499])),
  (44263, Witness.square 7 (true, [265579])),
  (44293, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [1063033])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk180Checked : validChunk E1052SupplierPrimes.check chunk180 = true := by decide +kernel

private def chunk181 : List Row := [
  (44381, Witness.square 5 (true, [355049])),
  (44449, Witness.collision 5 (Supplier.successor (true, [800083, 139])) (Supplier.successor (true, [1866859]))),
  (44483, Witness.square 5 (true, [266899])),
  (44497, Witness.square 7 (true, [2135857, 6173])),
  (44501, Witness.collision 7 (Supplier.successor (true, [89003, 7417, 3709])) (Supplier.successor (false, [661, 331, 83]))),
  (44623, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [267739, 1217])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk181Checked : validChunk E1052SupplierPrimes.check chunk181 = true := by decide +kernel

private def chunk182 : List Row := [
  (44633, Witness.collision 19 (Supplier.successor (true, [1071193, 3547, 887, 37])) (Supplier.successor (true, [1071193, 151]))),
  (44687, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [10724881]))),
  (44701, Witness.collision 5 (Supplier.successor (true, [447011, 4139])) (Supplier.successor (true, [804619]))),
  (44711, Witness.collision 17 (Supplier.successor (true, [357689, 11923, 271])) (Supplier.successor (false, [67]))),
  (44729, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [89459]))),
  (44771, Witness.square 5 (true, [1701299]))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk182Checked : validChunk E1052SupplierPrimes.check chunk182 = true := by decide +kernel

private def chunk183 : List Row := [
  (44867, Witness.square 5 (true, [7896593, 1316099])),
  (44893, Witness.collision 5 (Supplier.successor (true, [4309729, 631, 79])) (Supplier.successor (true, [4309729]))),
  (44909, Witness.square 5 (true, [89819, 499])),
  (44917, Witness.collision 7 (Supplier.successor (true, [449171, 4159, 13])) (Supplier.successor (false, [661, 331, 83]))),
  (44987, Witness.collision 7 (Supplier.successor (true, [269923, 67481, 163, 41])) (Supplier.successor (false, [661, 331, 83]))),
  (45053, Witness.collision 7 (Supplier.successor (true, [2252651, 187721, 10429])) (Supplier.successor (false, [661, 331, 83])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk183Checked : validChunk E1052SupplierPrimes.check chunk183 = true := by decide +kernel

private def chunk184 : List Row := [
  (45061, Witness.collision 7 (Supplier.successor (true, [1892563, 473141, 78857, 13])) (Supplier.successor (false, [661, 331, 83]))),
  (45121, Witness.collision 5 (Supplier.successor (true, [812179, 40609])) (Supplier.successor (true, [812179]))),
  (45131, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [15795851, 1316321]))),
  (45137, Witness.square 13 (true, [1083289])),
  (45263, Witness.square 5 (true, [4345249])),
  (45307, Witness.square 5 (true, [11961049]))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk184Checked : validChunk E1052SupplierPrimes.check chunk184 = true := by decide +kernel

private def chunk185 : List Row := [
  (45319, Witness.collision 5 (Supplier.successor (true, [997019, 29])) (Supplier.successor (true, [997019]))),
  (45329, Witness.collision 5 (Supplier.successor (true, [362633, 19])) (Supplier.successor (true, [90659]))),
  (45377, Witness.collision 17 (Supplier.successor (true, [363017])) (Supplier.successor (false, [67]))),
  (45427, Witness.square 11 (true, [3997577, 967])),
  (45433, Witness.collision 7 (Supplier.successor (true, [454331, 37861, 1721])) (Supplier.successor (false, [661, 331, 83]))),
  (45481, Witness.square 7 (true, [818659, 40933, 97]))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk185Checked : validChunk E1052SupplierPrimes.check chunk185 = true := by decide +kernel

private def chunk186 : List Row := [
  (45541, Witness.collision 7 (Supplier.successor (true, [1821641, 4159, 13])) (Supplier.successor (false, [661, 331, 83]))),
  (45569, Witness.square 7 (true, [91139])),
  (45641, Witness.square 7 (true, [2555897, 18521])),
  (45707, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [1096969]))),
  (45751, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [1372531]))),
  (45763, Witness.square 7 (true, [14278057, 15287]))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk186Checked : validChunk E1052SupplierPrimes.check chunk186 = true := by decide +kernel

private def chunk187 : List Row := [
  (45833, Witness.square 7 (true, [5224963, 1306241])),
  (45863, Witness.collision 83 (Supplier.successor (true, [6879451, 1719863, 23887, 1493])) (Supplier.successor (false, [661, 331]))),
  (45869, Witness.collision 17 (Supplier.successor (true, [366953, 8737])) (Supplier.successor (false, [67]))),
  (45887, Witness.collision 83 (Supplier.successor (false, [661, 331])) (Supplier.successor (true, [642419]))),
  (45971, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [275827]))),
  (46049, Witness.collision 5 (Supplier.successor (true, [1473569, 2339])) (Supplier.successor (true, [1473569])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk187Checked : validChunk E1052SupplierPrimes.check chunk187 = true := by decide +kernel

private def chunk188 : List Row := [
  (46061, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [7830371, 433]))),
  (46073, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [3317257]))),
  (46181, Witness.collision 11 (Supplier.successor (true, [3325033, 1662517])) (Supplier.successor (true, [92363, 43]))),
  (46199, Witness.collision 5 (Supplier.successor (true, [2864339, 15913, 109])) (Supplier.successor (true, [2864339]))),
  (46219, Witness.collision 5 (Supplier.successor (true, [16269089, 2389])) (Supplier.successor (true, [16269089]))),
  (46229, Witness.collision 67 (Supplier.successor (true, [92459])) Supplier.threeSeed)]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk188Checked : validChunk E1052SupplierPrimes.check chunk188 = true := by decide +kernel

private def chunk189 : List Row := [
  (46237, Witness.collision 331 (Supplier.successor (true, [4161331])) (Supplier.successor (false, [661]))),
  (46271, Witness.collision 5 (Supplier.successor (true, [370169, 457, 229])) (Supplier.successor (true, [370169]))),
  (46349, Witness.square 5 (true, [92699])),
  (46439, Witness.collision 7 (Supplier.successor (true, [371513, 433])) (Supplier.successor (true, [371513, 13]))),
  (46477, Witness.square 5 (true, [1115449])),
  (46511, Witness.collision 67 (Supplier.successor (true, [2604617, 144701, 8039])) Supplier.threeSeed)]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk189Checked : validChunk E1052SupplierPrimes.check chunk189 = true := by decide +kernel

private def chunk190 : List Row := [
  (46523, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [651323, 54277]))),
  (46559, Witness.square 5 (true, [372473, 20693, 3449])),
  (46589, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [93179, 1553]))),
  (46619, Witness.collision 13 (Supplier.successor (true, [1118857, 1871])) (Supplier.successor (true, [1118857]))),
  (46633, Witness.collision 17 (Supplier.successor (true, [746129])) (Supplier.successor (false, [67]))),
  (46663, Witness.collision 5 (Supplier.successor (true, [1866521, 2339])) (Supplier.successor (true, [1866521, 19])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk190Checked : validChunk E1052SupplierPrimes.check chunk190 = true := by decide +kernel

private def chunk191 : List Row := [
  (46703, Witness.collision 5 (Supplier.successor (true, [280219, 14011, 113, 19])) (Supplier.successor (true, [280219]))),
  (46751, Witness.square 5 (true, [280507, 3049])),
  (46807, Witness.square 5 (true, [3276491, 1993, 997, 499])),
  (46889, Witness.collision 17 (Supplier.successor (true, [375113, 101])) (Supplier.successor (false, [67]))),
  (47051, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [282307, 13]))),
  (47111, Witness.collision 17 (Supplier.successor (true, [376889])) (Supplier.successor (false, [67])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk191Checked : validChunk E1052SupplierPrimes.check chunk191 = true := by decide +kernel

private def chunk192 : List Row := [
  (47129, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [4901417, 139]))),
  (47189, Witness.square 11 (true, [94379])),
  (47207, Witness.collision 67 (Supplier.successor (true, [1132969])) Supplier.threeSeed),
  (47237, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [1228163]))),
  (47293, Witness.square 5 (true, [14377073, 33749])),
  (47297, Witness.collision 7 (Supplier.successor (true, [6054017, 409, 41])) (Supplier.successor (false, [661, 331, 83])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk192Checked : validChunk E1052SupplierPrimes.check chunk192 = true := by decide +kernel

private def chunk193 : List Row := [
  (47339, Witness.collision 13 (Supplier.successor (true, [2272273, 181])) (Supplier.successor (true, [16189939]))),
  (47497, Witness.collision 7 (Supplier.successor (true, [2279857, 162847])) (Supplier.successor (true, [2279857]))),
  (47501, Witness.collision 7 (Supplier.successor (true, [95003, 13])) (Supplier.successor (true, [95003]))),
  (47521, Witness.collision 17 (Supplier.successor (true, [5322353, 887059])) (Supplier.successor (false, [67]))),
  (47581, Witness.collision 17 (Supplier.successor (true, [856459])) (Supplier.successor (false, [67]))),
  (47609, Witness.square 23 (true, [95219]))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk193Checked : validChunk E1052SupplierPrimes.check chunk193 = true := by decide +kernel

private def chunk194 : List Row := [
  (47699, Witness.collision 7 (Supplier.successor (true, [1430971, 1873, 937])) (Supplier.successor (false, [661, 331, 83]))),
  (47701, Witness.square 5 (true, [2289649])),
  (47737, Witness.collision 7 (Supplier.successor (true, [5728441, 2864221, 1432111, 103, 13])) (Supplier.successor (false, [661, 331, 83]))),
  (47741, Witness.collision 5 (Supplier.successor (true, [95483, 73, 37, 19])) (Supplier.successor (true, [95483, 109]))),
  (47743, Witness.square 5 (true, [286459, 14323, 3581, 199])),
  (47779, Witness.collision 7 (Supplier.successor (true, [3726763, 931691, 77641, 38821])) (Supplier.successor (false, [661, 331, 83])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk194Checked : validChunk E1052SupplierPrimes.check chunk194 = true := by decide +kernel

private def chunk195 : List Row := [
  (47807, Witness.collision 23 (Supplier.successor (true, [8318419, 37811, 137])) (Supplier.successor (true, [8318419, 37811]))),
  (47819, Witness.collision 67 (Supplier.successor (true, [382553, 401])) Supplier.threeSeed),
  (47881, Witness.square 7 (true, [2011003, 97])),
  (47903, Witness.collision 5 (Supplier.successor (true, [6035779, 301789])) (Supplier.successor (true, [6035779]))),
  (47977, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [12665929, 1266593]))),
  (48017, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [5762041, 13])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk195Checked : validChunk E1052SupplierPrimes.check chunk195 = true := by decide +kernel

private def chunk196 : List Row := [
  (48029, Witness.collision 5 (Supplier.successor (true, [96059, 1601, 89])) (Supplier.successor (true, [96059]))),
  (48179, Witness.square 7 (true, [385433])),
  (48187, Witness.collision 5 (Supplier.successor (true, [3373091, 2179, 109])) (Supplier.successor (true, [3373091, 2179]))),
  (48193, Witness.collision 7 (Supplier.successor (true, [1638563, 136547, 3793])) (Supplier.successor (false, [661, 331, 83]))),
  (48247, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [1157929, 115793]))),
  (48299, Witness.collision 7 (Supplier.successor (true, [1835363, 152947, 38237, 6373, 3187, 797])) (Supplier.successor (false, [661, 331, 83])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk196Checked : validChunk E1052SupplierPrimes.check chunk196 = true := by decide +kernel

private def chunk197 : List Row := [
  (48311, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [386489, 13]))),
  (48397, Witness.collision 31 (Supplier.successor (true, [483971, 1301])) (Supplier.successor (true, [483971]))),
  (48413, Witness.collision 5 (Supplier.successor (true, [96827, 8069, 269])) (Supplier.successor (true, [96827, 8069]))),
  (48463, Witness.square 5 (true, [2229299])),
  (48527, Witness.square 7 (true, [7667267, 97])),
  (48539, Witness.collision 17 (Supplier.successor (true, [388313])) (Supplier.successor (false, [67])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk197Checked : validChunk E1052SupplierPrimes.check chunk197 = true := by decide +kernel

private def chunk198 : List Row := [
  (48593, Witness.collision 7 (Supplier.successor (true, [97187, 13])) (Supplier.successor (true, [97187]))),
  (48649, Witness.collision 7 (Supplier.successor (true, [486491, 571, 13])) (Supplier.successor (false, [661, 331, 83]))),
  (48679, Witness.collision 5 (Supplier.successor (true, [4283753, 59])) (Supplier.successor (true, [1070939]))),
  (48761, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [97523]))),
  (48817, Witness.collision 17 (Supplier.successor (true, [488171])) (Supplier.successor (false, [67]))),
  (48869, Witness.collision 7 (Supplier.successor (true, [390953, 2833, 13])) (Supplier.successor (false, [661, 331, 83])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk198Checked : validChunk E1052SupplierPrimes.check chunk198 = true := by decide +kernel

private def chunk199 : List Row := [
  (48883, Witness.square 29 (true, [782129])),
  (48889, Witness.square 7 (true, [12906697])),
  (48973, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [1175353, 587677]))),
  (48991, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [1469731, 33403]))),
  (49019, Witness.collision 7 (Supplier.successor (true, [392153, 9337])) (Supplier.successor (true, [392153]))),
  (49043, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [4708129])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk199Checked : validChunk E1052SupplierPrimes.check chunk199 = true := by decide +kernel

private def chunk200 : List Row := [
  (49171, Witness.square 5 (true, [1081763, 199])),
  (49201, Witness.collision 5 (Supplier.successor (true, [12693859, 3323, 277, 139])) (Supplier.successor (true, [12693859]))),
  (49207, Witness.collision 67 (Supplier.successor (true, [16139897])) Supplier.threeSeed),
  (49211, Witness.collision 7 (Supplier.successor (true, [8956403, 248789, 8293, 13])) (Supplier.successor (false, [661, 331, 83]))),
  (49223, Witness.square 13 (true, [1575137, 337])),
  (49333, Witness.collision 7 (Supplier.successor (true, [3255979, 13])) (Supplier.successor (true, [3255979])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk200Checked : validChunk E1052SupplierPrimes.check chunk200 = true := by decide +kernel

private def chunk201 : List Row := [
  (49391, Witness.collision 7 (Supplier.successor (true, [296347, 41])) (Supplier.successor (true, [296347, 13]))),
  (49409, Witness.collision 17 (Supplier.successor (true, [1185817])) (Supplier.successor (false, [67]))),
  (49433, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [98867]))),
  (49481, Witness.square 5 (true, [98963, 2749])),
  (49499, Witness.collision 23 (Supplier.successor (true, [5444891, 151247, 137])) (Supplier.successor (true, [5444891, 151247]))),
  (49529, Witness.collision 5 (Supplier.successor (true, [2377393, 62563, 15641, 79])) (Supplier.successor (true, [2377393, 19])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk201Checked : validChunk E1052SupplierPrimes.check chunk201 = true := by decide +kernel

private def chunk202 : List Row := [
  (49613, Witness.collision 5 (Supplier.successor (true, [2778329, 37, 19])) (Supplier.successor (true, [2778329]))),
  (49667, Witness.collision 47 (Supplier.successor (true, [397337, 1409])) (Supplier.successor (true, [397337]))),
  (49669, Witness.square 17 (true, [5562929, 1733])),
  (49727, Witness.collision 13 (Supplier.successor (true, [13127929, 7253])) (Supplier.successor (true, [13127929, 181]))),
  (49801, Witness.collision 5 (Supplier.successor (true, [12848659, 58403, 157, 79])) (Supplier.successor (true, [12848659]))),
  (49807, Witness.collision 7 (Supplier.successor (true, [8666419, 601])) (Supplier.successor (true, [8666419])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk202Checked : validChunk E1052SupplierPrimes.check chunk202 = true := by decide +kernel

private def chunk203 : List Row := [
  (49843, Witness.collision 5 (Supplier.successor (true, [299059, 19])) (Supplier.successor (true, [299059]))),
  (49853, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [99707]))),
  (49871, Witness.collision 83 (Supplier.successor (true, [13864139, 77023])) (Supplier.successor (false, [661, 331]))),
  (49877, Witness.collision 17 (Supplier.successor (true, [6883027])) (Supplier.successor (false, [67]))),
  (49921, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [10483411, 1987]))),
  (49939, Witness.collision 5 (Supplier.successor (true, [1198537, 347, 29])) (Supplier.successor (true, [1198537, 157, 79])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk203Checked : validChunk E1052SupplierPrimes.check chunk203 = true := by decide +kernel

private def chunk204 : List Row := [
  (49957, Witness.collision 17 (Supplier.successor (true, [799313, 101])) (Supplier.successor (false, [67]))),
  (49999, Witness.square 17 (true, [14399713])),
  (50021, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [100043]))),
  (50077, Witness.collision 17 (Supplier.successor (true, [10516171, 64123])) (Supplier.successor (false, [67]))),
  (50131, Witness.collision 11 (Supplier.successor (true, [14036681, 212677, 43])) (Supplier.successor (true, [14036681]))),
  (50159, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [1906043])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk204Checked : validChunk E1052SupplierPrimes.check chunk204 = true := by decide +kernel

private def chunk205 : List Row := [
  (50227, Witness.square 7 (true, [2410897])),
  (50263, Witness.collision 17 (Supplier.successor (true, [301579])) (Supplier.successor (false, [67]))),
  (50273, Witness.square 7 (true, [100547])),
  (50329, Witness.collision 23 (Supplier.successor (true, [905923, 229])) (Supplier.successor (true, [905923]))),
  (50333, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [1610657]))),
  (50383, Witness.square 5 (true, [302299]))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk205Checked : validChunk E1052SupplierPrimes.check chunk205 = true := by decide +kernel

private def chunk206 : List Row := [
  (50387, Witness.square 23 (true, [403097])),
  (50497, Witness.collision 17 (Supplier.successor (true, [10503377, 194507, 1801])) (Supplier.successor (false, [67]))),
  (50503, Witness.collision 5 (Supplier.successor (true, [303019, 109])) (Supplier.successor (true, [303019]))),
  (50527, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [8488537, 181]))),
  (50671, Witness.collision 7 (Supplier.successor (true, [810737, 617, 103, 13])) (Supplier.successor (false, [661, 331, 83]))),
  (50753, Witness.collision 5 (Supplier.successor (true, [11876203, 27239])) (Supplier.successor (true, [11876203, 109])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk206Checked : validChunk E1052SupplierPrimes.check chunk206 = true := by decide +kernel

private def chunk207 : List Row := [
  (50873, Witness.collision 7 (Supplier.successor (true, [101747, 139])) (Supplier.successor (true, [1220953]))),
  (50969, Witness.square 5 (true, [101939, 1699])),
  (50989, Witness.collision 7 (Supplier.successor (true, [7852307, 103, 13])) (Supplier.successor (false, [661, 331, 83]))),
  (50993, Witness.collision 7 (Supplier.successor (true, [101987, 2833, 13])) (Supplier.successor (false, [661, 331, 83]))),
  (51031, Witness.collision 5 (Supplier.successor (true, [10104139, 379])) (Supplier.successor (true, [10104139]))),
  (51059, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [714827, 839])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk207Checked : validChunk E1052SupplierPrimes.check chunk207 = true := by decide +kernel

private def chunk208 : List Row := [
  (51137, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [920467, 230117]))),
  (51193, Witness.square 41 (true, [14436427])),
  (51197, Witness.square 17 (true, [1331123, 110927, 2311])),
  (51203, Witness.square 11 (true, [13005563])),
  (51307, Witness.collision 17 (Supplier.successor (true, [307843, 76961, 101])) (Supplier.successor (false, [67]))),
  (51349, Witness.collision 5 (Supplier.successor (true, [924283, 859])) (Supplier.successor (true, [924283, 269])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk208Checked : validChunk E1052SupplierPrimes.check chunk208 = true := by decide +kernel

private def chunk209 : List Row := [
  (51431, Witness.square 5 (true, [411449])),
  (51437, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [1337363]))),
  (51439, Witness.collision 17 (Supplier.successor (true, [1234537, 617269])) (Supplier.successor (false, [67]))),
  (51473, Witness.collision 17 (Supplier.successor (true, [11118169])) (Supplier.successor (false, [67]))),
  (51487, Witness.collision 17 (Supplier.successor (true, [2059481])) (Supplier.successor (false, [67]))),
  (51521, Witness.collision 7 (Supplier.successor (true, [103043, 277, 139])) (Supplier.successor (false, [661, 331, 83])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk209Checked : validChunk E1052SupplierPrimes.check chunk209 = true := by decide +kernel

private def chunk210 : List Row := [
  (51563, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [1237513, 433]))),
  (51577, Witness.square 5 (true, [1237849])),
  (51647, Witness.collision 17 (Supplier.successor (true, [6610817, 1101803])) (Supplier.successor (false, [67]))),
  (51659, Witness.collision 7 (Supplier.successor (true, [2789587, 697397, 13])) (Supplier.successor (false, [661, 331, 83]))),
  (51691, Witness.collision 11 (Supplier.successor (true, [10751729, 1051, 263])) (Supplier.successor (true, [10751729]))),
  (51721, Witness.square 5 (true, [2172283, 199]))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk210Checked : validChunk E1052SupplierPrimes.check chunk210 = true := by decide +kernel

private def chunk211 : List Row := [
  (51767, Witness.collision 5 (Supplier.successor (true, [1553011, 388253, 64709, 719])) (Supplier.successor (true, [1553011, 388253, 64709]))),
  (51893, Witness.square 31 (true, [103787])),
  (51907, Witness.collision 5 (Supplier.successor (true, [4048747, 29])) (Supplier.successor (true, [4048747, 19]))),
  (51971, Witness.collision 11 (Supplier.successor (true, [311827, 373])) (Supplier.successor (true, [311827]))),
  (52121, Witness.collision 17 (Supplier.successor (true, [104243])) (Supplier.successor (false, [67]))),
  (52127, Witness.collision 5 (Supplier.successor (true, [5421209])) (Supplier.successor (true, [729779])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk211Checked : validChunk E1052SupplierPrimes.check chunk211 = true := by decide +kernel

private def chunk212 : List Row := [
  (52189, Witness.square 7 (true, [3340097, 97])),
  (52259, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [15364147, 4969]))),
  (52289, Witness.collision 83 (Supplier.successor (false, [661, 331])) (Supplier.successor (true, [104579]))),
  (52301, Witness.collision 5 (Supplier.successor (true, [15062689, 1506269])) (Supplier.successor (true, [15062689]))),
  (52361, Witness.collision 17 (Supplier.successor (true, [3455827])) (Supplier.successor (false, [67]))),
  (52363, Witness.collision 5 (Supplier.successor (true, [3351233, 558539, 29])) (Supplier.successor (true, [3351233, 558539])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk212Checked : validChunk E1052SupplierPrimes.check chunk212 = true := by decide +kernel

private def chunk213 : List Row := [
  (52517, Witness.collision 7 (Supplier.successor (true, [7667483, 2003, 167])) (Supplier.successor (false, [661, 331, 83]))),
  (52529, Witness.collision 7 (Supplier.successor (true, [7564177, 163, 41])) (Supplier.successor (false, [661, 331, 83]))),
  (52553, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [105107, 461]))),
  (52631, Witness.square 5 (true, [421049])),
  (52639, Witness.collision 17 (Supplier.successor (true, [1263337])) (Supplier.successor (false, [67]))),
  (52667, Witness.collision 13 (Supplier.successor (true, [316003, 103])) (Supplier.successor (true, [316003])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk213Checked : validChunk E1052SupplierPrimes.check chunk213 = true := by decide +kernel

private def chunk214 : List Row := [
  (52691, Witness.square 29 (true, [17704177, 31957])),
  (52697, Witness.square 5 (true, [948547, 237137, 3593, 599])),
  (52733, Witness.collision 17 (Supplier.successor (true, [105467])) (Supplier.successor (false, [67]))),
  (52757, Witness.collision 7 (Supplier.successor (true, [422057, 13])) (Supplier.successor (true, [422057]))),
  (52783, Witness.square 5 (true, [316699])),
  (52813, Witness.square 7 (true, [13203251, 97]))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk214Checked : validChunk E1052SupplierPrimes.check chunk214 = true := by decide +kernel

private def chunk215 : List Row := [
  (52883, Witness.square 5 (true, [13432283, 449])),
  (52903, Witness.collision 5 (Supplier.successor (true, [317419, 59])) (Supplier.successor (true, [317419]))),
  (52937, Witness.collision 17 (Supplier.successor (true, [423497, 70583])) (Supplier.successor (false, [67]))),
  (53003, Witness.square 5 (true, [9222523, 121349])),
  (53087, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [318523, 79631]))),
  (53089, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [3822409, 382241])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk215Checked : validChunk E1052SupplierPrimes.check chunk215 = true := by decide +kernel

private def chunk216 : List Row := [
  (53093, Witness.square 5 (true, [106187, 8849])),
  (53101, Witness.collision 17 (Supplier.successor (true, [2124041, 354007])) (Supplier.successor (false, [67]))),
  (53117, Witness.collision 83 (Supplier.successor (true, [956107, 239027, 19919])) (Supplier.successor (false, [661, 331]))),
  (53147, Witness.square 5 (true, [318883, 2749])),
  (53161, Witness.collision 5 (Supplier.successor (true, [11482777, 5741389, 89])) (Supplier.successor (true, [11482777, 5741389]))),
  (53173, Witness.collision 19 (Supplier.successor (true, [531731, 73, 37])) (Supplier.successor (true, [531731, 607])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk216Checked : validChunk E1052SupplierPrimes.check chunk216 = true := by decide +kernel

private def chunk217 : List Row := [
  (53309, Witness.collision 7 (Supplier.successor (true, [106619, 1777])) (Supplier.successor (true, [1279417]))),
  (53377, Witness.collision 37 (Supplier.successor (true, [854033, 3847])) (Supplier.successor (true, [854033]))),
  (53381, Witness.collision 7 (Supplier.successor (true, [10249153, 40351, 13])) (Supplier.successor (false, [661, 331, 83]))),
  (53453, Witness.collision 5 (Supplier.successor (true, [106907, 151, 19])) (Supplier.successor (true, [106907, 59]))),
  (53527, Witness.square 5 (true, [12846481, 149])),
  (53549, Witness.square 5 (true, [107099]))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk217Checked : validChunk E1052SupplierPrimes.check chunk217 = true := by decide +kernel

private def chunk218 : List Row := [
  (53551, Witness.collision 5 (Supplier.successor (true, [3748571, 569, 19])) (Supplier.successor (true, [3748571, 569]))),
  (53591, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [321547, 80387]))),
  (53617, Witness.square 5 (true, [857873, 142979, 2383, 149])),
  (53693, Witness.collision 5 (Supplier.successor (true, [18470393, 1019])) (Supplier.successor (true, [18470393, 19]))),
  (53699, Witness.collision 23 (Supplier.successor (true, [2899747, 733, 367])) (Supplier.successor (true, [2899747]))),
  (53731, Witness.square 7 (true, [18053617, 820619, 97]))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk218Checked : validChunk E1052SupplierPrimes.check chunk218 = true := by decide +kernel

private def chunk219 : List Row := [
  (53819, Witness.collision 7 (Supplier.successor (true, [430553, 983, 41])) (Supplier.successor (false, [661, 331, 83]))),
  (53849, Witness.square 5 (true, [107699])),
  (53857, Witness.collision 13 (Supplier.successor (true, [2154281, 389])) (Supplier.successor (true, [2154281]))),
  (53887, Witness.square 17 (true, [4742057, 41597, 2311])),
  (53897, Witness.collision 7 (Supplier.successor (true, [970147, 409, 41])) (Supplier.successor (false, [661, 331, 83]))),
  (53923, Witness.collision 5 (Supplier.successor (true, [862769, 28759])) (Supplier.successor (true, [862769])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk219Checked : validChunk E1052SupplierPrimes.check chunk219 = true := by decide +kernel

private def chunk220 : List Row := [
  (53939, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [755147, 62929]))),
  (53951, Witness.square 7 (true, [1618531, 293])),
  (54083, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [1297993, 648997]))),
  (54167, Witness.collision 5 (Supplier.successor (true, [433337, 72223, 37, 19])) (Supplier.successor (true, [758339]))),
  (54251, Witness.collision 17 (Supplier.successor (true, [434009])) (Supplier.successor (false, [67]))),
  (54293, Witness.square 5 (true, [108587, 9049]))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk220Checked : validChunk E1052SupplierPrimes.check chunk220 = true := by decide +kernel

private def chunk221 : List Row := [
  (54323, Witness.collision 5 (Supplier.successor (true, [325939, 379])) (Supplier.successor (true, [325939]))),
  (54331, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [325987, 13]))),
  (54347, Witness.square 11 (true, [17391041, 241])),
  (54361, Witness.collision 7 (Supplier.successor (true, [869777, 13])) (Supplier.successor (true, [869777]))),
  (54367, Witness.square 5 (true, [326203, 81551, 1699])),
  (54401, Witness.collision 7 (Supplier.successor (true, [108803, 9067, 2267])) (Supplier.successor (false, [661, 331, 83])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk221Checked : validChunk E1052SupplierPrimes.check chunk221 = true := by decide +kernel

private def chunk222 : List Row := [
  (54413, Witness.square 5 (true, [16976857, 599])),
  (54449, Witness.square 11 (true, [5662697, 943783, 117973, 967])),
  (54469, Witness.square 5 (true, [2287699])),
  (54539, Witness.collision 17 (Supplier.successor (true, [436313, 72719, 101])) (Supplier.successor (false, [67]))),
  (54547, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [1309129, 41]))),
  (54563, Witness.collision 7 (Supplier.successor (true, [11239979, 6043, 1511])) (Supplier.successor (false, [661, 331, 83])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk222Checked : validChunk E1052SupplierPrimes.check chunk222 = true := by decide +kernel

private def chunk223 : List Row := [
  (54601, Witness.square 7 (true, [3603667, 900917, 50051, 97])),
  (54623, Witness.collision 7 (Supplier.successor (true, [2949643, 737411, 13])) (Supplier.successor (false, [661, 331, 83]))),
  (54751, Witness.square 5 (true, [19272353, 199])),
  (54773, Witness.collision 17 (Supplier.successor (true, [109547])) (Supplier.successor (false, [67]))),
  (54869, Witness.square 5 (true, [438953, 149])),
  (54941, Witness.square 11 (true, [109883, 9157, 241]))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk223Checked : validChunk E1052SupplierPrimes.check chunk223 = true := by decide +kernel

private def chunk224 : List Row := [
  (54949, Witness.collision 5 (Supplier.successor (true, [4945411, 6907, 157, 79])) (Supplier.successor (true, [4945411, 179]))),
  (54959, Witness.square 5 (true, [2967787, 13999])),
  (55001, Witness.collision 5 (Supplier.successor (true, [440009, 4889])) (Supplier.successor (true, [440009]))),
  (55061, Witness.square 13 (true, [2642929, 11491])),
  (55171, Witness.collision 7 (Supplier.successor (true, [331027, 82757, 13])) (Supplier.successor (false, [661, 331, 83]))),
  (55217, Witness.collision 5 (Supplier.successor (true, [13252081, 348739])) (Supplier.successor (true, [13252081, 19])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk224Checked : validChunk E1052SupplierPrimes.check chunk224 = true := by decide +kernel

private def chunk225 : List Row := [
  (55229, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [110459]))),
  (55331, Witness.square 59 (true, [4315819, 6961])),
  (55351, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [6531419]))),
  (55399, Witness.collision 7 (Supplier.successor (true, [19832843, 1652737, 103, 13])) (Supplier.successor (false, [661, 331, 83]))),
  (55439, Witness.square 5 (true, [12418337, 2069723, 7499])),
  (55441, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [4546163])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk225Checked : validChunk E1052SupplierPrimes.check chunk225 = true := by decide +kernel

private def chunk226 : List Row := [
  (55469, Witness.square 43 (true, [110939])),
  (55501, Witness.square 5 (true, [2664049])),
  (55511, Witness.collision 5 (Supplier.successor (true, [444089, 113, 19])) (Supplier.successor (true, [444089]))),
  (55547, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [333283]))),
  (55589, Witness.collision 83 (Supplier.successor (false, [661, 331])) (Supplier.successor (true, [444713]))),
  (55619, Witness.collision 19 (Supplier.successor (true, [6674281, 37])) (Supplier.successor (true, [6674281])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk226Checked : validChunk E1052SupplierPrimes.check chunk226 = true := by decide +kernel

private def chunk227 : List Row := [
  (55639, Witness.collision 7 (Supplier.successor (true, [2670673, 16903, 2113])) (Supplier.successor (false, [661, 331, 83]))),
  (55661, Witness.collision 5 (Supplier.successor (true, [111323, 9277, 4639, 29])) (Supplier.successor (true, [111323, 9277, 4639]))),
  (55663, Witness.collision 7 (Supplier.successor (true, [890609, 4241])) (Supplier.successor (true, [890609]))),
  (55691, Witness.collision 5 (Supplier.successor (true, [1782113, 297019, 14851, 79])) (Supplier.successor (true, [1782113, 297019]))),
  (55721, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [111443, 251]))),
  (55733, Witness.collision 83 (Supplier.successor (true, [111467, 1327])) (Supplier.successor (false, [661, 331])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk227Checked : validChunk E1052SupplierPrimes.check chunk227 = true := by decide +kernel

private def chunk228 : List Row := [
  (55807, Witness.square 7 (true, [334843, 97])),
  (55817, Witness.square 5 (true, [4130459, 7649])),
  (55829, Witness.square 7 (true, [111659, 1861])),
  (55903, Witness.square 5 (true, [894449])),
  (55933, Witness.collision 37 (Supplier.successor (true, [11298467, 25447, 3181])) (Supplier.successor (true, [11298467]))),
  (55967, Witness.collision 7 (Supplier.successor (true, [18804913, 9402457, 13])) (Supplier.successor (false, [661, 331, 83])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk228Checked : validChunk E1052SupplierPrimes.check chunk228 = true := by decide +kernel

private def chunk229 : List Row := [
  (56009, Witness.collision 7 (Supplier.successor (true, [112019, 1867, 467, 13])) (Supplier.successor (false, [661, 331, 83]))),
  (56039, Witness.collision 19 (Supplier.successor (true, [784547, 37])) (Supplier.successor (true, [784547]))),
  (56041, Witness.collision 5 (Supplier.successor (true, [560411, 5189, 173, 29])) (Supplier.successor (true, [560411, 5189]))),
  (56053, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [560531]))),
  (56081, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [112163, 13]))),
  (56087, Witness.collision 17 (Supplier.successor (true, [448697])) (Supplier.successor (false, [67])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk229Checked : validChunk E1052SupplierPrimes.check chunk229 = true := by decide +kernel

private def chunk230 : List Row := [
  (56101, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [1009819]))),
  (56393, Witness.square 11 (true, [112787, 241])),
  (56473, Witness.collision 5 (Supplier.successor (true, [903569, 30119])) (Supplier.successor (true, [903569]))),
  (56489, Witness.collision 5 (Supplier.successor (true, [112979, 269])) (Supplier.successor (true, [112979]))),
  (56501, Witness.collision 5 (Supplier.successor (true, [452009, 19])) (Supplier.successor (true, [452009]))),
  (56503, Witness.collision 17 (Supplier.successor (true, [8475451])) (Supplier.successor (false, [67])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk230Checked : validChunk E1052SupplierPrimes.check chunk230 = true := by decide +kernel

private def chunk231 : List Row := [
  (56597, Witness.collision 5 (Supplier.successor (true, [11319401, 19])) (Supplier.successor (true, [10979819]))),
  (56629, Witness.collision 5 (Supplier.successor (true, [1925387, 677, 113, 19])) (Supplier.successor (true, [1925387, 79]))),
  (56633, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [2831651, 167]))),
  (56681, Witness.collision 67 (Supplier.successor (true, [113363])) Supplier.threeSeed),
  (56687, Witness.collision 5 (Supplier.successor (true, [6802441, 3401221, 2917, 1459, 73, 37, 19])) (Supplier.successor (true, [6802441, 3401221, 2917, 1459]))),
  (56711, Witness.collision 331 (Supplier.successor (true, [340267])) (Supplier.successor (false, [661])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk231Checked : validChunk E1052SupplierPrimes.check chunk231 = true := by decide +kernel

private def chunk232 : List Row := [
  (56731, Witness.collision 11 (Supplier.successor (true, [340387, 1979])) (Supplier.successor (true, [340387, 43]))),
  (56773, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [2270921, 1217]))),
  (56807, Witness.collision 11 (Supplier.successor (true, [9543577, 373])) (Supplier.successor (true, [9543577]))),
  (56813, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [9203707, 2300927]))),
  (56857, Witness.collision 83 (Supplier.successor (true, [15919961, 2653327, 165833])) (Supplier.successor (false, [661, 331]))),
  (56873, Witness.square 5 (true, [1364953, 9349]))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk232Checked : validChunk E1052SupplierPrimes.check chunk232 = true := by decide +kernel

private def chunk233 : List Row := [
  (56909, Witness.collision 17 (Supplier.successor (true, [113819, 271])) (Supplier.successor (false, [67]))),
  (56929, Witness.square 5 (true, [2732593, 1366297, 683149])),
  (56951, Witness.square 5 (true, [2733649])),
  (56993, Witness.collision 7 (Supplier.successor (true, [1481819, 24697, 233, 13])) (Supplier.successor (false, [661, 331, 83]))),
  (57047, Witness.collision 7 (Supplier.successor (true, [456377, 5851])) (Supplier.successor (true, [456377, 13]))),
  (57097, Witness.square 5 (true, [10505849]))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk233Checked : validChunk E1052SupplierPrimes.check chunk233 = true := by decide +kernel

private def chunk234 : List Row := [
  (57149, Witness.square 5 (true, [114299])),
  (57163, Witness.collision 5 (Supplier.successor (true, [914609, 709])) (Supplier.successor (true, [914609]))),
  (57173, Witness.collision 23 (Supplier.successor (true, [18867091, 137])) (Supplier.successor (true, [4230803]))),
  (57179, Witness.collision 11 (Supplier.successor (true, [457433, 197])) (Supplier.successor (true, [457433, 43]))),
  (57191, Witness.square 7 (true, [8578651, 112877, 6271])),
  (57193, Witness.square 11 (true, [8807723, 81553]))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk234Checked : validChunk E1052SupplierPrimes.check chunk234 = true := by decide +kernel

private def chunk235 : List Row := [
  (57287, Witness.collision 67 (Supplier.successor (true, [11457401])) Supplier.threeSeed),
  (57301, Witness.collision 19 (Supplier.successor (true, [2406643, 5623, 37])) (Supplier.successor (true, [2406643, 5623]))),
  (57329, Witness.square 7 (true, [114659])),
  (57367, Witness.square 7 (true, [5507233, 587])),
  (57413, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [114827]))),
  (57503, Witness.collision 83 (Supplier.successor (true, [345019, 1327])) (Supplier.successor (false, [661, 331])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk235Checked : validChunk E1052SupplierPrimes.check chunk235 = true := by decide +kernel

private def chunk236 : List Row := [
  (57667, Witness.square 13 (true, [13724747, 127081, 63541, 31771])),
  (57679, Witness.collision 5 (Supplier.successor (true, [4037531, 4259])) (Supplier.successor (true, [4037531, 79]))),
  (57713, Witness.square 7 (true, [6925561])),
  (57737, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [5542753]))),
  (57751, Witness.collision 67 (Supplier.successor (true, [12820723, 1741])) Supplier.threeSeed),
  (57773, Witness.collision 11 (Supplier.successor (true, [8781497, 44351])) (Supplier.successor (true, [8781497])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk236Checked : validChunk E1052SupplierPrimes.check chunk236 = true := by decide +kernel

private def chunk237 : List Row := [
  (57781, Witness.collision 17 (Supplier.successor (true, [1040059])) (Supplier.successor (false, [67]))),
  (57791, Witness.collision 7 (Supplier.successor (true, [5894683, 1473671, 61403])) (Supplier.successor (false, [661, 331, 83]))),
  (57809, Witness.collision 17 (Supplier.successor (true, [12602363, 1050197, 101])) (Supplier.successor (false, [67]))),
  (57847, Witness.square 5 (true, [10643849])),
  (57881, Witness.collision 11 (Supplier.successor (true, [115763, 877, 439])) (Supplier.successor (true, [115763]))),
  (57923, Witness.collision 5 (Supplier.successor (true, [347539, 17377, 8689])) (Supplier.successor (true, [347539])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk237Checked : validChunk E1052SupplierPrimes.check chunk237 = true := by decide +kernel

private def chunk238 : List Row := [
  (57947, Witness.square 7 (true, [811259, 4507])),
  (58013, Witness.square 7 (true, [116027, 293])),
  (58043, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [1741291]))),
  (58049, Witness.square 5 (true, [116099])),
  (58171, Witness.collision 17 (Supplier.successor (true, [2675867])) (Supplier.successor (false, [67]))),
  (58229, Witness.collision 83 (Supplier.successor (false, [661, 331])) (Supplier.successor (true, [1048123])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk238Checked : validChunk E1052SupplierPrimes.check chunk238 = true := by decide +kernel

private def chunk239 : List Row := [
  (58231, Witness.collision 7 (Supplier.successor (true, [349387, 6719])) (Supplier.successor (true, [349387, 13]))),
  (58237, Witness.square 17 (true, [582371, 2311])),
  (58243, Witness.square 5 (true, [16657499])),
  (58313, Witness.square 13 (true, [2449147])),
  (58363, Witness.collision 5 (Supplier.successor (true, [350179, 17509])) (Supplier.successor (true, [350179]))),
  (58379, Witness.square 11 (true, [10624979, 2903]))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk239Checked : validChunk E1052SupplierPrimes.check chunk239 = true := by decide +kernel

private def chunk240 : List Row := [
  (58427, Witness.collision 17 (Supplier.successor (true, [350563, 87641, 541, 271])) (Supplier.successor (false, [67]))),
  (58441, Witness.collision 19 (Supplier.successor (true, [11220673, 379])) (Supplier.successor (true, [11220673, 113]))),
  (58451, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [4208473, 44771]))),
  (58511, Witness.collision 5 (Supplier.successor (true, [3627683, 100769, 3359])) (Supplier.successor (true, [3627683, 100769]))),
  (58543, Witness.collision 7 (Supplier.successor (true, [351259, 13])) (Supplier.successor (true, [351259]))),
  (58567, Witness.collision 5 (Supplier.successor (true, [10190659, 8353, 4177, 2089])) (Supplier.successor (true, [10190659])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk240Checked : validChunk E1052SupplierPrimes.check chunk240 = true := by decide +kernel

private def chunk241 : List Row := [
  (58573, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [21086281]))),
  (58579, Witness.collision 7 (Supplier.successor (true, [8435377, 461])) (Supplier.successor (true, [8435377]))),
  (58657, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [586571]))),
  (58687, Witness.collision 7 (Supplier.successor (true, [352123, 1873, 937])) (Supplier.successor (false, [661, 331, 83]))),
  (58711, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [352267]))),
  (58763, Witness.square 17 (true, [352579]))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk241Checked : validChunk E1052SupplierPrimes.check chunk241 = true := by decide +kernel

private def chunk242 : List Row := [
  (58889, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [117779, 13]))),
  (58901, Witness.collision 5 (Supplier.successor (true, [471209, 139])) (Supplier.successor (true, [471209]))),
  (58907, Witness.square 5 (true, [824699])),
  (58937, Witness.collision 11 (Supplier.successor (true, [5304331, 4157])) (Supplier.successor (true, [5304331]))),
  (58963, Witness.square 5 (true, [14504899])),
  (58979, Witness.collision 7 (Supplier.successor (true, [1415497, 101107])) (Supplier.successor (true, [1415497])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk242Checked : validChunk E1052SupplierPrimes.check chunk242 = true := by decide +kernel

private def chunk243 : List Row := [
  (59009, Witness.collision 11 (Supplier.successor (true, [6727027])) (Supplier.successor (true, [2832433]))),
  (59023, Witness.collision 17 (Supplier.successor (true, [14165521])) (Supplier.successor (false, [67]))),
  (59077, Witness.collision 7 (Supplier.successor (true, [590771, 13])) (Supplier.successor (true, [590771]))),
  (59083, Witness.square 7 (true, [9807779, 5273, 293])),
  (59107, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [354643, 88661]))),
  (59113, Witness.collision 19 (Supplier.successor (true, [2364521, 37])) (Supplier.successor (true, [945809, 113])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk243Checked : validChunk E1052SupplierPrimes.check chunk243 = true := by decide +kernel

private def chunk244 : List Row := [
  (59119, Witness.square 5 (true, [1773571, 14303, 149])),
  (59167, Witness.collision 83 (Supplier.successor (true, [3195019, 1493])) (Supplier.successor (false, [661, 331]))),
  (59197, Witness.collision 5 (Supplier.successor (true, [3907003, 2767, 173, 29])) (Supplier.successor (true, [3907003, 353, 59]))),
  (59239, Witness.collision 5 (Supplier.successor (true, [1421737, 1109, 37, 19])) (Supplier.successor (true, [1421737, 1109]))),
  (59369, Witness.collision 5 (Supplier.successor (true, [118739, 1979])) (Supplier.successor (true, [118739]))),
  (59393, Witness.collision 5 (Supplier.successor (true, [118787, 521, 29])) (Supplier.successor (true, [118787, 19])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk244Checked : validChunk E1052SupplierPrimes.check chunk244 = true := by decide +kernel

private def chunk245 : List Row := [
  (59407, Witness.square 13 (true, [356443, 8101, 4051, 1013])),
  (59417, Witness.collision 11 (Supplier.successor (true, [1069507, 109])) (Supplier.successor (true, [1069507]))),
  (59443, Witness.square 7 (true, [951089])),
  (59453, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [1902497, 13]))),
  (59473, Witness.collision 7 (Supplier.successor (true, [2378921, 13])) (Supplier.successor (true, [2378921]))),
  (59513, Witness.collision 7 (Supplier.successor (true, [119027, 13])) (Supplier.successor (true, [119027])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk245Checked : validChunk E1052SupplierPrimes.check chunk245 = true := by decide +kernel

private def chunk246 : List Row := [
  (59581, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [953297, 251]))),
  (59621, Witness.collision 5 (Supplier.successor (true, [119243, 19])) (Supplier.successor (true, [10016329]))),
  (59651, Witness.collision 7 (Supplier.successor (true, [477209, 15907, 41])) (Supplier.successor (false, [661, 331, 83]))),
  (59747, Witness.square 7 (true, [358483])),
  (59771, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [478169]))),
  (59833, Witness.collision 83 (Supplier.successor (true, [19744891, 159233, 26539, 1327])) (Supplier.successor (false, [661, 331])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk246Checked : validChunk E1052SupplierPrimes.check chunk246 = true := by decide +kernel

private def chunk247 : List Row := [
  (59981, Witness.square 313 (true, [5878139])),
  (60077, Witness.square 5 (true, [1441849])),
  (60089, Witness.collision 7 (Supplier.successor (true, [2523739, 491, 41])) (Supplier.successor (false, [661, 331, 83]))),
  (60091, Witness.collision 5 (Supplier.successor (true, [14782387, 99881, 179])) (Supplier.successor (true, [14782387, 37, 19]))),
  (60149, Witness.square 5 (true, [120299])),
  (60161, Witness.collision 5 (Supplier.successor (true, [20214097, 7841, 1307, 109])) (Supplier.successor (true, [20214097, 1289])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk247Checked : validChunk E1052SupplierPrimes.check chunk247 = true := by decide +kernel

private def chunk248 : List Row := [
  (60257, Witness.collision 7 (Supplier.successor (true, [11689859, 13])) (Supplier.successor (true, [11689859]))),
  (60293, Witness.collision 7 (Supplier.successor (true, [120587, 13])) (Supplier.successor (true, [5426371]))),
  (60331, Witness.square 7 (true, [8567003, 713917, 356959, 97])),
  (60383, Witness.collision 11 (Supplier.successor (true, [7608259, 34583])) (Supplier.successor (true, [7608259]))),
  (60413, Witness.collision 7 (Supplier.successor (true, [15949033, 613, 307])) (Supplier.successor (false, [661, 331, 83]))),
  (60443, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [14868979])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk248Checked : validChunk E1052SupplierPrimes.check chunk248 = true := by decide +kernel

private def chunk249 : List Row := [
  (60449, Witness.square 5 (true, [120899])),
  (60457, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [16927961, 503]))),
  (60509, Witness.collision 5 (Supplier.successor (true, [121019, 2017, 1009])) (Supplier.successor (true, [121019]))),
  (60589, Witness.collision 11 (Supplier.successor (true, [2544739, 43])) (Supplier.successor (true, [2544739]))),
  (60637, Witness.collision 7 (Supplier.successor (true, [5336057, 13])) (Supplier.successor (true, [5336057]))),
  (60689, Witness.square 17 (true, [121379]))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk249Checked : validChunk E1052SupplierPrimes.check chunk249 = true := by decide +kernel

private def chunk250 : List Row := [
  (60757, Witness.square 11 (true, [972113])),
  (60761, Witness.collision 7 (Supplier.successor (true, [121523, 41])) (Supplier.successor (true, [121523, 13]))),
  (60773, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [121547]))),
  (60779, Witness.square 5 (true, [3768299])),
  (60821, Witness.square 7 (true, [486569])),
  (61001, Witness.collision 5 (Supplier.successor (true, [7320121, 2069])) (Supplier.successor (true, [7320121, 29])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk250Checked : validChunk E1052SupplierPrimes.check chunk250 = true := by decide +kernel

private def chunk251 : List Row := [
  (61007, Witness.collision 7 (Supplier.successor (true, [488057, 81343, 41])) (Supplier.successor (false, [661, 331, 83]))),
  (61027, Witness.square 5 (true, [1464649])),
  (61121, Witness.square 11 (true, [2567083, 49367])),
  (61169, Witness.square 5 (true, [14802899])),
  (61211, Witness.collision 5 (Supplier.successor (true, [489689, 5441, 907, 227, 19])) (Supplier.successor (true, [489689]))),
  (61261, Witness.collision 17 (Supplier.successor (true, [612611])) (Supplier.successor (false, [67])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk251Checked : validChunk E1052SupplierPrimes.check chunk251 = true := by decide +kernel

private def chunk252 : List Row := [
  (61283, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [10785809]))),
  (61339, Witness.square 7 (true, [12758513, 1567])),
  (61403, Witness.collision 83 (Supplier.successor (true, [6754331, 1493])) (Supplier.successor (false, [661, 331]))),
  (61409, Witness.collision 5 (Supplier.successor (true, [122819, 89])) (Supplier.successor (true, [122819]))),
  (61463, Witness.square 29 (true, [1475113])),
  (61469, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [19301267])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk252Checked : validChunk E1052SupplierPrimes.check chunk252 = true := by decide +kernel

private def chunk253 : List Row := [
  (61543, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [984689]))),
  (61559, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [1969889, 13]))),
  (61651, Witness.square 5 (true, [12206899])),
  (61667, Witness.collision 7 (Supplier.successor (true, [370003, 233, 13])) (Supplier.successor (false, [661, 331, 83]))),
  (61687, Witness.collision 11 (Supplier.successor (true, [17765857, 807539, 43])) (Supplier.successor (true, [17765857]))),
  (61703, Witness.collision 5 (Supplier.successor (true, [5306459, 59])) (Supplier.successor (true, [5306459])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk253Checked : validChunk E1052SupplierPrimes.check chunk253 = true := by decide +kernel

private def chunk254 : List Row := [
  (61723, Witness.collision 5 (Supplier.successor (true, [1481353, 5569])) (Supplier.successor (true, [1481353, 19]))),
  (61781, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [4077547, 27551]))),
  (61837, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [5565331, 47977]))),
  (61861, Witness.collision 7 (Supplier.successor (true, [2598163, 649541, 3733, 1867, 467, 13])) (Supplier.successor (false, [661, 331, 83]))),
  (61961, Witness.square 5 (true, [123923, 449])),
  (62003, Witness.collision 5 (Supplier.successor (true, [14880721, 8009])) (Supplier.successor (true, [14880721, 929])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk254Checked : validChunk E1052SupplierPrimes.check chunk254 = true := by decide +kernel

private def chunk255 : List Row := [
  (62053, Witness.square 7 (true, [620531, 1567])),
  (62081, Witness.collision 5 (Supplier.successor (true, [7946369, 19])) (Supplier.successor (true, [7946369]))),
  (62129, Witness.collision 1491097 (Supplier.successor (true, [2982193])) Supplier.twoSeed),
  (62137, Witness.collision 7 (Supplier.successor (true, [13048771, 296563, 491, 41])) (Supplier.successor (false, [661, 331, 83]))),
  (62143, Witness.square 13 (true, [6960017, 89231])),
  (62213, Witness.collision 17 (Supplier.successor (true, [124427, 10369])) (Supplier.successor (false, [67])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk255Checked : validChunk E1052SupplierPrimes.check chunk255 = true := by decide +kernel

private def chunk256 : List Row := [
  (62233, Witness.collision 7 (Supplier.successor (true, [11948737, 5974369, 597437, 33191, 461])) (Supplier.successor (false, [661, 331, 83]))),
  (62327, Witness.square 7 (true, [373963, 93491])),
  (62347, Witness.collision 7 (Supplier.successor (true, [17955937, 13])) (Supplier.successor (true, [17955937]))),
  (62423, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [1872691, 468173]))),
  (62459, Witness.collision 661 (Supplier.successor (true, [499673, 11897])) Supplier.threeSeed),
  (62507, Witness.collision 5 (Supplier.successor (true, [375043, 93761, 5209, 521, 29])) (Supplier.successor (true, [375043, 93761, 5209])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk256Checked : validChunk E1052SupplierPrimes.check chunk256 = true := by decide +kernel

private def chunk257 : List Row := [
  (62549, Witness.square 5 (true, [500393, 83399])),
  (62603, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [876443, 73037]))),
  (62639, Witness.collision 17 (Supplier.successor (true, [17037809, 63103])) (Supplier.successor (false, [67]))),
  (62653, Witness.collision 7 (Supplier.successor (true, [12029377, 82393, 13])) (Supplier.successor (false, [661, 331, 83]))),
  (62683, Witness.square 5 (true, [376099])),
  (62761, Witness.collision 5 (Supplier.successor (true, [627611, 52301, 379, 19])) (Supplier.successor (true, [627611, 52301, 379])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk257Checked : validChunk E1052SupplierPrimes.check chunk257 = true := by decide +kernel

private def chunk258 : List Row := [
  (62773, Witness.square 7 (true, [1506553])),
  (62869, Witness.collision 7 (Supplier.successor (true, [7544281, 3772141, 5531, 461])) (Supplier.successor (false, [661, 331, 83]))),
  (62927, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [377563, 8581]))),
  (62939, Witness.square 7 (true, [881147, 97])),
  (62971, Witness.collision 7 (Supplier.successor (true, [377827, 277, 139])) (Supplier.successor (false, [661, 331, 83]))),
  (62981, Witness.square 5 (true, [125963, 3499]))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk258Checked : validChunk E1052SupplierPrimes.check chunk258 = true := by decide +kernel

private def chunk259 : List Row := [
  (62983, Witness.collision 5 (Supplier.successor (true, [1007729, 11197, 509])) (Supplier.successor (true, [1007729]))),
  (63079, Witness.collision 5 (Supplier.successor (true, [4920163, 1579])) (Supplier.successor (true, [4920163, 19]))),
  (63097, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [8581193, 433]))),
  (63103, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [378619, 1721]))),
  (63113, Witness.collision 67 (Supplier.successor (true, [126227])) Supplier.threeSeed),
  (63367, Witness.square 7 (true, [2534681, 1861]))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk259Checked : validChunk E1052SupplierPrimes.check chunk259 = true := by decide +kernel

private def chunk260 : List Row := [
  (63409, Witness.square 5 (true, [634091, 997, 499])),
  (63421, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [634211, 223]))),
  (63473, Witness.square 11 (true, [2665867, 666467])),
  (63587, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [5468483]))),
  (63601, Witness.collision 7 (Supplier.successor (true, [3688859])) (Supplier.successor (true, [1017617]))),
  (63671, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [1910131])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk260Checked : validChunk E1052SupplierPrimes.check chunk260 = true := by decide +kernel

private def chunk261 : List Row := [
  (63709, Witness.square 7 (true, [16819177, 193, 97])),
  (63727, Witness.collision 17 (Supplier.successor (true, [382363])) (Supplier.successor (false, [67]))),
  (63761, Witness.square 7 (true, [510089])),
  (63823, Witness.collision 13 (Supplier.successor (true, [382939, 467])) (Supplier.successor (true, [1914691]))),
  (63839, Witness.square 5 (true, [2042849])),
  (63841, Witness.collision 11 (Supplier.successor (true, [1021457, 170243, 4729, 43])) (Supplier.successor (true, [1021457, 170243, 4729])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk261Checked : validChunk E1052SupplierPrimes.check chunk261 = true := by decide +kernel

private def chunk262 : List Row := [
  (63863, Witness.square 7 (true, [383179])),
  (63929, Witness.collision 7 (Supplier.successor (true, [127859, 2131, 13])) (Supplier.successor (false, [661, 331, 83]))),
  (64081, Witness.square 7 (true, [1153459])),
  (64151, Witness.collision 17 (Supplier.successor (true, [23094361, 11547181])) (Supplier.successor (false, [67]))),
  (64153, Witness.collision 17 (Supplier.successor (true, [7185137, 20297])) (Supplier.successor (false, [67]))),
  (64171, Witness.collision 17 (Supplier.successor (true, [2951867, 245989])) (Supplier.successor (false, [67])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk262Checked : validChunk E1052SupplierPrimes.check chunk262 = true := by decide +kernel

private def chunk263 : List Row := [
  (64217, Witness.collision 13 (Supplier.successor (true, [1155907, 22229])) (Supplier.successor (true, [1155907]))),
  (64223, Witness.collision 31 (Supplier.successor (true, [899123, 2417])) (Supplier.successor (true, [899123]))),
  (64237, Witness.collision 17 (Supplier.successor (true, [2569481])) (Supplier.successor (false, [67]))),
  (64301, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [128603]))),
  (64373, Witness.collision 5 (Supplier.successor (true, [128747, 10729, 29])) (Supplier.successor (true, [128747, 10729]))),
  (64403, Witness.collision 5 (Supplier.successor (true, [3606569, 3643, 911, 19])) (Supplier.successor (true, [3606569])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk263Checked : validChunk E1052SupplierPrimes.check chunk263 = true := by decide +kernel

private def chunk264 : List Row := [
  (64553, Witness.square 7 (true, [15492721])),
  (64627, Witness.square 5 (true, [1551049])),
  (64633, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [2197523]))),
  (64667, Witness.collision 5 (Supplier.successor (true, [3621353, 54869])) (Supplier.successor (true, [3492019]))),
  (64693, Witness.collision 17 (Supplier.successor (true, [2717107, 679277, 113213, 18869])) (Supplier.successor (false, [67]))),
  (64709, Witness.square 5 (true, [4659049]))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk264Checked : validChunk E1052SupplierPrimes.check chunk264 = true := by decide +kernel

private def chunk265 : List Row := [
  (64793, Witness.square 5 (true, [129587, 10799])),
  (64853, Witness.collision 7 (Supplier.successor (true, [129707, 1201, 601])) (Supplier.successor (false, [661, 331, 83]))),
  (64901, Witness.collision 17 (Supplier.successor (true, [129803, 373])) (Supplier.successor (false, [67]))),
  (64937, Witness.collision 7 (Supplier.successor (true, [5844331, 167])) (Supplier.successor (true, [5844331, 13]))),
  (65029, Witness.square 17 (true, [650291, 1153, 577])),
  (65053, Witness.collision 67 (Supplier.successor (true, [7416043, 1854011, 154501])) Supplier.threeSeed)]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk265Checked : validChunk E1052SupplierPrimes.check chunk265 = true := by decide +kernel

private def chunk266 : List Row := [
  (65101, Witness.collision 7 (Supplier.successor (true, [6249697, 13])) (Supplier.successor (true, [6249697]))),
  (65129, Witness.collision 7 (Supplier.successor (true, [130259, 167])) (Supplier.successor (true, [130259, 13]))),
  (65183, Witness.square 7 (true, [1955491])),
  (65239, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [5741033, 13]))),
  (65309, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [130619]))),
  (65327, Witness.square 11 (true, [914579, 5081]))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk266Checked : validChunk E1052SupplierPrimes.check chunk266 = true := by decide +kernel

private def chunk267 : List Row := [
  (65371, Witness.collision 7 (Supplier.successor (true, [1438163, 13])) (Supplier.successor (true, [1438163]))),
  (65393, Witness.collision 7 (Supplier.successor (false, [661, 331, 83])) (Supplier.successor (true, [130787]))),
  (65407, Witness.collision 17 (Supplier.successor (true, [392443, 7547])) (Supplier.successor (false, [67]))),
  (65437, Witness.collision 7 (Supplier.successor (true, [1046993, 433])) (Supplier.successor (true, [1046993, 13])))]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 5500000 in
private theorem chunk267Checked : validChunk E1052SupplierPrimes.check chunk267 = true := by decide +kernel

private def exclusionChunks : List (List Row) := [chunk0, chunk1, chunk2, chunk3, chunk4, chunk5, chunk6, chunk7, chunk8, chunk9, chunk10, chunk11, chunk12, chunk13, chunk14, chunk15, chunk16, chunk17, chunk18, chunk19, chunk20, chunk21, chunk22, chunk23, chunk24, chunk25, chunk26, chunk27, chunk28, chunk29, chunk30, chunk31, chunk32, chunk33, chunk34, chunk35, chunk36, chunk37, chunk38, chunk39, chunk40, chunk41, chunk42, chunk43, chunk44, chunk45, chunk46, chunk47, chunk48, chunk49, chunk50, chunk51, chunk52, chunk53, chunk54, chunk55, chunk56, chunk57, chunk58, chunk59, chunk60, chunk61, chunk62, chunk63, chunk64, chunk65, chunk66, chunk67, chunk68, chunk69, chunk70, chunk71, chunk72, chunk73, chunk74, chunk75, chunk76, chunk77, chunk78, chunk79, chunk80, chunk81, chunk82, chunk83, chunk84, chunk85, chunk86, chunk87, chunk88, chunk89, chunk90, chunk91, chunk92, chunk93, chunk94, chunk95, chunk96, chunk97, chunk98, chunk99, chunk100, chunk101, chunk102, chunk103, chunk104, chunk105, chunk106, chunk107, chunk108, chunk109, chunk110, chunk111, chunk112, chunk113, chunk114, chunk115, chunk116, chunk117, chunk118, chunk119, chunk120, chunk121, chunk122, chunk123, chunk124, chunk125, chunk126, chunk127, chunk128, chunk129, chunk130, chunk131, chunk132, chunk133, chunk134, chunk135, chunk136, chunk137, chunk138, chunk139, chunk140, chunk141, chunk142, chunk143, chunk144, chunk145, chunk146, chunk147, chunk148, chunk149, chunk150, chunk151, chunk152, chunk153, chunk154, chunk155, chunk156, chunk157, chunk158, chunk159, chunk160, chunk161, chunk162, chunk163, chunk164, chunk165, chunk166, chunk167, chunk168, chunk169, chunk170, chunk171, chunk172, chunk173, chunk174, chunk175, chunk176, chunk177, chunk178, chunk179, chunk180, chunk181, chunk182, chunk183, chunk184, chunk185, chunk186, chunk187, chunk188, chunk189, chunk190, chunk191, chunk192, chunk193, chunk194, chunk195, chunk196, chunk197, chunk198, chunk199, chunk200, chunk201, chunk202, chunk203, chunk204, chunk205, chunk206, chunk207, chunk208, chunk209, chunk210, chunk211, chunk212, chunk213, chunk214, chunk215, chunk216, chunk217, chunk218, chunk219, chunk220, chunk221, chunk222, chunk223, chunk224, chunk225, chunk226, chunk227, chunk228, chunk229, chunk230, chunk231, chunk232, chunk233, chunk234, chunk235, chunk236, chunk237, chunk238, chunk239, chunk240, chunk241, chunk242, chunk243, chunk244, chunk245, chunk246, chunk247, chunk248, chunk249, chunk250, chunk251, chunk252, chunk253, chunk254, chunk255, chunk256, chunk257, chunk258, chunk259, chunk260, chunk261, chunk262, chunk263, chunk264, chunk265, chunk266, chunk267]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem all_checked (rows : List Row) (member : rows ∈ exclusionChunks) :
    validChunk E1052SupplierPrimes.check rows = true := by
  simp only [exclusionChunks, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact chunk0Checked
  · exact chunk1Checked
  · exact chunk2Checked
  · exact chunk3Checked
  · exact chunk4Checked
  · exact chunk5Checked
  · exact chunk6Checked
  · exact chunk7Checked
  · exact chunk8Checked
  · exact chunk9Checked
  · exact chunk10Checked
  · exact chunk11Checked
  · exact chunk12Checked
  · exact chunk13Checked
  · exact chunk14Checked
  · exact chunk15Checked
  · exact chunk16Checked
  · exact chunk17Checked
  · exact chunk18Checked
  · exact chunk19Checked
  · exact chunk20Checked
  · exact chunk21Checked
  · exact chunk22Checked
  · exact chunk23Checked
  · exact chunk24Checked
  · exact chunk25Checked
  · exact chunk26Checked
  · exact chunk27Checked
  · exact chunk28Checked
  · exact chunk29Checked
  · exact chunk30Checked
  · exact chunk31Checked
  · exact chunk32Checked
  · exact chunk33Checked
  · exact chunk34Checked
  · exact chunk35Checked
  · exact chunk36Checked
  · exact chunk37Checked
  · exact chunk38Checked
  · exact chunk39Checked
  · exact chunk40Checked
  · exact chunk41Checked
  · exact chunk42Checked
  · exact chunk43Checked
  · exact chunk44Checked
  · exact chunk45Checked
  · exact chunk46Checked
  · exact chunk47Checked
  · exact chunk48Checked
  · exact chunk49Checked
  · exact chunk50Checked
  · exact chunk51Checked
  · exact chunk52Checked
  · exact chunk53Checked
  · exact chunk54Checked
  · exact chunk55Checked
  · exact chunk56Checked
  · exact chunk57Checked
  · exact chunk58Checked
  · exact chunk59Checked
  · exact chunk60Checked
  · exact chunk61Checked
  · exact chunk62Checked
  · exact chunk63Checked
  · exact chunk64Checked
  · exact chunk65Checked
  · exact chunk66Checked
  · exact chunk67Checked
  · exact chunk68Checked
  · exact chunk69Checked
  · exact chunk70Checked
  · exact chunk71Checked
  · exact chunk72Checked
  · exact chunk73Checked
  · exact chunk74Checked
  · exact chunk75Checked
  · exact chunk76Checked
  · exact chunk77Checked
  · exact chunk78Checked
  · exact chunk79Checked
  · exact chunk80Checked
  · exact chunk81Checked
  · exact chunk82Checked
  · exact chunk83Checked
  · exact chunk84Checked
  · exact chunk85Checked
  · exact chunk86Checked
  · exact chunk87Checked
  · exact chunk88Checked
  · exact chunk89Checked
  · exact chunk90Checked
  · exact chunk91Checked
  · exact chunk92Checked
  · exact chunk93Checked
  · exact chunk94Checked
  · exact chunk95Checked
  · exact chunk96Checked
  · exact chunk97Checked
  · exact chunk98Checked
  · exact chunk99Checked
  · exact chunk100Checked
  · exact chunk101Checked
  · exact chunk102Checked
  · exact chunk103Checked
  · exact chunk104Checked
  · exact chunk105Checked
  · exact chunk106Checked
  · exact chunk107Checked
  · exact chunk108Checked
  · exact chunk109Checked
  · exact chunk110Checked
  · exact chunk111Checked
  · exact chunk112Checked
  · exact chunk113Checked
  · exact chunk114Checked
  · exact chunk115Checked
  · exact chunk116Checked
  · exact chunk117Checked
  · exact chunk118Checked
  · exact chunk119Checked
  · exact chunk120Checked
  · exact chunk121Checked
  · exact chunk122Checked
  · exact chunk123Checked
  · exact chunk124Checked
  · exact chunk125Checked
  · exact chunk126Checked
  · exact chunk127Checked
  · exact chunk128Checked
  · exact chunk129Checked
  · exact chunk130Checked
  · exact chunk131Checked
  · exact chunk132Checked
  · exact chunk133Checked
  · exact chunk134Checked
  · exact chunk135Checked
  · exact chunk136Checked
  · exact chunk137Checked
  · exact chunk138Checked
  · exact chunk139Checked
  · exact chunk140Checked
  · exact chunk141Checked
  · exact chunk142Checked
  · exact chunk143Checked
  · exact chunk144Checked
  · exact chunk145Checked
  · exact chunk146Checked
  · exact chunk147Checked
  · exact chunk148Checked
  · exact chunk149Checked
  · exact chunk150Checked
  · exact chunk151Checked
  · exact chunk152Checked
  · exact chunk153Checked
  · exact chunk154Checked
  · exact chunk155Checked
  · exact chunk156Checked
  · exact chunk157Checked
  · exact chunk158Checked
  · exact chunk159Checked
  · exact chunk160Checked
  · exact chunk161Checked
  · exact chunk162Checked
  · exact chunk163Checked
  · exact chunk164Checked
  · exact chunk165Checked
  · exact chunk166Checked
  · exact chunk167Checked
  · exact chunk168Checked
  · exact chunk169Checked
  · exact chunk170Checked
  · exact chunk171Checked
  · exact chunk172Checked
  · exact chunk173Checked
  · exact chunk174Checked
  · exact chunk175Checked
  · exact chunk176Checked
  · exact chunk177Checked
  · exact chunk178Checked
  · exact chunk179Checked
  · exact chunk180Checked
  · exact chunk181Checked
  · exact chunk182Checked
  · exact chunk183Checked
  · exact chunk184Checked
  · exact chunk185Checked
  · exact chunk186Checked
  · exact chunk187Checked
  · exact chunk188Checked
  · exact chunk189Checked
  · exact chunk190Checked
  · exact chunk191Checked
  · exact chunk192Checked
  · exact chunk193Checked
  · exact chunk194Checked
  · exact chunk195Checked
  · exact chunk196Checked
  · exact chunk197Checked
  · exact chunk198Checked
  · exact chunk199Checked
  · exact chunk200Checked
  · exact chunk201Checked
  · exact chunk202Checked
  · exact chunk203Checked
  · exact chunk204Checked
  · exact chunk205Checked
  · exact chunk206Checked
  · exact chunk207Checked
  · exact chunk208Checked
  · exact chunk209Checked
  · exact chunk210Checked
  · exact chunk211Checked
  · exact chunk212Checked
  · exact chunk213Checked
  · exact chunk214Checked
  · exact chunk215Checked
  · exact chunk216Checked
  · exact chunk217Checked
  · exact chunk218Checked
  · exact chunk219Checked
  · exact chunk220Checked
  · exact chunk221Checked
  · exact chunk222Checked
  · exact chunk223Checked
  · exact chunk224Checked
  · exact chunk225Checked
  · exact chunk226Checked
  · exact chunk227Checked
  · exact chunk228Checked
  · exact chunk229Checked
  · exact chunk230Checked
  · exact chunk231Checked
  · exact chunk232Checked
  · exact chunk233Checked
  · exact chunk234Checked
  · exact chunk235Checked
  · exact chunk236Checked
  · exact chunk237Checked
  · exact chunk238Checked
  · exact chunk239Checked
  · exact chunk240Checked
  · exact chunk241Checked
  · exact chunk242Checked
  · exact chunk243Checked
  · exact chunk244Checked
  · exact chunk245Checked
  · exact chunk246Checked
  · exact chunk247Checked
  · exact chunk248Checked
  · exact chunk249Checked
  · exact chunk250Checked
  · exact chunk251Checked
  · exact chunk252Checked
  · exact chunk253Checked
  · exact chunk254Checked
  · exact chunk255Checked
  · exact chunk256Checked
  · exact chunk257Checked
  · exact chunk258Checked
  · exact chunk259Checked
  · exact chunk260Checked
  · exact chunk261Checked
  · exact chunk262Checked
  · exact chunk263Checked
  · exact chunk264Checked
  · exact chunk265Checked
  · exact chunk266Checked
  · exact chunk267Checked

private def excludedExponents : Finset ℕ :=
  (exclusionChunks.flatMap (List.map Prod.fst)).toFinset

theorem new_exclusions {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (only : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) (eleven : n.factorization 3 = 11)
    (odd : padicValNat 2 n % 2 = 1) : ∀ d ∈ excludedExponents, ¬ d ∣ padicValNat 2 n := by
  intro d member
  obtain ⟨rows, inChunks, inRows⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp member)
  exact chunk_excludes E1052SupplierPrimes.check_sound (all_checked rows inChunks)
    perfect only eleven odd d inRows

end E1052OddSupplierScout

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R2_H1_R1_H1_R1

open E1052OddSupplierScout
open Finset

/-- The original low-weight inputs with the checked divisor exclusions added. -/
private def Admissible (n : ℕ) : Prop :=
  let a := padicValNat 2 n
  let w := (a.primeFactorsList.filter (fun p => p%3=0)).length + (a.primeFactorsList.filter (fun p => p%3=2)).length
  let S := n.primeFactors.filter (fun q => q ≠ 5 ∧ (q%24=5 ∨ q%24=23))
  Erdos1052.IsUnitaryPerfect n ∧ (∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) ∧
  n.factorization 3=11 ∧
  (∀ d∈({10,12,14,18,20,22,24,25,26,27,28,29,32,33,34,35,37,38,39,45,46,48,51,52,55,56,57,59,62,63,64,65,67,68,69,74,76,77,80,82,83,85,86,91,94,95,97,106,112,115,116,118,119,121,122,123,124,131,133,134,141,142,143,146,147,149,152,155,157} : Finset ℕ), a%(2*d)≠d) ∧
  (∀ d∈({4,16} : Finset ℕ), a%(2*d)≠d) ∧
  (∀ d∈({6,15,17,19,21,41,107,113,159,166,173,178,194,200,202,206,213,214,218,226,227,232,233,237,239,241,248,253,254,263,267,274,278,279,283,293,296,298,299,301,305,309,326,327,329,331,337,341,344,365,367,373,381,382,386,394,395,397,398} : Finset ℕ), a%(2*d)≠d) ∧
  (∀ d∈({419,421,446,454,458,461,466,499,502,509,526,536,538,541,542,554,557,562,569,577,586,607,614,617,622,626,641,659,661,662,674,683,698,712,718,727,746,751,758,766,769,773,776,778,787,794,797,807,808,809,813,818,821,823,824,838,856,862,866,877,878,881,883,887,898,904,911,914,922,933,934,937,941,947,967,971,974,977,997,998} : Finset ℕ), a%(2*d)≠d) ∧
  5∣n ∧ 1000^6<a ∧ a%2=1 ∧
  (¬∀p∈a.primeFactors, p≤1000 ∧ p%3≠1) ∧
  w + (if 11∣n ∧ ¬5∣a then 1 else 0) + (∑ q ∈ S, (q+1).factorization 3) ≤ 6 ∧
  w≤3 ∧ ¬ (w = 3 ∧ 9 ∣ a) ∧ (a.primeFactors.filter (fun l => 5 ≤ l)).card ≤ 7 ∧
  (¬ 49 ∣ a) ∧ (∀ d ∈ excludedExponents, ¬ d ∣ a)

/-- Uniform bound when the prime support of the exponent is in the remaining finite range. -/
def H1 : Prop := ∃ bound : ℕ, ∀ n : ℕ, Admissible n →
  (∀ p ∈ (padicValNat 2 n).primeFactors, p ≤ 65535) → padicValNat 2 n ≤ bound

/-- Uniform bound when at least one prime divisor of the exponent lies beyond the sieve. -/
def H2 : Prop := ∃ bound : ℕ, ∀ n : ℕ, Admissible n →
  (∃ p ∈ (padicValNat 2 n).primeFactors, 65535 < p) → padicValNat 2 n ≤ bound

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R2_H1_R1.H1 := by
  rintro ⟨a, first⟩ ⟨b, second⟩
  refine ⟨max a b, ?_⟩
  intro n
  dsimp only
  intro perfect only eleven s1 s2 s3 s4 five big odd nonsmooth weight w3 no39 card
  have admissible : Admissible n :=
    ⟨perfect, only, eleven, s1, s2, s3, s4, five, big, odd, nonsmooth, weight, w3, no39, card,
      not_dvd_49 perfect only eleven odd, new_exclusions perfect only eleven odd⟩
  by_cases small : ∀ p ∈ (padicValNat 2 n).primeFactors, p ≤ 65535
  · exact (first n admissible small).trans (le_max_left _ _)
  · push Not at small
    exact (second n admissible small).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R2_H1_R1_H1_R1
