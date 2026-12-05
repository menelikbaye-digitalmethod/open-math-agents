import OMAStatements.S_oeis_a310936

namespace OMA.S_oeis_a310936






/-- The vertex of class s in the cell (x, y) of the translation lattice is (x, y, s). -/
abbrev V := ℤ × ℤ × Fin 24

/-- Field k of the B-bit fields packed in the natural number T, as stored. The table accessors call
the kernel's natural number primitives directly: through the operators' type-class instances the
kernel decisions take more memory. -/
def tgetN (T B k : ℕ) : ℕ := Nat.mod (Nat.shiftRight T (Nat.mul B k)) (Nat.pow 2 B)

/-- Field k of the B-bit fields packed in T, each stored as value + off. -/
def tget (T B off k : ℕ) : ℤ := Int.subNatNat (tgetN T B k) off

def CcT (s : ℕ) : ℕ :=
  match s with
  | 0 => 665730419577744248
  | 1 => 705392180279659123
  | 2 => 668273802705684050
  | 3 => 591458481164968725
  | 4 => 628649497440444148
  | 5 => 629811715556104948
  | 6 => 667002660897511125
  | 7 => 704192506727323350
  | 8 => 556738315717036623
  | 9 => 592730793418804848
  | 10 => 555539777143329425
  | 11 => 518348796334888625
  | 12 => 741384657981427348
  | 13 => 631083956875871825
  | 14 => 704193641705951925
  | 15 => 592657019738675923
  | 16 => 555538642164700850
  | 17 => 593893011534465648
  | 18 => 631120276226622000
  | 19 => 591494835982753523
  | 20 => 556810953311240750
  | 21 => 593929330885215823
  | 22 => 554376458408778450
  | 23 => 594001969586716173
  | _ => 0

/-- The potential t is Ac t * x + Bc t * y + Cc s t at (x, y, s) (packed tables). -/
def Ac (i : Fin 12) : ℤ := tget 410483691857981800 5 16 i.val

def Bc (i : Fin 12) : ℤ := tget 671872716961587500 5 16 i.val

def Cc (s : Fin 24) (i : Fin 12) : ℤ := tget (CcT s.val) 5 16 i.val

/-- The potential t at v. -/
def pot (v : V) (i : Fin 12) : ℤ := Ac i * v.1 + Bc i * v.2.1 + Cc v.2.2 i

/-- The largest potential at v. -/
def F (v : V) : ℤ := max (max (max (max (max (max (max (max (max (max (max (pot v 0) (pot v 1)) (pot v 2)) (pot v 3)) (pot v 4)) (pot v 5)) (pot v 6)) (pot v 7)) (pot v 8)) (pot v 9)) (pot v 10)) (pot v 11)

theorem le_F0 (v : V) : pot v 0 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_refl _)))))))))))
theorem le_F1 (v : V) : pot v 1 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_right _ _))))))))))
theorem le_F2 (v : V) : pot v 2 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_right _ _)))))))))
theorem le_F3 (v : V) : pot v 3 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_right _ _))))))))
theorem le_F4 (v : V) : pot v 4 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_right _ _)))))))
theorem le_F5 (v : V) : pot v 5 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_right _ _))))))
theorem le_F6 (v : V) : pot v 6 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_right _ _)))))
theorem le_F7 (v : V) : pot v 7 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_right _ _))))
theorem le_F8 (v : V) : pot v 8 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_right _ _)))
theorem le_F9 (v : V) : pot v 9 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_right _ _))
theorem le_F10 (v : V) : pot v 10 ≤ F v := le_max_of_le_left (le_max_right _ _)
theorem le_F11 (v : V) : pot v 11 ≤ F v := le_max_right _ _

theorem le_F (v : V) (i : Fin 12) : pot v i ≤ F v := by
  fin_cases i
  exacts [le_F0 v, le_F1 v, le_F2 v, le_F3 v, le_F4 v, le_F5 v, le_F6 v, le_F7 v, le_F8 v, le_F9 v, le_F10 v, le_F11 v]

theorem F_le (v : V) (t : ℤ) (h0 : pot v 0 ≤ t) (h1 : pot v 1 ≤ t) (h2 : pot v 2 ≤ t) (h3 : pot v 3 ≤ t) (h4 : pot v 4 ≤ t) (h5 : pot v 5 ≤ t) (h6 : pot v 6 ≤ t) (h7 : pot v 7 ≤ t) (h8 : pot v 8 ≤ t) (h9 : pot v 9 ≤ t) (h10 : pot v 10 ≤ t) (h11 : pot v 11 ≤ t) : F v ≤ t :=
  max_le (max_le (max_le (max_le (max_le (max_le (max_le (max_le (max_le (max_le (max_le (h0) h1) h2) h3) h4) h5) h6) h7) h8) h9) h10) h11

theorem F_le_all (v : V) (t : ℤ) (h : ∀ i, pot v i ≤ t) : F v ≤ t :=
  F_le v t (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7) (h 8) (h 9) (h 10) (h 11)

theorem max_ex {v : V} {a b : ℤ} (ha : ∃ i, a = pot v i) (hb : ∃ i, b = pot v i) :
    ∃ i, max a b = pot v i := by
  rcases max_choice a b with h | h <;> rw [h] <;> assumption

theorem exists_F (v : V) : ∃ i, F v = pot v i :=
  max_ex (max_ex (max_ex (max_ex (max_ex (max_ex (max_ex (max_ex (max_ex (max_ex (max_ex (⟨0, rfl⟩) ⟨1, rfl⟩) ⟨2, rfl⟩) ⟨3, rfl⟩) ⟨4, rfl⟩) ⟨5, rfl⟩) ⟨6, rfl⟩) ⟨7, rfl⟩) ⟨8, rfl⟩) ⟨9, rfl⟩) ⟨10, rfl⟩) ⟨11, rfl⟩

/-- The level of class s beyond which the far argument runs (the near box of class s covers the rest). -/
def R0N (s : Fin 24) : ℕ := tgetN 684672604548077765133258627088789869 5 s.val

def R0c (s : Fin 24) : ℤ := (R0N s : ℤ)

/-- The pairs (class s, potential t) and the classes whose rule, far, side and near checks are made;
the others follow by the symmetry sig. -/
def repB (s : Fin 24) (t : Fin 12) : Bool := decide (tgetN 15419934339278729659771005466881393880480468944618466602250842388720234908493290143743 1 (s.val * 12 + t.val) = 1)

def repC (s : Fin 24) : Bool := decide (tgetN 10226175 1 s.val = 1)

/-- A symmetry of order 2 of the graph that fixes v0 and permutes the potentials:
(x, y, s) ↦ (1 x + 1 y + tauX s, 0 x + (-1) y + tauY s, piS s), and potential t goes to rhoP t. -/
def piS (s : Fin 24) : Fin 24 := ⟨tgetN 982143580483373628030118872353245228 5 s.val % 24, Nat.mod_lt _ (by norm_num)⟩

def tauX (s : Fin 24) : ℤ := tget 41945459438697596634577467527 4 8 s.val

def tauY (s : Fin 24) : ℤ := tget 42585132629050598586884659337 4 8 s.val

def rhoP (t : Fin 12) : Fin 12 := ⟨tgetN 20015998343856 4 t.val % 12, Nat.mod_lt _ (by norm_num)⟩

def sig (v : V) : V :=
  (1 * v.1 + 1 * v.2.1 + tauX v.2.2, 0 * v.1 + (-1) * v.2.1 + tauY v.2.2, piS v.2.2)

/-- The change of the potential j along the edge e. -/
def dl (e : Fin 24 × Fin 24 × ℤ × ℤ) (j : Fin 12) : ℤ := Ac j * e.2.2.1 + Bc j * e.2.2.2 + Cc e.2.1 j - Cc e.1 j

/-- Along an edge e the potential j changes by dl e j. -/
theorem shift (x y : ℤ) (e : Fin 24 × Fin 24 × ℤ × ℤ) (j : Fin 12) :
    pot (x + e.2.2.1, y + e.2.2.2, e.2.1) j = pot (x, y, e.1) j + dl e j := by
  simp only [pot, dl]
  ring

theorem pair_of {a f b : ℤ} (hl : a ≤ f) (hf : f = b) : a ≤ b + 0 := by omega

theorem bound_of {r f b : ℤ} (hr : r < f) (hf : f = b) : r + 1 ≤ b := by omega

theorem not_pair2 {a b : ℤ} (h : ¬ a ≤ b + (-2)) : b ≤ a + 1 := by omega

/-- Three facts pot a_k ≤ pot b_k + t_k and a bound r ≤ pot i0 at (x, y, s), with multipliers
whose x and y parts cancel and whose constants add up to a positive number, cannot hold together. -/
theorem farkas (x y : ℤ) (s : Fin 24) (a1 b1 a2 b2 a3 b3 i0 : Fin 12) (t1 t2 t3 r l1 l2 l3 l0 : ℤ)
    (hc : 0 ≤ l1 ∧ 0 ≤ l2 ∧ 0 ≤ l3 ∧ 0 ≤ l0 ∧
      l1 * (Ac a1 - Ac b1) + l2 * (Ac a2 - Ac b2) + l3 * (Ac a3 - Ac b3) - l0 * Ac i0 = 0 ∧
      l1 * (Bc a1 - Bc b1) + l2 * (Bc a2 - Bc b2) + l3 * (Bc a3 - Bc b3) - l0 * Bc i0 = 0 ∧
      0 < l1 * (Cc s a1 - Cc s b1 - t1) + l2 * (Cc s a2 - Cc s b2 - t2) +
        l3 * (Cc s a3 - Cc s b3 - t3) + l0 * (r - Cc s i0))
    (h1 : pot (x, y, s) a1 ≤ pot (x, y, s) b1 + t1) (h2 : pot (x, y, s) a2 ≤ pot (x, y, s) b2 + t2)
    (h3 : pot (x, y, s) a3 ≤ pot (x, y, s) b3 + t3) (h0 : r ≤ pot (x, y, s) i0) : False := by
  obtain ⟨hl1, hl2, hl3, hl0, hx, hy, hk⟩ := hc
  have e1 := mul_le_mul_of_nonneg_left h1 hl1
  have e2 := mul_le_mul_of_nonneg_left h2 hl2
  have e3 := mul_le_mul_of_nonneg_left h3 hl3
  have e0 := mul_le_mul_of_nonneg_left h0 hl0
  have hx' : (l1 * (Ac a1 - Ac b1) + l2 * (Ac a2 - Ac b2) + l3 * (Ac a3 - Ac b3) - l0 * Ac i0) * x = 0 := by
    rw [hx, zero_mul]
  have hy' : (l1 * (Bc a1 - Bc b1) + l2 * (Bc a2 - Bc b2) + l3 * (Bc a3 - Bc b3) - l0 * Bc i0) * y = 0 := by
    rw [hy, zero_mul]
  simp only [pot] at e1 e2 e3 e0
  nlinarith [e1, e2, e3, e0, hx', hy', hk]

/-- The neighbor slots of potential t: slots 0 and 1 on the side of the previous potentials and
slots 2 and 3 on the side of the next ones, nearest first; unused slots hold t itself. -/
def nb (t : Fin 12) (k : Fin 4) : Fin 12 :=
  ⟨(tget 4333386883544895356624794624158270329309893608034834325931 4 0 (t.val * 4 + k.val)).toNat % 12, Nat.mod_lt _ (by norm_num)⟩

/-- The slot k of t holds another potential. -/
def real (t : Fin 12) (k : Fin 4) : Bool := decide (nb t k ≠ t)

/-- The potential t is a facet: a slot on each side cannot both come within 1 of t beyond R0c. -/
def facetB (t : Fin 12) : Bool := decide (tget 1301 1 0 t.val = 1)

/-- The potential j is neither t nor in a slot of t. -/
def nonadj (t j : Fin 12) : Bool :=
  decide (j ≠ t) && decide (j ≠ nb t 0) && decide (j ≠ nb t 1) && decide (j ≠ nb t 2) && decide (j ≠ nb t 3)

/-- Certificates of the far facts, the same for every class: for maximal potential t and a potential
j that is not a neighbor of t, the fields k1, k2, m1, m2, m0, mj of entry t * 12 + j give the facts
pot k1 ≤ pot t, pot k2 ≤ pot t, R0c s + 1 ≤ pot t and pot t ≤ pot j + 1 with multipliers m1, m2, m0, mj. -/
def fd (t j : Fin 12) (f : ℕ) : ℤ := tget 26302668935763096542170799768769996966482973163920930620905200077591815074047595957941521589850402920945245387000731653272127645818352850986234541583845203321107593746652812734880335433909238395503550981151926501819974386759918825604008262790149635032304587053784490551796594227744642222454913512806276833913558698097650923893640423509826960269654846830080953374209033150838319301602940786936835452734304318607591198457297357457127150516134392547751360456751327037919685919502347660514564940734767634143595888577280032185152557818473320981216622785444143040515068941762703121006495634764676611543800274156620955753149984463730511342149626156060031777968288889969237438679831952939269716442302981685537381638429652866459408313768355504457219394740119471155605023059757051383109306076263947973526646114352659946817066091818529346882555674222402866832653217501844086134922436115545630190624872042906684921331496801600485387321038532257210140364254536326725783698816772726261964036474122811982204524986183786076656596124808755082416581616935007199441185167314967491479117575255394629651904429334703080854823211216996286629940186478910247764095806377013453781914514043102839108182258763777576842841960719806098535247862974072759038778041940608637286537308204282370706748457343457875783394768666049386464478409513834197030320093057144914083723366116599267768894338509440585488759770269892331781447699768356338156870978526944979769975847106110673406531501341369758937459018211829281474287490407973249697929593961925716788572662691590499188812444289897614675538473681976272855780616536557461969257797135372735662432616566070436433874275059347119488354127713047044067745955225855830631358410457174530869100318069912257743226391903774042174711521970216242402607512434236938986660202659206154635370305439535970442721544899476765049004736868073628499524849417534031101793844115364914033301293937761458504475707332191567043821235992495910635714866134869538033952429140469297439891578827902108593916714951992285167968375901374587637773671907793317076587002451854954097253320652009668217820708992 8 128 ((t.val * 12 + j.val) * 6 + f)

def fk1 (t j : Fin 12) : Fin 12 := ⟨(fd t j 0).toNat % 12, Nat.mod_lt _ (by norm_num)⟩

def fk2 (t j : Fin 12) : Fin 12 := ⟨(fd t j 1).toNat % 12, Nat.mod_lt _ (by norm_num)⟩

/-- The x and y parts of the far certificate of (t, j) cancel. -/
def farXY (t j : Fin 12) : Bool :=
  decide (0 ≤ fd t j 2 ∧ 0 ≤ fd t j 3 ∧ 0 ≤ fd t j 5 ∧ 0 ≤ fd t j 4 ∧
    fd t j 2 * (Ac (fk1 t j) - Ac t) + fd t j 3 * (Ac (fk2 t j) - Ac t) + fd t j 5 * (Ac t - Ac j) -
      fd t j 4 * Ac t = 0 ∧
    fd t j 2 * (Bc (fk1 t j) - Bc t) + fd t j 3 * (Bc (fk2 t j) - Bc t) + fd t j 5 * (Bc t - Bc j) -
      fd t j 4 * Bc t = 0)

/-- The constants of the far certificate of (t, j) at class s add up to a positive number. -/
def farC (s : Fin 24) (t j : Fin 12) : Bool :=
  decide (0 < fd t j 2 * (Cc s (fk1 t j) - Cc s t - 0) + fd t j 3 * (Cc s (fk2 t j) - Cc s t - 0) +
    fd t j 5 * (Cc s t - Cc s j - 1) + fd t j 4 * (R0c s + 1 - Cc s t))

/-- The far certificates of the maximal potential t are valid. -/
def farsOK (t : Fin 12) : Bool :=
  (List.finRange 12).all fun j => !nonadj t j || (farXY t j && (List.finRange 24).all fun s => !repB s t || farC s t j)

/-- Beyond F = R0c s, a potential that is not a neighbor of a maximal potential t has slack at least 2. -/
theorem far (s : Fin 24) (t j : Fin 12) (hxy : farXY t j = true) (hc0 : farC s t j = true) (x y : ℤ)
    (h : F (x, y, s) = pot (x, y, s) t) (hF : R0c s < F (x, y, s)) :
    pot (x, y, s) j ≤ pot (x, y, s) t + (-2) := by
  by_contra hc
  have q := of_decide_eq_true hxy
  exact farkas x y s (fk1 t j) t (fk2 t j) t t j t 0 0 1 (R0c s + 1) (fd t j 2) (fd t j 3) (fd t j 5) (fd t j 4)
    ⟨q.1, q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2.1, q.2.2.2.2.2, of_decide_eq_true hc0⟩
    (pair_of (le_F _ _) h) (pair_of (le_F _ _) h) (not_pair2 hc) (bound_of hF h)

/-- Certificates of the side facts, the same for every class: for a facet t, entry i of t, for the
slots (0, 2), (0, 3), (1, 2), (1, 3), has fields k, mk, mL, mR, m0 for the facts pot k ≤ pot t,
pot t ≤ pot (left slot) + 1, pot t ≤ pot (right slot) + 1 and R0c s + 1 ≤ pot t. -/
def sd (t : Fin 12) (i f : ℕ) : ℤ := tget 27087502756090915767954627890985696586083102206064450801917645610846966751517526644541060167178142559384289806172949245851517840606035256239826210881949401968090741518116556209205259170696157168414945922043867803385151673261492246777349598987762281826307964476729860546020328131375326208516129410536409762176163828324174149338365332064435341338146669091662430240508629364028883939770318961564960325665143772402230165068581912063536744265688969723975128862798533318868740342284778519510768524260924909494336 7 64 ((t.val * 4 + i) * 5 + f)

def sk (t : Fin 12) (i : ℕ) : Fin 12 := ⟨(sd t i 0).toNat % 12, Nat.mod_lt _ (by norm_num)⟩

def sideXY (t : Fin 12) (kl kr : Fin 4) (i : ℕ) : Bool :=
  decide (0 ≤ sd t i 1 ∧ 0 ≤ sd t i 2 ∧ 0 ≤ sd t i 3 ∧ 0 ≤ sd t i 4 ∧
    sd t i 1 * (Ac (sk t i) - Ac t) + sd t i 2 * (Ac t - Ac (nb t kl)) + sd t i 3 * (Ac t - Ac (nb t kr)) -
      sd t i 4 * Ac t = 0 ∧
    sd t i 1 * (Bc (sk t i) - Bc t) + sd t i 2 * (Bc t - Bc (nb t kl)) + sd t i 3 * (Bc t - Bc (nb t kr)) -
      sd t i 4 * Bc t = 0)

def sideC (s : Fin 24) (t : Fin 12) (kl kr : Fin 4) (i : ℕ) : Bool :=
  decide (0 < sd t i 1 * (Cc s (sk t i) - Cc s t - 0) + sd t i 2 * (Cc s t - Cc s (nb t kl) - 1) +
    sd t i 3 * (Cc s t - Cc s (nb t kr) - 1) + sd t i 4 * (R0c s + 1 - Cc s t))

def sideOK (t : Fin 12) (kl kr : Fin 4) (i : ℕ) : Bool :=
  !(real t kl && real t kr) || (sideXY t kl kr i && (List.finRange 24).all fun s => !repB s t || sideC s t kl kr i)

/-- All side certificates are valid. -/
def sidesOK : Bool :=
  (List.finRange 12).all fun t =>
    !facetB t || (sideOK t 0 2 0 && sideOK t 0 3 1 && sideOK t 1 2 2 && sideOK t 1 3 3)

/-- Beyond F = R0c s, a facet t has no slot on each side within 1 of it. -/
theorem side (s : Fin 24) (t : Fin 12) (kl kr : Fin 4) (i : ℕ) (hxy : sideXY t kl kr i = true)
    (hc0 : sideC s t kl kr i = true) (x y : ℤ) (hL : pot (x, y, s) t ≤ pot (x, y, s) (nb t kl) + 1)
    (hR : pot (x, y, s) t ≤ pot (x, y, s) (nb t kr) + 1) (h : F (x, y, s) = pot (x, y, s) t)
    (hF : R0c s < F (x, y, s)) : False := by
  have q := of_decide_eq_true hxy
  exact farkas x y s (sk t i) t t (nb t kl) t (nb t kr) t 0 1 1 (R0c s + 1) (sd t i 1) (sd t i 2) (sd t i 3)
    (sd t i 4) ⟨q.1, q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2.1, q.2.2.2.2.2, of_decide_eq_true hc0⟩
    (pair_of (le_F _ _) h) hL hR (bound_of hF h)

/-- The edges of E by position p: source and target class, cell offset, and the potential changes dl
(entry p * 12 + j). -/
def srcv (p : ℕ) : ℕ := tgetN 2157069672984628889784710933916363884691123995328325753190906822078085287745363191733224722780685652030698536878504827149668279219388416 5 p

def tgtv (p : ℕ) : ℕ := tgetN 2056657517998047595697231301019014040152404533446018104247129818704338077896073482609719089006824090944602193791705258947610318364979553 5 p

def tgtF (p : ℕ) : Fin 24 := ⟨tgtv p % 24, Nat.mod_lt _ (by norm_num)⟩

def dxv (p : ℕ) : ℤ := tget 1253165254715916753117345334110019164770903317679297821017246779679256079991941722202980599799192915964098680 4 8 p

def dyv (p : ℕ) : ℤ := tget 1399373551740541632013476568269638520601534423799768259876844687126034935297137852414727948763726212804212615 4 8 p

/-- dlv p j + 8, as a natural number (the rule checks compare naturals). -/
def dlvN (p : ℕ) (j : Fin 12) : ℕ := tgetN 16893943840709624120164755477031550697248648136090217902812280124197875304782650906731023632712675902295289671221031417329637459230526396156527577633725563351381157228391389083444800029220465792497874732801346343484031130385112353324172760437411749761881634053838098181368178545838333366160724841484043782902347740716414380972008053812457385382569025198831371538887379625777049822182582330102894719750096954328565871540593755900765686184081746725447117344866289393666899998283152573280999584328074327042543100339469580370161299330578446935342888544956111311760677464554802925236361456456145640043500531372557793882551667449420596413395377587816059489652336846970600806889679060170264759543243657130779921522249350826188785207903961900879421536230749293948034828383301183636700109832185618818551832664914718581579186076897423795144510687469747112503968041712232691300274218301469142233999975778325361506996455413505338113325722824056469769121487400144865310704116442747035491657724607852166125925119547416174316133448502662045185670347736155678179060233223446964974335764436149157541862523236354681496494909302454191614475147563378721484750564239089368546151816960642854286175024622216332653708465512907347988845394263180323022815663905468584236096976565390016536739280901063038068797322943964103940215 4 (p * 12 + j.val)

def dlv (p : ℕ) (j : Fin 12) : ℤ := (dlvN p j : ℤ) - 8

/-- The edge tables agree with the edges of a list l from position p on, every edge moves, and every
potential changes by at most one along every edge. -/
def dlOKl : List (Fin 24 × Fin 24 × ℤ × ℤ) → ℕ → Bool
  | [], _ => true
  | e :: l, p => decide (srcv p = e.1.val ∧ tgtv p = e.2.1.val ∧ dxv p = e.2.2.1 ∧ dyv p = e.2.2.2 ∧
        (e.2.2.1 ≠ 0 ∨ e.2.2.2 ≠ 0 ∨ e.1 ≠ e.2.1)) &&
      ((List.finRange 12).all fun j => decide (dlv p j = dl e j ∧ dl e j ≤ 1 ∧ -dl e j ≤ 1)) && dlOKl l (p + 1)

/-- The edge tables agree with E. -/
def dlOK : Bool := dlOKl E 0

/-- The slack class of a slack d ≥ 0: 2 when d ≥ 2, else d. -/
def scl (d : ℤ) : Fin 3 := if 2 ≤ d then 2 else if d = 1 then 1 else 0

theorem scl_le (d : ℤ) (hd : 0 ≤ d) : ((scl d).val : ℤ) ≤ d := by
  have e2 : ((2 : Fin 3).val : ℤ) = 2 := rfl
  have e1 : ((1 : Fin 3).val : ℤ) = 1 := rfl
  have e0 : ((0 : Fin 3).val : ℤ) = 0 := rfl
  unfold scl
  split_ifs <;> omega

theorem scl_eq (d : ℤ) (hd : 0 ≤ d) (h1 : (scl d).val ≤ 1) : d = (scl d).val := by
  have e2 : (2 : Fin 3).val = 2 := rfl
  have e1 : (1 : Fin 3).val = 1 := rfl
  have e0 : (0 : Fin 3).val = 0 := rfl
  unfold scl at *
  split_ifs at * <;> omega

/-- The pattern (c0, c1, c2, c3) of slack classes of the slots of t can occur beyond R0c: unused
slots have class 0, and a facet has no slot on each side of class at most 1. -/
def padOK (t : Fin 12) (c0 c1 c2 c3 : ℕ) : Bool :=
  (real t 0 || decide (c0 = 0)) && (real t 1 || decide (c1 = 0)) && (real t 2 || decide (c2 = 0)) &&
    (real t 3 || decide (c3 = 0))

def closeL (t : Fin 12) (c0 c1 : ℕ) : Bool := (real t 0 && decide (c0 ≤ 1)) || (real t 1 && decide (c1 ≤ 1))

def closeR (t : Fin 12) (c2 c3 : ℕ) : Bool := (real t 2 && decide (c2 ≤ 1)) || (real t 3 && decide (c3 ≤ 1))

def adm (t : Fin 12) (c0 c1 c2 c3 : ℕ) : Bool :=
  padOK t c0 c1 c2 c3 && (!facetB t || !closeL t c0 c1 || !closeR t c2 c3)

/-- Descent rules beyond F = R0c s, one word of 32 bits per class s, potential t and admissible
pattern (c0, c1, c2, c3), at position POFF t + (the rank of the pattern among the admissible patterns
of t): kind 0 names an edge by its position in E; kind 1 is a Farkas certificate: multipliers m1, m2,
m3 of the slot facts of slots k1, k2, k3 (slack ≥ c for a multiplier ≥ 0, slack ≤ c for a negative
multiplier, where c ≤ 1) and l0 ≥ 0 of the bound R0c s + 1 ≤ pot t, whose x and y parts cancel and
whose constants add up to a positive number; kind 2 is a line of slot k1 without lattice points
(modulus l0). Fields from bit 0: kind (2 bits), edge position (7), k1, k2, k3 (2 each), m1, m2, m3
(5 each, stored as value + 16), l0 (2). -/
def ruleT : ℕ := 807808577948292252528680243127114553711174426167446660636514648755774162378079965659789483472460942182236793381887198632509187902490525636330668754330121444500170671465711104527630181249009439885832358916829214205731319482333096015506791469567311513619168601678491651925011549948771848410307741625067103136658637944488758566407290419165405196804817620582951869942619788491769012546114083662287941916536731202937298195197167850620368455894954727471458535013402975929668124571147640263561916068598724335465190486382667895397235396657960137558624747776395164526702078826560919999124556116576788554653449407040965562846855823550902653035222634619887402555277262686094111404671930361145378192498465291965658376211267306242209042521788546163836801722291448711079287040435289501783015370352249338579332867966356298310496675150859463074469060231991220091089938625981530548187868329089294824028921628131647128429507321894877938488472907134460611105366096904705447854390056343703633325140483792752971977884288436885774760891891412561700888165364605498848218925427255518131214144891560570357648034655151230064135163248154572570291964684270067721821409405722743696659525506787227089769730021083167020543838314992004787793164208178570064292579574568678324935464221907038585901454622787682180826937366017189892117128872960108006616772515039186556930622311499107165401680337690160594233511838494953209502100530362171459299700890681726056636640618352570659782995121407707670631293919246849309413679170233779205896387121110025458213025880016299778000683840211524615931853347376538215865351333800235383959284536463853854043064865694258813410445763674100876105783197937218664297922785910217847693627106895917665301647043675701656559351105098940324597909231352762433308238117316424453281380581796703938426446528168865779744301822465201478992160242117661168914407287894686411292699853451404439173482145014299329540894548410212151005438607798512369314361410411102854919248793667228485544297293708513825100548081945299745453599463179810996443143446048954288659800764779211658011054715578503274885440505243621194576852825096497540019248407753144098570798503351984897487176525272745203074429774576086901886422873850459907021648510770690981586418024858749242150132816765816563976057413840980911293187998230566192175668759508877882771544137395002616313432595665047702126806663975941023151633851308518215359296477446889217637322092025238917045214934960384006698963921460787782390318280546617915819321900042461042519921107479995188856189887296381381278784735259354041709101219750448814259815106269725325366619430558521486672169092008180736909299856371795238366416034151480460727610206197436629199718794149294501277397138460001647846222674278572851801007051618743966772795443948362830866934044527583503727233192404327606680158650561233527630859339876254134208106168093444773276568244133013439505254263063249277991433525136630754215417899201208165696398682093225149599925203245522159517685844831334090298255528753766558861987337011795707672268439417441210370462977088895286820696704921475113602077032859528117278917724051620592332509147550524848540628509948112950078694945437901648021256994983240353460485712892623515819527648496321362765525707212824794749511115972360524723341238782692171858833975969191609382482560117467277182788090317288064310822735983178395288984558693420572034075706911333217694935294307392003079699994246141802512006956848545450468435505510834313237538106944762176612493107849757072952671890412247384705019027929809088854299761536719928644899652605268381133809182332558475939131578032672308923413877724200187767246038335503365800130866929946149725277334730974450211204086181036464252845160130106847882189525010015631099395241453571225818079598608742708323689221532713403236805393209057111426921378102252519426251943696438432266116744504559430373414835058364876781028187757378242482811313710497045948315870111916105536364553761578171362852103373959214709441509626044735380030134379993346384227206066589555087521861043676977998206105421097239153988386797650826741876004568453170400563021990359513865526821294922866740524905640221050748094768495478516268981332033954527515932887471647512112348535921556738108175496843899740634006888246760679624022309496761468780493174755823255818806340303299722740688414357870235663811328361707860718748791901215061304596920731064482562104166406058606677644238989575316003326085698462859087232819048513974237140485986815831525471664843925083378641388042054832292453928365571169816821015847634560272465279872636290696088860673457361339272518869919410284271116768758350367665736090650031754005767629558354080034771694876193806374972674775470532318188212482686354049784397948606253325028982670484536495582492512052374574068306848571554020208722867720927330745864811415562059869957502578239179066429208675360429812463886420109133115861204633400468969761054943242332078669383780740444414182751944425811933364888837332899521222133505807484377740823670336457917078379553665590204361705127254129885384991343023867588370995349979502922212499908528318342353361533986685073362261943855518556155380377985127646915069163255468162148956920010638332033449524925465201576918525913565899807433849619491224726671346702642470122927823776986013810206432026370174967376410930545482972074827454641017039374449804180680912462684384020341937558610700971904658740455837819985215180457130908979882379033332476233645478469000574228304427073171846965753657201457133914168908029364761695573038851395625440758349322471624884042402245149277797310564721379461156106484731518127789961815600004010145117641414351396094270392149902991190664986583153431783411330124132796419530815731322686536711382353515318064774955919935620374662979285918757894299620066561152097092232474517323001981173564033083527194056891690334293416975813109787789115371048435019369758861894563125231465865985233331301884653670244591331094187080460038100465491537922011681829559147091091816994975429994119922151481051551625037514111115686535498343992154576036930168833174077659278899883789607478888482902681419550390146570274364043717650725976877631073817517997835331920580259833372921736209987511701915345715913492864398341789790100125414385849507468210535893474505505696145363738878477517464212454076582036230
def ruleV : ℕ := 765866606949474803442866461037912463131350022548769119530789165373935883615768202732844593282806488598691567121720108291402205248871421560722878967208341547907688588751617280009158693570155710598985702498128087236694449846657910081553009925022412943461164224801474122083789383927864098692911057642980238928620508221489214666164287589302975099214558889205338983544584428343424751437830663779420121944089681341253445702430693713626812659131451403181150577785978011223190251283741321095626350900473442691637991498045483812399020174196030677048808946272438091336080841421222092286977116699780223428315747300976194464405333202527795545620201761296108327641743111252683414527277271525359616

def rword (s : Fin 24) (t : Fin 12) (c0 c1 c2 c3 : ℕ) : ℕ :=
  tgetN ruleV 32 (tgetN ruleT 7 (Nat.add (Nat.mul s.val 124) (Nat.add (tgetN 17501972501209794059077760 7 t.val) (tgetN 12786318841964067512679981696361598455135244753332592346206363752782291545035835004518753665638823115562496340201990829977488311657389618889743170419162113069324723427903388277853602843216257031496355886673102407730399001836238116304690241019159675730207110469949556979053857705797161137346005550562929444114862514344930079177608385682239544433486505577055512288917623620814685249994830461337233723484180869752853804788918053028683974492234863325872384298285387955508345823524003760208074647769615751060832743286165416698176121358174738454765572294937191711537528758682116951511981460491092298216250270677209444638565640255272827346198346856116546962620195552070280646746656611657351686737744986137064266105450751457846791565925749111544793000088627248815526543602593427894430844898179355491672366122488377165760681903906596732645911572125877222828359660141331875512452873635340281448152483058915459568193712718022944869732785947555024558950775010361025426718340866416090238597938070673674589297697010303785336787753405494642025031566906316284235895679492060133502159554910067625584830576306712135357110423776042129344246256969557555966381920894329848450758157760760243394430781766914170240594282963287223430794736797666968096294018042231633454489365449349469850053243031299895271932786509114767788998371337164182961305620609492377239817089702294219521887692151590288883712 5
    (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul t.val 81) c0) (Nat.mul 3 c1)) (Nat.mul 9 c2)) (Nat.mul 27 c3))))))

/-- The field of B bits from bit o of the word w. -/
def fld (w o B : ℕ) : ℕ := Nat.mod (Nat.shiftRight w o) (Nat.pow 2 B)

def rk (s : Fin 24) (t : Fin 12) (c0 c1 c2 c3 : ℕ) : ℕ := fld (rword s t c0 c1 c2 c3) 0 2

def re (s : Fin 24) (t : Fin 12) (c0 c1 c2 c3 : ℕ) : ℕ := fld (rword s t c0 c1 c2 c3) 2 7

def rsl (s : Fin 24) (t : Fin 12) (c0 c1 c2 c3 : ℕ) (i : ℕ) : Fin 4 :=
  ⟨fld (rword s t c0 c1 c2 c3) (Nat.add 9 (Nat.mul 2 i)) 2 % 4, Nat.mod_lt _ (by norm_num)⟩

def rm (s : Fin 24) (t : Fin 12) (c0 c1 c2 c3 : ℕ) (i : ℕ) : ℤ := Int.subNatNat (fld (rword s t c0 c1 c2 c3) (Nat.add 15 (Nat.mul 5 i)) 5) 16

def rl0 (s : Fin 24) (t : Fin 12) (c0 c1 c2 c3 : ℕ) : ℤ := Int.ofNat (fld (rword s t c0 c1 c2 c3) 30 2)

/-- The class of slot k in the pattern (c0, c1, c2, c3). -/
def cv (c0 c1 c2 c3 : ℕ) (k : Fin 4) : ℕ := if k.val = 0 then c0 else if k.val = 1 then c1 else if k.val = 2 then c2 else c3

/-- The slack of the slot k below t in x and y, and its constant: pot t - pot (nb t k) at (x, y, s)
is dA t k * x + dB t k * y + dC s t k. -/
def dA (t : Fin 12) (k : Fin 4) : ℤ := Ac t - Ac (nb t k)

def dB (t : Fin 12) (k : Fin 4) : ℤ := Bc t - Bc (nb t k)

def dC (s : Fin 24) (t : Fin 12) (k : Fin 4) : ℤ := Cc s t - Cc s (nb t k)

/-- Kind 0: the edge at position re descends from class s for this pattern. -/
def ok0 (s : Fin 24) (t : Fin 12) (c0 c1 c2 c3 : ℕ) : Bool :=
  Nat.blt (re s t c0 c1 c2 c3) 90 && Nat.beq (srcv (re s t c0 c1 c2 c3)) s.val && Nat.ble (Nat.add (dlvN (re s t c0 c1 c2 c3) t) 1) 8 &&
    Nat.ble (Nat.add (dlvN (re s t c0 c1 c2 c3) (nb t 0)) 1) (Nat.add c0 8) &&
    Nat.ble (Nat.add (dlvN (re s t c0 c1 c2 c3) (nb t 1)) 1) (Nat.add c1 8) &&
    Nat.ble (Nat.add (dlvN (re s t c0 c1 c2 c3) (nb t 2)) 1) (Nat.add c2 8) &&
    Nat.ble (Nat.add (dlvN (re s t c0 c1 c2 c3) (nb t 3)) 1) (Nat.add c3 8)

/-- Kind 1: the Farkas certificate over the slot facts and the bound is valid. -/
def ok1 (s : Fin 24) (t : Fin 12) (c0 c1 c2 c3 : ℕ) : Bool :=
    decide (0 ≤ rl0 s t c0 c1 c2 c3 ∧
      (rm s t c0 c1 c2 c3 0 < 0 → cv c0 c1 c2 c3 (rsl s t c0 c1 c2 c3 0) ≤ 1) ∧ (rm s t c0 c1 c2 c3 1 < 0 → cv c0 c1 c2 c3 (rsl s t c0 c1 c2 c3 1) ≤ 1) ∧
      (rm s t c0 c1 c2 c3 2 < 0 → cv c0 c1 c2 c3 (rsl s t c0 c1 c2 c3 2) ≤ 1) ∧
      rm s t c0 c1 c2 c3 0 * dA t (rsl s t c0 c1 c2 c3 0) + rm s t c0 c1 c2 c3 1 * dA t (rsl s t c0 c1 c2 c3 1) + rm s t c0 c1 c2 c3 2 * dA t (rsl s t c0 c1 c2 c3 2) +
        rl0 s t c0 c1 c2 c3 * Ac t = 0 ∧
      rm s t c0 c1 c2 c3 0 * dB t (rsl s t c0 c1 c2 c3 0) + rm s t c0 c1 c2 c3 1 * dB t (rsl s t c0 c1 c2 c3 1) + rm s t c0 c1 c2 c3 2 * dB t (rsl s t c0 c1 c2 c3 2) +
        rl0 s t c0 c1 c2 c3 * Bc t = 0 ∧
      0 < rm s t c0 c1 c2 c3 0 * ((cv c0 c1 c2 c3 (rsl s t c0 c1 c2 c3 0) : ℤ) - dC s t (rsl s t c0 c1 c2 c3 0)) +
        rm s t c0 c1 c2 c3 1 * ((cv c0 c1 c2 c3 (rsl s t c0 c1 c2 c3 1) : ℤ) - dC s t (rsl s t c0 c1 c2 c3 1)) +
        rm s t c0 c1 c2 c3 2 * ((cv c0 c1 c2 c3 (rsl s t c0 c1 c2 c3 2) : ℤ) - dC s t (rsl s t c0 c1 c2 c3 2)) + rl0 s t c0 c1 c2 c3 * (R0c s + 1 - Cc s t))

/-- Kind 2: the line of slot k1 has no lattice points. -/
def ok2 (s : Fin 24) (t : Fin 12) (c0 c1 c2 c3 : ℕ) : Bool :=
  decide (cv c0 c1 c2 c3 (rsl s t c0 c1 c2 c3 0) ≤ 1 ∧ rl0 s t c0 c1 c2 c3 ∣ dA t (rsl s t c0 c1 c2 c3 0) ∧ rl0 s t c0 c1 c2 c3 ∣ dB t (rsl s t c0 c1 c2 c3 0) ∧
    ¬ rl0 s t c0 c1 c2 c3 ∣ (cv c0 c1 c2 c3 (rsl s t c0 c1 c2 c3 0) : ℤ) - dC s t (rsl s t c0 c1 c2 c3 0))

def ruleOK (s : Fin 24) (t : Fin 12) (c0 c1 c2 c3 : ℕ) : Bool :=
  if rk s t c0 c1 c2 c3 = 0 then ok0 s t c0 c1 c2 c3 else if rk s t c0 c1 c2 c3 = 1 then ok1 s t c0 c1 c2 c3 else if rk s t c0 c1 c2 c3 = 2 then ok2 s t c0 c1 c2 c3 else false

/-- Every pattern of slack classes that can occur at the maximal potential t has a valid rule. -/
def rulesOK (t : Fin 12) : Bool :=
  (List.range 3).all fun c0 => (List.range 3).all fun c1 => (List.range 3).all fun c2 => (List.range 3).all fun c3 =>
    !adm t c0 c1 c2 c3 || (List.finRange 24).all fun s => !repB s t || ruleOK s t c0 c1 c2 c3

/-- The side certificates and the edge tables. The kernel decisions are definitions, which the
elaborator checks one after another, and the large ones come in pieces (one per potential or class):
as theorems they run in parallel and their memory adds up. -/
def tables_ok_dec : PLift (sidesOK = true ∧ dlOK = true) := ⟨by
  decide +kernel⟩

theorem tables_ok : sidesOK = true ∧ dlOK = true := tables_ok_dec.down

def farsOK0_dec : PLift (farsOK 0 = true) := ⟨by
  decide +kernel⟩

def farsOK1_dec : PLift (farsOK 1 = true) := ⟨by
  decide +kernel⟩

def farsOK2_dec : PLift (farsOK 2 = true) := ⟨by
  decide +kernel⟩

def farsOK3_dec : PLift (farsOK 3 = true) := ⟨by
  decide +kernel⟩

def farsOK4_dec : PLift (farsOK 4 = true) := ⟨by
  decide +kernel⟩

def farsOK5_dec : PLift (farsOK 5 = true) := ⟨by
  decide +kernel⟩

def farsOK6_dec : PLift (farsOK 6 = true) := ⟨by
  decide +kernel⟩

def farsOK7_dec : PLift (farsOK 7 = true) := ⟨by
  decide +kernel⟩

def farsOK8_dec : PLift (farsOK 8 = true) := ⟨by
  decide +kernel⟩

def farsOK9_dec : PLift (farsOK 9 = true) := ⟨by
  decide +kernel⟩

def farsOK10_dec : PLift (farsOK 10 = true) := ⟨by
  decide +kernel⟩

def farsOK11_dec : PLift (farsOK 11 = true) := ⟨by
  decide +kernel⟩

theorem farsOK_all (k : Fin 12) : farsOK k = true := by
  fin_cases k
  exacts [farsOK0_dec.down, farsOK1_dec.down, farsOK2_dec.down, farsOK3_dec.down, farsOK4_dec.down, farsOK5_dec.down, farsOK6_dec.down, farsOK7_dec.down, farsOK8_dec.down, farsOK9_dec.down, farsOK10_dec.down, farsOK11_dec.down]

def rulesOK0_dec : PLift (rulesOK 0 = true) := ⟨by
  decide +kernel⟩

def rulesOK1_dec : PLift (rulesOK 1 = true) := ⟨by
  decide +kernel⟩

def rulesOK2_dec : PLift (rulesOK 2 = true) := ⟨by
  decide +kernel⟩

def rulesOK3_dec : PLift (rulesOK 3 = true) := ⟨by
  decide +kernel⟩

def rulesOK4_dec : PLift (rulesOK 4 = true) := ⟨by
  decide +kernel⟩

def rulesOK5_dec : PLift (rulesOK 5 = true) := ⟨by
  decide +kernel⟩

def rulesOK6_dec : PLift (rulesOK 6 = true) := ⟨by
  decide +kernel⟩

def rulesOK7_dec : PLift (rulesOK 7 = true) := ⟨by
  decide +kernel⟩

def rulesOK8_dec : PLift (rulesOK 8 = true) := ⟨by
  decide +kernel⟩

def rulesOK9_dec : PLift (rulesOK 9 = true) := ⟨by
  decide +kernel⟩

def rulesOK10_dec : PLift (rulesOK 10 = true) := ⟨by
  decide +kernel⟩

def rulesOK11_dec : PLift (rulesOK 11 = true) := ⟨by
  decide +kernel⟩

theorem rulesOK_all (k : Fin 12) : rulesOK k = true := by
  fin_cases k
  exacts [rulesOK0_dec.down, rulesOK1_dec.down, rulesOK2_dec.down, rulesOK3_dec.down, rulesOK4_dec.down, rulesOK5_dec.down, rulesOK6_dec.down, rulesOK7_dec.down, rulesOK8_dec.down, rulesOK9_dec.down, rulesOK10_dec.down, rulesOK11_dec.down]

theorem far_ok (s : Fin 24) (t j : Fin 12) (hrep : repB s t = true) (hjt : j ≠ t) (hjn : ∀ k, j ≠ nb t k) :
    farXY t j = true ∧ farC s t j = true := by
  have h := farsOK_all t
  unfold farsOK at h
  simp only [List.all_eq_true, List.mem_finRange, forall_const] at h
  have hn : nonadj t j = true := by simp [nonadj, hjt, hjn]
  have h' := h j
  rw [hn] at h'
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
    forall_const] at h'
  have h2 := h'.2 s
  rw [hrep] at h2
  exact ⟨h'.1, by simpa using h2⟩

theorem side_ok (s : Fin 24) (t : Fin 12) (kl kr : Fin 4) (i : ℕ) (hrep : repB s t = true) (hsp : facetB t = true)
    (hi : (kl = 0 ∧ kr = 2 ∧ i = 0) ∨ (kl = 0 ∧ kr = 3 ∧ i = 1) ∨ (kl = 1 ∧ kr = 2 ∧ i = 2) ∨
      (kl = 1 ∧ kr = 3 ∧ i = 3))
    (hl : real t kl = true) (hr : real t kr = true) : sideXY t kl kr i = true ∧ sideC s t kl kr i = true := by
  have h := tables_ok.1
  unfold sidesOK at h
  simp only [List.all_eq_true, List.mem_finRange, forall_const] at h
  have h' := h t
  rw [hsp] at h'
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at h'
  have key : sideOK t kl kr i = true := by
    rcases hi with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact h'.1.1.1
    · exact h'.1.1.2
    · exact h'.1.2
    · exact h'.2
  unfold sideOK at key
  rw [hl, hr] at key
  simp only [Bool.and_self, Bool.not_true, Bool.false_or, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
    forall_const] at key
  have h2 := key.2 s
  rw [hrep] at h2
  exact ⟨key.1, by simpa using h2⟩

theorem rule_ok (s : Fin 24) (t : Fin 12) (c0 c1 c2 c3 : ℕ) (hrep : repB s t = true) (h0 : c0 < 3) (h1 : c1 < 3) (h2 : c2 < 3) (h3 : c3 < 3)
    (ha : adm t c0 c1 c2 c3 = true) : ruleOK s t c0 c1 c2 c3 = true := by
  have h := rulesOK_all t
  unfold rulesOK at h
  simp only [List.all_eq_true, List.mem_range] at h
  have h' := h c0 h0 c1 h1 c2 h2 c3 h3
  rw [ha] at h'
  simp only [Bool.not_true, Bool.false_or, List.all_eq_true, List.mem_finRange, forall_const] at h'
  have h4 := h' s
  rw [hrep] at h4
  simpa using h4

theorem dlOKl_spec : ∀ (l : List (Fin 24 × Fin 24 × ℤ × ℤ)) (p : ℕ), dlOKl l p = true →
    ∀ i (hi : i < l.length), (srcv (p + i) = l[i].1.val ∧ tgtv (p + i) = l[i].2.1.val ∧ dxv (p + i) = l[i].2.2.1 ∧
      dyv (p + i) = l[i].2.2.2 ∧ (l[i].2.2.1 ≠ 0 ∨ l[i].2.2.2 ≠ 0 ∨ l[i].1 ≠ l[i].2.1)) ∧
      ∀ j, dlv (p + i) j = dl l[i] j ∧ dl l[i] j ≤ 1 ∧ -dl l[i] j ≤ 1
  | [], _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | e :: l, p, h, i, hi => by
    simp only [dlOKl, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_finRange, forall_const] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    cases i with
    | zero => exact ⟨h1, h2⟩
    | succ i =>
      have h4 := dlOKl_spec l (p + 1) h3 i (by simpa using hi)
      rw [show p + (i + 1) = p + 1 + i by omega]
      exact h4

theorem E_len : E.length = 90 := by
  decide +kernel

/-- The edge at position p of E, read from the tables. -/
theorem edge_of (p : ℕ) (hp : p < 90) : ∃ e ∈ E, e.1.val = srcv p ∧ e.2.1.val = tgtv p ∧
    e.2.2.1 = dxv p ∧ e.2.2.2 = dyv p ∧ ∀ j, dlv p j = dl e j := by
  have hp' : p < E.length := E_len ▸ hp
  obtain ⟨⟨h1, h2, h3, h4, -⟩, h5⟩ := dlOKl_spec E 0 tables_ok.2 p hp'
  simp only [Nat.zero_add] at h1 h2 h3 h4 h5
  exact ⟨E[p], List.getElem_mem hp', h1.symm, h2.symm, h3.symm, h4.symm, fun j => (h5 j).1⟩

theorem E_step : ∀ e ∈ E, ∀ j : Fin 12, dl e j ≤ 1 ∧ -dl e j ≤ 1 := by
  intro e he j
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
  exact ((dlOKl_spec E 0 tables_ok.2 i hi).2 j).2

theorem E_move : ∀ e ∈ E, e.2.2.1 ≠ 0 ∨ e.2.2.2 ≠ 0 ∨ e.1 ≠ e.2.1 := by
  intro e he
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
  exact (dlOKl_spec E 0 tables_ok.2 i hi).1.2.2.2.2

theorem adj_of_mem (e : Fin 24 × Fin 24 × ℤ × ℤ) (he : e ∈ E) (x y : ℤ) :
    G.Adj (x, y, e.1) (x + e.2.2.1, y + e.2.2.2, e.2.1) := by
  rw [G, SimpleGraph.fromRel_adj]
  refine ⟨?_, Or.inl ⟨e, he, rfl, rfl, rfl, rfl⟩⟩
  intro h
  simp only [Prod.mk.injEq] at h
  rcases E_move e he with h' | h' | h' <;> omega

theorem lip (u w : V) (h : G.Adj u w) : F w ≤ F u + 1 := by
  rw [G, SimpleGraph.fromRel_adj] at h
  obtain ⟨-, h | h⟩ := h
  · obtain ⟨e, he, h1, h2, h3, h4⟩ := h
    obtain ⟨x, y, s⟩ := u
    obtain ⟨x', y', s'⟩ := w
    simp only at h1 h2 h3 h4
    subst h1 h2 h3 h4
    apply F_le_all
    intro j
    have hs := (E_step e he j).1
    have hu := le_F (x, y, e.1) j
    rw [shift x y e j]
    omega
  · obtain ⟨e, he, h1, h2, h3, h4⟩ := h
    obtain ⟨x, y, s⟩ := w
    obtain ⟨x', y', s'⟩ := u
    simp only at h1 h2 h3 h4
    subst h1 h2 h3 h4
    apply F_le_all
    intro j
    have hs := (E_step e he j).2
    have hu := le_F (x + e.2.2.1, y + e.2.2.2, e.2.1) j
    rw [shift x y e j] at hu
    omega

theorem step_down (v w : V) (hadj : G.Adj v w) (h : ∀ j, pot w j ≤ F v - 1) : F w + 1 = F v := by
  have hw := F_le_all w (F v - 1) h
  have hl := lip w v hadj.symm
  omega

/-- Slot facts m * c ≤ m * slack for three slots and the bound R0c s + 1 ≤ pot t, with multipliers
whose x and y parts cancel and whose constants add up to a positive number, cannot hold together. -/
theorem farkas_slot (x y : ℤ) (s : Fin 24) (t : Fin 12) (k1 k2 k3 : Fin 4) (c1 c2 c3 m1 m2 m3 l0 : ℤ)
    (hl0 : 0 ≤ l0)
    (ha : m1 * dA t k1 + m2 * dA t k2 + m3 * dA t k3 + l0 * Ac t = 0)
    (hb : m1 * dB t k1 + m2 * dB t k2 + m3 * dB t k3 + l0 * Bc t = 0)
    (hc : 0 < m1 * (c1 - dC s t k1) + m2 * (c2 - dC s t k2) + m3 * (c3 - dC s t k3) + l0 * (R0c s + 1 - Cc s t))
    (h1 : m1 * c1 ≤ m1 * (pot (x, y, s) t - pot (x, y, s) (nb t k1)))
    (h2 : m2 * c2 ≤ m2 * (pot (x, y, s) t - pot (x, y, s) (nb t k2)))
    (h3 : m3 * c3 ≤ m3 * (pot (x, y, s) t - pot (x, y, s) (nb t k3)))
    (hF : R0c s < pot (x, y, s) t) : False := by
  have e0 := mul_le_mul_of_nonneg_left (show R0c s + 1 ≤ pot (x, y, s) t by omega) hl0
  have ha' : (m1 * dA t k1 + m2 * dA t k2 + m3 * dA t k3 + l0 * Ac t) * x = 0 := by rw [ha, zero_mul]
  have hb' : (m1 * dB t k1 + m2 * dB t k2 + m3 * dB t k3 + l0 * Bc t) * y = 0 := by rw [hb, zero_mul]
  simp only [pot, dA, dB, dC] at h1 h2 h3 e0 ha' hb' hc
  linarith

theorem dvd_contra (x y : ℤ) (a b c g : ℤ) (ha : g ∣ a) (hb : g ∣ b) (hc : ¬ g ∣ c) (e : a * x + b * y = c) :
    False :=
  hc (e ▸ dvd_add (dvd_mul_of_dvd_left ha x) (dvd_mul_of_dvd_left hb y))

/-- Beyond F = R0c s every vertex of class s has a neighbor where F is one less. -/
theorem far_step (s : Fin 24) (t : Fin 12) (x y : ℤ) (h : F (x, y, s) = pot (x, y, s) t)
    (hF : R0c s < F (x, y, s)) (hrep : repB s t = true) : ∃ w, G.Adj (x, y, s) w ∧ F w + 1 = F (x, y, s) := by
  have p : ∀ k, 0 ≤ pot (x, y, s) t - pot (x, y, s) (nb t k) := fun k => by
    have := le_F (x, y, s) (nb t k)
    omega
  obtain ⟨c, hc⟩ : ∃ c : Fin 4 → ℕ, ∀ k, c k = (scl (pot (x, y, s) t - pot (x, y, s) (nb t k))).val :=
    ⟨_, fun _ => rfl⟩
  have c3 : ∀ k, c k < 3 := fun k => by
    rw [hc k]
    exact (scl _).isLt
  have q : ∀ k, (c k : ℤ) ≤ pot (x, y, s) t - pot (x, y, s) (nb t k) := fun k => by
    rw [hc k]
    exact scl_le _ (p k)
  have e : ∀ k, c k ≤ 1 → pot (x, y, s) t - pot (x, y, s) (nb t k) = c k := fun k hk => by
    rw [hc k] at hk ⊢
    exact scl_eq _ (p k) hk
  have hs : ∀ (m : ℤ) k, (m < 0 → c k ≤ 1) →
      m * (c k : ℤ) ≤ m * (pot (x, y, s) t - pot (x, y, s) (nb t k)) := fun m k hk => by
    by_cases hm : m < 0
    · exact le_of_eq (by rw [e k (hk hm)])
    · exact mul_le_mul_of_nonneg_left (q k) (by omega)
  have hcv : ∀ k, cv (c 0) (c 1) (c 2) (c 3) k = c k := by
    intro k
    fin_cases k <;> rfl
  have hpad : padOK t (c 0) (c 1) (c 2) (c 3) = true := by
    have hk : ∀ k, real t k = true ∨ c k = 0 := fun k => by
      by_cases hr : real t k = true
      · exact Or.inl hr
      right
      simp only [real, decide_eq_true_eq, not_not] at hr
      rw [hc k, hr, sub_self]
      rfl
    simp only [padOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨hk 0, hk 1⟩, hk 2⟩, hk 3⟩
  have hadm : adm t (c 0) (c 1) (c 2) (c 3) = true := by
    unfold adm
    rw [hpad, Bool.true_and]
    cases hsp : facetB t
    · rfl
    cases hl : closeL t (c 0) (c 1)
    · rfl
    cases hr : closeR t (c 2) (c 3)
    · rfl
    exfalso
    simp only [closeL, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hl
    simp only [closeR, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hr
    rcases hl with ⟨hl, hl1⟩ | ⟨hl, hl1⟩ <;> rcases hr with ⟨hr, hr1⟩ | ⟨hr, hr1⟩
    · obtain ⟨hxy, hc0⟩ := side_ok s t 0 2 0 hrep hsp (Or.inl ⟨rfl, rfl, rfl⟩) hl hr
      exact side s t 0 2 0 hxy hc0 x y (by have := e 0 hl1; omega) (by have := e 2 hr1; omega) h hF
    · obtain ⟨hxy, hc0⟩ := side_ok s t 0 3 1 hrep hsp (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) hl hr
      exact side s t 0 3 1 hxy hc0 x y (by have := e 0 hl1; omega) (by have := e 3 hr1; omega) h hF
    · obtain ⟨hxy, hc0⟩ := side_ok s t 1 2 2 hrep hsp (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) hl hr
      exact side s t 1 2 2 hxy hc0 x y (by have := e 1 hl1; omega) (by have := e 2 hr1; omega) h hF
    · obtain ⟨hxy, hc0⟩ := side_ok s t 1 3 3 hrep hsp (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))) hl hr
      exact side s t 1 3 3 hxy hc0 x y (by have := e 1 hl1; omega) (by have := e 3 hr1; omega) h hF
  have hv := rule_ok s t (c 0) (c 1) (c 2) (c 3) hrep (c3 0) (c3 1) (c3 2) (c3 3) hadm
  unfold ruleOK at hv
  split_ifs at hv with k0 k1 k2
  · -- an edge that descends
    simp only [ok0, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, Nat.ble_eq, Nat.add_eq, and_assoc] at hv
    obtain ⟨hlen, hsrc, hdiN, hd0, hd1, hd2, hd3⟩ := hv
    have hdi : dlv (re s t (c 0) (c 1) (c 2) (c 3)) t ≤ -1 := by
      unfold dlv
      omega
    have hd' : ∀ k, dlvN (re s t (c 0) (c 1) (c 2) (c 3)) (nb t k) + 1 ≤ c k + 8 := by
      intro k
      fin_cases k
      exacts [hd0, hd1, hd2, hd3]
    have hdk : ∀ k, dlv (re s t (c 0) (c 1) (c 2) (c 3)) (nb t k) ≤ (c k : ℤ) - 1 := fun k => by
      have := hd' k
      unfold dlv
      omega
    obtain ⟨e, hmem, hs1, -, -, -, hdl⟩ := edge_of _ hlen
    rw [hdl] at hdi
    simp only [hdl] at hdk
    have hs' : e.1 = s := Fin.ext (hs1.trans hsrc)
    have ha := adj_of_mem e hmem x y
    rw [hs'] at ha
    refine ⟨_, ha, step_down _ _ ha (fun j => ?_)⟩
    have hsh := shift x y e j
    rw [hs'] at hsh
    rw [hsh]
    have hst := (E_step e hmem j).1
    have hj := le_F (x, y, s) j
    by_cases hjt : j = t
    · subst hjt
      omega
    by_cases hjn : ∃ k, j = nb t k
    · obtain ⟨k, rfl⟩ := hjn
      have := hdk k
      have := q k
      omega
    push Not at hjn
    have hf := far_ok s t j hrep hjt hjn
    have := far s t j hf.1 hf.2 x y h hF
    omega
  · -- a Farkas certificate over the slot facts and the bound
    simp only [ok1, decide_eq_true_eq, hcv] at hv
    obtain ⟨hl0, hn1, hn2, hn3, ha, hb, hcc⟩ := hv
    exact (farkas_slot x y s t _ _ _ _ _ _ _ _ _ _ hl0 ha hb hcc (hs _ _ hn1) (hs _ _ hn2) (hs _ _ hn3)
      (h ▸ hF)).elim
  · -- a line without lattice points
    simp only [ok2, decide_eq_true_eq, hcv] at hv
    obtain ⟨hc1, ha, hb, hcc⟩ := hv
    have e1 := e _ hc1
    simp only [pot] at e1
    exact (dvd_contra x y _ _ _ _ ha hb hcc (by simp only [dA, dB, dC]; linear_combination e1)).elim

theorem far_step' (v : V) (t : Fin 12) (h : F v = pot v t) (hF : R0c v.2.2 < F v) (hrep : repB v.2.2 t = true) :
    ∃ w, G.Adj v w ∧ F w + 1 = F v := by
  obtain ⟨x, y, s⟩ := v
  exact far_step s t x y h hF hrep

/-- The symmetry maps the edge table onto itself, is an involution, permutes the potentials with F
invariant, keeps R0c, fixes v0, and every pair and class has its checked representative. -/
def sym_ok_dec : PLift ((∀ e ∈ E, (piS e.1, piS e.2.1, 1 * e.2.2.1 + 1 * e.2.2.2 + tauX e.2.1 - tauX e.1,
      0 * e.2.2.1 + (-1) * e.2.2.2 + tauY e.2.1 - tauY e.1) ∈ E) ∧
    (∀ s, piS (piS s) = s ∧ 1 * tauX s + 1 * tauY s + tauX (piS s) = 0 ∧
      0 * tauX s + (-1) * tauY s + tauY (piS s) = 0 ∧ R0c (piS s) = R0c s ∧
      (repC s = true ∨ repC (piS s) = true)) ∧
    (∀ t, rhoP (rhoP t) = t ∧ Ac (rhoP t) * 1 + Bc (rhoP t) * 0 = Ac t ∧
      Ac (rhoP t) * 1 + Bc (rhoP t) * (-1) = Bc t) ∧
    (∀ s t, Ac (rhoP t) * tauX s + Bc (rhoP t) * tauY s + Cc (piS s) (rhoP t) = Cc s t ∧
      (repB s t = true ∨ repB (piS s) (rhoP t) = true)) ∧
    sig v0 = v0) := ⟨by
  decide +kernel⟩

theorem sym_ok : (∀ e ∈ E, (piS e.1, piS e.2.1, 1 * e.2.2.1 + 1 * e.2.2.2 + tauX e.2.1 - tauX e.1,
      0 * e.2.2.1 + (-1) * e.2.2.2 + tauY e.2.1 - tauY e.1) ∈ E) ∧
    (∀ s, piS (piS s) = s ∧ 1 * tauX s + 1 * tauY s + tauX (piS s) = 0 ∧
      0 * tauX s + (-1) * tauY s + tauY (piS s) = 0 ∧ R0c (piS s) = R0c s ∧
      (repC s = true ∨ repC (piS s) = true)) ∧
    (∀ t, rhoP (rhoP t) = t ∧ Ac (rhoP t) * 1 + Bc (rhoP t) * 0 = Ac t ∧
      Ac (rhoP t) * 1 + Bc (rhoP t) * (-1) = Bc t) ∧
    (∀ s t, Ac (rhoP t) * tauX s + Bc (rhoP t) * tauY s + Cc (piS s) (rhoP t) = Cc s t ∧
      (repB s t = true ∨ repB (piS s) (rhoP t) = true)) ∧
    sig v0 = v0 := sym_ok_dec.down

theorem sig_sig (v : V) : sig (sig v) = v := by
  obtain ⟨x, y, s⟩ := v
  obtain ⟨h1, h2, h3, -, -⟩ := sym_ok.2.1 s
  simp only [sig, Prod.mk.injEq]
  exact ⟨by linear_combination h2, by linear_combination h3, h1⟩

theorem sig_inj {u w : V} (h : sig u = sig w) : u = w := by
  rw [← sig_sig u, ← sig_sig w, h]

theorem sig_adj (u w : V) (h : G.Adj u w) : G.Adj (sig u) (sig w) := by
  rw [G, SimpleGraph.fromRel_adj] at h ⊢
  obtain ⟨hne, h | h⟩ := h
  · refine ⟨fun e => hne (sig_inj e), Or.inl ?_⟩
    obtain ⟨e, he, h1, h2, h3, h4⟩ := h
    obtain ⟨x, y, s⟩ := u
    obtain ⟨x', y', s'⟩ := w
    simp only at h1 h2 h3 h4
    subst h1 h2 h3 h4
    exact ⟨_, sym_ok.1 e he, rfl, rfl, by simp only [sig]; ring, by simp only [sig]; ring⟩
  · refine ⟨fun e => hne (sig_inj e), Or.inr ?_⟩
    obtain ⟨e, he, h1, h2, h3, h4⟩ := h
    obtain ⟨x, y, s⟩ := w
    obtain ⟨x', y', s'⟩ := u
    simp only at h1 h2 h3 h4
    subst h1 h2 h3 h4
    exact ⟨_, sym_ok.1 e he, rfl, rfl, by simp only [sig]; ring, by simp only [sig]; ring⟩

theorem sig_pot (v : V) (t : Fin 12) : pot (sig v) (rhoP t) = pot v t := by
  obtain ⟨x, y, s⟩ := v
  obtain ⟨-, ha, hb⟩ := sym_ok.2.2.1 t
  obtain ⟨hc, -⟩ := sym_ok.2.2.2.1 s t
  simp only [pot, sig]
  linear_combination x * ha + y * hb + hc

theorem sig_F (v : V) : F (sig v) = F v := by
  apply le_antisymm
  · apply F_le_all
    intro t
    have h := sig_pot v (rhoP t)
    rw [(sym_ok.2.2.1 t).1] at h
    rw [h]
    exact le_F v (rhoP t)
  · apply F_le_all
    intro t
    rw [← sig_pot v t]
    exact le_F (sig v) (rhoP t)

theorem far_desc (v : V) (hF : R0c v.2.2 < F v) : ∃ w, G.Adj v w ∧ F w + 1 = F v := by
  obtain ⟨x, y, s⟩ := v
  obtain ⟨t, ht⟩ := exists_F (x, y, s)
  rcases (sym_ok.2.2.2.1 s t).2 with hr | hr
  · exact far_step s t x y ht hF hr
  · obtain ⟨w, hw, he⟩ := far_step' (sig (x, y, s)) (rhoP t) (by rw [sig_F, sig_pot]; exact ht)
      (by rw [sig_F]; show R0c (piS s) < F (x, y, s); rw [(sym_ok.2.1 s).2.2.2.1]; exact hF) hr
    refine ⟨sig w, ?_, ?_⟩
    · have := sig_adj _ _ hw
      rwa [sig_sig] at this
    · rw [sig_F]
      rw [sig_F] at he
      exact he

/-- Three bounds pot a_k ≤ t and one linear fact px x + py y + q ≤ 0 at (x, y, s), with
multipliers whose x and y parts cancel and whose constants add up to a positive number, cannot
hold together. -/
theorem farkas_ub (x y : ℤ) (s : Fin 24) (a1 a2 a3 : Fin 12) (t l1 l2 l3 px py q lq : ℤ)
    (hc : 0 ≤ l1 ∧ 0 ≤ l2 ∧ 0 ≤ l3 ∧ 0 ≤ lq ∧
      l1 * Ac a1 + l2 * Ac a2 + l3 * Ac a3 + lq * px = 0 ∧
      l1 * Bc a1 + l2 * Bc a2 + l3 * Bc a3 + lq * py = 0 ∧
      0 < l1 * (Cc s a1 - t) + l2 * (Cc s a2 - t) + l3 * (Cc s a3 - t) + lq * q)
    (h1 : pot (x, y, s) a1 ≤ t) (h2 : pot (x, y, s) a2 ≤ t) (h3 : pot (x, y, s) a3 ≤ t)
    (h4 : px * x + py * y + q ≤ 0) : False := by
  obtain ⟨hl1, hl2, hl3, hlq, hx, hy, hk⟩ := hc
  have e1 := mul_le_mul_of_nonneg_left h1 hl1
  have e2 := mul_le_mul_of_nonneg_left h2 hl2
  have e3 := mul_le_mul_of_nonneg_left h3 hl3
  have e4 := mul_le_mul_of_nonneg_left h4 hlq
  have hx' : (l1 * Ac a1 + l2 * Ac a2 + l3 * Ac a3 + lq * px) * x = 0 := by rw [hx, zero_mul]
  have hy' : (l1 * Bc a1 + l2 * Bc a2 + l3 * Bc a3 + lq * py) * y = 0 := by rw [hy, zero_mul]
  simp only [pot] at e1 e2 e3
  nlinarith [e1, e2, e3, e4, hx', hy', hk]

/-- The near box of class s: the cells |x| ≤ BXn s, |y| ≤ BYn s hold its vertices with F ≤ R0c s. -/
def BXn (s : Fin 24) : ℕ := tgetN 187648910731946 2 s.val

def BYn (s : Fin 24) : ℕ := tgetN 205517048425111 2 s.val

theorem nb_c0 : ∀ s : Fin 24, 0 < 2 * (Cc s 0 - (R0c s)) + 4 * (Cc s 11 - (R0c s)) + 0 * (Cc s 0 - (R0c s)) + 36 * ((BXn s : ℤ) + 1) := by
  decide +kernel

theorem sb_c0 : ∀ s : Fin 24, 0 < 2 * (Cc s 2 - (6)) + 8 * (Cc s 11 - (6)) + 0 * (Cc s 0 - (6)) + 48 * (2) := by
  decide +kernel

theorem nb_c1 : ∀ s : Fin 24, 0 < 4 * (Cc s 4 - (R0c s)) + 4 * (Cc s 6 - (R0c s)) + 0 * (Cc s 0 - (R0c s)) + 48 * ((BXn s : ℤ) + 1) := by
  decide +kernel

theorem sb_c1 : ∀ s : Fin 24, 0 < 5 * (Cc s 4 - (6)) + 4 * (Cc s 7 - (6)) + 0 * (Cc s 0 - (6)) + 48 * (2) := by
  decide +kernel

theorem nb_c2 : ∀ s : Fin 24, 0 < 2 * (Cc s 2 - (R0c s)) + 4 * (Cc s 3 - (R0c s)) + 0 * (Cc s 0 - (R0c s)) + 36 * ((BYn s : ℤ) + 1) := by
  decide +kernel

theorem sb_c2 : ∀ s : Fin 24, 0 < 5 * (Cc s 3 - (6)) + 2 * (Cc s 11 - (6)) + 0 * (Cc s 0 - (6)) + 21 * (2) := by
  decide +kernel

theorem nb_c3 : ∀ s : Fin 24, 0 < 5 * (Cc s 9 - (R0c s)) + 2 * (Cc s 11 - (R0c s)) + 0 * (Cc s 0 - (R0c s)) + 39 * ((BYn s : ℤ) + 1) := by
  decide +kernel

theorem sb_c3 : ∀ s : Fin 24, 0 < 5 * (Cc s 9 - (6)) + 2 * (Cc s 11 - (6)) + 0 * (Cc s 0 - (6)) + 39 * (2) := by
  decide +kernel

theorem nn_c : ∀ s : Fin 24, 0 < 4 * (Cc s 4 - (-1)) + 4 * (Cc s 10 - (-1)) + 0 * (Cc s 0 - (-1)) + 0 * (0) := by
  decide +kernel

/-- Every vertex of class s with F at most R0c s lies in the near box of class s. -/
theorem near_box (x y : ℤ) (s : Fin 24) (hF : F (x, y, s) ≤ R0c s) :
    -(BXn s : ℤ) ≤ x ∧ x ≤ BXn s ∧ -(BYn s : ℤ) ≤ y ∧ y ≤ BYn s := by
  have u := fun k => (le_F (x, y, s) k).trans hF
  refine ⟨?_, ?_, ?_, ?_⟩ <;> by_contra hc
  · exact farkas_ub x y s 0 11 0 (R0c s) 2 4 0 (1) (0) ((BXn s : ℤ) + 1) 36 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, nb_c0 s⟩ (u _) (u _) (u _) (by omega)
  · exact farkas_ub x y s 4 6 0 (R0c s) 4 4 0 (-1) (0) ((BXn s : ℤ) + 1) 48 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, nb_c1 s⟩ (u _) (u _) (u _) (by omega)
  · exact farkas_ub x y s 2 3 0 (R0c s) 2 4 0 (0) (1) ((BYn s : ℤ) + 1) 36 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, nb_c2 s⟩ (u _) (u _) (u _) (by omega)
  · exact farkas_ub x y s 9 11 0 (R0c s) 5 2 0 (0) (-1) ((BYn s : ℤ) + 1) 39 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, nb_c3 s⟩ (u _) (u _) (u _) (by omega)

/-- Every vertex with F at most 6 lies in the cells |x| ≤ 1, |y| ≤ 1. -/
theorem small_box (x y : ℤ) (s : Fin 24) (hF : F (x, y, s) ≤ 6) :
    -1 ≤ x ∧ x ≤ 1 ∧ -1 ≤ y ∧ y ≤ 1 := by
  have u := fun k => (le_F (x, y, s) k).trans hF
  refine ⟨?_, ?_, ?_, ?_⟩ <;> by_contra hc
  · exact farkas_ub x y s 2 11 0 (6) 2 8 0 (1) (0) (2) 48 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, sb_c0 s⟩ (u _) (u _) (u _) (by omega)
  · exact farkas_ub x y s 4 7 0 (6) 5 4 0 (-1) (0) (2) 48 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, sb_c1 s⟩ (u _) (u _) (u _) (by omega)
  · exact farkas_ub x y s 3 11 0 (6) 5 2 0 (0) (1) (2) 21 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, sb_c2 s⟩ (u _) (u _) (u _) (by omega)
  · exact farkas_ub x y s 9 11 0 (6) 5 2 0 (0) (-1) (2) 39 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, sb_c3 s⟩ (u _) (u _) (u _) (by omega)

theorem F_nonneg (v : V) : 0 ≤ F v := by
  obtain ⟨x, y, s⟩ := v
  by_contra hc
  have u := fun k => (le_F (x, y, s) k).trans (show F (x, y, s) ≤ -1 by omega)
  exact farkas_ub x y s 4 10 0 (-1) 4 4 0 (0) (0) (0) 0 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, nn_c s⟩ (u _) (u _) (u _) (by norm_num)

/-- The vertices near v0 where the graph distance is not the largest potential, with the distance. -/
def O : List (V × ℤ) :=
  [((0, 0, 18), 0),
    ((0, 0, 13), 1),
    ((0, 0, 21), 1),
    ((0, 1, 3), 1),
    ((0, 1, 19), 1),
    ((0, 0, 8), 2),
    ((0, 0, 17), 2),
    ((0, 0, 20), 2),
    ((0, 1, 4), 2),
    ((0, 1, 15), 2),
    ((0, 1, 22), 2),
    ((0, 0, 23), 3),
    ((0, 1, 11), 3),
    ((0, 1, 16), 3),
    ((1, 0, 7), 3),
    ((1, 0, 14), 3),
    ((1, 0, 12), 4),
    ((1, 1, 0), 4)]

/-- The cells (x, y) of the vertices of O. -/
def obox (x y : ℤ) : Bool := decide (0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ y ∧ y ≤ 1)

/-- The distance formula: the value listed in O, and the largest potential off O. -/
def fv (v : V) : ℤ :=
  if obox v.1 v.2.1 then ((O.find? fun o => decide (o.1 = v)).map Prod.snd).getD (F v) else F v

theorem fv_out (x y : ℤ) (s : Fin 24) (h : ¬ obox x y = true) : fv (x, y, s) = F (x, y, s) := by
  unfold fv
  rw [if_neg h]

theorem fv_of (v : V) (h : ∀ o ∈ O, o.1 ≠ v) : fv v = F v := by
  have hn : O.find? (fun o => decide (o.1 = v)) = none := by
    rw [List.find?_eq_none]
    intro o ho
    simpa using h o ho
  unfold fv
  split_ifs
  · simp [hn]
  · rfl

/-- The vertices of O have F and fv below 6 and fv nonnegative, and fv changes by at most one
along the edges at the vertices of O. -/
def O_ok_dec : PLift (∀ o ∈ O, F o.1 < 6 ∧ 0 ≤ fv o.1 ∧ fv o.1 < 6 ∧ ∀ e ∈ E,
    (e.1 = o.1.2.2 → fv (o.1.1 + e.2.2.1, o.1.2.1 + e.2.2.2, e.2.1) ≤ fv o.1 + 1 ∧
      fv o.1 ≤ fv (o.1.1 + e.2.2.1, o.1.2.1 + e.2.2.2, e.2.1) + 1) ∧
    (e.2.1 = o.1.2.2 → fv (o.1.1 - e.2.2.1, o.1.2.1 - e.2.2.2, e.1) ≤ fv o.1 + 1 ∧
      fv o.1 ≤ fv (o.1.1 - e.2.2.1, o.1.2.1 - e.2.2.2, e.1) + 1)) := ⟨by
  decide +kernel⟩

theorem O_ok : ∀ o ∈ O, F o.1 < 6 ∧ 0 ≤ fv o.1 ∧ fv o.1 < 6 ∧ ∀ e ∈ E,
    (e.1 = o.1.2.2 → fv (o.1.1 + e.2.2.1, o.1.2.1 + e.2.2.2, e.2.1) ≤ fv o.1 + 1 ∧
      fv o.1 ≤ fv (o.1.1 + e.2.2.1, o.1.2.1 + e.2.2.2, e.2.1) + 1) ∧
    (e.2.1 = o.1.2.2 → fv (o.1.1 - e.2.2.1, o.1.2.1 - e.2.2.2, e.1) ≤ fv o.1 + 1 ∧
      fv o.1 ≤ fv (o.1.1 - e.2.2.1, o.1.2.1 - e.2.2.2, e.1) + 1) := O_ok_dec.down

theorem adj_cases (u w : V) (h : G.Adj u w) : ∃ e ∈ E,
    (e.1 = u.2.2 ∧ w = (u.1 + e.2.2.1, u.2.1 + e.2.2.2, e.2.1)) ∨
    (e.2.1 = u.2.2 ∧ w = (u.1 - e.2.2.1, u.2.1 - e.2.2.2, e.1)) := by
  rw [G, SimpleGraph.fromRel_adj] at h
  obtain ⟨x, y, s⟩ := u
  obtain ⟨x', y', s'⟩ := w
  obtain ⟨-, ⟨e, he, h1, h2, h3, h4⟩ | ⟨e, he, h1, h2, h3, h4⟩⟩ := h
  · simp only at h1 h2 h3 h4
    exact ⟨e, he, Or.inl ⟨h1.symm, by rw [h2, h3, h4]⟩⟩
  · simp only at h1 h2 h3 h4
    refine ⟨e, he, Or.inr ⟨h2.symm, ?_⟩⟩
    rw [h1, h3, h4]
    simp

theorem lip_fv (u w : V) (h : G.Adj u w) : fv w ≤ fv u + 1 := by
  by_cases hu : ∃ o ∈ O, o.1 = u
  · obtain ⟨o, ho, rfl⟩ := hu
    obtain ⟨-, -, -, hO⟩ := O_ok o ho
    obtain ⟨e, he, ⟨h1, rfl⟩ | ⟨h1, rfl⟩⟩ := adj_cases o.1 w h
    · exact ((hO e he).1 h1).1
    · exact ((hO e he).2 h1).1
  by_cases hw : ∃ o ∈ O, o.1 = w
  · obtain ⟨o, ho, rfl⟩ := hw
    obtain ⟨-, -, -, hO⟩ := O_ok o ho
    obtain ⟨e, he, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := adj_cases o.1 u h.symm
    · rw [h2]
      exact ((hO e he).1 h1).2
    · rw [h2]
      exact ((hO e he).2 h1).2
  push Not at hu hw
  rw [fv_of u hu, fv_of w hw]
  exact lip u w h

theorem fv_nonneg (v : V) : 0 ≤ fv v := by
  by_cases hv : ∃ o ∈ O, o.1 = v
  · obtain ⟨o, ho, rfl⟩ := hv
    exact (O_ok o ho).2.1
  push Not at hv
  rw [fv_of v hv]
  exact F_nonneg v

def R0c_ge_dec : PLift (∀ s, 6 ≤ R0c s) := ⟨by
  decide +kernel⟩

theorem R0c_ge : ∀ s, 6 ≤ R0c s := R0c_ge_dec.down

/-- The near check computes the potentials as differences of natural numbers: at the cell (a, b) of
the near box of class s, pot = potP - potQ. -/
def apN (i : Fin 12) : ℕ := tgetN 156639698944 4 i.val

def amN (i : Fin 12) : ℕ := tgetN 92358976734296 4 i.val

def bpN (i : Fin 12) : ℕ := tgetN 40099226058752 4 i.val

def bmN (i : Fin 12) : ℕ := tgetN 284788 4 i.val

def kpN (s : Fin 24) (i : Fin 12) : ℕ := tgetN 1418416529798507260684665695192080104855545909834413046645658265141728298792703317659694833453594172394027603555966468908143659294245708155836778404825388797317613283650518553971373591157769655237767327170149924163687000180062131914222704538687804265958211532740462156476609836296563170938150347374312832700596567370948886877802657514566053184111348546188997209285105160203341695695286809093580696380468683488800770133919563965165299927341635759402243866696828026677533142333247304139907325488054083960818265803313818276 6 (Nat.add (Nat.mul s.val 12) i.val)

def kmN (s : Fin 24) (i : Fin 12) : ℕ := tgetN 4638269307343576741184094226170823788694144360474064424505031090692752102067832799544728129029742749513976576332613095367298890667307923812090350404954192849956889975463253502357545594693570616313391305413600599641218242770576942268227556083700850752068194729069103561890140336550707568598914178789395751954832001610305143694560334354453029562647870218835108718496235514482519325387796065362978081041822853496264280909986895850021509837648803674843126682585121634399260326485420818142093290840462678409152349188653056 6 (Nat.add (Nat.mul s.val 12) i.val)

def pqOK : Bool :=
  (List.finRange 12).all fun i => decide ((apN i : ℤ) - amN i = Ac i ∧ (bpN i : ℤ) - bmN i = Bc i) &&
    (List.finRange 24).all fun s => decide ((kpN s i : ℤ) - kmN s i = Cc s i - Ac i * BXn s - Bc i * BYn s)

def pq_ok_dec : PLift (pqOK = true) := ⟨by
  decide +kernel⟩

theorem pq_ok : pqOK = true := pq_ok_dec.down

def potP (s : Fin 24) (a b : ℕ) (i : Fin 12) : ℕ :=
  Nat.add (Nat.add (Nat.mul (apN i) a) (Nat.mul (bpN i) b)) (kpN s i)

def potQ (s : Fin 24) (a b : ℕ) (i : Fin 12) : ℕ :=
  Nat.add (Nat.add (Nat.mul (amN i) a) (Nat.mul (bmN i) b)) (kmN s i)

theorem potPQ_val (s : Fin 24) (a b : ℕ) (i : Fin 12) :
    (potP s a b i : ℤ) - potQ s a b i = pot ((a : ℤ) - BXn s, (b : ℤ) - BYn s, s) i := by
  have h := pq_ok
  unfold pqOK at h
  simp only [List.all_eq_true, List.mem_finRange, Bool.and_eq_true, decide_eq_true_eq, forall_const] at h
  obtain ⟨⟨hA, hB⟩, hK⟩ := h i
  have hK' := hK s
  simp only [potP, potQ, pot, Nat.add_eq, Nat.mul_eq]
  push_cast
  linear_combination (a : ℤ) * hA + (b : ℤ) * hB + hK'

/-- The larger of the differences p.1 - p.2 and q.1 - q.2, as a pair. -/
def pmax (p q : ℕ × ℕ) : ℕ × ℕ := cond (Nat.ble (Nat.add p.1 q.2) (Nat.add q.1 p.2)) q p

theorem pmax_val (p q : ℕ × ℕ) :
    ((pmax p q).1 : ℤ) - (pmax p q).2 = max ((p.1 : ℤ) - p.2) ((q.1 : ℤ) - q.2) := by
  unfold pmax
  cases h : Nat.ble (Nat.add p.1 q.2) (Nat.add q.1 p.2)
  · have h' : ¬ Nat.add p.1 q.2 ≤ Nat.add q.1 p.2 := fun hc =>
      absurd (Nat.ble_eq_true_of_le hc) (by rw [h]; decide)
    simp only [cond_false, Nat.add_eq] at h' ⊢
    omega
  · have h' := Nat.le_of_ble_eq_true h
    simp only [cond_true, Nat.add_eq] at h' ⊢
    omega

/-- F at the cell (a, b) of the near box of class s, and at the end of the edge at position p from
there, as pairs. -/
def FP (s : Fin 24) (a b : ℕ) : ℕ × ℕ :=
  pmax (pmax (pmax (pmax (pmax (pmax (pmax (pmax (pmax (pmax (pmax ((potP s a b 0, potQ s a b 0)) (potP s a b 1, potQ s a b 1)) (potP s a b 2, potQ s a b 2)) (potP s a b 3, potQ s a b 3)) (potP s a b 4, potQ s a b 4)) (potP s a b 5, potQ s a b 5)) (potP s a b 6, potQ s a b 6)) (potP s a b 7, potQ s a b 7)) (potP s a b 8, potQ s a b 8)) (potP s a b 9, potQ s a b 9)) (potP s a b 10, potQ s a b 10)) (potP s a b 11, potQ s a b 11)

def FPn (s : Fin 24) (a b p : ℕ) : ℕ × ℕ :=
  pmax (pmax (pmax (pmax (pmax (pmax (pmax (pmax (pmax (pmax (pmax ((Nat.add (potP s a b 0) (dlvN p 0), Nat.add (potQ s a b 0) 8)) (Nat.add (potP s a b 1) (dlvN p 1), Nat.add (potQ s a b 1) 8)) (Nat.add (potP s a b 2) (dlvN p 2), Nat.add (potQ s a b 2) 8)) (Nat.add (potP s a b 3) (dlvN p 3), Nat.add (potQ s a b 3) 8)) (Nat.add (potP s a b 4) (dlvN p 4), Nat.add (potQ s a b 4) 8)) (Nat.add (potP s a b 5) (dlvN p 5), Nat.add (potQ s a b 5) 8)) (Nat.add (potP s a b 6) (dlvN p 6), Nat.add (potQ s a b 6) 8)) (Nat.add (potP s a b 7) (dlvN p 7), Nat.add (potQ s a b 7) 8)) (Nat.add (potP s a b 8) (dlvN p 8), Nat.add (potQ s a b 8) 8)) (Nat.add (potP s a b 9) (dlvN p 9), Nat.add (potQ s a b 9) 8)) (Nat.add (potP s a b 10) (dlvN p 10), Nat.add (potQ s a b 10) 8)) (Nat.add (potP s a b 11) (dlvN p 11), Nat.add (potQ s a b 11) 8)

theorem FP_val (s : Fin 24) (a b : ℕ) :
    ((FP s a b).1 : ℤ) - (FP s a b).2 = F ((a : ℤ) - BXn s, (b : ℤ) - BYn s, s) := by
  simp only [FP, F, pmax_val, potPQ_val]

theorem FPn_val (s : Fin 24) (a b p : ℕ) (hp : p < 90) (hs : srcv p = s.val) :
    ((FPn s a b p).1 : ℤ) - (FPn s a b p).2 = F ((a : ℤ) - BXn s + dxv p, (b : ℤ) - BYn s + dyv p, tgtF p) := by
  obtain ⟨e, -, h1, h2, h3, h4, h5⟩ := edge_of p hp
  have hs' : e.1 = s := Fin.ext (h1.trans hs)
  have ht' : e.2.1 = tgtF p := Fin.ext (by
    show e.2.1.val = tgtv p % 24
    rw [← h2, Nat.mod_eq_of_lt e.2.1.isLt])
  have key : ∀ i, ((Nat.add (potP s a b i) (dlvN p i) : ℕ) : ℤ) - (Nat.add (potQ s a b i) 8 : ℕ) =
      pot ((a : ℤ) - BXn s + dxv p, (b : ℤ) - BYn s + dyv p, tgtF p) i := by
    intro i
    have hsh := shift ((a : ℤ) - BXn s) ((b : ℤ) - BYn s) e i
    rw [hs', ht', h3, h4] at hsh
    rw [hsh, ← potPQ_val, ← h5 i]
    simp only [dlv, Nat.add_eq]
    push_cast
    ring
  simp only [FPn, F, pmax_val, key]

/-- fv at the cell (a, b) of the near box of class s, and at the end of the edge at position p from
there: by the pairs off the cells of O. -/
def fvN (s : Fin 24) (a b : ℕ) : ℤ :=
  if obox ((a : ℤ) - BXn s) ((b : ℤ) - BYn s) then fv ((a : ℤ) - BXn s, (b : ℤ) - BYn s, s)
  else Int.subNatNat (FP s a b).1 (FP s a b).2

def fvNn (s : Fin 24) (a b p : ℕ) : ℤ :=
  if obox ((a : ℤ) - BXn s + dxv p) ((b : ℤ) - BYn s + dyv p) then
    fv ((a : ℤ) - BXn s + dxv p, (b : ℤ) - BYn s + dyv p, tgtF p)
  else Int.subNatNat (FPn s a b p).1 (FPn s a b p).2

theorem fvN_eq (s : Fin 24) (a b : ℕ) : fvN s a b = fv ((a : ℤ) - BXn s, (b : ℤ) - BYn s, s) := by
  unfold fvN
  split_ifs with h
  · rfl
  · rw [fv_out _ _ _ h, ← FP_val, Int.subNatNat_eq_coe]

theorem fvNn_eq (s : Fin 24) (a b p : ℕ) (hp : p < 90) (hs : srcv p = s.val) :
    fvNn s a b p = fv ((a : ℤ) - BXn s + dxv p, (b : ℤ) - BYn s + dyv p, tgtF p) := by
  unfold fvNn
  split_ifs with h
  · rfl
  · rw [fv_out _ _ _ h, ← FPn_val s a b p hp hs, Int.subNatNat_eq_coe]

/-- For each class s and each cell of its near box with F at most R0c s, other than v0, the position
in E of an edge along which fv decreases. -/
def nearT (s : ℕ) : ℕ :=
  match s with
  | 0 => 27172216755057383603062004459952437906425097106862670189602514403328
  | 1 => 78282706515200733494640640
  | 2 => 136465831102892801607598080
  | 3 => 228359740581384786049592155216948257206560620544
  | 4 => 319703636813670777053786109370432711614313529344
  | 5 => 437273013396785435053085368050745003798995927040
  | 6 => 506316120873733223359572890093179354773654077440
  | 7 => 575359228265605227638947918407822134629875318784
  | 8 => 20094188914934163917373748311601709056
  | 9 => 0
  | 10 => 0
  | 11 => 3429610740847511965823603211277860601856
  | 12 => 0
  | 13 => 0
  | 14 => 0
  | 15 => 0
  | 16 => 0
  | 17 => 0
  | 18 => 11774799123693116111742952600128125589977563136
  | 19 => 14743720834030483617866187874221402919366513923815946984288245776384
  | 20 => 13558859426838768419447312116023671650612592640
  | 21 => 0
  | 22 => 0
  | 23 => 15699732164929265981277780772641188812395216896
  | _ => 0

def nearE (s : Fin 24) (a b : ℕ) : ℕ := tgetN (nearT s.val) 7 (a * (2 * BYn s + 1) + b)

/-- The near check of class s. -/
def nearOK (s : Fin 24) : Bool :=
  !repC s || (List.range (2 * BXn s + 1)).all fun a => (List.range (2 * BYn s + 1)).all fun b =>
    Nat.blt (Nat.add (R0N s) (FP s a b).2) (FP s a b).1 ||
      (Nat.beq a (BXn s) && Nat.beq b (BYn s) && Nat.beq s.val 18) ||
      (Nat.blt (nearE s a b) 90 && Nat.beq (srcv (nearE s a b)) s.val &&
        decide (fvNn s a b (nearE s a b) + 1 = fvN s a b))

def nearOK0_dec : PLift (nearOK 0 = true) := ⟨by
  decide +kernel⟩

def nearOK1_dec : PLift (nearOK 1 = true) := ⟨by
  decide +kernel⟩

def nearOK2_dec : PLift (nearOK 2 = true) := ⟨by
  decide +kernel⟩

def nearOK3_dec : PLift (nearOK 3 = true) := ⟨by
  decide +kernel⟩

def nearOK4_dec : PLift (nearOK 4 = true) := ⟨by
  decide +kernel⟩

def nearOK5_dec : PLift (nearOK 5 = true) := ⟨by
  decide +kernel⟩

def nearOK6_dec : PLift (nearOK 6 = true) := ⟨by
  decide +kernel⟩

def nearOK7_dec : PLift (nearOK 7 = true) := ⟨by
  decide +kernel⟩

def nearOK8_dec : PLift (nearOK 8 = true) := ⟨by
  decide +kernel⟩

def nearOK9_dec : PLift (nearOK 9 = true) := ⟨by
  decide +kernel⟩

def nearOK10_dec : PLift (nearOK 10 = true) := ⟨by
  decide +kernel⟩

def nearOK11_dec : PLift (nearOK 11 = true) := ⟨by
  decide +kernel⟩

def nearOK12_dec : PLift (nearOK 12 = true) := ⟨by
  decide +kernel⟩

def nearOK13_dec : PLift (nearOK 13 = true) := ⟨by
  decide +kernel⟩

def nearOK14_dec : PLift (nearOK 14 = true) := ⟨by
  decide +kernel⟩

def nearOK15_dec : PLift (nearOK 15 = true) := ⟨by
  decide +kernel⟩

def nearOK16_dec : PLift (nearOK 16 = true) := ⟨by
  decide +kernel⟩

def nearOK17_dec : PLift (nearOK 17 = true) := ⟨by
  decide +kernel⟩

def nearOK18_dec : PLift (nearOK 18 = true) := ⟨by
  decide +kernel⟩

def nearOK19_dec : PLift (nearOK 19 = true) := ⟨by
  decide +kernel⟩

def nearOK20_dec : PLift (nearOK 20 = true) := ⟨by
  decide +kernel⟩

def nearOK21_dec : PLift (nearOK 21 = true) := ⟨by
  decide +kernel⟩

def nearOK22_dec : PLift (nearOK 22 = true) := ⟨by
  decide +kernel⟩

def nearOK23_dec : PLift (nearOK 23 = true) := ⟨by
  decide +kernel⟩

theorem nearOK_all (k : Fin 24) : nearOK k = true := by
  fin_cases k
  exacts [nearOK0_dec.down, nearOK1_dec.down, nearOK2_dec.down, nearOK3_dec.down, nearOK4_dec.down, nearOK5_dec.down, nearOK6_dec.down, nearOK7_dec.down, nearOK8_dec.down, nearOK9_dec.down, nearOK10_dec.down, nearOK11_dec.down, nearOK12_dec.down, nearOK13_dec.down, nearOK14_dec.down, nearOK15_dec.down, nearOK16_dec.down, nearOK17_dec.down, nearOK18_dec.down, nearOK19_dec.down, nearOK20_dec.down, nearOK21_dec.down, nearOK22_dec.down, nearOK23_dec.down]

/-- Every vertex of a checked class s with F at most R0c s, other than v0, has a neighbor where fv is
one less. -/
theorem near_desc_rep (v : V) (hF : F v ≤ R0c v.2.2) (hv : v ≠ v0) (hrep : repC v.2.2 = true) :
    ∃ w, G.Adj v w ∧ fv w + 1 = fv v := by
  obtain ⟨x, y, s⟩ := v
  change F (x, y, s) ≤ R0c s at hF
  change repC s = true at hrep
  obtain ⟨hx1, hx2, hy1, hy2⟩ := near_box x y s hF
  have h1 := nearOK_all s
  unfold nearOK at h1
  rw [hrep] at h1
  simp only [Bool.not_true, Bool.false_or, List.all_eq_true, List.mem_range] at h1
  have h' := h1 (x + BXn s).toNat (by omega) (y + BYn s).toNat (by omega)
  have ex : (((x + BXn s).toNat : ℕ) : ℤ) - BXn s = x := by omega
  have ey : (((y + BYn s).toNat : ℕ) : ℤ) - BYn s = y := by omega
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Nat.blt_eq, Nat.beq_eq, Nat.add_eq] at h'
  rcases h' with (h2 | ⟨⟨h2, h3⟩, h4⟩) | ⟨⟨hlt, hs⟩, hfe⟩
  · have hv' := FP_val s (x + BXn s).toNat (y + BYn s).toNat
    rw [ex, ey] at hv'
    have hr : R0c s = (R0N s : ℤ) := rfl
    omega
  · exfalso
    apply hv
    have hx0 : x = 0 := by omega
    have hy0 : y = 0 := by omega
    have hs0 : s = 18 := Fin.ext h4
    rw [hx0, hy0, hs0]
    rfl
  · rw [fvNn_eq _ _ _ _ hlt hs, fvN_eq, ex, ey] at hfe
    obtain ⟨e, hmem, h1, h2, h3, h4, -⟩ := edge_of _ hlt
    have ha := adj_of_mem e hmem x y
    have hs' : e.1 = s := Fin.ext (h1.trans hs)
    have ht' : e.2.1 = tgtF (nearE s (x + BXn s).toNat (y + BYn s).toNat) := Fin.ext (by
      show e.2.1.val = tgtv (nearE s (x + BXn s).toNat (y + BYn s).toNat) % 24
      rw [← h2, Nat.mod_eq_of_lt e.2.1.isLt])
    rw [hs', ht', h3, h4] at ha
    exact ⟨_, ha, hfe⟩

def sym_O_dec : PLift (∀ o ∈ O, (∃ o' ∈ O, o'.1 = sig o.1) ∧ fv (sig o.1) = fv o.1) := ⟨by
  decide +kernel⟩

theorem sym_O : ∀ o ∈ O, (∃ o' ∈ O, o'.1 = sig o.1) ∧ fv (sig o.1) = fv o.1 := sym_O_dec.down

theorem sig_fv (v : V) : fv (sig v) = fv v := by
  by_cases hv : ∃ o ∈ O, o.1 = v
  · obtain ⟨o, ho, rfl⟩ := hv
    exact (sym_O o ho).2
  push Not at hv
  have hs : ∀ o ∈ O, o.1 ≠ sig v := by
    intro o ho he
    obtain ⟨o', ho', he'⟩ := (sym_O o ho).1
    apply hv o' ho'
    rw [he', he, sig_sig]
  rw [fv_of _ hs, fv_of _ hv, sig_F]

theorem near_desc (v : V) (hF : F v ≤ R0c v.2.2) (hv : v ≠ v0) : ∃ w, G.Adj v w ∧ fv w + 1 = fv v := by
  rcases (sym_ok.2.1 v.2.2).2.2.2.2 with hr | hr
  · exact near_desc_rep v hF hv hr
  · have hu : F (sig v) ≤ R0c (sig v).2.2 := by
      rw [sig_F]
      show F v ≤ R0c (piS v.2.2)
      rw [(sym_ok.2.1 v.2.2).2.2.2.1]
      exact hF
    have huv : sig v ≠ v0 := fun h => hv (by rw [← sig_sig v, h, sym_ok.2.2.2.2])
    obtain ⟨w, hw, he⟩ := near_desc_rep (sig v) hu huv hr
    refine ⟨sig w, ?_, ?_⟩
    · have := sig_adj _ _ hw
      rwa [sig_sig] at this
    · rw [sig_fv]
      rw [sig_fv] at he
      exact he

theorem desc (v : V) (hv : v ≠ v0) : ∃ w, G.Adj v w ∧ fv w + 1 = fv v := by
  by_cases hF : F v ≤ R0c v.2.2
  · exact near_desc v hF hv
  have hge := R0c_ge v.2.2
  have hvO : ∀ o ∈ O, o.1 ≠ v := fun o ho he => by
    have := (O_ok o ho).1
    rw [he] at this
    omega
  obtain ⟨w, hw, he⟩ := far_desc v (by omega)
  have hwO : ∀ o ∈ O, o.1 ≠ w := fun o ho hw' => by
    have := (O_ok o ho).1
    rw [hw'] at this
    omega
  exact ⟨w, hw, by rw [fv_of v hvO, fv_of w hwO]; exact he⟩

theorem dist_eq_of_potential {W : Type*} (H : SimpleGraph W) (w0 : W) (f : W → ℕ)
    (h0 : f w0 = 0) (hlip : ∀ u w, H.Adj u w → f w ≤ f u + 1)
    (hdesc : ∀ v, v ≠ w0 → ∃ w, H.Adj v w ∧ f w + 1 = f v) (v : W) :
    H.dist w0 v = f v := by
  have up : ∀ n, ∀ v, f v = n → ∃ p : H.Walk w0 v, p.length = n := by
    intro n
    induction n with
    | zero =>
      intro v hv
      by_cases hv0 : v = w0
      · subst hv0
        exact ⟨SimpleGraph.Walk.nil, rfl⟩
      · obtain ⟨w, -, hw⟩ := hdesc v hv0
        omega
    | succ n ih =>
      intro v hv
      have hv0 : v ≠ w0 := by
        rintro rfl
        omega
      obtain ⟨w, hvw, hw⟩ := hdesc v hv0
      obtain ⟨p, hp⟩ := ih w (by omega)
      exact ⟨p.concat hvw.symm, by rw [SimpleGraph.Walk.length_concat, hp]⟩
  have low : ∀ (u : W) (p : H.Walk u v), f v ≤ f u + p.length := by
    intro u p
    induction p with
    | nil => simp
    | cons h p ih =>
      rw [SimpleGraph.Walk.length_cons]
      have := hlip _ _ h
      omega
  obtain ⟨p, hp⟩ := up (f v) v rfl
  apply le_antisymm
  · exact (H.dist_le p).trans hp.le
  · obtain ⟨q, hq⟩ := SimpleGraph.Reachable.exists_walk_length_eq_dist (G := H) ⟨p⟩
    have := low w0 q
    omega

/-- The graph distance from v0 is fv: the value listed in O, and the largest potential off O. -/
theorem dist_eq (v : V) : G.dist v0 v = (fv v).toNat := by
  apply dist_eq_of_potential G v0 (fun v => (fv v).toNat)
  · show (fv v0).toNat = 0
    decide +kernel
  · intro u w h
    have := lip_fv u w h
    have := fv_nonneg w
    have := fv_nonneg u
    show (fv w).toNat ≤ (fv u).toNat + 1
    omega
  · intro v hv
    obtain ⟨w, hw, he⟩ := desc v hv
    refine ⟨w, hw, ?_⟩
    have := fv_nonneg w
    show (fv w).toNat + 1 = (fv v).toNat
    omega

/-- Off the list O the graph distance from v0 is the largest potential. -/
theorem dist_eq_F (v : V) (hv : ∀ o ∈ O, o.1 ≠ v) : G.dist v0 v = (F v).toNat := by
  rw [dist_eq v, fv_of v hv]

/-- From n = 6 on, the coordination sequence counts the level set F = n. -/
theorem a_eq_F (n : ℕ) (hn : 6 ≤ n) : a n = Set.ncard {v : V | (F v).toNat = n} := by
  unfold a
  congr 1
  ext v
  simp only [Set.mem_ofPred_eq]
  rw [dist_eq v]
  by_cases hv : ∃ o ∈ O, o.1 = v
  · obtain ⟨o, ho, rfl⟩ := hv
    obtain ⟨h1, h2, h3, -⟩ := O_ok o ho
    omega
  push Not at hv
  rw [fv_of v hv]

/-- The cells |x| ≤ 1, |y| ≤ 1, every class. -/
def boxF : Finset V :=
  (Finset.range 3 ×ˢ Finset.range 3 ×ˢ (Finset.univ : Finset (Fin 24))).map
    ⟨fun p => ((p.1 : ℤ) - 1, (p.2.1 : ℤ) - 1, p.2.2), fun a b h => by
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (by omega) (Prod.ext (by omega) h.2.2)⟩

theorem mem_boxF (v : V) (h : (fv v).toNat ≤ 6) : v ∈ boxF := by
  obtain ⟨x, y, s⟩ := v
  have hb : F (x, y, s) ≤ 6 := by
    by_cases hv : ∃ o ∈ O, o.1 = (x, y, s)
    · obtain ⟨o, ho, he⟩ := hv
      have := (O_ok o ho).1
      rw [he] at this
      omega
    push Not at hv
    rw [fv_of _ hv] at h
    have := F_nonneg (x, y, s)
    omega
  obtain ⟨h1, h2, h3, h4⟩ := small_box x y s hb
  rw [boxF, Finset.mem_map]
  refine ⟨((x + 1).toNat, (y + 1).toNat, s), ?_, ?_⟩
  · simp only [Finset.mem_product, Finset.mem_range, Finset.mem_univ, and_true]
    omega
  · show ((((x + 1).toNat : ℕ) : ℤ) - 1, (((y + 1).toNat : ℕ) : ℤ) - 1, s) = (x, y, s)
    rw [Prod.mk.injEq, Prod.mk.injEq]
    exact ⟨by omega, by omega, rfl⟩

/-- Up to n = 6, a n counts the cells of the box where fv = n. -/
theorem a_small (n : ℕ) (hn : n ≤ 6) : a n = (boxF.filter fun v => (fv v).toNat = n).card := by
  unfold a
  rw [← Set.ncard_coe_finset]
  congr 1
  ext v
  simp only [Set.mem_ofPred_eq, Finset.coe_filter]
  rw [dist_eq v]
  constructor
  · intro h
    exact ⟨mem_boxF v (by omega), h⟩
  · rintro ⟨-, h⟩
    exact h

/-- The coordination sequence below n = 6. -/
theorem small_vals : (List.range 6).map a = [1, 4, 7, 8, 8, 10] := by
  rw [List.map_congr_left (fun n hn => a_small n (by rw [List.mem_range] at hn; omega))]
  decide +kernel


/-! ## Counting the spheres

The sphere F = n splits into pieces: class s and the first facet i attaining the maximum. The
gradient of facet i is gc i times the primitive vector (Ap i, Bp i), so the points of class s with
pot_i = n lie on the line Ap i x + Bp i y = c with c = lev s i n, and only when gc i divides
n - Cc s i. That line is par s i c u = (al i c + Bp i u, be i c - Ap i u), and potential j is
ka i j c + Dm i j u + Cc s j there (`pot_par`). The previous facet bounds u from above, the next one
from below, and for n ≥ 12 the other facets lie below by Farkas certificates (`cf1` .. `cf0`: the
gradient part is checked once by `certG_ok`, the constant part for every class by `certC_ok`). So
each piece is an interval of integers (`piece_eq`), the sphere size is a sum of floor quotients
(`cnt_eq_S`), and shifting n by 12 moves every quotient by an integer (`inner_shift`, `S_shift`).
The tables are fields of natural numbers (`ctab`), which the kernel reads in constant time. The
section lives in the namespace `Count`; `gf`, `recur`, `controls` and `a_step` (and `a_closed` for
a short period) are restated after it. -/

namespace Count

/-- Field k of the B-bit fields packed in T (a table entry plus its offset). -/
def ctabN (T B k : ℕ) : ℕ := T >>> (B * k) % 2 ^ B

def gcV (k : ℕ) : ℕ := ctabN 13089424140 3 k

def gcN (k : ℕ) : ℤ := (gcV k : ℤ)

def gc (i : Fin 12) : ℤ := gcN i.val

def ApV (k : ℕ) : ℕ := ctabN 4908204323843 4 k

def ApN (k : ℕ) : ℤ := (ApV k : ℤ) - 5

def Ap (i : Fin 12) : ℤ := ApN i.val

def BpV (k : ℕ) : ℕ := ctabN 168129860084998 4 k

def BpN (k : ℕ) : ℤ := (BpV k : ℤ) - 7

def Bp (i : Fin 12) : ℤ := BpN i.val

def alV (k : ℕ) : ℕ := ctabN 37651100291 3 k

def alN (k : ℕ) : ℤ := (alV k : ℤ) - 3

def al (i : Fin 12) : ℤ := alN i.val

def beV (k : ℕ) : ℕ := ctabN 56435418346 3 k

def beN (k : ℕ) : ℤ := (beV k : ℤ) - 3

def be (i : Fin 12) : ℤ := beN i.val

theorem prim : ∀ i : Fin 12, Ac i = gc i * Ap i ∧ Bc i = gc i * Bp i ∧ 0 < gc i ∧
    al i * Ap i + be i * Bp i = 1 := by
  decide +kernel

/-- Potential j changes by Dm i j along the line of facet i, per lattice step. -/
def Dm (i j : Fin 12) : ℤ := Ac j * Bp i - Bc j * Ap i

def ka (i j : Fin 12) : ℤ := Ac j * al i + Bc j * be i

theorem orient : ∀ i : Fin 12, 0 < Dm i (i - 1) ∧ Dm i (i + 1) < 0 := by decide +kernel

/-- The point with parameter u on the line Ap i x + Bp i y = c, in class s. -/
def par (s : Fin 24) (i : Fin 12) (c u : ℤ) : V :=
  (al i * c + Bp i * u, be i * c - Ap i * u, s)

theorem pot_par (s : Fin 24) (i j : Fin 12) (c u : ℤ) :
    pot (par s i c u) j = ka i j * c + Dm i j * u + Cc s j := by
  simp only [pot, par, ka, Dm]
  ring

theorem par_inv (v : V) (i : Fin 12) :
    v = par v.2.2 i (Ap i * v.1 + Bp i * v.2.1) (be i * v.1 - al i * v.2.1) := by
  obtain ⟨x, y, s⟩ := v
  have hb := (prim i).2.2.2
  simp only [par, Prod.mk.injEq, and_true]
  constructor
  · linear_combination (-x) * hb
  · linear_combination (-y) * hb

theorem pot_lev (v : V) (i : Fin 12) : pot v i = gc i * (Ap i * v.1 + Bp i * v.2.1) + Cc v.2.2 i := by
  obtain ⟨h1, h2, -, -⟩ := prim i
  simp only [pot]
  rw [h1, h2]
  ring

theorem par_inj (s : Fin 24) (i : Fin 12) (c : ℤ) : Function.Injective (par s i c) := by
  intro u u' h
  simp only [par, Prod.mk.injEq] at h
  have hb := (prim i).2.2.2
  have h1 : Bp i * (u - u') = 0 := by linarith [h.1]
  have h2 : Ap i * (u - u') = 0 := by linarith [h.2.1]
  have h3 : (u - u') = (u - u') * (al i * Ap i + be i * Bp i) := by rw [hb, mul_one]
  have : u - u' = 0 := by
    rw [h3]
    linear_combination (al i) * h2 + (be i) * h1
  linarith

/-- Some facet attains the maximum. -/
theorem F_attained (v : V) : ∃ k : Fin 12, pot v k = F v := by
  by_contra hne
  have h : ∀ k, pot v k ≤ F v - 1 := fun k => by
    have h1 := le_F v k
    have h2 : pot v k ≠ F v := fun e => hne ⟨k, e⟩
    omega
  have := F_le v (F v - 1) (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7) (h 8) (h 9) (h 10) (h 11)
  omega

/-- The first facet attaining the maximum. -/
noncomputable def fi (v : V) : Fin 12 := Fin.find (fun k => pot v k = F v) (F_attained v)

theorem fi_spec (v : V) : pot v (fi v) = F v ∧ ∀ j, j < fi v → pot v j < F v :=
  ⟨Fin.find_spec (F_attained v), fun j hj =>
    lt_of_le_of_ne (le_F v j) (Fin.find_min (F_attained v) hj)⟩

theorem fi_iff (v : V) (i : Fin 12) : fi v = i ↔ pot v i = F v ∧ ∀ j, j < i → pot v j < F v := by
  constructor
  · rintro rfl
    exact fi_spec v
  · rintro ⟨h1, h2⟩
    obtain ⟨g1, g2⟩ := fi_spec v
    rcases lt_trichotomy (fi v) i with h | h | h
    · exact absurd g1 (ne_of_lt (h2 _ h))
    · exact h
    · exact absurd h1 (ne_of_lt (g2 _ h))

theorem ite01 (c : Prop) [Decidable c] : (0 : ℤ) ≤ (if c then 1 else 0) ∧ (if c then 1 else 0 : ℤ) ≤ 1 := by
  split_ifs <;> norm_num

/-- On the sphere F = n, the first maximal facet is i exactly when potential i is n and every
potential j is at most n - [j < i]. -/
theorem piece_iff (v : V) (i : Fin 12) (n : ℤ) :
    (F v = n ∧ fi v = i) ↔ (pot v i = n ∧ ∀ j, pot v j ≤ n - (if j < i then 1 else 0)) := by
  rw [fi_iff]
  constructor
  · rintro ⟨rfl, h1, h2⟩
    refine ⟨h1, fun j => ?_⟩
    split_ifs with hj
    · have := h2 j hj
      omega
    · have := le_F v j
      omega
  · rintro ⟨h1, h2⟩
    have h3 : ∀ j, pot v j ≤ n := fun j => le_trans (h2 j) (sub_le_self n (ite01 _).1)
    have hF : F v = n := le_antisymm (F_le_all v n h3) (h1 ▸ le_F v i)
    refine ⟨hF, hF ▸ h1, fun j hj => ?_⟩
    have := h2 j
    rw [if_pos hj] at this
    omega

/-! The Farkas multipliers (cf1, cf2, cf3, cf0) of the facet pair (i, j): cf1 times
(pot_(i-1) ≤ pot_i - [i-1 < i]) plus cf2 times (pot_(i+1) ≤ pot_i - [i+1 < i]) plus cf3 times
(pot_i ≤ pot_j) plus cf0 times (12 ≤ pot_i) is a contradiction, for every class. -/

def cf1V (k : ℕ) : ℕ := ctabN 803192570229937042103878152386095306009950188363158292823031829725920199687703834066268893761874939681514305223020414946471078535441173726967615883457902360724212689154048 4 k

def cf1N (k : ℕ) : ℤ := (cf1V k : ℤ)

def cf1 (i : Fin 12) (j : Fin 12) : ℤ := cf1N (j.val + 12 * i.val)

def cf2V (k : ℕ) : ℕ := ctabN 68903676592102408939396195285323559159758017349266073452225233819732002372601738792757624360191191882637323716745725267923385304985577112932055291610067042564338688 4 k

def cf2N (k : ℕ) : ℤ := (cf2V k : ℤ)

def cf2 (i : Fin 12) (j : Fin 12) : ℤ := cf2N (j.val + 12 * i.val)

def cf3V (k : ℕ) : ℕ := ctabN 90756058920863174153046260517442466098815853888055852699158357331153823782384184893733878601468630587665157113001107318790010560 3 k

def cf3N (k : ℕ) : ℤ := (cf3V k : ℤ)

def cf3 (i : Fin 12) (j : Fin 12) : ℤ := cf3N (j.val + 12 * i.val)

def cf0V (k : ℕ) : ℕ := ctabN 70158462594058203184773774144021845691125728769068110512458382285393941855314546873059896868873249965433678005723237566135250944 3 k

def cf0N (k : ℕ) : ℤ := (cf0V k : ℤ)

def cf0 (i : Fin 12) (j : Fin 12) : ℤ := cf0N (j.val + 12 * i.val)


/-- The class-independent part of the certificate of (i, j): nonnegative multipliers whose
combination of the gradients vanishes. -/
def certG (i j : Fin 12) : Prop :=
  let h := i - 1
  let k := i + 1
  0 ≤ cf1 i j ∧ 0 ≤ cf2 i j ∧ 0 ≤ cf3 i j ∧ 0 ≤ cf0 i j ∧
    cf1 i j * (Ac h - Ac i) + cf2 i j * (Ac k - Ac i) + cf3 i j * (Ac i - Ac j) - cf0 i j * Ac i = 0 ∧
    cf1 i j * (Bc h - Bc i) + cf2 i j * (Bc k - Bc i) + cf3 i j * (Bc i - Bc j) - cf0 i j * Bc i = 0

/-- The class constants Cc s i, packed for the kernel. -/
def cTV (k : ℕ) : ℕ := ctabN 9785864005680986964519748547109491872820353326901878244083346015088723781628306373145661702044889152586334701052581043086990391288919716087326583572818177176972117999654915592904683371876346524311224547560107757605734000338582501909724149140051375832396080840825231971653500862270436520955704787147623773690947945753512325168009697063711174904000497524943286831007629313919352527453963300487571152634160221315119126547197852835599026 5 k

def cTN (k : ℕ) : ℤ := (cTV k : ℤ) - 10

def cT (s : Fin 24) (i : Fin 12) : ℤ := cTN (i.val + 12 * s.val)

theorem cT_eq : ∀ s : Fin 24, ∀ i : Fin 12, cT s i = Cc s i := by
  decide +kernel

/-- The part of the certificate of (i, j) for class s: the combination of the constants is positive. -/
def certC (s : Fin 24) (i j : Fin 12) : Prop :=
  let h := i - 1
  let k := i + 1
  0 < cf1 i j * (cT s h - cT s i + (if h < i then 1 else 0)) +
    cf2 i j * (cT s k - cT s i + (if k < i then 1 else 0)) + cf3 i j * (cT s i - cT s j) +
    cf0 i j * (12 - cT s i)

instance (i j : Fin 12) : Decidable (certG i j) := by
  unfold certG; infer_instance

theorem certG_ok : ∀ i j : Fin 12, j ≠ i - 1 → j ≠ i → j ≠ i + 1 → certG i j := by
  decide +kernel

/-- j is i or a neighbour of i around the growth polygon. -/
def nearB (i j : ℕ) : Bool := j == i || j == (i + 1) % 12 || j == (i + 11) % 12

/-- certC in natural numbers, for the kernel: Cc = cTV - 10, the negative terms moved across; the
previous facet of i is (i + 11) % 12, the next one (i + 1) % 12. -/
def certNat (s i j : ℕ) : Bool :=
  Nat.blt ((cf1V (j + 12 * i) + cf2V (j + 12 * i) + cf0V (j + 12 * i)) * cTV (i + 12 * s) +
      cf3V (j + 12 * i) * cTV (j + 12 * s))
    (cf1V (j + 12 * i) * (cTV ((i + 11) % 12 + 12 * s) + (if (i + 11) % 12 < i then 1 else 0)) +
      cf2V (j + 12 * i) * (cTV ((i + 1) % 12 + 12 * s) + (if (i + 1) % 12 < i then 1 else 0)) +
      cf3V (j + 12 * i) * cTV (i + 12 * s) + cf0V (j + 12 * i) * 22)

def certOK : Bool :=
  (List.range 24).all fun s => (List.range 12).all fun i => (List.range 12).all fun j =>
    nearB i j || certNat s i j

theorem certOK_eq : certOK = true := by
  decide +kernel

theorem fin_prev : ∀ i : Fin 12, (i - 1).val = (i.val + 11) % 12 := by decide +kernel

theorem fin_next : ∀ i : Fin 12, (i + 1).val = (i.val + 1) % 12 := by decide +kernel

/-- The constant parts of the certificates hold in the integers: the natural-number check moved
across. -/
theorem certC_ok (s : Fin 24) (i j : Fin 12) (e1 : j ≠ i - 1) (e2 : j ≠ i) (e3 : j ≠ i + 1) :
    certC s i j := by
  have a1 := fin_prev i
  have a2 := fin_next i
  have hn : nearB i.val j.val = false := by
    have n1 : j.val ≠ i.val := fun h => e2 (Fin.ext h)
    have n2 : j.val ≠ (i.val + 1) % 12 := fun h => e3 (Fin.ext (h.trans a2.symm))
    have n3 : j.val ≠ (i.val + 11) % 12 := fun h => e1 (Fin.ext (h.trans a1.symm))
    simp only [nearB, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    exact ⟨⟨n1, n2⟩, n3⟩
  have hc := certOK_eq
  unfold certOK at hc
  simp only [List.all_eq_true, List.mem_range] at hc
  have hk := hc s.val s.isLt i.val i.isLt j.val j.isLt
  rw [hn, Bool.false_or] at hk
  simp only [certNat, Nat.blt_eq] at hk
  have ck := (Nat.cast_lt (α := ℤ)).mpr hk
  show 0 < cf1 i j * (cT s (i - 1) - cT s i + (if i - 1 < i then 1 else 0)) +
    cf2 i j * (cT s (i + 1) - cT s i + (if i + 1 < i then 1 else 0)) +
    cf3 i j * (cT s i - cT s j) + cf0 i j * (12 - cT s i)
  simp only [cf1, cf2, cf3, cf0, cf1N, cf2N, cf3N, cf0N, cT, cTN, Fin.lt_def, a1, a2]
  push_cast at ck ⊢
  ring_nf at ck ⊢
  linarith

theorem farkas4 (v : V) (h i k j : Fin 12) (e1 e2 r l1 l2 l3 l0 : ℤ)
    (hl : 0 ≤ l1 ∧ 0 ≤ l2 ∧ 0 ≤ l3 ∧ 0 ≤ l0)
    (hx : l1 * (Ac h - Ac i) + l2 * (Ac k - Ac i) + l3 * (Ac i - Ac j) - l0 * Ac i = 0)
    (hy : l1 * (Bc h - Bc i) + l2 * (Bc k - Bc i) + l3 * (Bc i - Bc j) - l0 * Bc i = 0)
    (hc : 0 < l1 * (Cc v.2.2 h - Cc v.2.2 i + e1) + l2 * (Cc v.2.2 k - Cc v.2.2 i + e2) +
      l3 * (Cc v.2.2 i - Cc v.2.2 j) + l0 * (r - Cc v.2.2 i))
    (f1 : pot v h ≤ pot v i - e1) (f2 : pot v k ≤ pot v i - e2) (f3 : pot v i ≤ pot v j)
    (f0 : r ≤ pot v i) : False := by
  have g1 := mul_nonpos_of_nonneg_of_nonpos hl.1 (show pot v h - pot v i + e1 ≤ 0 by linarith)
  have g2 := mul_nonpos_of_nonneg_of_nonpos hl.2.1 (show pot v k - pot v i + e2 ≤ 0 by linarith)
  have g3 := mul_nonpos_of_nonneg_of_nonpos hl.2.2.1 (show pot v i - pot v j ≤ 0 by linarith)
  have g0 := mul_nonpos_of_nonneg_of_nonpos hl.2.2.2 (show r - pot v i ≤ 0 by linarith)
  have e : l1 * (pot v h - pot v i + e1) + l2 * (pot v k - pot v i + e2) +
      l3 * (pot v i - pot v j) + l0 * (r - pot v i) =
      l1 * (Cc v.2.2 h - Cc v.2.2 i + e1) + l2 * (Cc v.2.2 k - Cc v.2.2 i + e2) +
        l3 * (Cc v.2.2 i - Cc v.2.2 j) + l0 * (r - Cc v.2.2 i) := by
    simp only [pot]
    linear_combination v.1 * hx + v.2.1 * hy
  linarith

/-- The level of the line of facet i through the points of class s with pot_i = n. -/
def lev (s : Fin 24) (i : Fin 12) (n : ℤ) : ℤ := (n - Cc s i) / gc i

theorem lev_mul (s : Fin 24) (i : Fin 12) (n : ℤ) (hd : (n - Cc s i) % gc i = 0) :
    gc i * lev s i n = n - Cc s i :=
  Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hd)

/-- The bound R in Dm i j * u ≤ R that says pot_j ≤ n - [j < i] on the piece (s, i). -/
def Rb (s : Fin 24) (i j : Fin 12) (n : ℤ) : ℤ :=
  n - (if j < i then 1 else 0) - ka i j * lev s i n - Cc s j

def hi (s : Fin 24) (i : Fin 12) (n : ℤ) : ℤ := Rb s i (i - 1) n / Dm i (i - 1)

def lo (s : Fin 24) (i : Fin 12) (n : ℤ) : ℤ := -(Rb s i (i + 1) n / (-Dm i (i + 1)))

theorem pot_le_iff (s : Fin 24) (i j : Fin 12) (n u : ℤ) :
    pot (par s i (lev s i n) u) j ≤ n - (if j < i then 1 else 0) ↔ Dm i j * u ≤ Rb s i j n := by
  rw [pot_par, Rb]
  constructor <;> intro h <;> linarith

theorem le_hi_iff (s : Fin 24) (i : Fin 12) (n u : ℤ) :
    u ≤ hi s i n ↔ Dm i (i - 1) * u ≤ Rb s i (i - 1) n := by
  rw [hi, Int.le_ediv_iff_mul_le (orient i).1, mul_comm]

theorem lo_le_iff (s : Fin 24) (i : Fin 12) (n u : ℤ) :
    lo s i n ≤ u ↔ Dm i (i + 1) * u ≤ Rb s i (i + 1) n := by
  have hd : 0 < -Dm i (i + 1) := by linarith [(orient i).2]
  rw [lo, neg_le, Int.le_ediv_iff_mul_le hd]
  constructor <;> intro h <;> linarith

theorem ka_self (i : Fin 12) : ka i i = gc i := by
  obtain ⟨h1, h2, -, hb⟩ := prim i
  rw [ka, h1, h2]
  linear_combination (gc i) * hb

theorem Dm_self (i : Fin 12) : Dm i i = 0 := by
  obtain ⟨h1, h2, -, -⟩ := prim i
  rw [Dm, h1, h2]
  ring

theorem pot_par_self (s : Fin 24) (i : Fin 12) (n u : ℤ) (hd : (n - Cc s i) % gc i = 0) :
    pot (par s i (lev s i n) u) i = n := by
  rw [pot_par, ka_self, Dm_self, lev_mul s i n hd]
  ring

/-- From n = 12 on, the points of the interval [lo, hi] are the piece. -/
theorem par_piece (s : Fin 24) (i : Fin 12) (n u : ℤ) (hn : 12 ≤ n)
    (hd : (n - Cc s i) % gc i = 0) (h1 : lo s i n ≤ u) (h2 : u ≤ hi s i n) :
    ∀ j, pot (par s i (lev s i n) u) j ≤ n - (if j < i then 1 else 0) := by
  have hi' := pot_par_self s i n u hd
  have hh := (pot_le_iff s i (i - 1) n u).2 ((le_hi_iff s i n u).1 h2)
  have hk := (pot_le_iff s i (i + 1) n u).2 ((lo_le_iff s i n u).1 h1)
  intro j
  by_cases e1 : j = i - 1
  · rw [e1]; exact hh
  by_cases e2 : j = i
  · simp only [e2, hi', lt_irrefl, if_false, sub_zero, le_refl]
  by_cases e3 : j = i + 1
  · rw [e3]; exact hk
  obtain ⟨c1, c2, c3, c0, cx, cy⟩ := certG_ok i j e1 e2 e3
  have cc := certC_ok s i j e1 e2 e3
  simp only [certC, cT_eq] at cc
  by_contra hne
  have f3 : pot (par s i (lev s i n) u) i ≤ pot (par s i (lev s i n) u) j := by
    have := (ite01 (j < i)).2
    rw [hi']
    linarith [not_le.1 hne]
  exact farkas4 (par s i (lev s i n) u) (i - 1) i (i + 1) j _ _ 12 _ _ _ _ ⟨c1, c2, c3, c0⟩ cx cy cc
    (by rw [hi']; exact hh) (by rw [hi']; exact hk) f3 (by rw [hi']; exact hn)

/-- The box that holds the sphere F = n. -/
noncomputable def Bx (n : ℤ) : Finset V :=
  Finset.Icc (-(1 * n + 11)) (1 * n + 11) ×ˢ
    (Finset.Icc (-(1 * n + 11)) (1 * n + 11) ×ˢ Finset.univ)

theorem Cbound : ∀ s : Fin 24, ∀ j : Fin 12, -11 ≤ Cc s j ∧ Cc s j ≤ 11 := by decide +kernel

/-- Weighted pairs of facets whose gradients add up to a multiple of an axis direction. -/
theorem box_pairs : 1 * Ac 4 + 2 * Ac 5 = 18 ∧ 1 * Bc 4 + 2 * Bc 5 = 0 ∧
    1 * Ac 0 + 1 * Ac 10 = (-12) ∧ 1 * Bc 0 + 1 * Bc 10 = 0 ∧
    1 * Ac 8 + 1 * Ac 10 = 0 ∧ 1 * Bc 8 + 1 * Bc 10 = 12 ∧
    1 * Ac 2 + 2 * Ac 3 = 0 ∧ 1 * Bc 2 + 2 * Bc 3 = (-18) := by
  decide +kernel

/-- Each weighted pair of facets bounds one coordinate by F. -/
theorem coord_le (x y : ℤ) (s : Fin 24) :
    18 * x ≤ 3 * F (x, y, s) + 33 ∧
    12 * (-x) ≤ 2 * F (x, y, s) + 22 ∧
    12 * y ≤ 2 * F (x, y, s) + 22 ∧
    18 * (-y) ≤ 3 * F (x, y, s) + 33 := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩ := box_pairs
  have e0 : 1 * pot (x, y, s) 4 + 2 * pot (x, y, s) 5 =
      18 * x + 1 * Cc s 4 + 2 * Cc s 5 := by
    simp only [pot]; linear_combination x * p1 + y * p2
  have q0 := le_F (x, y, s) 4
  have r0 := le_F (x, y, s) 5
  have k0 := Cbound s 4
  have l0 := Cbound s 5
  have e1 : 1 * pot (x, y, s) 0 + 1 * pot (x, y, s) 10 =
      12 * (-x) + 1 * Cc s 0 + 1 * Cc s 10 := by
    simp only [pot]; linear_combination x * p3 + y * p4
  have q1 := le_F (x, y, s) 0
  have r1 := le_F (x, y, s) 10
  have k1 := Cbound s 0
  have l1 := Cbound s 10
  have e2 : 1 * pot (x, y, s) 8 + 1 * pot (x, y, s) 10 =
      12 * y + 1 * Cc s 8 + 1 * Cc s 10 := by
    simp only [pot]; linear_combination x * p5 + y * p6
  have q2 := le_F (x, y, s) 8
  have r2 := le_F (x, y, s) 10
  have k2 := Cbound s 8
  have l2 := Cbound s 10
  have e3 : 1 * pot (x, y, s) 2 + 2 * pot (x, y, s) 3 =
      18 * (-y) + 1 * Cc s 2 + 2 * Cc s 3 := by
    simp only [pot]; linear_combination x * p7 + y * p8
  have q3 := le_F (x, y, s) 2
  have r3 := le_F (x, y, s) 3
  have k3 := Cbound s 2
  have l3 := Cbound s 3
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem mem_Bx (v : V) (n : ℤ) (h : F v ≤ n) : v ∈ Bx n := by
  obtain ⟨x, y, s⟩ := v
  obtain ⟨b1, b2, b3, b4⟩ := coord_le x y s
  have h0 := F_nonneg (x, y, s)
  simp only [Bx, Finset.mem_product, Finset.mem_Icc, Finset.mem_univ, and_true]
  omega

/-- The piece of the sphere F = n with class s and first maximal facet i. -/
noncomputable def PF (s : Fin 24) (i : Fin 12) (n : ℤ) : Finset V :=
  (Bx n).filter (fun v => v.2.2 = s ∧ F v = n ∧ fi v = i)

theorem piece_eq (s : Fin 24) (i : Fin 12) (n : ℤ) (hn : 12 ≤ n) :
    PF s i n = if (n - Cc s i) % gc i = 0 then
      (Finset.Icc (lo s i n) (hi s i n)).image (par s i (lev s i n)) else ∅ := by
  split_ifs with hd
  · ext v
    simp only [PF, Finset.mem_filter, Finset.mem_image, Finset.mem_Icc]
    constructor
    · rintro ⟨-, hs, hv⟩
      obtain ⟨h1, h2⟩ := (piece_iff v i n).1 hv
      have hl : lev s i n = Ap i * v.1 + Bp i * v.2.1 := by
        rw [lev, ← h1, pot_lev, hs, Int.add_sub_cancel,
          Int.mul_ediv_cancel_left _ (ne_of_gt (prim i).2.2.1)]
      have hv' := par_inv v i
      rw [hs, ← hl] at hv'
      refine ⟨be i * v.1 - al i * v.2.1, ⟨?_, ?_⟩, hv'.symm⟩
      · rw [lo_le_iff, ← pot_le_iff, ← hv']
        exact h2 (i + 1)
      · rw [le_hi_iff, ← pot_le_iff, ← hv']
        exact h2 (i - 1)
    · rintro ⟨u, ⟨h1, h2⟩, rfl⟩
      have hp := par_piece s i n u hn hd h1 h2
      have hv := (piece_iff (par s i (lev s i n) u) i n).2 ⟨pot_par_self s i n u hd, hp⟩
      exact ⟨mem_Bx _ n (le_of_eq hv.1), rfl, hv⟩
  · rw [PF]
    apply Finset.filter_false_of_mem
    rintro v - ⟨hs, hv⟩
    obtain ⟨h1, -⟩ := (piece_iff v i n).1 hv
    apply hd
    rw [← hs, ← h1, pot_lev, Int.add_sub_cancel, Int.mul_emod_right]

/-- The length of the piece (s, i) at level n, as an integer. -/
def inner (s : Fin 24) (i : Fin 12) (n : ℤ) : ℤ :=
  if (n - Cc s i) % gc i = 0 then hi s i n + 1 - lo s i n else 0

theorem card_piece (s : Fin 24) (i : Fin 12) (n : ℤ) (hn : 12 ≤ n) :
    (PF s i n).card = (inner s i n).toNat := by
  rw [piece_eq s i n hn, inner]
  split_ifs
  · rw [Finset.card_image_of_injective _ (par_inj s i _), Int.card_Icc]
  · rfl

/-- The number of points with F = n. -/
noncomputable def cnt (n : ℤ) : ℕ := Set.ncard {v : V | F v = n}

theorem cnt_eq_card (n : ℤ) : cnt n = ((Bx n).filter (fun v => F v = n)).card := by
  rw [cnt, ← Set.ncard_coe_finset]
  congr 1
  ext v
  simp only [Set.mem_ofPred_eq, Finset.coe_filter]
  exact ⟨fun h => ⟨mem_Bx v n (le_of_eq h), h⟩, fun h => h.2⟩

theorem cnt_eq_sum (n : ℤ) : cnt n = ∑ p : Fin 24 × Fin 12, (PF p.1 p.2 n).card := by
  rw [cnt_eq_card, Finset.card_eq_sum_card_fiberwise (f := fun v => (v.2.2, fi v))
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [PF, Finset.filter_filter]
  congr 1
  apply Finset.filter_congr
  intro v _
  constructor
  · rintro ⟨h1, h2⟩
    rw [← h2]
    exact ⟨rfl, h1, rfl⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h2, by rw [h1, h3]⟩

/-- The closed form of the sphere size: the sum of the piece lengths. -/
def S (n : ℤ) : ℤ := ∑ p : Fin 24 × Fin 12, inner p.1 p.2 n

/-! Shifting n by 12 = gc i * Lq i moves each quotient of a piece length by an integer. -/

def LqV (k : ℕ) : ℕ := ctabN 215245570425795 4 k

def LqN (k : ℕ) : ℤ := (LqV k : ℤ)

def Lq (i : Fin 12) : ℤ := LqN i.val

def mhV (k : ℕ) : ℕ := ctabN 7450848011817 4 k

def mhN (k : ℕ) : ℤ := (mhV k : ℤ) - 7

def mh (i : Fin 12) : ℤ := mhN i.val

def mkV (k : ℕ) : ℕ := ctabN 218832956794788 4 k

def mkN (k : ℕ) : ℤ := (mkV k : ℤ) - 5

def mk (i : Fin 12) : ℤ := mkN i.val

theorem shift_ok : ∀ i : Fin 12, (12 : ℤ) = gc i * Lq i ∧
    12 - ka i (i - 1) * Lq i = Dm i (i - 1) * mh i ∧
    12 - ka i (i + 1) * Lq i = (-Dm i (i + 1)) * mk i := by
  decide +kernel

theorem inner_shift (s : Fin 24) (i : Fin 12) (n : ℤ) :
    inner s i (n + 12) = inner s i n + (if (n - Cc s i) % gc i = 0 then mh i + mk i else 0) := by
  obtain ⟨e0, e1, e2⟩ := shift_ok i
  have hg := (prim i).2.2.1
  have hx : n + 12 - Cc s i = (n - Cc s i) + gc i * Lq i := by linear_combination e0
  have hm : (n + 12 - Cc s i) % gc i = (n - Cc s i) % gc i := by
    rw [hx, Int.add_mul_emod_self_left]
  have hl : lev s i (n + 12) = lev s i n + Lq i := by
    rw [lev, lev, hx, Int.add_mul_ediv_left _ _ (ne_of_gt hg)]
  have r1 : Rb s i (i - 1) (n + 12) = Rb s i (i - 1) n + Dm i (i - 1) * mh i := by
    rw [← e1]; simp only [Rb, hl]; ring
  have r2 : Rb s i (i + 1) (n + 12) = Rb s i (i + 1) n + (-Dm i (i + 1)) * mk i := by
    rw [← e2]; simp only [Rb, hl]; ring
  rw [inner, inner, hm]
  split_ifs
  · simp only [hi, lo, r1, r2]
    rw [Int.add_mul_ediv_left _ _ (ne_of_gt (orient i).1),
      Int.add_mul_ediv_left _ _ (ne_of_gt (show 0 < -Dm i (i + 1) by linarith [(orient i).2]))]
    ring
  · ring

/-- The growth of S over one period, from the residue of n mod 4 = gc i * lgq i. -/
def Gs (n : ℤ) : ℤ :=
  ∑ q : Fin 24 × Fin 12, (if (n - Cc q.1 q.2) % gc q.2 = 0 then mh q.2 + mk q.2 else 0)

theorem S_shift (n : ℤ) : S (n + 12) = S n + Gs n := by
  simp only [S, Gs, inner_shift, Finset.sum_add_distrib]

def lgqV (k : ℕ) : ℕ := ctabN 35995916385 3 k

def lgqN (k : ℕ) : ℤ := (lgqV k : ℤ)

def lgq (i : Fin 12) : ℤ := lgqN i.val

theorem lg_ok : ∀ i : Fin 12, (4 : ℤ) = gc i * lgq i := by
  decide +kernel

theorem Gs_periodic (x q : ℤ) : Gs (x + 4 * q) = Gs x := by
  simp only [Gs]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  have e : x + 4 * q - Cc r.1 r.2 = (x - Cc r.1 r.2) + gc r.2 * (lgq r.2 * q) := by
    linear_combination q * lg_ok r.2
  rw [e, Int.add_mul_emod_self_left]

theorem mhk_nonneg : ∀ i : Fin 12, 0 ≤ mh i + mk i := by decide +kernel

/-- The growth of the piece with index c = i + 12 s, read by the kernel from the tables. -/
def gsN (c : ℕ) (n : ℤ) : ℤ :=
  if (n - cTN c) % gcN (c % 12) = 0 then mhN (c % 12) + mkN (c % 12) else 0

theorem gsN_eq (s : Fin 24) (i : Fin 12) (n : ℤ) :
    gsN (i.val + 12 * s.val) n = (if (n - Cc s i) % gc i = 0 then mh i + mk i else 0) := by
  have hi := i.isLt
  have h : (i.val + 12 * s.val) % 12 = i.val := by omega
  rw [gsN, h, ← cT_eq]
  rfl

def GsN (n : ℤ) : ℤ := ((List.range (24 * 12)).map fun c => gsN c n).sum

/-! The piece length in table form, for the kernel: on a level with points, inner s i n is
(uh i c + vh s i) / dh i + (uk i c + vk s i) / dk i + 1 with c = lev s i n. -/

def uhV (k : ℕ) : ℕ := ctabN 302458762078205973 5 k

def uhN (k : ℕ) : ℤ := (uhV k : ℤ) - 15

def uh (i : Fin 12) : ℤ := uhN i.val

def dhV (k : ℕ) : ℕ := ctabN 896038768157855332617 6 k

def dhN (k : ℕ) : ℤ := (dhV k : ℤ)

def dh (i : Fin 12) : ℤ := dhN i.val

def ukV (k : ℕ) : ℕ := ctabN 2675935598251001074956 6 k

def ukN (k : ℕ) : ℤ := (ukV k : ℤ) - 15

def uk (i : Fin 12) : ℤ := ukN i.val

def dkV (k : ℕ) : ℕ := ctabN 2660439432448139367177 6 k

def dkN (k : ℕ) : ℤ := (dkV k : ℤ)

def dk (i : Fin 12) : ℤ := dkN i.val

def vhV (k : ℕ) : ℕ := ctabN 27587528020335671887982553025944940651115841570611811098546146424186004365870087176221237052747530144426282978649581268579243557724893214702384993161076353261319931019527117046091451002341202209612064543789801954475930204210122665047203245168628775428644275093919102774218995314285884194070525735057297408266023052255598405686780576145138654578077 4 k

def vhN (k : ℕ) : ℤ := (vhV k : ℤ) - 7

def vh (s : Fin 24) (i : Fin 12) : ℤ := vhN (i.val + 12 * s.val)

def vkV (k : ℕ) : ℕ := ctabN 35998714785984631850175990266430708597748577594781486329709156325711961537817751618683094785096993937168932065270418874809653026168116931614497246334351262286295509264561124526634048408049116535314784608145724535197440352086779538550847815149520101622562130335122779043767872629786502130242438876017033751315659208820581558300400414545749815963012 4 k

def vkN (k : ℕ) : ℤ := (vkV k : ℤ) - 7

def vk (s : Fin 24) (i : Fin 12) : ℤ := vkN (i.val + 12 * s.val)

def levT (s : Fin 24) (i : Fin 12) (n : ℤ) : ℤ := (n - cT s i) / gc i

def innerT (s : Fin 24) (i : Fin 12) (n : ℤ) : ℤ :=
  if (n - cT s i) % gc i = 0 then
    (uh i * levT s i n + vh s i) / dh i + (uk i * levT s i n + vk s i) / dk i + 1 else 0

theorem tab_facet : ∀ i : Fin 12, uh i = gc i - ka i (i - 1) ∧ dh i = Dm i (i - 1) ∧
    uk i = gc i - ka i (i + 1) ∧ dk i = -Dm i (i + 1) := by
  decide +kernel

theorem tab_class : ∀ s : Fin 24, ∀ i : Fin 12,
    vh s i = cT s i - cT s (i - 1) - (if i - 1 < i then 1 else 0) ∧
    vk s i = cT s i - cT s (i + 1) - (if i + 1 < i then 1 else 0) := by
  decide +kernel

theorem tab_ok (s : Fin 24) (i : Fin 12) : uh i = gc i - ka i (i - 1) ∧
    vh s i = Cc s i - Cc s (i - 1) - (if i - 1 < i then 1 else 0) ∧
    dh i = Dm i (i - 1) ∧ uk i = gc i - ka i (i + 1) ∧
    vk s i = Cc s i - Cc s (i + 1) - (if i + 1 < i then 1 else 0) ∧
    dk i = -Dm i (i + 1) := by
  obtain ⟨f1, f2, f3, f4⟩ := tab_facet i
  obtain ⟨c1, c2⟩ := tab_class s i
  simp only [cT_eq] at c1 c2
  exact ⟨f1, c1, f2, f3, c2, f4⟩

theorem inner_eq (s : Fin 24) (i : Fin 12) (n : ℤ) : inner s i n = innerT s i n := by
  have hl : levT s i n = lev s i n := by rw [levT, lev, cT_eq]
  rw [inner, innerT, cT_eq, hl]
  split_ifs with hd
  · obtain ⟨e1, e2, e3, e4, e5, e6⟩ := tab_ok s i
    have hc := lev_mul s i n hd
    have r1 : Rb s i (i - 1) n = uh i * lev s i n + vh s i := by
      rw [e1, e2, Rb]; linear_combination (-1 : ℤ) * hc
    have r2 : Rb s i (i + 1) n = uk i * lev s i n + vk s i := by
      rw [e4, e5, Rb]; linear_combination (-1 : ℤ) * hc
    rw [hi, lo, r1, r2, e3, e6]
    ring
  · rfl

/-- The closed form in table form. -/
def ST (n : ℤ) : ℤ := ∑ p : Fin 24 × Fin 12, innerT p.1 p.2 n

theorem S_eq_ST (n : ℤ) : S n = ST n := by
  simp only [S, ST, inner_eq]

/-- The piece length with index c = i + 12 s, read by the kernel from the tables directly. -/
def innerN (c : ℕ) (n : ℤ) : ℤ :=
  if (n - cTN c) % gcN (c % 12) = 0 then
    (uhN (c % 12) * ((n - cTN c) / gcN (c % 12)) + vhN c) / dhN (c % 12) +
      (ukN (c % 12) * ((n - cTN c) / gcN (c % 12)) + vkN c) / dkN (c % 12) + 1
  else 0

theorem innerN_eq (s : Fin 24) (i : Fin 12) (n : ℤ) :
    innerN (i.val + 12 * s.val) n = innerT s i n := by
  have hi := i.isLt
  have h : (i.val + 12 * s.val) % 12 = i.val := by omega
  rw [innerN, h]
  rfl

theorem sum_range_list (f : ℕ → ℤ) (N : ℕ) :
    ∑ c ∈ Finset.range N, f c = ((List.range N).map f).sum := by
  rw [Finset.sum_eq_multiset_sum, Finset.range_val, ← Multiset.coe_range, Multiset.map_coe,
    Multiset.sum_coe]

/-- The closed form over the indices of the pieces. -/
def STN (n : ℤ) : ℤ := ((List.range (24 * 12)).map fun c => innerN c n).sum

theorem ST_eq_STN (n : ℤ) : ST n = STN n := by
  rw [ST, STN, Fintype.sum_equiv finProdFinEquiv (fun q : Fin 24 × Fin 12 => innerT q.1 q.2 n)
    (fun c : Fin (24 * 12) => innerN c.val n) (fun q => (innerN_eq q.1 q.2 n).symm),
    Fin.sum_univ_eq_sum_range (fun c => innerN c n) (24 * 12), sum_range_list]

theorem Gs_eq_GsN (n : ℤ) : Gs n = GsN n := by
  rw [Gs, GsN, Fintype.sum_equiv finProdFinEquiv
    (fun q : Fin 24 × Fin 12 => if (n - Cc q.1 q.2) % gc q.2 = 0 then mh q.2 + mk q.2 else 0)
    (fun c : Fin (24 * 12) => gsN c.val n) (fun q => (gsN_eq q.1 q.2 n).symm),
    Fin.sum_univ_eq_sum_range (fun c => gsN c n) (24 * 12), sum_range_list]

/-- The closed form's tables, packed: the steps, the values on one period from 6 and below 6. -/
def dtabV (k : ℕ) : ℕ := ctabN 2696189852871703013670 6 k

def tblV (k : ℕ) : ℕ := ctabN 3595687349967918319121 6 k

def initV (k : ℕ) : ℕ := ctabN 11044673 4 k

/-- The step of the closed form at residue t mod 12. -/
def dv (t : ℕ) : ℕ := dtabV (t % 12)

/-- The sequence in closed form: b(n + 12) = b(n) + dv (n - 6) for n ≥ 6. -/
def b (n : ℕ) : ℕ :=
  if n < 6 then initV n else dv (n - 6) * ((n - 6) / 12) + tblV ((n - 6) % 12)

theorem b_step (n : ℕ) (hn : 6 ≤ n) : b (n + 12) = b n + dv (n - 6) := by
  rw [b, b, if_neg (show ¬ (n + 12 < 6) by omega), if_neg (show ¬ (n < 6) by omega),
    show n + 12 - 6 = n - 6 + 12 by omega, dv, dv, Nat.add_mod_right,
    Nat.add_div_right _ (by norm_num : 0 < 12)]
  ring

theorem b_shift (n : ℕ) (hn : 6 ≤ n) : b (n + 12) = b n + 1 * dv (n - 6) := by
  rw [b, b, if_neg (show ¬ (n + 12 < 6) by omega), if_neg (show ¬ (n < 6) by omega),
    show n + 12 - 6 = n - 6 + 12 * 1 by omega, dv, dv, Nat.add_mul_mod_self_left,
    Nat.add_mul_div_left _ _ (by norm_num : 0 < 12)]
  ring

/-- b on the residue class of 6 + j mod 12. -/
theorem b_res (k j : ℕ) (hj : j < 12) : b (12 * k + (6 + j)) = dv j * k + tblV j := by
  rw [b, if_neg (show ¬ (12 * k + (6 + j) < 6) by omega),
    show 12 * k + (6 + j) - 6 = j + 12 * k by omega, dv, dv, Nat.add_mul_mod_self_left,
    Nat.add_mul_div_left _ _ (by norm_num : 0 < 12), Nat.mod_eq_of_lt hj, Nat.div_eq_of_lt hj]
  ring

/-- The growth of S over one period at each residue mod 4. -/
def GsT : List ℤ := [34, 36, 38, 36]

theorem Gs_tab : ∀ r : ℕ, r < 4 → GsN (r : ℤ) = GsT.getD r 0 := by
  decide +kernel

/-- The growth of b over 12 terms is that of S, on one period of the residues. -/
theorem grow_base : ∀ t : ℕ, t < 12 → 1 * (dv t : ℤ) = GsT.getD ((6 + t) % 4) 0 := by
  decide +kernel

theorem grow (n : ℕ) (_hn : 6 ≤ n) : 1 * (dv (n - 6) : ℤ) = Gs n := by
  have h1 := grow_base ((n - 6) % 12) (Nat.mod_lt _ (by norm_num))
  have e1 : dv ((n - 6) % 12) = dv (n - 6) := by
    rw [dv, dv, Nat.mod_mod_of_dvd _ (by norm_num : 12 ∣ 12)]
  have e2 : (6 + (n - 6) % 12) % 4 = n % 4 := by omega
  rw [e1, e2, ← Gs_tab (n % 4) (Nat.mod_lt _ (by norm_num)), ← Gs_eq_GsN] at h1
  rw [h1]
  have e3 : (((n % 4 : ℕ) : ℤ) + 4 * ((n / 4 : ℕ) : ℤ)) = n := by omega
  rw [← e3, Gs_periodic]

/-- One kernel pass over n = 12, ..., 23: every piece length is nonnegative and the
closed form agrees with b. -/
theorem period_ok : ∀ r : ℕ, r < 12 →
    ((List.range (24 * 12)).all fun c => decide (0 ≤ innerN c (12 + (r : ℤ)))) = true ∧
      STN (12 + (r : ℤ)) = b (12 + r) := by
  decide +kernel

/-- Every piece length is nonnegative from n = 12 on: checked on one period, then shifted. -/
theorem inner_nonneg (s : Fin 24) (i : Fin 12) (n : ℤ) (hn : 12 ≤ n) : 0 ≤ inner s i n := by
  obtain ⟨t, rfl⟩ : ∃ t : ℕ, n = 12 + t := ⟨(n - 12).toNat, by omega⟩
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    by_cases ht : t < 12
    · rw [inner_eq, ← innerN_eq]
      have hc : i.val + 12 * s.val < 24 * 12 := by
        have := i.isLt
        have := s.isLt
        omega
      exact of_decide_eq_true (List.all_eq_true.1 (period_ok t ht).1 _ (List.mem_range.2 hc))
    · have := ih (t - 12) (by omega) (by omega)
      have e : (12 : ℤ) + t = (12 + (t - 12 : ℕ)) + 12 := by
        push_cast [Nat.cast_sub (by omega : 12 ≤ t)]; ring
      rw [e, inner_shift]
      have hpos := mhk_nonneg i
      split_ifs <;> linarith

theorem cnt_eq_S (n : ℤ) (hn : 12 ≤ n) : (cnt n : ℤ) = S n := by
  rw [cnt_eq_sum, S, Nat.cast_sum]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [card_piece p.1 p.2 n hn]
  exact Int.toNat_of_nonneg (inner_nonneg p.1 p.2 n hn)

theorem S_eq_b (n : ℕ) (hn : 12 ≤ n) : S n = b n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n < 24
    · obtain ⟨r, rfl⟩ : ∃ r, n = 12 + r := ⟨n - 12, by omega⟩
      rw [S_eq_ST, ST_eq_STN]
      push_cast
      exact (period_ok r (by omega)).2
    · have h1 := ih (n - 12) (by omega) (by omega)
      have h2 := S_shift ((n - 12 : ℕ) : ℤ)
      have h3 := b_shift (n - 12) (by omega)
      have h4 := grow (n - 12) (by omega)
      rw [show n - 12 + 12 = n by omega] at h3
      rw [show ((n - 12 : ℕ) : ℤ) + 12 = n by omega] at h2
      rw [h2, h1, h3]
      push_cast
      linarith

/-! ## The small spheres

The points with F ≤ 11 lie in the box -3 ≤ x ≤ 3, -3 ≤ y ≤ 3 (`small_box`), and
the kernel checks that those of the box are the 190 points of `smallL` (`smallOK_eq`). -/

theorem small_box (x y : ℤ) (s : Fin 24) (h : F (x, y, s) ≤ 11) :
    -3 ≤ x ∧ x ≤ 3 ∧ -3 ≤ y ∧ y ≤ 3 := by
  obtain ⟨b1, b2, b3, b4⟩ := coord_le x y s
  omega

/-- The points with F ≤ 11, with their values of F. -/
def smallV : List (V × ℤ) :=
  [((0, 0, 18), 1), ((0, 0, 2), 2), ((0, 0, 13), 2), ((0, 0, 21), 2), ((0, 1, 3), 2), ((0, 1, 19), 2), ((0, 0, 1), 3), ((0, 0, 8), 3), ((0, 0, 9), 3), ((0, 0, 17), 3), ((0, 0, 20), 3), ((0, 1, 4), 3), ((0, 1, 5), 3), ((0, 1, 15), 3), ((0, 1, 22), 3), ((0, 0, 10), 4), ((0, 0, 12), 4), ((0, 0, 23), 4), ((0, 1, 0), 4), ((0, 1, 6), 4), ((0, 1, 10), 4), ((0, 1, 11), 4), ((0, 1, 16), 4), ((1, 0, 6), 4), ((1, 0, 7), 4), ((1, 0, 14), 4), (((-1), 0, 23), 5), (((-1), 1, 11), 5), ((0, 0, 11), 5), ((0, 0, 14), 5), ((0, 0, 16), 5), ((0, 1, 7), 5), ((0, 1, 9), 5), ((0, 1, 14), 5), ((1, 0, 1), 5), ((1, 0, 5), 5), ((1, 0, 12), 5), ((1, 1, 0), 5), (((-1), 0, 20), 6), (((-1), 1, 8), 6), (((-1), 1, 10), 6), (((-1), 1, 16), 6), (((-1), 1, 20), 6), (((-1), 1, 22), 6), ((0, 0, 6), 6), ((0, 0, 7), 6), ((0, 0, 15), 6), ((0, 0, 22), 6), ((0, 1, 8), 6), ((0, 1, 12), 6), ((0, 1, 17), 6), ((1, 0, 0), 6), ((1, 0, 2), 6), ((1, 0, 4), 6), ((1, 0, 15), 6), (((-1), 0, 8), 7), (((-1), 0, 21), 7), (((-1), 1, 9), 7), (((-1), 1, 15), 7), (((-1), 1, 17), 7), (((-1), 1, 19), 7), (((-1), 1, 21), 7), (((-1), 1, 23), 7), ((0, (-1), 23), 7), ((0, 0, 4), 7), ((0, 0, 5), 7), ((0, 0, 19), 7), ((0, 1, 1), 7), ((0, 1, 13), 7), ((0, 1, 21), 7), ((0, 2, 0), 7), ((1, (-1), 1), 7), ((1, (-1), 12), 7), ((1, 0, 3), 7), ((1, 0, 13), 7), ((1, 0, 16), 7), ((1, 0, 19), 7), ((1, 1, 3), 7), ((1, 1, 7), 7), (((-1), 0, 9), 8), (((-1), 0, 17), 8), (((-1), 0, 18), 8), (((-1), 1, 4), 8), (((-1), 1, 5), 8), (((-1), 1, 13), 8), (((-1), 1, 18), 8), (((-1), 2, 11), 8), (((-1), 2, 22), 8), ((0, (-1), 18), 8), ((0, (-1), 20), 8), ((0, 0, 3), 8), ((0, 1, 2), 8), ((0, 1, 18), 8), ((0, 1, 20), 8), ((0, 2, 3), 8), ((1, (-1), 2), 8), ((1, (-1), 13), 8), ((1, (-1), 14), 8), ((1, (-1), 18), 8), ((1, 0, 10), 8), ((1, 0, 11), 8), ((1, 0, 17), 8), ((1, 0, 18), 8), ((1, 0, 22), 8), ((1, 1, 4), 8), ((1, 1, 6), 8), ((1, 1, 14), 8), (((-1), 0, 10), 9), (((-1), 0, 13), 9), (((-1), 1, 2), 9), (((-1), 1, 3), 9), (((-1), 1, 6), 9), (((-1), 2, 3), 9), (((-1), 2, 10), 9), (((-1), 2, 16), 9), (((-1), 2, 19), 9), ((0, (-1), 2), 9), ((0, (-1), 13), 9), ((0, (-1), 21), 9), ((0, 1, 23), 9), ((0, 2, 4), 9), ((0, 2, 19), 9), ((1, (-1), 6), 9), ((1, (-1), 7), 9), ((1, (-1), 17), 9), ((1, (-1), 21), 9), ((1, (-1), 23), 9), ((1, 0, 8), 9), ((1, 0, 9), 9), ((1, 0, 21), 9), ((1, 1, 5), 9), ((1, 1, 12), 9), ((1, 1, 15), 9), ((1, 1, 19), 9), ((2, 0, 0), 9), (((-1), 0, 2), 10), (((-1), 0, 11), 10), (((-1), 0, 16), 10), (((-1), 1, 1), 10), (((-1), 1, 7), 10), (((-1), 1, 14), 10), (((-1), 2, 4), 10), (((-1), 2, 9), 10), (((-1), 2, 15), 10), ((0, (-1), 1), 10), ((0, (-1), 8), 10), ((0, (-1), 17), 10), ((0, 2, 5), 10), ((0, 2, 15), 10), ((0, 2, 22), 10), ((1, (-1), 5), 10), ((1, (-1), 8), 10), ((1, (-1), 9), 10), ((1, (-1), 20), 10), ((1, 0, 20), 10), ((1, 1, 1), 10), ((1, 1, 16), 10), ((1, 1, 22), 10), ((1, 2, 0), 10), ((2, (-1), 1), 10), ((2, (-1), 12), 10), ((2, 0, 7), 10), (((-2), 1, 8), 11), (((-2), 1, 20), 11), (((-1), 0, 1), 11), (((-1), 0, 15), 11), (((-1), 0, 22), 11), (((-1), 1, 12), 11), (((-1), 2, 0), 11), (((-1), 2, 5), 11), (((-1), 2, 8), 11), (((-1), 2, 17), 11), ((0, (-1), 9), 11), ((0, (-1), 12), 11), ((0, 0, 0), 11), ((0, 2, 6), 11), ((0, 2, 11), 11), ((0, 2, 16), 11), ((1, (-1), 4), 11), ((1, (-1), 10), 11), ((1, (-1), 15), 11), ((1, 0, 23), 11), ((1, 1, 2), 11), ((1, 1, 10), 11), ((1, 1, 11), 11), ((2, (-1), 2), 11), ((2, (-1), 7), 11), ((2, (-1), 14), 11), ((2, 0, 6), 11), ((2, 0, 14), 11)]

def smallL : List V := smallV.map Prod.fst

theorem smallV_ok : (smallV.all fun q => decide (F q.1 = q.2)) = true := by
  decide +kernel

/-- The potentials, packed: Ac = ATV - 8, Bc = BTV - 8. -/
def ATV (k : ℕ) : ℕ := ctabN 112955561636860000 5 k

def ATN (k : ℕ) : ℤ := (ATV k : ℤ) - 8

def AT (i : Fin 12) : ℤ := ATN i.val

def BTV (k : ℕ) : ℕ := ctabN 374344586740465700 5 k

def BTN (k : ℕ) : ℤ := (BTV k : ℤ) - 8

def BT (i : Fin 12) : ℤ := BTN i.val

theorem AB_eq : ∀ i : Fin 12, AT i = Ac i ∧ BT i = Bc i := by
  decide +kernel

/-- Some potential exceeds 11 at the box point ((a : ℤ) - 3, (b : ℤ) - 3, s), in natural
numbers: the negative terms moved across. -/
def bigNat (a b s : ℕ) : Bool :=
  (List.range 12).any fun i =>
    Nat.blt (21 + ATV i * 3 + 8 * a + BTV i * 3 + 8 * b)
      (ATV i * a + 24 + BTV i * b + 24 + cTV (i + 12 * s))

theorem big_pot (a b : ℕ) (s : Fin 24) (h : bigNat a b s.val = true) :
    (11 : ℤ) < F ((a : ℤ) - 3, (b : ℤ) - 3, s) := by
  obtain ⟨i, hi, hb⟩ := List.any_eq_true.1 h
  rw [List.mem_range] at hi
  have hl := (Nat.cast_lt (α := ℤ)).mpr (Nat.blt_eq.mp hb)
  have hp := le_F ((a : ℤ) - 3, (b : ℤ) - 3, s) ⟨i, hi⟩
  obtain ⟨eA, eB⟩ := AB_eq ⟨i, hi⟩
  have e3 := cT_eq s ⟨i, hi⟩
  simp only [pot] at hp
  rw [← eA, ← eB, ← e3] at hp
  simp only [AT, BT, ATN, BTN, cT, cTN] at hp
  push_cast at hl hp
  ring_nf at hl hp ⊢
  linarith

def smallOK : Bool :=
  (List.range 7).all fun a => (List.range 7).all fun b => (List.finRange 24).all fun s =>
    bigNat a b s.val || decide (((a : ℤ) - 3, (b : ℤ) - 3, s) ∈ smallL)

theorem smallOK_eq : smallOK = true := by
  decide +kernel

theorem small_mem (v : V) (hF : F v ≤ 11) : v ∈ smallL := by
  obtain ⟨x, y, s⟩ := v
  obtain ⟨hx1, hx2, hy1, hy2⟩ := small_box x y s hF
  have h := smallOK_eq
  unfold smallOK at h
  simp only [List.all_eq_true, List.mem_range, List.mem_finRange, forall_const] at h
  have h' := h (x + 3).toNat (by omega) (y + 3).toNat (by omega) s
  have ex : (((x + 3).toNat : ℕ) : ℤ) - 3 = x := by omega
  have ey : (((y + 3).toNat : ℕ) : ℤ) - 3 = y := by omega
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h'
  rcases h' with h1 | h1
  · have := big_pot _ _ s h1
    rw [ex, ey] at this
    omega
  · rw [ex, ey] at h1
    exact h1

theorem cnt_small (n : ℤ) (hn : n ≤ 11) :
    cnt n = (((smallV.filter (fun q => decide (q.2 = n))).map Prod.fst).toFinset).card := by
  rw [cnt, ← Set.ncard_coe_finset]
  congr 1
  ext v
  have hv := smallV_ok
  simp only [List.all_eq_true, decide_eq_true_eq] at hv
  simp only [Set.mem_ofPred_eq, List.coe_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · intro h
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (small_mem v (by omega))
    exact ⟨q, ⟨hq, by rw [← hv q hq]; exact h⟩, rfl⟩
  · rintro ⟨q, ⟨hq, h2⟩, rfl⟩
    rw [hv q hq]
    exact h2

/-- The small spheres from 6 on, in closed form. -/
theorem small_ok : ∀ n : ℕ, 6 ≤ n → n < 12 →
    (((smallV.filter (fun q => decide (q.2 = (n : ℤ)))).map Prod.fst).toFinset).card = b n := by
  decide +kernel

/-! ## The coordination sequence

`a n` counts the level set F = n from n = 6 on (`a_eq_cnt`, from `a_eq_F`), and `small_vals`
lists the terms below 6. The terms from 6 to 11 are counted in `smallL`, those from 12 on
are S(n), and all agree with the closed form b (`a_eq_b`). The step from n to n + 12, the closed form
per residue (`a_closed`), the controls, the recurrence and the g.f. follow, their base cases checked by
the kernel on b. -/

theorem a_eq_cnt (n : ℕ) (hn : 6 ≤ n) : a n = cnt n := by
  rw [a_eq_F n hn, cnt]
  congr 1
  ext v
  simp only [Set.mem_ofPred_eq]
  have := F_nonneg v
  omega

theorem a_eq_S (n : ℕ) (hn : 12 ≤ n) : (a n : ℤ) = S n := by
  rw [a_eq_cnt n (by omega)]
  exact cnt_eq_S n (by exact_mod_cast hn)

theorem a_lt_R0 (n : ℕ) (hn : n < 6) : a n = b n := by
  have h : (List.range 6).map a = (List.range 6).map b := by
    rw [small_vals]
    decide +kernel
  exact List.map_inj_left.1 h n (List.mem_range.2 hn)

/-- The coordination sequence in closed form. -/
theorem a_eq_b (n : ℕ) : a n = b n := by
  rcases (show n < 6 ∨ (6 ≤ n ∧ n < 12) ∨ 12 ≤ n by omega) with h | ⟨h1, h2⟩ | h
  · exact a_lt_R0 n h
  · rw [a_eq_cnt n h1, cnt_small _ (by omega)]
    exact small_ok n h1 h2
  · have h1 := a_eq_S n h
    rw [S_eq_b n h] at h1
    exact_mod_cast h1

/-- The step a(n + 12) = a(n) + dv (n - 6) for n ≥ 6. -/
theorem a_step (n : ℕ) (hn : 6 ≤ n) : a (n + 12) = a n + dv (n - 6) := by
  rw [a_eq_b, a_eq_b]
  exact b_step n hn

/-- The steps and the values on one period, by the kernel. -/
theorem closed_vals : dv 0 = 38 ∧ tblV 0 = 17 ∧ dv 1 = 36 ∧ tblV 1 = 24 ∧ dv 2 = 34 ∧ tblV 2 = 28 ∧ dv 3 = 36 ∧ tblV 3 = 28 ∧ dv 4 = 38 ∧ tblV 4 = 27 ∧ dv 5 = 36 ∧ tblV 5 = 28 ∧ dv 6 = 34 ∧ tblV 6 = 32 ∧ dv 7 = 36 ∧ tblV 7 = 40 ∧ dv 8 = 38 ∧ tblV 8 = 47 ∧ dv 9 = 36 ∧ tblV 9 = 48 ∧ dv 10 = 34 ∧ tblV 10 = 46 ∧ dv 11 = 36 ∧ tblV 11 = 48 := by
  decide +kernel

/-- The closed form per residue of n mod 12, for n ≥ 6. -/
theorem a_closed (k : ℕ) :
    a (12 * k + 6) = 38 * k + 17 ∧
    a (12 * k + 7) = 36 * k + 24 ∧
    a (12 * k + 8) = 34 * k + 28 ∧
    a (12 * k + 9) = 36 * k + 28 ∧
    a (12 * k + 10) = 38 * k + 27 ∧
    a (12 * k + 11) = 36 * k + 28 ∧
    a (12 * k + 12) = 34 * k + 32 ∧
    a (12 * k + 13) = 36 * k + 40 ∧
    a (12 * k + 14) = 38 * k + 47 ∧
    a (12 * k + 15) = 36 * k + 48 ∧
    a (12 * k + 16) = 34 * k + 46 ∧
    a (12 * k + 17) = 36 * k + 48 := by
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23⟩ := closed_vals
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 12 * k + 6 = 12 * k + (6 + 0) from rfl, b_res k 0 (by norm_num), c0, c1]
  · rw [show 12 * k + 7 = 12 * k + (6 + 1) from rfl, b_res k 1 (by norm_num), c2, c3]
  · rw [show 12 * k + 8 = 12 * k + (6 + 2) from rfl, b_res k 2 (by norm_num), c4, c5]
  · rw [show 12 * k + 9 = 12 * k + (6 + 3) from rfl, b_res k 3 (by norm_num), c6, c7]
  · rw [show 12 * k + 10 = 12 * k + (6 + 4) from rfl, b_res k 4 (by norm_num), c8, c9]
  · rw [show 12 * k + 11 = 12 * k + (6 + 5) from rfl, b_res k 5 (by norm_num), c10, c11]
  · rw [show 12 * k + 12 = 12 * k + (6 + 6) from rfl, b_res k 6 (by norm_num), c12, c13]
  · rw [show 12 * k + 13 = 12 * k + (6 + 7) from rfl, b_res k 7 (by norm_num), c14, c15]
  · rw [show 12 * k + 14 = 12 * k + (6 + 8) from rfl, b_res k 8 (by norm_num), c16, c17]
  · rw [show 12 * k + 15 = 12 * k + (6 + 9) from rfl, b_res k 9 (by norm_num), c18, c19]
  · rw [show 12 * k + 16 = 12 * k + (6 + 10) from rfl, b_res k 10 (by norm_num), c20, c21]
  · rw [show 12 * k + 17 = 12 * k + (6 + 11) from rfl, b_res k 11 (by norm_num), c22, c23]

/-- Controls: the entry's data a(0..49). -/
theorem controls : (List.range 50).map a =
    [1, 4, 7, 8, 8, 10, 17, 24, 28, 28, 27, 28, 32, 40, 47, 48, 46, 48, 55, 60, 62, 64, 65, 64, 66, 76, 85, 84, 80, 84, 93, 96, 96, 100, 103, 100, 100, 112, 123, 120, 114, 120, 131, 132, 130, 136, 141, 136, 134, 148] := by
  rw [show a = b from funext a_eq_b]
  decide +kernel

/-- The steps satisfy the recurrence, on one period of the residues. -/
theorem drec_base : ∀ t : ℕ, t < 12 → (dv (t + 12) : ℤ) = 3 * (dv (t + 11) : ℤ) - 5 * (dv (t + 10) : ℤ) + 6 * (dv (t + 9) : ℤ) - 5 * (dv (t + 8) : ℤ) + 3 * (dv (t + 7) : ℤ) - 2 * (dv (t + 6) : ℤ) + 3 * (dv (t + 5) : ℤ) - 5 * (dv (t + 4) : ℤ) + 6 * (dv (t + 3) : ℤ) - 5 * (dv (t + 2) : ℤ) + 3 * (dv (t + 1) : ℤ) - (dv (t + 0) : ℤ) := by
  decide +kernel

theorem drec (t : ℕ) : (dv (t + 12) : ℤ) = 3 * (dv (t + 11) : ℤ) - 5 * (dv (t + 10) : ℤ) + 6 * (dv (t + 9) : ℤ) - 5 * (dv (t + 8) : ℤ) + 3 * (dv (t + 7) : ℤ) - 2 * (dv (t + 6) : ℤ) + 3 * (dv (t + 5) : ℤ) - 5 * (dv (t + 4) : ℤ) + 6 * (dv (t + 3) : ℤ) - 5 * (dv (t + 2) : ℤ) + 3 * (dv (t + 1) : ℤ) - (dv (t + 0) : ℤ) := by
  have e : ∀ o : ℕ, dv (t + o) = dv (t % 12 + o) := fun o => by
    rw [dv, dv, Nat.mod_add_mod]
  rw [e 0, e 1, e 2, e 3, e 4, e 5, e 6, e 7, e 8, e 9, e 10, e 11, e 12]
  exact drec_base (t % 12) (Nat.mod_lt _ (by norm_num))

/-- The recurrence on its first 12 terms, by the kernel. -/
theorem recur_base : ∀ q : ℕ, q < 12 → (b (q + 18) : ℤ) = 3 * b (q + 17) - 5 * b (q + 16) + 6 * b (q + 15) - 5 * b (q + 14) + 3 * b (q + 13) - 2 * b (q + 12) + 3 * b (q + 11) - 5 * b (q + 10) + 6 * b (q + 9) - 5 * b (q + 8) + 3 * b (q + 7) - b (q + 6) := by
  decide +kernel

theorem b_recur (q : ℕ) : (b (q + 18) : ℤ) = 3 * b (q + 17) - 5 * b (q + 16) + 6 * b (q + 15) - 5 * b (q + 14) + 3 * b (q + 13) - 2 * b (q + 12) + 3 * b (q + 11) - 5 * b (q + 10) + 6 * b (q + 9) - 5 * b (q + 8) + 3 * b (q + 7) - b (q + 6) := by
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    rcases (show q < 12 ∨ 12 ≤ q by omega) with hq | hq
    · exact recur_base q hq
    · obtain ⟨v, rfl⟩ : ∃ v, q = v + 12 := ⟨q - 12, by omega⟩
      have h0 : (b (v + 18) : ℤ) = 3 * b (v + 17) - 5 * b (v + 16) + 6 * b (v + 15) - 5 * b (v + 14) + 3 * b (v + 13) - 2 * b (v + 12) + 3 * b (v + 11) - 5 * b (v + 10) + 6 * b (v + 9) - 5 * b (v + 8) + 3 * b (v + 7) - b (v + 6) := ih (v + 0) (by omega)
      have s6 : b (v + 18) = b (v + 6) + dv (v + 0) := by
        have h := b_step (v + 6) (by omega)
        rw [show v + 6 + 12 = v + 18 by omega,
          show v + 6 - 6 = v + 0 by omega] at h
        exact h
      have s7 : b (v + 19) = b (v + 7) + dv (v + 1) := by
        have h := b_step (v + 7) (by omega)
        rw [show v + 7 + 12 = v + 19 by omega,
          show v + 7 - 6 = v + 1 by omega] at h
        exact h
      have s8 : b (v + 20) = b (v + 8) + dv (v + 2) := by
        have h := b_step (v + 8) (by omega)
        rw [show v + 8 + 12 = v + 20 by omega,
          show v + 8 - 6 = v + 2 by omega] at h
        exact h
      have s9 : b (v + 21) = b (v + 9) + dv (v + 3) := by
        have h := b_step (v + 9) (by omega)
        rw [show v + 9 + 12 = v + 21 by omega,
          show v + 9 - 6 = v + 3 by omega] at h
        exact h
      have s10 : b (v + 22) = b (v + 10) + dv (v + 4) := by
        have h := b_step (v + 10) (by omega)
        rw [show v + 10 + 12 = v + 22 by omega,
          show v + 10 - 6 = v + 4 by omega] at h
        exact h
      have s11 : b (v + 23) = b (v + 11) + dv (v + 5) := by
        have h := b_step (v + 11) (by omega)
        rw [show v + 11 + 12 = v + 23 by omega,
          show v + 11 - 6 = v + 5 by omega] at h
        exact h
      have s12 : b (v + 24) = b (v + 12) + dv (v + 6) := by
        have h := b_step (v + 12) (by omega)
        rw [show v + 12 + 12 = v + 24 by omega,
          show v + 12 - 6 = v + 6 by omega] at h
        exact h
      have s13 : b (v + 25) = b (v + 13) + dv (v + 7) := by
        have h := b_step (v + 13) (by omega)
        rw [show v + 13 + 12 = v + 25 by omega,
          show v + 13 - 6 = v + 7 by omega] at h
        exact h
      have s14 : b (v + 26) = b (v + 14) + dv (v + 8) := by
        have h := b_step (v + 14) (by omega)
        rw [show v + 14 + 12 = v + 26 by omega,
          show v + 14 - 6 = v + 8 by omega] at h
        exact h
      have s15 : b (v + 27) = b (v + 15) + dv (v + 9) := by
        have h := b_step (v + 15) (by omega)
        rw [show v + 15 + 12 = v + 27 by omega,
          show v + 15 - 6 = v + 9 by omega] at h
        exact h
      have s16 : b (v + 28) = b (v + 16) + dv (v + 10) := by
        have h := b_step (v + 16) (by omega)
        rw [show v + 16 + 12 = v + 28 by omega,
          show v + 16 - 6 = v + 10 by omega] at h
        exact h
      have s17 : b (v + 29) = b (v + 17) + dv (v + 11) := by
        have h := b_step (v + 17) (by omega)
        rw [show v + 17 + 12 = v + 29 by omega,
          show v + 17 - 6 = v + 11 by omega] at h
        exact h
      have s18 : b (v + 30) = b (v + 18) + dv (v + 12) := by
        have h := b_step (v + 18) (by omega)
        rw [show v + 18 + 12 = v + 30 by omega,
          show v + 18 - 6 = v + 12 by omega] at h
        exact h
      have hd := drec v
      show (b (v + 30) : ℤ) = 3 * b (v + 29) - 5 * b (v + 28) + 6 * b (v + 27) - 5 * b (v + 26) + 3 * b (v + 25) - 2 * b (v + 24) + 3 * b (v + 23) - 5 * b (v + 22) + 6 * b (v + 21) - 5 * b (v + 20) + 3 * b (v + 19) - b (v + 18)
      omega

/-- The recurrence. -/
theorem recur : ∀ n : ℕ, 17 < n → (a n : ℤ) = 3 * a (n - 1) - 5 * a (n - 2) + 6 * a (n - 3) - 5 * a (n - 4) + 3 * a (n - 5) - 2 * a (n - 6) + 3 * a (n - 7) - 5 * a (n - 8) + 6 * a (n - 9) - 5 * a (n - 10) + 3 * a (n - 11) - a (n - 12) := by
  intro n hn
  obtain ⟨q, rfl⟩ : ∃ q, n = q + 18 := ⟨n - 18, by omega⟩
  rw [show q + 18 - 1 = q + 17 by omega, show q + 18 - 2 = q + 16 by omega, show q + 18 - 3 = q + 15 by omega, show q + 18 - 4 = q + 14 by omega, show q + 18 - 5 = q + 13 by omega, show q + 18 - 6 = q + 12 by omega, show q + 18 - 7 = q + 11 by omega, show q + 18 - 8 = q + 10 by omega, show q + 18 - 9 = q + 9 by omega, show q + 18 - 10 = q + 8 by omega, show q + 18 - 11 = q + 7 by omega, show q + 18 - 12 = q + 6 by omega]
  simp only [a_eq_b]
  exact b_recur q

/-- The coefficients of the g.f. below 18, by the kernel. -/
theorem gf_base : ∀ n : ℕ, n < 18 → 1 * (b n : ℤ) - 3 * (if 1 ≤ n then (b (n - 1) : ℤ) else 0) + 5 * (if 2 ≤ n then (b (n - 2) : ℤ) else 0) - 6 * (if 3 ≤ n then (b (n - 3) : ℤ) else 0) + 5 * (if 4 ≤ n then (b (n - 4) : ℤ) else 0) - 3 * (if 5 ≤ n then (b (n - 5) : ℤ) else 0) + 2 * (if 6 ≤ n then (b (n - 6) : ℤ) else 0) - 3 * (if 7 ≤ n then (b (n - 7) : ℤ) else 0) + 5 * (if 8 ≤ n then (b (n - 8) : ℤ) else 0) - 6 * (if 9 ≤ n then (b (n - 9) : ℤ) else 0) + 5 * (if 10 ≤ n then (b (n - 10) : ℤ) else 0) - 3 * (if 11 ≤ n then (b (n - 11) : ℤ) else 0) + 1 * (if 12 ≤ n then (b (n - 12) : ℤ) else 0) = (if n = 0 then (1 : ℤ) else 0) + (if n = 1 then (1 : ℤ) else 0) * 1 + (if n = 3 then (1 : ℤ) else 0) * 1 + (if n = 5 then (1 : ℤ) else 0) * 1 + (if n = 6 then (1 : ℤ) else 0) * 4 - (if n = 7 then (1 : ℤ) else 0) * 1 + (if n = 8 then (1 : ℤ) else 0) * 4 - (if n = 9 then (1 : ℤ) else 0) * 3 + (if n = 10 then (1 : ℤ) else 0) * 2 - (if n = 11 then (1 : ℤ) else 0) * 1 + (if n = 12 then (1 : ℤ) else 0) * 3 + (if n = 14 then (1 : ℤ) else 0) * 2 - (if n = 15 then (1 : ℤ) else 0) * 2 + (if n = 16 then (1 : ℤ) else 0) * 2 - (if n = 17 then (1 : ℤ) else 0) * 2 := by
  decide +kernel

open PowerSeries in
/-- The generating function. -/
theorem gf : PowerSeries.mk (fun n => (a n : ℚ)) * ((X - 1) ^ 2 * (X ^ 2 + 1) ^ 2 * (X ^ 2 - X + 1) * (X ^ 4 - X ^ 2 + 1)) =
      -2 * X ^ 17 + 2 * X ^ 16 - 2 * X ^ 15 + 2 * X ^ 14 + 3 * X ^ 12 - X ^ 11 + 2 * X ^ 10 - 3 * X ^ 9 + 4 * X ^ 8 - X ^ 7 + 4 * X ^ 6 + X ^ 5 + X ^ 3 + X + 1 := by
  set A : ℚ⟦X⟧ := PowerSeries.mk (fun n => (a n : ℚ)) with hA
  have e1 : A * ((X - 1) ^ 2 * (X ^ 2 + 1) ^ 2 * (X ^ 2 - X + 1) * (X ^ 4 - X ^ 2 + 1)) = C 1 * A - C 3 * (A * X ^ 1) + C 5 * (A * X ^ 2) - C 6 * (A * X ^ 3) + C 5 * (A * X ^ 4) - C 3 * (A * X ^ 5) + C 2 * (A * X ^ 6) - C 3 * (A * X ^ 7) + C 5 * (A * X ^ 8) - C 6 * (A * X ^ 9) + C 5 * (A * X ^ 10) - C 3 * (A * X ^ 11) + C 1 * (A * X ^ 12) := by
    simp only [map_ofNat, map_one]
    ring
  have e2 : (-2 * X ^ 17 + 2 * X ^ 16 - 2 * X ^ 15 + 2 * X ^ 14 + 3 * X ^ 12 - X ^ 11 + 2 * X ^ 10 - 3 * X ^ 9 + 4 * X ^ 8 - X ^ 7 + 4 * X ^ 6 + X ^ 5 + X ^ 3 + X + 1 : ℚ⟦X⟧) = C 1 + X ^ 1 * C 1 + X ^ 3 * C 1 + X ^ 5 * C 1 + X ^ 6 * C 4 - X ^ 7 * C 1 + X ^ 8 * C 4 - X ^ 9 * C 3 + X ^ 10 * C 2 - X ^ 11 * C 1 + X ^ 12 * C 3 + X ^ 14 * C 2 - X ^ 15 * C 2 + X ^ 16 * C 2 - X ^ 17 * C 2 := by
    simp only [map_ofNat, map_one]
    ring
  rw [e1, e2]
  ext n
  have hc : ∀ k, coeff k A = (b k : ℚ) := fun k => by rw [hA, coeff_mk, a_eq_b]
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_C, coeff_X_pow, coeff_mul_X_pow',
    coeff_C, hc]
  rcases Nat.lt_or_ge n 18 with hn | hn
  · have h := congrArg (fun z : ℤ => (z : ℚ)) (gf_base n hn)
    push_cast at h
    linarith
  · obtain ⟨q, rfl⟩ : ∃ q, n = q + 18 := ⟨n - 18, by omega⟩
    have h : (b (q + 18) : ℤ) = 3 * b (q + 17) - 5 * b (q + 16) + 6 * b (q + 15) - 5 * b (q + 14) + 3 * b (q + 13) - 2 * b (q + 12) + 3 * b (q + 11) - 5 * b (q + 10) + 6 * b (q + 9) - 5 * b (q + 8) + 3 * b (q + 7) - b (q + 6) := b_recur (q + 0)
    have hq := congrArg (fun z : ℤ => (z : ℚ)) h
    push_cast at hq
    simp only [show q + 18 - 1 = q + 17 by omega, show q + 18 - 2 = q + 16 by omega, show q + 18 - 3 = q + 15 by omega, show q + 18 - 4 = q + 14 by omega, show q + 18 - 5 = q + 13 by omega, show q + 18 - 6 = q + 12 by omega, show q + 18 - 7 = q + 11 by omega, show q + 18 - 8 = q + 10 by omega, show q + 18 - 9 = q + 9 by omega, show q + 18 - 10 = q + 8 by omega, show q + 18 - 11 = q + 7 by omega, show q + 18 - 12 = q + 6 by omega, show 1 ≤ q + 18 by omega, show 2 ≤ q + 18 by omega, show 3 ≤ q + 18 by omega, show 4 ≤ q + 18 by omega, show 5 ≤ q + 18 by omega, show 6 ≤ q + 18 by omega, show 7 ≤ q + 18 by omega, show 8 ≤ q + 18 by omega, show 9 ≤ q + 18 by omega, show 10 ≤ q + 18 by omega, show 11 ≤ q + 18 by omega, show 12 ≤ q + 18 by omega, show ¬ q + 18 = 0 by omega, show ¬ q + 18 = 1 by omega, show ¬ q + 18 = 3 by omega, show ¬ q + 18 = 5 by omega, show ¬ q + 18 = 6 by omega, show ¬ q + 18 = 7 by omega, show ¬ q + 18 = 8 by omega, show ¬ q + 18 = 9 by omega, show ¬ q + 18 = 10 by omega, show ¬ q + 18 = 11 by omega, show ¬ q + 18 = 12 by omega, show ¬ q + 18 = 14 by omega, show ¬ q + 18 = 15 by omega, show ¬ q + 18 = 16 by omega, show ¬ q + 18 = 17 by omega, if_true, if_false]
    linear_combination (1) * hq

end Count

open PowerSeries in
/-- The generating function. -/
theorem gf : PowerSeries.mk (fun n => (a n : ℚ)) * ((X - 1) ^ 2 * (X ^ 2 + 1) ^ 2 * (X ^ 2 - X + 1) * (X ^ 4 - X ^ 2 + 1)) =
      -2 * X ^ 17 + 2 * X ^ 16 - 2 * X ^ 15 + 2 * X ^ 14 + 3 * X ^ 12 - X ^ 11 + 2 * X ^ 10 - 3 * X ^ 9 + 4 * X ^ 8 - X ^ 7 + 4 * X ^ 6 + X ^ 5 + X ^ 3 + X + 1 := Count.gf

/-- The recurrence. -/
theorem recur : ∀ n : ℕ, 17 < n → (a n : ℤ) = 3 * a (n - 1) - 5 * a (n - 2) + 6 * a (n - 3) - 5 * a (n - 4) + 3 * a (n - 5) - 2 * a (n - 6) + 3 * a (n - 7) - 5 * a (n - 8) + 6 * a (n - 9) - 5 * a (n - 10) + 3 * a (n - 11) - a (n - 12) := Count.recur

/-- Controls: the entry's data a(0..49). -/
theorem controls : (List.range 50).map a =
    [1, 4, 7, 8, 8, 10, 17, 24, 28, 28, 27, 28, 32, 40, 47, 48, 46, 48, 55, 60, 62, 64, 65, 64, 66, 76, 85, 84, 80, 84, 93, 96, 96, 100, 103, 100, 100, 112, 123, 120, 114, 120, 131, 132, 130, 136, 141, 136, 134, 148] := Count.controls

/-- The step a(n + 12) = a(n) + Count.dv (n - 6) for n ≥ 6. -/
theorem a_step (n : ℕ) (hn : 6 ≤ n) : a (n + 12) = a n + Count.dv (n - 6) := Count.a_step n hn

/-- The closed form per residue of n mod 12, for n ≥ 6. -/
theorem a_closed (k : ℕ) :
    a (12 * k + 6) = 38 * k + 17 ∧
    a (12 * k + 7) = 36 * k + 24 ∧
    a (12 * k + 8) = 34 * k + 28 ∧
    a (12 * k + 9) = 36 * k + 28 ∧
    a (12 * k + 10) = 38 * k + 27 ∧
    a (12 * k + 11) = 36 * k + 28 ∧
    a (12 * k + 12) = 34 * k + 32 ∧
    a (12 * k + 13) = 36 * k + 40 ∧
    a (12 * k + 14) = 38 * k + 47 ∧
    a (12 * k + 15) = 36 * k + 48 ∧
    a (12 * k + 16) = 34 * k + 46 ∧
    a (12 * k + 17) = 36 * k + 48 := Count.a_closed k

open PowerSeries in
/-- main of the statement, word for word. -/
theorem conjecture :
    PowerSeries.mk (fun n => (a n : ℚ)) * ((X - 1) ^ 2 * (X ^ 2 + 1) ^ 2 * (X ^ 2 - X + 1) * (X ^ 4 - X ^ 2 + 1)) =
      -2 * X ^ 17 + 2 * X ^ 16 - 2 * X ^ 15 + 2 * X ^ 14 + 3 * X ^ 12 - X ^ 11 + 2 * X ^ 10 - 3 * X ^ 9 + 4 * X ^ 8 - X ^ 7 + 4 * X ^ 6 + X ^ 5 + X ^ 3 + X + 1 ∧
    ∀ n : ℕ, 17 < n → (a n : ℤ) = 3 * a (n - 1) - 5 * a (n - 2) + 6 * a (n - 3) - 5 * a (n - 4) + 3 * a (n - 5) - 2 * a (n - 6) + 3 * a (n - 7) - 5 * a (n - 8) + 6 * a (n - 9) - 5 * a (n - 10) + 3 * a (n - 11) - a (n - 12) :=
  ⟨gf, recur⟩

end OMA.S_oeis_a310936

theorem OMA.solution : type_of% @OMA.S_oeis_a310936.main :=
  OMA.S_oeis_a310936.conjecture
