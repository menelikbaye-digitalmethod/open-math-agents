import OMAStatements.S_oeis_a313265

namespace OMA.S_oeis_a313265






/-- The vertex of class s in the cell (x, y) of the translation lattice is (x, y, s). -/
abbrev V := ℤ × ℤ × Fin 17

/-- Field k of the B-bit fields packed in the natural number T, as stored. The table accessors call
the kernel's natural number primitives directly: through the operators' type-class instances the
kernel decisions take more memory. -/
def tgetN (T B k : ℕ) : ℕ := Nat.mod (Nat.shiftRight T (Nat.mul B k)) (Nat.pow 2 B)

/-- Field k of the B-bit fields packed in T, each stored as value + off. -/
def tget (T B off k : ℕ) : ℤ := Int.subNatNat (tgetN T B k) off

def CcT (s : ℕ) : ℕ :=
  match s with
  | 0 => 42557912746160109
  | 1 => 33307945868180393
  | 2 => 33289180887698618
  | 3 => 38430785539705224
  | 4 => 47680683698207948
  | 5 => 47699448678689723
  | 6 => 33326710848662168
  | 7 => 38093015891033274
  | 8 => 43215786843081113
  | 9 => 38130545851996824
  | 10 => 47380444010499548
  | 11 => 42878017194409163
  | 12 => 42896782174890938
  | 13 => 47718213659171498
  | 14 => 42915547155372713
  | 15 => 42576677726641884
  | 16 => 38074250910551499
  | _ => 0

/-- The potential t is Ac t * x + Bc t * y + Cc s t at (x, y, s) (packed tables). -/
def Ac (i : Fin 14) : ℤ := tget 24395748638872627 4 8 i.val

def Bc (i : Fin 14) : ℤ := tget 48376087756092502 4 8 i.val

def Cc (s : Fin 17) (i : Fin 14) : ℤ := tget (CcT s.val) 4 8 i.val

/-- The potential t at v. -/
def pot (v : V) (i : Fin 14) : ℤ := Ac i * v.1 + Bc i * v.2.1 + Cc v.2.2 i

/-- The largest potential at v. -/
def F (v : V) : ℤ := max (max (max (max (max (max (max (max (max (max (max (max (max (pot v 0) (pot v 1)) (pot v 2)) (pot v 3)) (pot v 4)) (pot v 5)) (pot v 6)) (pot v 7)) (pot v 8)) (pot v 9)) (pot v 10)) (pot v 11)) (pot v 12)) (pot v 13)

theorem le_F0 (v : V) : pot v 0 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_refl _)))))))))))))
theorem le_F1 (v : V) : pot v 1 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_right _ _))))))))))))
theorem le_F2 (v : V) : pot v 2 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_right _ _)))))))))))
theorem le_F3 (v : V) : pot v 3 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_right _ _))))))))))
theorem le_F4 (v : V) : pot v 4 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_right _ _)))))))))
theorem le_F5 (v : V) : pot v 5 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_right _ _))))))))
theorem le_F6 (v : V) : pot v 6 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_right _ _)))))))
theorem le_F7 (v : V) : pot v 7 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_right _ _))))))
theorem le_F8 (v : V) : pot v 8 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_right _ _)))))
theorem le_F9 (v : V) : pot v 9 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_right _ _))))
theorem le_F10 (v : V) : pot v 10 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_right _ _)))
theorem le_F11 (v : V) : pot v 11 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_right _ _))
theorem le_F12 (v : V) : pot v 12 ≤ F v := le_max_of_le_left (le_max_right _ _)
theorem le_F13 (v : V) : pot v 13 ≤ F v := le_max_right _ _

theorem le_F (v : V) (i : Fin 14) : pot v i ≤ F v := by
  fin_cases i
  exacts [le_F0 v, le_F1 v, le_F2 v, le_F3 v, le_F4 v, le_F5 v, le_F6 v, le_F7 v, le_F8 v, le_F9 v, le_F10 v, le_F11 v, le_F12 v, le_F13 v]

theorem F_le (v : V) (t : ℤ) (h0 : pot v 0 ≤ t) (h1 : pot v 1 ≤ t) (h2 : pot v 2 ≤ t) (h3 : pot v 3 ≤ t) (h4 : pot v 4 ≤ t) (h5 : pot v 5 ≤ t) (h6 : pot v 6 ≤ t) (h7 : pot v 7 ≤ t) (h8 : pot v 8 ≤ t) (h9 : pot v 9 ≤ t) (h10 : pot v 10 ≤ t) (h11 : pot v 11 ≤ t) (h12 : pot v 12 ≤ t) (h13 : pot v 13 ≤ t) : F v ≤ t :=
  max_le (max_le (max_le (max_le (max_le (max_le (max_le (max_le (max_le (max_le (max_le (max_le (max_le (h0) h1) h2) h3) h4) h5) h6) h7) h8) h9) h10) h11) h12) h13

theorem F_le_all (v : V) (t : ℤ) (h : ∀ i, pot v i ≤ t) : F v ≤ t :=
  F_le v t (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7) (h 8) (h 9) (h 10) (h 11) (h 12) (h 13)

theorem max_ex {v : V} {a b : ℤ} (ha : ∃ i, a = pot v i) (hb : ∃ i, b = pot v i) :
    ∃ i, max a b = pot v i := by
  rcases max_choice a b with h | h <;> rw [h] <;> assumption

theorem exists_F (v : V) : ∃ i, F v = pot v i :=
  max_ex (max_ex (max_ex (max_ex (max_ex (max_ex (max_ex (max_ex (max_ex (max_ex (max_ex (max_ex (max_ex (⟨0, rfl⟩) ⟨1, rfl⟩) ⟨2, rfl⟩) ⟨3, rfl⟩) ⟨4, rfl⟩) ⟨5, rfl⟩) ⟨6, rfl⟩) ⟨7, rfl⟩) ⟨8, rfl⟩) ⟨9, rfl⟩) ⟨10, rfl⟩) ⟨11, rfl⟩) ⟨12, rfl⟩) ⟨13, rfl⟩

/-- The level of class s beyond which the far argument runs (the near box of class s covers the rest). -/
def R0N (s : Fin 17) : ℕ := tgetN 27418825004802259735366260 5 s.val

def R0c (s : Fin 17) : ℤ := (R0N s : ℤ)

/-- The pairs (class s, potential t) and the classes whose rule, far, side and near checks are made;
here all of them. -/
def repB (s : Fin 17) (t : Fin 14) : Bool := decide (tgetN 441711766194596082395824375185729628956870974218904739530401550323154943 1 (s.val * 14 + t.val) = 1)

def repC (s : Fin 17) : Bool := decide (tgetN 131071 1 s.val = 1)

/-- The change of the potential j along the edge e. -/
def dl (e : Fin 17 × Fin 17 × ℤ × ℤ) (j : Fin 14) : ℤ := Ac j * e.2.2.1 + Bc j * e.2.2.2 + Cc e.2.1 j - Cc e.1 j

/-- Along an edge e the potential j changes by dl e j. -/
theorem shift (x y : ℤ) (e : Fin 17 × Fin 17 × ℤ × ℤ) (j : Fin 14) :
    pot (x + e.2.2.1, y + e.2.2.2, e.2.1) j = pot (x, y, e.1) j + dl e j := by
  simp only [pot, dl]
  ring

theorem pair_of {a f b : ℤ} (hl : a ≤ f) (hf : f = b) : a ≤ b + 0 := by omega

theorem bound_of {r f b : ℤ} (hr : r < f) (hf : f = b) : r + 1 ≤ b := by omega

theorem not_pair2 {a b : ℤ} (h : ¬ a ≤ b + (-2)) : b ≤ a + 1 := by omega

/-- Three facts pot a_k ≤ pot b_k + t_k and a bound r ≤ pot i0 at (x, y, s), with multipliers
whose x and y parts cancel and whose constants add up to a positive number, cannot hold together. -/
theorem farkas (x y : ℤ) (s : Fin 17) (a1 b1 a2 b2 a3 b3 i0 : Fin 14) (t1 t2 t3 r l1 l2 l3 l0 : ℤ)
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
def nb (t : Fin 14) (k : Fin 4) : Fin 14 :=
  ⟨(tget 21995790118890912569379303040050069860763082900557669276255219876109 4 0 (t.val * 4 + k.val)).toNat % 14, Nat.mod_lt _ (by norm_num)⟩

/-- The slot k of t holds another potential. -/
def real (t : Fin 14) (k : Fin 4) : Bool := decide (nb t k ≠ t)

/-- The potential t is a facet: a slot on each side cannot both come within 1 of t beyond R0c. -/
def facetB (t : Fin 14) : Bool := decide (tget 15867 1 0 t.val = 1)

/-- The potential j is neither t nor in a slot of t. -/
def nonadj (t j : Fin 14) : Bool :=
  decide (j ≠ t) && decide (j ≠ nb t 0) && decide (j ≠ nb t 1) && decide (j ≠ nb t 2) && decide (j ≠ nb t 3)

/-- Certificates of the far facts, the same for every class: for maximal potential t and a potential
j that is not a neighbor of t, the fields k1, k2, m1, m2, m0, mj of entry t * 14 + j give the facts
pot k1 ≤ pot t, pot k2 ≤ pot t, R0c s + 1 ≤ pot t and pot t ≤ pot j + 1 with multipliers m1, m2, m0, mj. -/
def fd (t j : Fin 14) (f : ℕ) : ℤ := tget 604366744233595572729060691294217608688451171889396794170679227740990993047067557535527466244367069665003604183774403364056054199328585290844050217961537497874390598164220419066484216749570318470288718388983791076735571461555917001041856165288047156892712139619065236533067514455672117328433543060136750838196170223003986684739672737069637321999376597319771404383279351832494206987860317787915403523276231737667108527003368762656669214179832392145659184580493641804175666604945500282850846972535646630070502263856250727119821753619981966479091380730354109006801746686233606957824304461225009972199802005563266786797919908565215897079663956293166626068436317243740521704929774193947143451795750688464782274388340147826317271732237931481573304603364215179843248318437833154667974535270205902154112103595206817337046763539576032859194116279890434134006231893179028822836925291142309231178632539604038258080871921507821981357553361847387091571440499945848437970633607716337853118100029875380505731589116960329103276225147641822670506319380870680764692491569173648427532408942375569056381394472326191568146553081663831946103344250071720170846538154359789028411818335148543707967951368288247742643797445990805410567434048993088048066273312434368566734253525809163965869999963236447985969727418681923701020547750760560773545180551155302292994902336360576830907482388905994293781784505238357996543479358061706547279455474067162005040576666206099635365137327330108612765487852338325109946410470113457047325482543005598186239328968286724665765847770092226235039209379478909687460434980343779948029207950926609216879995035337335872273936154007252509853535872134578910701761663172397269936987918614804653104270711458625906690774694401780623055460062145232048503532412415942818272045620851790786160020265772995781080411975711417389950978931976166163557645554559029008438517864481497925769136993267774396534123176163102897241571242668788959515471783578904568078497297727759890805620900845604955237617317116015719185935531255190797071940521212282707887885657440010020195288360812485569371790744728896137140265209305662716678181571791003920788866683624772704872303601525728365594643980269298165564907533238521752145427794299665835076167714208926334626615635850958528021663129544992738141472979496263983738337739236427925134844668134552758180034436899954068010029599109814293170509118881225363037975442779485917043808464213907038863473394495752610710135231452609076538476483867399064812585492544 7 64 ((t.val * 14 + j.val) * 6 + f)

def fk1 (t j : Fin 14) : Fin 14 := ⟨(fd t j 0).toNat % 14, Nat.mod_lt _ (by norm_num)⟩

def fk2 (t j : Fin 14) : Fin 14 := ⟨(fd t j 1).toNat % 14, Nat.mod_lt _ (by norm_num)⟩

/-- The x and y parts of the far certificate of (t, j) cancel. -/
def farXY (t j : Fin 14) : Bool :=
  decide (0 ≤ fd t j 2 ∧ 0 ≤ fd t j 3 ∧ 0 ≤ fd t j 5 ∧ 0 ≤ fd t j 4 ∧
    fd t j 2 * (Ac (fk1 t j) - Ac t) + fd t j 3 * (Ac (fk2 t j) - Ac t) + fd t j 5 * (Ac t - Ac j) -
      fd t j 4 * Ac t = 0 ∧
    fd t j 2 * (Bc (fk1 t j) - Bc t) + fd t j 3 * (Bc (fk2 t j) - Bc t) + fd t j 5 * (Bc t - Bc j) -
      fd t j 4 * Bc t = 0)

/-- The constants of the far certificate of (t, j) at class s add up to a positive number. -/
def farC (s : Fin 17) (t j : Fin 14) : Bool :=
  decide (0 < fd t j 2 * (Cc s (fk1 t j) - Cc s t - 0) + fd t j 3 * (Cc s (fk2 t j) - Cc s t - 0) +
    fd t j 5 * (Cc s t - Cc s j - 1) + fd t j 4 * (R0c s + 1 - Cc s t))

/-- The far certificates of the maximal potential t are valid. -/
def farsOK (t : Fin 14) : Bool :=
  (List.finRange 14).all fun j => !nonadj t j || (farXY t j && (List.finRange 17).all fun s => !repB s t || farC s t j)

/-- Beyond F = R0c s, a potential that is not a neighbor of a maximal potential t has slack at least 2. -/
theorem far (s : Fin 17) (t j : Fin 14) (hxy : farXY t j = true) (hc0 : farC s t j = true) (x y : ℤ)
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
def sd (t : Fin 14) (i f : ℕ) : ℤ := tget 27302482936694811924843156685183836644143066841091389808613028110648514043896640617258001724412239501737290857987871393043976861235807834400913770826014261709910731944275259093444976500084178110558496467881764859653609496170770361350414282997688315439463404156373810647058801045711731586238982859538089554131899386586256805783406929695180594911325350933543195263720458428285439899953266322546043171243748179831035077669305835398675044363784314837112481003145125795054801308675225194009393707898488307734560 6 32 ((t.val * 4 + i) * 5 + f)

def sk (t : Fin 14) (i : ℕ) : Fin 14 := ⟨(sd t i 0).toNat % 14, Nat.mod_lt _ (by norm_num)⟩

def sideXY (t : Fin 14) (kl kr : Fin 4) (i : ℕ) : Bool :=
  decide (0 ≤ sd t i 1 ∧ 0 ≤ sd t i 2 ∧ 0 ≤ sd t i 3 ∧ 0 ≤ sd t i 4 ∧
    sd t i 1 * (Ac (sk t i) - Ac t) + sd t i 2 * (Ac t - Ac (nb t kl)) + sd t i 3 * (Ac t - Ac (nb t kr)) -
      sd t i 4 * Ac t = 0 ∧
    sd t i 1 * (Bc (sk t i) - Bc t) + sd t i 2 * (Bc t - Bc (nb t kl)) + sd t i 3 * (Bc t - Bc (nb t kr)) -
      sd t i 4 * Bc t = 0)

def sideC (s : Fin 17) (t : Fin 14) (kl kr : Fin 4) (i : ℕ) : Bool :=
  decide (0 < sd t i 1 * (Cc s (sk t i) - Cc s t - 0) + sd t i 2 * (Cc s t - Cc s (nb t kl) - 1) +
    sd t i 3 * (Cc s t - Cc s (nb t kr) - 1) + sd t i 4 * (R0c s + 1 - Cc s t))

def sideOK (t : Fin 14) (kl kr : Fin 4) (i : ℕ) : Bool :=
  !(real t kl && real t kr) || (sideXY t kl kr i && (List.finRange 17).all fun s => !repB s t || sideC s t kl kr i)

/-- All side certificates are valid. -/
def sidesOK : Bool :=
  (List.finRange 14).all fun t =>
    !facetB t || (sideOK t 0 2 0 && sideOK t 0 3 1 && sideOK t 1 2 2 && sideOK t 1 3 3)

/-- Beyond F = R0c s, a facet t has no slot on each side within 1 of it. -/
theorem side (s : Fin 17) (t : Fin 14) (kl kr : Fin 4) (i : ℕ) (hxy : sideXY t kl kr i = true)
    (hc0 : sideC s t kl kr i = true) (x y : ℤ) (hL : pot (x, y, s) t ≤ pot (x, y, s) (nb t kl) + 1)
    (hR : pot (x, y, s) t ≤ pot (x, y, s) (nb t kr) + 1) (h : F (x, y, s) = pot (x, y, s) t)
    (hF : R0c s < F (x, y, s)) : False := by
  have q := of_decide_eq_true hxy
  exact farkas x y s (sk t i) t t (nb t kl) t (nb t kr) t 0 1 1 (R0c s + 1) (sd t i 1) (sd t i 2) (sd t i 3)
    (sd t i 4) ⟨q.1, q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2.1, q.2.2.2.2.2, of_decide_eq_true hc0⟩
    (pair_of (le_F _ _) h) hL hR (bound_of hF h)

/-- The edges of E by position p: source and target class, cell offset, and the potential changes dl
(entry p * 14 + j). -/
def srcv (p : ℕ) : ℕ := tgetN 1301537234514663929834328890489673952795139844041385725875691263704825124587491587392571024764204507959082755830054912 5 p

def tgtv (p : ℕ) : ℕ := tgetN 1209781744712775567486602596712199502952664673004694193093427857809052742712893361938101731628329886811003244384786593 5 p

def tgtF (p : ℕ) : Fin 17 := ⟨tgtv p % 17, Nat.mod_lt _ (by norm_num)⟩

def dxv (p : ℕ) : ℤ := tget 4449972991380479199225520487587433869162331689106394247855206192154174599764021588438696888199 4 8 p

def dyv (p : ℕ) : ℤ := tget 4447935924442859250528810979393911214412065967502499187617516243991163990349532968212849260664 4 8 p

/-- dlv p j + 8, as a natural number (the rule checks compare naturals). -/
def dlvN (p : ℕ) (j : Fin 14) : ℕ := tgetN 4722087089306230003871928463796262452412898002376177190830840883372917562135629137921207429184682028044936870484205440404256412159950591200804246740171544827813299622355499866130147679830598864426737756582641317158974441059361796853251988647433207504272586731411430059507561880680293355491529476078625686790603574008989286689864643321231468237709448249098143748564548768590795677276700559550880640866276032678280967134558736074106435576711517357070985865580203236935111075281487135194310807050635671630199218480563146471674538082010450907162368882166284432188086350903167778416422669897441513120298951750083672059996628049811442548888204782059571922797110884958355575687493420292692558671548511002832250133660792578703128652679601204046627499472292712668697815959449948613541255422566364006195611132994135880588703294015705773274647264940998647635396416471447010814136220829680185430489999815561317176952472827857154210000656504345206980980455100546044796598304138175435757438830773284157619942408692885549321028903226071858308138400575189641046629430954006859893553027099236873249134183055950028543878237787295391706539054802857694551660852696078634716865716657016782446245857216092794072381394839317993892574536808906700412315925084189736741026700743638252940236156979584399802295185818682194036784324691445188761 4 (p * 14 + j.val)

def dlv (p : ℕ) (j : Fin 14) : ℤ := (dlvN p j : ℤ) - 8

/-- The edge tables agree with the edges of a list l from position p on, every edge moves, and every
potential changes by at most one along every edge. -/
def dlOKl : List (Fin 17 × Fin 17 × ℤ × ℤ) → ℕ → Bool
  | [], _ => true
  | e :: l, p => decide (srcv p = e.1.val ∧ tgtv p = e.2.1.val ∧ dxv p = e.2.2.1 ∧ dyv p = e.2.2.2 ∧
        (e.2.2.1 ≠ 0 ∨ e.2.2.2 ≠ 0 ∨ e.1 ≠ e.2.1)) &&
      ((List.finRange 14).all fun j => decide (dlv p j = dl e j ∧ dl e j ≤ 1 ∧ -dl e j ≤ 1)) && dlOKl l (p + 1)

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
def padOK (t : Fin 14) (c0 c1 c2 c3 : ℕ) : Bool :=
  (real t 0 || decide (c0 = 0)) && (real t 1 || decide (c1 = 0)) && (real t 2 || decide (c2 = 0)) &&
    (real t 3 || decide (c3 = 0))

def closeL (t : Fin 14) (c0 c1 : ℕ) : Bool := (real t 0 && decide (c0 ≤ 1)) || (real t 1 && decide (c1 ≤ 1))

def closeR (t : Fin 14) (c2 c3 : ℕ) : Bool := (real t 2 && decide (c2 ≤ 1)) || (real t 3 && decide (c3 ≤ 1))

def adm (t : Fin 14) (c0 c1 c2 c3 : ℕ) : Bool :=
  padOK t c0 c1 c2 c3 && (!facetB t || !closeL t c0 c1 || !closeR t c2 c3)

/-- Descent rules beyond F = R0c s, one word of 29 bits per class s, potential t and admissible
pattern (c0, c1, c2, c3), at position POFF t + (the rank of the pattern among the admissible patterns
of t): kind 0 names an edge by its position in E; kind 1 is a Farkas certificate: multipliers m1, m2,
m3 of the slot facts of slots k1, k2, k3 (slack ≥ c for a multiplier ≥ 0, slack ≤ c for a negative
multiplier, where c ≤ 1) and l0 ≥ 0 of the bound R0c s + 1 ≤ pot t, whose x and y parts cancel and
whose constants add up to a positive number; kind 2 is a line of slot k1 without lattice points
(modulus l0). Fields from bit 0: kind (2 bits), edge position (7), k1, k2, k3 (2 each), m1, m2, m3
(4 each, stored as value + 8), l0 (2). -/
def ruleT : ℕ := 483920893777743910791429999591714476386693932799472426614017659955373517314057143946438915060002550559505859620060105742497107111169456838161580643895841892148315509023543203049269495869426408433156644302466725826130691650962855418736249281231736755631651998601475171277193618503527294749578876930878544218964932042356689959411112370598498984951384948753973911089498750212749138959878708506467606171224843939819158552010321277327909879890026433894047515774074345923152013825809551094740657455507044992051091091281192244185789944578629815258893117466002808436712554455827313934578669359873702709130348745395983639033324766413726019083328004295529851332070204943242189515126113889358472069722789429241056923830777588300330360194985529990416091377179326573592218268675358992783847033025451938426703946340098716223273985710280314700227991554317803658579987181154539971691923476035326453637895213960564666130034376091964935394695646052792061650696997797438064456486308240973919439152677883536204149460190012913542908923301739277949628270782522376820124820427400657752961301119394163496885709602190556159028176776849786253457635541341779555019912548093250930378021742414903710207554390933795365607843989040022759952142289283108923724173621528849515543134896231082983043204167975146073297132622985995362341569882647562963054716524827582895771890928422426681176363970693297819108896985037415813207612181142742377919003712201155394147516497451696093465883116987763754830768061926365954636799780379043144875323097726526753157352654061439572870277342881446641057504140296357844217415227647754392486141104419819980148192743566359910545557845446999979382984556054395240671986201036083233312939814357238971028635941148906544504583766118245579420641032436894878265271265567333860200556452023218872074027366787669424473412558836275807599985222671833649335392617204230549832485817889929662111752176110909181133817064341473164773404437767077911161024900788682375939031097040955597831018040598408662072119062422917556971171610361254952099688125812659861385481114063414062755583166303785951353998304641511479859951448066836101996307137644504807008465233317595283608472311391829004816663009152381211176463851149340702476191469209384410810456293958708018667432457484962619108588115701867897352852744719840016433366457239379030286776247453694091574964362491947037181248095623057862991018125929295549771256732251718823872974066195895062433391218280099253113848690220069629635947404543412715700525093221339100473603934052972137199416346100549231950521811688807791346670194611201999059213077123069914638189672882289561829260493470469508689601708373107853121730090008115045895647354303962854527867236321577977009340173990115007928410875221108310399280057997401320609156709610349644162547164546217114967405933418435196405728202425622149521166134772115472705387086992256322650774735340924519644654205196058525728123506939371277059782640447608930276203557199811065806297055549566329024156429967627754159561560577938214263436548623675883915473732004148151196793683986444997366812698832233861774658663253917450231380613141922379411235986029619549055473205950572154481542044464609487867073662355124442297469224105989453950647752967900886796848282091550881912855948063583555657867210400679967107996163799934374271247344129543451649747468919551439572386404211784151957991854537209084572366024695154253369639649021344376461281947591380912396507282555211340099989006280820586381171059386401654655627600370514007459161515549778940626773339613051400819464166155328763971867884299151256231659581498572900648121365934881603357399210818699387883387739007136784539831921286296230763526173262726023
def ruleV : ℕ := 12902705138477758010152557739423857002149007929420077287919347535617008753930456478958235864156625148414079375810946740345812951702819991395125103756588989625469859436806453240097370447692343751952567683911213298483194765802827887349086415010787392010283459659362047048254196856437885858412914171795491775049317491236553996174954149089040351114299710469439770595019744664238180464905693245888326988416682339398840702117239896494966226417898618234647057083352766361036863362278828720459185481330115890158429285301616213605706780028282153528961328053924057360579073028045475406854707615543818442475379242503174304976507982287300843828972140722507027574138862894901701396411168342990007845803878755105121415582764909863833583314572148736

def rword (s : Fin 17) (t : Fin 14) (c0 c1 c2 c3 : ℕ) : ℕ :=
  tgetN ruleV 29 (tgetN ruleT 7 (Nat.add (Nat.mul s.val 102) (Nat.add (tgetN 241953143843118057002755162752 7 t.val) (tgetN 440053729324801121915659636619497276498480864851867196006500585773734154092561082369939472277433178217048682242933625005426529798146174968885227270250656806843212587423879589718566734508096112119579214217676293807856881485514893512001174784136438013388240204156929572426964780076477294047828755089195642036116063455620620240419610221044434182193609677439161017957107895759420154894892786747882886663693520088325163663933785450311563819136248522031222870551842084184906729056715941893702522980968806673926167477279921977544994781182676772179856608342263239269142018828830065116752892977175676852585581465032454763791635172087871405413924431836520573476983270447833457931436602164504907669673444523481384628583466176455788001525725723429118888963315384285258389909945692329504133875956244960593015728607498009348322709432557942383004413056283159325000996973899507370312653783491771248999322996833641020445202780328308052113137789276376106450566991902760722936762770720594362588809518557779640820572067952877061947320337712016069456754219147592578104884475495046418426066906363380417756810200738223277821271691273287194051270538221508970823949282197437488133597148958330659399412475980703903193297111085670815064269992547304822569585685880453037862261080632352085800926966651893860006990972977152 4
    (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul t.val 81) c0) (Nat.mul 3 c1)) (Nat.mul 9 c2)) (Nat.mul 27 c3))))))

/-- The field of B bits from bit o of the word w. -/
def fld (w o B : ℕ) : ℕ := Nat.mod (Nat.shiftRight w o) (Nat.pow 2 B)

def rk (s : Fin 17) (t : Fin 14) (c0 c1 c2 c3 : ℕ) : ℕ := fld (rword s t c0 c1 c2 c3) 0 2

def re (s : Fin 17) (t : Fin 14) (c0 c1 c2 c3 : ℕ) : ℕ := fld (rword s t c0 c1 c2 c3) 2 7

def rsl (s : Fin 17) (t : Fin 14) (c0 c1 c2 c3 : ℕ) (i : ℕ) : Fin 4 :=
  ⟨fld (rword s t c0 c1 c2 c3) (Nat.add 9 (Nat.mul 2 i)) 2 % 4, Nat.mod_lt _ (by norm_num)⟩

def rm (s : Fin 17) (t : Fin 14) (c0 c1 c2 c3 : ℕ) (i : ℕ) : ℤ := Int.subNatNat (fld (rword s t c0 c1 c2 c3) (Nat.add 15 (Nat.mul 4 i)) 4) 8

def rl0 (s : Fin 17) (t : Fin 14) (c0 c1 c2 c3 : ℕ) : ℤ := Int.ofNat (fld (rword s t c0 c1 c2 c3) 27 2)

/-- The class of slot k in the pattern (c0, c1, c2, c3). -/
def cv (c0 c1 c2 c3 : ℕ) (k : Fin 4) : ℕ := if k.val = 0 then c0 else if k.val = 1 then c1 else if k.val = 2 then c2 else c3

/-- The slack of the slot k below t in x and y, and its constant: pot t - pot (nb t k) at (x, y, s)
is dA t k * x + dB t k * y + dC s t k. -/
def dA (t : Fin 14) (k : Fin 4) : ℤ := Ac t - Ac (nb t k)

def dB (t : Fin 14) (k : Fin 4) : ℤ := Bc t - Bc (nb t k)

def dC (s : Fin 17) (t : Fin 14) (k : Fin 4) : ℤ := Cc s t - Cc s (nb t k)

/-- Kind 0: the edge at position re descends from class s for this pattern. -/
def ok0 (s : Fin 17) (t : Fin 14) (c0 c1 c2 c3 : ℕ) : Bool :=
  Nat.blt (re s t c0 c1 c2 c3) 78 && Nat.beq (srcv (re s t c0 c1 c2 c3)) s.val && Nat.ble (Nat.add (dlvN (re s t c0 c1 c2 c3) t) 1) 8 &&
    Nat.ble (Nat.add (dlvN (re s t c0 c1 c2 c3) (nb t 0)) 1) (Nat.add c0 8) &&
    Nat.ble (Nat.add (dlvN (re s t c0 c1 c2 c3) (nb t 1)) 1) (Nat.add c1 8) &&
    Nat.ble (Nat.add (dlvN (re s t c0 c1 c2 c3) (nb t 2)) 1) (Nat.add c2 8) &&
    Nat.ble (Nat.add (dlvN (re s t c0 c1 c2 c3) (nb t 3)) 1) (Nat.add c3 8)

/-- Kind 1: the Farkas certificate over the slot facts and the bound is valid. -/
def ok1 (s : Fin 17) (t : Fin 14) (c0 c1 c2 c3 : ℕ) : Bool :=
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
def ok2 (s : Fin 17) (t : Fin 14) (c0 c1 c2 c3 : ℕ) : Bool :=
  decide (cv c0 c1 c2 c3 (rsl s t c0 c1 c2 c3 0) ≤ 1 ∧ rl0 s t c0 c1 c2 c3 ∣ dA t (rsl s t c0 c1 c2 c3 0) ∧ rl0 s t c0 c1 c2 c3 ∣ dB t (rsl s t c0 c1 c2 c3 0) ∧
    ¬ rl0 s t c0 c1 c2 c3 ∣ (cv c0 c1 c2 c3 (rsl s t c0 c1 c2 c3 0) : ℤ) - dC s t (rsl s t c0 c1 c2 c3 0))

def ruleOK (s : Fin 17) (t : Fin 14) (c0 c1 c2 c3 : ℕ) : Bool :=
  if rk s t c0 c1 c2 c3 = 0 then ok0 s t c0 c1 c2 c3 else if rk s t c0 c1 c2 c3 = 1 then ok1 s t c0 c1 c2 c3 else if rk s t c0 c1 c2 c3 = 2 then ok2 s t c0 c1 c2 c3 else false

/-- Every pattern of slack classes that can occur at the maximal potential t has a valid rule. -/
def rulesOK (t : Fin 14) : Bool :=
  (List.range 3).all fun c0 => (List.range 3).all fun c1 => (List.range 3).all fun c2 => (List.range 3).all fun c3 =>
    !adm t c0 c1 c2 c3 || (List.finRange 17).all fun s => !repB s t || ruleOK s t c0 c1 c2 c3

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

def farsOK12_dec : PLift (farsOK 12 = true) := ⟨by
  decide +kernel⟩

def farsOK13_dec : PLift (farsOK 13 = true) := ⟨by
  decide +kernel⟩

theorem farsOK_all (k : Fin 14) : farsOK k = true := by
  fin_cases k
  exacts [farsOK0_dec.down, farsOK1_dec.down, farsOK2_dec.down, farsOK3_dec.down, farsOK4_dec.down, farsOK5_dec.down, farsOK6_dec.down, farsOK7_dec.down, farsOK8_dec.down, farsOK9_dec.down, farsOK10_dec.down, farsOK11_dec.down, farsOK12_dec.down, farsOK13_dec.down]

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

def rulesOK12_dec : PLift (rulesOK 12 = true) := ⟨by
  decide +kernel⟩

def rulesOK13_dec : PLift (rulesOK 13 = true) := ⟨by
  decide +kernel⟩

theorem rulesOK_all (k : Fin 14) : rulesOK k = true := by
  fin_cases k
  exacts [rulesOK0_dec.down, rulesOK1_dec.down, rulesOK2_dec.down, rulesOK3_dec.down, rulesOK4_dec.down, rulesOK5_dec.down, rulesOK6_dec.down, rulesOK7_dec.down, rulesOK8_dec.down, rulesOK9_dec.down, rulesOK10_dec.down, rulesOK11_dec.down, rulesOK12_dec.down, rulesOK13_dec.down]

theorem far_ok (s : Fin 17) (t j : Fin 14) (hrep : repB s t = true) (hjt : j ≠ t) (hjn : ∀ k, j ≠ nb t k) :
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

theorem side_ok (s : Fin 17) (t : Fin 14) (kl kr : Fin 4) (i : ℕ) (hrep : repB s t = true) (hsp : facetB t = true)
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

theorem rule_ok (s : Fin 17) (t : Fin 14) (c0 c1 c2 c3 : ℕ) (hrep : repB s t = true) (h0 : c0 < 3) (h1 : c1 < 3) (h2 : c2 < 3) (h3 : c3 < 3)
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

theorem dlOKl_spec : ∀ (l : List (Fin 17 × Fin 17 × ℤ × ℤ)) (p : ℕ), dlOKl l p = true →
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

theorem E_len : E.length = 78 := by
  decide +kernel

/-- The edge at position p of E, read from the tables. -/
theorem edge_of (p : ℕ) (hp : p < 78) : ∃ e ∈ E, e.1.val = srcv p ∧ e.2.1.val = tgtv p ∧
    e.2.2.1 = dxv p ∧ e.2.2.2 = dyv p ∧ ∀ j, dlv p j = dl e j := by
  have hp' : p < E.length := E_len ▸ hp
  obtain ⟨⟨h1, h2, h3, h4, -⟩, h5⟩ := dlOKl_spec E 0 tables_ok.2 p hp'
  simp only [Nat.zero_add] at h1 h2 h3 h4 h5
  exact ⟨E[p], List.getElem_mem hp', h1.symm, h2.symm, h3.symm, h4.symm, fun j => (h5 j).1⟩

theorem E_step : ∀ e ∈ E, ∀ j : Fin 14, dl e j ≤ 1 ∧ -dl e j ≤ 1 := by
  intro e he j
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
  exact ((dlOKl_spec E 0 tables_ok.2 i hi).2 j).2

theorem E_move : ∀ e ∈ E, e.2.2.1 ≠ 0 ∨ e.2.2.2 ≠ 0 ∨ e.1 ≠ e.2.1 := by
  intro e he
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
  exact (dlOKl_spec E 0 tables_ok.2 i hi).1.2.2.2.2

theorem adj_of_mem (e : Fin 17 × Fin 17 × ℤ × ℤ) (he : e ∈ E) (x y : ℤ) :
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
theorem farkas_slot (x y : ℤ) (s : Fin 17) (t : Fin 14) (k1 k2 k3 : Fin 4) (c1 c2 c3 m1 m2 m3 l0 : ℤ)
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
theorem far_step (s : Fin 17) (t : Fin 14) (x y : ℤ) (h : F (x, y, s) = pot (x, y, s) t)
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

theorem far_step' (v : V) (t : Fin 14) (h : F v = pot v t) (hF : R0c v.2.2 < F v) (hrep : repB v.2.2 t = true) :
    ∃ w, G.Adj v w ∧ F w + 1 = F v := by
  obtain ⟨x, y, s⟩ := v
  exact far_step s t x y h hF hrep

def rep_all_dec : PLift ((∀ s t, repB s t = true) ∧ ∀ s, repC s = true) := ⟨by
  decide +kernel⟩

theorem rep_all : (∀ s t, repB s t = true) ∧ ∀ s, repC s = true := rep_all_dec.down

theorem far_desc (v : V) (hF : R0c v.2.2 < F v) : ∃ w, G.Adj v w ∧ F w + 1 = F v := by
  obtain ⟨x, y, s⟩ := v
  obtain ⟨t, ht⟩ := exists_F (x, y, s)
  exact far_step s t x y ht hF (rep_all.1 s t)

/-- Three bounds pot a_k ≤ t and one linear fact px x + py y + q ≤ 0 at (x, y, s), with
multipliers whose x and y parts cancel and whose constants add up to a positive number, cannot
hold together. -/
theorem farkas_ub (x y : ℤ) (s : Fin 17) (a1 a2 a3 : Fin 14) (t l1 l2 l3 px py q lq : ℤ)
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
def BXn (s : Fin 17) : ℕ := tgetN 1612904987547941 3 s.val

def BYn (s : Fin 17) : ℕ := tgetN 1894370300545389 3 s.val

theorem nb_c0 : ∀ s : Fin 17, 0 < 2 * (Cc s 1 - (R0c s)) + 3 * (Cc s 13 - (R0c s)) + 0 * (Cc s 0 - (R0c s)) + 19 * ((BXn s : ℤ) + 1) := by
  decide +kernel

theorem sb_c0 : ∀ s : Fin 17, 0 < 2 * (Cc s 4 - (3)) + 5 * (Cc s 13 - (3)) + 0 * (Cc s 0 - (3)) + 19 * (2) := by
  decide +kernel

theorem nb_c1 : ∀ s : Fin 17, 0 < 2 * (Cc s 6 - (R0c s)) + 2 * (Cc s 7 - (R0c s)) + 0 * (Cc s 0 - (R0c s)) + 16 * ((BXn s : ℤ) + 1) := by
  decide +kernel

theorem sb_c1 : ∀ s : Fin 17, 0 < 5 * (Cc s 6 - (3)) + 2 * (Cc s 11 - (3)) + 0 * (Cc s 0 - (3)) + 19 * (2) := by
  decide +kernel

theorem nb_c2 : ∀ s : Fin 17, 0 < 2 * (Cc s 4 - (R0c s)) + 2 * (Cc s 5 - (R0c s)) + 0 * (Cc s 0 - (R0c s)) + 16 * ((BYn s : ℤ) + 1) := by
  decide +kernel

theorem sb_c2 : ∀ s : Fin 17, 0 < 4 * (Cc s 4 - (3)) + 2 * (Cc s 9 - (3)) + 0 * (Cc s 0 - (3)) + 12 * (2) := by
  decide +kernel

theorem nb_c3 : ∀ s : Fin 17, 0 < 2 * (Cc s 11 - (R0c s)) + 2 * (Cc s 12 - (R0c s)) + 0 * (Cc s 0 - (R0c s)) + 16 * ((BYn s : ℤ) + 1) := by
  decide +kernel

theorem sb_c3 : ∀ s : Fin 17, 0 < 3 * (Cc s 11 - (3)) + 2 * (Cc s 13 - (3)) + 0 * (Cc s 0 - (3)) + 19 * (2) := by
  decide +kernel

theorem nn_c : ∀ s : Fin 17, 0 < 3 * (Cc s 6 - (-1)) + 3 * (Cc s 13 - (-1)) + 0 * (Cc s 0 - (-1)) + 0 * (0) := by
  decide +kernel

/-- Every vertex of class s with F at most R0c s lies in the near box of class s. -/
theorem near_box (x y : ℤ) (s : Fin 17) (hF : F (x, y, s) ≤ R0c s) :
    -(BXn s : ℤ) ≤ x ∧ x ≤ BXn s ∧ -(BYn s : ℤ) ≤ y ∧ y ≤ BYn s := by
  have u := fun k => (le_F (x, y, s) k).trans hF
  refine ⟨?_, ?_, ?_, ?_⟩ <;> by_contra hc
  · exact farkas_ub x y s 1 13 0 (R0c s) 2 3 0 (1) (0) ((BXn s : ℤ) + 1) 19 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, nb_c0 s⟩ (u _) (u _) (u _) (by omega)
  · exact farkas_ub x y s 6 7 0 (R0c s) 2 2 0 (-1) (0) ((BXn s : ℤ) + 1) 16 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, nb_c1 s⟩ (u _) (u _) (u _) (by omega)
  · exact farkas_ub x y s 4 5 0 (R0c s) 2 2 0 (0) (1) ((BYn s : ℤ) + 1) 16 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, nb_c2 s⟩ (u _) (u _) (u _) (by omega)
  · exact farkas_ub x y s 11 12 0 (R0c s) 2 2 0 (0) (-1) ((BYn s : ℤ) + 1) 16 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, nb_c3 s⟩ (u _) (u _) (u _) (by omega)

/-- Every vertex with F at most 3 lies in the cells |x| ≤ 1, |y| ≤ 1. -/
theorem small_box (x y : ℤ) (s : Fin 17) (hF : F (x, y, s) ≤ 3) :
    -1 ≤ x ∧ x ≤ 1 ∧ -1 ≤ y ∧ y ≤ 1 := by
  have u := fun k => (le_F (x, y, s) k).trans hF
  refine ⟨?_, ?_, ?_, ?_⟩ <;> by_contra hc
  · exact farkas_ub x y s 4 13 0 (3) 2 5 0 (1) (0) (2) 19 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, sb_c0 s⟩ (u _) (u _) (u _) (by omega)
  · exact farkas_ub x y s 6 11 0 (3) 5 2 0 (-1) (0) (2) 19 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, sb_c1 s⟩ (u _) (u _) (u _) (by omega)
  · exact farkas_ub x y s 4 9 0 (3) 4 2 0 (0) (1) (2) 12 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, sb_c2 s⟩ (u _) (u _) (u _) (by omega)
  · exact farkas_ub x y s 11 13 0 (3) 3 2 0 (0) (-1) (2) 19 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, sb_c3 s⟩ (u _) (u _) (u _) (by omega)

theorem F_nonneg (v : V) : 0 ≤ F v := by
  obtain ⟨x, y, s⟩ := v
  by_contra hc
  have u := fun k => (le_F (x, y, s) k).trans (show F (x, y, s) ≤ -1 by omega)
  exact farkas_ub x y s 6 13 0 (-1) 3 3 0 (0) (0) (0) 0 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, nn_c s⟩ (u _) (u _) (u _) (by norm_num)

/-- The vertices near v0 where the graph distance is not the largest potential, with the distance. -/
def O : List (V × ℤ) :=
  [((0, 0, 3), 0),
    ((0, 0, 9), 1)]

/-- The cells (x, y) of the vertices of O. -/
def obox (x y : ℤ) : Bool := decide (0 ≤ x ∧ x ≤ 0 ∧ 0 ≤ y ∧ y ≤ 0)

/-- The distance formula: the value listed in O, and the largest potential off O. -/
def fv (v : V) : ℤ :=
  if obox v.1 v.2.1 then ((O.find? fun o => decide (o.1 = v)).map Prod.snd).getD (F v) else F v

theorem fv_out (x y : ℤ) (s : Fin 17) (h : ¬ obox x y = true) : fv (x, y, s) = F (x, y, s) := by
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

/-- The vertex o of O has F and fv below 3 and fv nonnegative, and fv changes by at most one
along the edges at o. -/
def OokB (o : V × ℤ) : Bool :=
  decide (F o.1 < 3 ∧ 0 ≤ fv o.1 ∧ fv o.1 < 3) && E.all fun e =>
    (!decide (e.1 = o.1.2.2) || decide (fv (o.1.1 + e.2.2.1, o.1.2.1 + e.2.2.2, e.2.1) ≤ fv o.1 + 1 ∧
      fv o.1 ≤ fv (o.1.1 + e.2.2.1, o.1.2.1 + e.2.2.2, e.2.1) + 1)) &&
    (!decide (e.2.1 = o.1.2.2) || decide (fv (o.1.1 - e.2.2.1, o.1.2.1 - e.2.2.2, e.1) ≤ fv o.1 + 1 ∧
      fv o.1 ≤ fv (o.1.1 - e.2.2.1, o.1.2.1 - e.2.2.2, e.1) + 1))

/-- The check of entry k of O, one definition per entry. -/
def Ook (k : ℕ) : Bool := OokB (O.getD k ((0, 0, 0), 0))

def Ook0_dec : PLift (Ook 0 = true) := ⟨by
  decide +kernel⟩

def Ook1_dec : PLift (Ook 1 = true) := ⟨by
  decide +kernel⟩

theorem Ook_all (k : Fin 2) : Ook k = true := by
  fin_cases k
  exacts [Ook0_dec.down, Ook1_dec.down]

theorem O_len : O.length = 2 := by
  decide +kernel

/-- The vertices of O have F and fv below 3 and fv nonnegative, and fv changes by at most one
along the edges at the vertices of O. -/
theorem O_ok : ∀ o ∈ O, F o.1 < 3 ∧ 0 ≤ fv o.1 ∧ fv o.1 < 3 ∧ ∀ e ∈ E,
    (e.1 = o.1.2.2 → fv (o.1.1 + e.2.2.1, o.1.2.1 + e.2.2.2, e.2.1) ≤ fv o.1 + 1 ∧
      fv o.1 ≤ fv (o.1.1 + e.2.2.1, o.1.2.1 + e.2.2.2, e.2.1) + 1) ∧
    (e.2.1 = o.1.2.2 → fv (o.1.1 - e.2.2.1, o.1.2.1 - e.2.2.2, e.1) ≤ fv o.1 + 1 ∧
      fv o.1 ≤ fv (o.1.1 - e.2.2.1, o.1.2.1 - e.2.2.2, e.1) + 1) := by
  intro o ho
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ho
  have h := Ook_all ⟨i, O_len ▸ hi⟩
  change Ook i = true at h
  unfold Ook OokB at h
  rw [List.getD_eq_getElem _ _ hi] at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not,
    List.all_eq_true] at h
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := h
  refine ⟨h1, h2, h3, fun e he => ⟨fun hc => ?_, fun hc => ?_⟩⟩
  · exact (h4 e he).1.resolve_left (not_not.2 hc)
  · exact (h4 e he).2.resolve_left (not_not.2 hc)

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

def R0c_ge_dec : PLift (∀ s, 3 ≤ R0c s) := ⟨by
  decide +kernel⟩

theorem R0c_ge : ∀ s, 3 ≤ R0c s := R0c_ge_dec.down

/-- The near check computes the potentials as differences of natural numbers: at the cell (a, b) of
the near box of class s, pot = potP - potQ. -/
def apN (i : Fin 14) : ℕ := tgetN 21033189376 3 i.val

def amN (i : Fin 14) : ℕ := tgetN 1786706405165 3 i.val

def bpN (i : Fin 14) : ℕ := tgetN 1354579836928 3 i.val

def bmN (i : Fin 14) : ℕ := tgetN 645914 3 i.val

def kpN (s : Fin 17) (i : Fin 14) : ℕ := tgetN 348156965875195582262037671339190528299608031663459279317673698404100210692530426603149038225202812376087372382054751270452318178679121029405682621276126477243460776831755806117486580267392442392654260389029699883025863074610985730728481439656110653051028217753419825936386062104577044667837113831866714195913175532011584655518453493752571776249773174778170358030158370170394424102644838335567950865698112161607407332780649675688 6 (Nat.add (Nat.mul s.val 14) i.val)

def kmN (s : Fin 17) (i : Fin 14) : ℕ := tgetN 17588536355564470860171519478732872793882561446365294325802335091929010585350131978112561315114189199577186347152713680131177112113196192122275542727367257779052879342749584109414504532794832537990156932283799933934242455975281376738949024603208587248199186531660659369048848045244309813165191264237290783482928000611255440851115139629024292808673952249165578921640146572823834263422814447748106256367176779968851502071294197760 6 (Nat.add (Nat.mul s.val 14) i.val)

def pqOK : Bool :=
  (List.finRange 14).all fun i => decide ((apN i : ℤ) - amN i = Ac i ∧ (bpN i : ℤ) - bmN i = Bc i) &&
    (List.finRange 17).all fun s => decide ((kpN s i : ℤ) - kmN s i = Cc s i - Ac i * BXn s - Bc i * BYn s)

def pq_ok_dec : PLift (pqOK = true) := ⟨by
  decide +kernel⟩

theorem pq_ok : pqOK = true := pq_ok_dec.down

def potP (s : Fin 17) (a b : ℕ) (i : Fin 14) : ℕ :=
  Nat.add (Nat.add (Nat.mul (apN i) a) (Nat.mul (bpN i) b)) (kpN s i)

def potQ (s : Fin 17) (a b : ℕ) (i : Fin 14) : ℕ :=
  Nat.add (Nat.add (Nat.mul (amN i) a) (Nat.mul (bmN i) b)) (kmN s i)

theorem potPQ_val (s : Fin 17) (a b : ℕ) (i : Fin 14) :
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
def FP (s : Fin 17) (a b : ℕ) : ℕ × ℕ :=
  pmax (pmax (pmax (pmax (pmax (pmax (pmax (pmax (pmax (pmax (pmax (pmax (pmax ((potP s a b 0, potQ s a b 0)) (potP s a b 1, potQ s a b 1)) (potP s a b 2, potQ s a b 2)) (potP s a b 3, potQ s a b 3)) (potP s a b 4, potQ s a b 4)) (potP s a b 5, potQ s a b 5)) (potP s a b 6, potQ s a b 6)) (potP s a b 7, potQ s a b 7)) (potP s a b 8, potQ s a b 8)) (potP s a b 9, potQ s a b 9)) (potP s a b 10, potQ s a b 10)) (potP s a b 11, potQ s a b 11)) (potP s a b 12, potQ s a b 12)) (potP s a b 13, potQ s a b 13)

def FPn (s : Fin 17) (a b p : ℕ) : ℕ × ℕ :=
  pmax (pmax (pmax (pmax (pmax (pmax (pmax (pmax (pmax (pmax (pmax (pmax (pmax ((Nat.add (potP s a b 0) (dlvN p 0), Nat.add (potQ s a b 0) 8)) (Nat.add (potP s a b 1) (dlvN p 1), Nat.add (potQ s a b 1) 8)) (Nat.add (potP s a b 2) (dlvN p 2), Nat.add (potQ s a b 2) 8)) (Nat.add (potP s a b 3) (dlvN p 3), Nat.add (potQ s a b 3) 8)) (Nat.add (potP s a b 4) (dlvN p 4), Nat.add (potQ s a b 4) 8)) (Nat.add (potP s a b 5) (dlvN p 5), Nat.add (potQ s a b 5) 8)) (Nat.add (potP s a b 6) (dlvN p 6), Nat.add (potQ s a b 6) 8)) (Nat.add (potP s a b 7) (dlvN p 7), Nat.add (potQ s a b 7) 8)) (Nat.add (potP s a b 8) (dlvN p 8), Nat.add (potQ s a b 8) 8)) (Nat.add (potP s a b 9) (dlvN p 9), Nat.add (potQ s a b 9) 8)) (Nat.add (potP s a b 10) (dlvN p 10), Nat.add (potQ s a b 10) 8)) (Nat.add (potP s a b 11) (dlvN p 11), Nat.add (potQ s a b 11) 8)) (Nat.add (potP s a b 12) (dlvN p 12), Nat.add (potQ s a b 12) 8)) (Nat.add (potP s a b 13) (dlvN p 13), Nat.add (potQ s a b 13) 8)

theorem FP_val (s : Fin 17) (a b : ℕ) :
    ((FP s a b).1 : ℤ) - (FP s a b).2 = F ((a : ℤ) - BXn s, (b : ℤ) - BYn s, s) := by
  simp only [FP, F, pmax_val, potPQ_val]

theorem FPn_val (s : Fin 17) (a b p : ℕ) (hp : p < 78) (hs : srcv p = s.val) :
    ((FPn s a b p).1 : ℤ) - (FPn s a b p).2 = F ((a : ℤ) - BXn s + dxv p, (b : ℤ) - BYn s + dyv p, tgtF p) := by
  obtain ⟨e, -, h1, h2, h3, h4, h5⟩ := edge_of p hp
  have hs' : e.1 = s := Fin.ext (h1.trans hs)
  have ht' : e.2.1 = tgtF p := Fin.ext (by
    show e.2.1.val = tgtv p % 17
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
def fvN (s : Fin 17) (a b : ℕ) : ℤ :=
  if obox ((a : ℤ) - BXn s) ((b : ℤ) - BYn s) then fv ((a : ℤ) - BXn s, (b : ℤ) - BYn s, s)
  else Int.subNatNat (FP s a b).1 (FP s a b).2

def fvNn (s : Fin 17) (a b p : ℕ) : ℤ :=
  if obox ((a : ℤ) - BXn s + dxv p) ((b : ℤ) - BYn s + dyv p) then
    fv ((a : ℤ) - BXn s + dxv p, (b : ℤ) - BYn s + dyv p, tgtF p)
  else Int.subNatNat (FPn s a b p).1 (FPn s a b p).2

theorem fvN_eq (s : Fin 17) (a b : ℕ) : fvN s a b = fv ((a : ℤ) - BXn s, (b : ℤ) - BYn s, s) := by
  unfold fvN
  split_ifs with h
  · rfl
  · rw [fv_out _ _ _ h, ← FP_val, Int.subNatNat_eq_coe]

theorem fvNn_eq (s : Fin 17) (a b p : ℕ) (hp : p < 78) (hs : srcv p = s.val) :
    fvNn s a b p = fv ((a : ℤ) - BXn s + dxv p, (b : ℤ) - BYn s + dyv p, tgtF p) := by
  unfold fvNn
  split_ifs with h
  · rfl
  · rw [fv_out _ _ _ h, ← FPn_val s a b p hp hs, Int.subNatNat_eq_coe]

/-- For each class s and each cell of its near box with F at most R0c s, other than v0, the position
in E of an edge along which fv decreases. -/
def nearT (s : ℕ) : ℕ :=
  match s with
  | 0 => 69617335722213934218551462425030989281448064982099064618460568647837317799145764544777142454977101894301399481799677386664638673797281911436152838265350101886712501638669570291280486858752
  | 1 => 56505862693318212962397310245004435416127438971211907260983189253617060635056017135553778928191725041581924757819702108128008598957770557284184002963427468392378193516877989985590738362318486241280
  | 2 => 113008802573115761705982676055095784666011104563020608730601431831367614438369614262471971921360700820210483107376742214920359318627961342322882056808021897722979559113265303750148876767850817126400
  | 3 => 1771211650969210050974087450449762152926513348038832043397144755399599710201368807680355176245882933310432684032917877486668204267429666356203277117106585337856
  | 4 => 1313982897875194575449916055869050868994987740644147532789034323770254386036439648094641921898429260105370192410679854125378470056468239705150583852580659376030092684052869591799762631289319981056
  | 5 => 1691524858983431883251523515333999485441577667132151915457283412256695751896997165875095369810106048874415870794743226569875771769079053412077766141494843914048896971174909635286783566758235078656
  | 6 => 38424465614960621795924143972112560062099644333813408269201079993231035174818572429297508535386367130827332504775025570475832658937191291173203520000187783343904776798598966399804508320570205594998688933451354932386988032
  | 7 => 3134769886003168519608587274477028371246305673999867704038391969945507681938810226433246912792546361490183214825649477294827168329015234680179918646839411996884906006513119921303050736247952435462727274389440467978549664557019680627279635096727693703954721723196607068467479698262938786617870079907136906607028338688
  | 8 => 4206659514595707484732016045562702427947200400995702875280070624283082857083746425014311016273333253534050597670213828079213047101459233925966090818097950752768
  | 9 => 4895959881987930306007407369673747476166866284421170632505492572226972715646715634608398981696123552006392924405246788657474370486138880836095759167477758662697017930379655981663293310781119810581820867838947948089039164950816322882810773867173706079527885683872463187346142590822488831894726878260195538016296083738630627347416708284416
  | 10 => 13789758362211941372911337611082137120189776843581300367055292947347210685505352196382929138944244334920030864821140106141291424347812999865135327106908431345974765617785849442670573583392683183550851587720773734917550703328113991380077341117427903748530288269256988192600726417654677504
  | 11 => 1624921663140655302492976559908850435806282887650464144369088468035899197525636423529946009341209385756935872433473741171891722516803018736882330721710428299541435115774618993230822263869518668265507005367465623893354686193417401170198348938732579012960000233254682624
  | 12 => 6119949852484912882509259212092184345208582856783608798103001550014178375905892483335963654920344878952610999492448181364696949125886891852395078605682491346307965947364438107545215837293405421773791745887325261282122405634738642139380313855364582882431828416896353789151031863907451669240104330885878837948778579888647529202112673087488
  | 13 => 774387479380013593834296292387754621447787618174900457257676751576277335067780263875615313653320842750763207330718514819563963876719025317868829564861437780169077026366453068932451167087468549421404059402924132303297596011846714483265241088
  | 14 => 7455211638481621147783911683567105789065458336341365474305412473029149199566922007480874698946067229453849167616698140365146478031013845684216650627516445725309232248471582695679231437147760895614056669743734251606321911989491855012707982684284999417149508290031883159511760541011515732375604511868079363896391415610354553503884601458688
  | 15 => 14623861290900049593082784471428215319877657479243087444608750707721319899918420917670170313108144811128011813286693875171287932546763576598382504634421867302466169403331468967335252645470916515085623536044846085508404224974798568026481042128896
  | 16 => 2954285753196547770361628929131269969606059916408331462192181908964841497336375878269602016956162298783646597305846542150889237729558683736011027417119111260413336795949831460589733735768842527598607630011446265151963753016469592760133271117073485680290653700446994907285725506161571004416
  | _ => 0

def nearE (s : Fin 17) (a b : ℕ) : ℕ := tgetN (nearT s.val) 7 (a * (2 * BYn s + 1) + b)

/-- The near check of class s. -/
def nearOK (s : Fin 17) : Bool :=
  !repC s || (List.range (2 * BXn s + 1)).all fun a => (List.range (2 * BYn s + 1)).all fun b =>
    Nat.blt (Nat.add (R0N s) (FP s a b).2) (FP s a b).1 ||
      (Nat.beq a (BXn s) && Nat.beq b (BYn s) && Nat.beq s.val 3) ||
      (Nat.blt (nearE s a b) 78 && Nat.beq (srcv (nearE s a b)) s.val &&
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

theorem nearOK_all (k : Fin 17) : nearOK k = true := by
  fin_cases k
  exacts [nearOK0_dec.down, nearOK1_dec.down, nearOK2_dec.down, nearOK3_dec.down, nearOK4_dec.down, nearOK5_dec.down, nearOK6_dec.down, nearOK7_dec.down, nearOK8_dec.down, nearOK9_dec.down, nearOK10_dec.down, nearOK11_dec.down, nearOK12_dec.down, nearOK13_dec.down, nearOK14_dec.down, nearOK15_dec.down, nearOK16_dec.down]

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
    have hs0 : s = 3 := Fin.ext h4
    rw [hx0, hy0, hs0]
    rfl
  · rw [fvNn_eq _ _ _ _ hlt hs, fvN_eq, ex, ey] at hfe
    obtain ⟨e, hmem, h1, h2, h3, h4, -⟩ := edge_of _ hlt
    have ha := adj_of_mem e hmem x y
    have hs' : e.1 = s := Fin.ext (h1.trans hs)
    have ht' : e.2.1 = tgtF (nearE s (x + BXn s).toNat (y + BYn s).toNat) := Fin.ext (by
      show e.2.1.val = tgtv (nearE s (x + BXn s).toNat (y + BYn s).toNat) % 17
      rw [← h2, Nat.mod_eq_of_lt e.2.1.isLt])
    rw [hs', ht', h3, h4] at ha
    exact ⟨_, ha, hfe⟩

theorem near_desc (v : V) (hF : F v ≤ R0c v.2.2) (hv : v ≠ v0) : ∃ w, G.Adj v w ∧ fv w + 1 = fv v :=
  near_desc_rep v hF hv (rep_all.2 v.2.2)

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

/-- From n = 3 on, the coordination sequence counts the level set F = n. -/
theorem a_eq_F (n : ℕ) (hn : 3 ≤ n) : a n = Set.ncard {v : V | (F v).toNat = n} := by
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

/-- The cells |x| ≤ 1, |y| ≤ 1 of class s. -/
def boxS (s : Fin 17) : Finset V :=
  (Finset.range 3 ×ˢ Finset.range 3).map
    ⟨fun p => ((p.1 : ℤ) - 1, (p.2 : ℤ) - 1, s), fun a b h => by
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (by omega) (by omega)⟩

theorem boxS_cls (s : Fin 17) (v : V) (h : v ∈ boxS s) : v.2.2 = s := by
  rw [boxS, Finset.mem_map] at h
  obtain ⟨p, -, rfl⟩ := h
  rfl

theorem mem_boxS (v : V) (h : (fv v).toNat ≤ 3) : v ∈ boxS v.2.2 := by
  obtain ⟨x, y, s⟩ := v
  have hb : F (x, y, s) ≤ 3 := by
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
  rw [boxS, Finset.mem_map]
  refine ⟨((x + 1).toNat, (y + 1).toNat), ?_, ?_⟩
  · simp only [Finset.mem_product, Finset.mem_range]
    omega
  · show ((((x + 1).toNat : ℕ) : ℤ) - 1, (((y + 1).toNat : ℕ) : ℤ) - 1, s) = (x, y, s)
    rw [Prod.mk.injEq, Prod.mk.injEq]
    exact ⟨by omega, by omega, rfl⟩

/-- Up to n = 3, a n counts the cells of the boxes where fv = n. -/
theorem a_small (n : ℕ) (hn : n ≤ 3) : a n = ∑ s : Fin 17, ((boxS s).filter fun v => (fv v).toNat = n).card := by
  have hd : ((Finset.univ : Finset (Fin 17)) : Set (Fin 17)).PairwiseDisjoint
      fun s => (boxS s).filter fun v => (fv v).toNat = n := by
    intro s _ t _ hst
    show Disjoint _ _
    rw [Finset.disjoint_left]
    intro v hv hv'
    exact hst ((boxS_cls s v (Finset.mem_filter.1 hv).1).symm.trans (boxS_cls t v (Finset.mem_filter.1 hv').1))
  rw [← Finset.card_biUnion hd]
  unfold a
  rw [← Set.ncard_coe_finset]
  congr 1
  ext v
  rw [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_biUnion, dist_eq v]
  constructor
  · intro h
    exact ⟨v.2.2, Finset.mem_univ _, Finset.mem_filter.2 ⟨mem_boxS v (by omega), h⟩⟩
  · rintro ⟨s, -, hs⟩
    exact (Finset.mem_filter.1 hs).2

/-- The number of vertices of class s at distance n, for n < 3. -/
def smallT (s : Fin 17) (n : ℕ) : ℕ := tgetN 1145730082415264 1 (Nat.add (Nat.mul s.val 3) n)

/-- The kernel's count of the cells of the box of class s by fv. -/
def smallOK (s : Fin 17) : Bool :=
  (List.range 3).all fun n => decide (((boxS s).filter fun v => (fv v).toNat = n).card = smallT s n)

def smallOK0_dec : PLift (smallOK 0 = true) := ⟨by
  decide +kernel⟩

def smallOK1_dec : PLift (smallOK 1 = true) := ⟨by
  decide +kernel⟩

def smallOK2_dec : PLift (smallOK 2 = true) := ⟨by
  decide +kernel⟩

def smallOK3_dec : PLift (smallOK 3 = true) := ⟨by
  decide +kernel⟩

def smallOK4_dec : PLift (smallOK 4 = true) := ⟨by
  decide +kernel⟩

def smallOK5_dec : PLift (smallOK 5 = true) := ⟨by
  decide +kernel⟩

def smallOK6_dec : PLift (smallOK 6 = true) := ⟨by
  decide +kernel⟩

def smallOK7_dec : PLift (smallOK 7 = true) := ⟨by
  decide +kernel⟩

def smallOK8_dec : PLift (smallOK 8 = true) := ⟨by
  decide +kernel⟩

def smallOK9_dec : PLift (smallOK 9 = true) := ⟨by
  decide +kernel⟩

def smallOK10_dec : PLift (smallOK 10 = true) := ⟨by
  decide +kernel⟩

def smallOK11_dec : PLift (smallOK 11 = true) := ⟨by
  decide +kernel⟩

def smallOK12_dec : PLift (smallOK 12 = true) := ⟨by
  decide +kernel⟩

def smallOK13_dec : PLift (smallOK 13 = true) := ⟨by
  decide +kernel⟩

def smallOK14_dec : PLift (smallOK 14 = true) := ⟨by
  decide +kernel⟩

def smallOK15_dec : PLift (smallOK 15 = true) := ⟨by
  decide +kernel⟩

def smallOK16_dec : PLift (smallOK 16 = true) := ⟨by
  decide +kernel⟩

theorem smallOK_all (k : Fin 17) : smallOK k = true := by
  fin_cases k
  exacts [smallOK0_dec.down, smallOK1_dec.down, smallOK2_dec.down, smallOK3_dec.down, smallOK4_dec.down, smallOK5_dec.down, smallOK6_dec.down, smallOK7_dec.down, smallOK8_dec.down, smallOK9_dec.down, smallOK10_dec.down, smallOK11_dec.down, smallOK12_dec.down, smallOK13_dec.down, smallOK14_dec.down, smallOK15_dec.down, smallOK16_dec.down]

/-- The coordination sequence below n = 3. -/
theorem small_vals : (List.range 3).map a = [1, 4, 9] := by
  have hc : ∀ n ∈ List.range 3, a n = ∑ s : Fin 17, smallT s n := by
    intro n hn
    rw [List.mem_range] at hn
    rw [a_small n (by omega)]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    have h := smallOK_all s
    unfold smallOK at h
    rw [List.all_eq_true] at h
    exact of_decide_eq_true (h n (List.mem_range.2 hn))
  rw [List.map_congr_left hc]
  decide +kernel


/-! ## Counting the spheres

The sphere F = n splits into pieces: class s and the first facet i attaining the maximum. The
gradient of facet i is gc i times the primitive vector (Ap i, Bp i), so the points of class s with
pot_i = n lie on the line Ap i x + Bp i y = c with c = lev s i n, and only when gc i divides
n - Cc s i. That line is par s i c u = (al i c + Bp i u, be i c - Ap i u), and potential j is
ka i j c + Dm i j u + Cc s j there (`pot_par`). The previous facet bounds u from above, the next one
from below, and for n ≥ 13 the other facets lie below by Farkas certificates (`certG_ok`,
`certC_ok`). So each piece is an interval of integers (`piece_eq`), the sphere size is a sum of floor
quotients (`cnt_eq_S`), and shifting n by 40 moves every quotient by an integer (`inner_shift`,
`S_shift`). The kernel checks run over natural numbers in loops by the recursor of ℕ (`allR`,
`sumR`, `maxR`), on tables packed into natural numbers (`ctabN`). The section lives in the namespace
`Count`; `gf`, `recur`, `controls`, `a_step` and `a_closed` are restated after it. -/

namespace Count

/-- Field k of the B-bit fields packed in T. -/
def ctabN (T B k : ℕ) : ℕ := Nat.mod (Nat.shiftRight T (Nat.mul B k)) (Nat.pow 2 B)

/-- f 0 && ... && f (n - 1), by the recursor of ℕ: the kernel's cheapest loop. -/
noncomputable def allR (n : ℕ) (f : ℕ → Bool) : Bool := Nat.rec true (fun k acc => f k && acc) n

theorem allR_iff (n : ℕ) (f : ℕ → Bool) : allR n f = true ↔ ∀ k, k < n → f k = true := by
  induction n with
  | zero => exact ⟨fun _ k hk => absurd hk (Nat.not_lt_zero k), fun _ => rfl⟩
  | succ n ih =>
    show (f n && allR n f) = true ↔ _
    rw [Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ k hk
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h | h
      · exact h2 k h
      · exact h ▸ h1
    · intro h
      exact ⟨h n (Nat.lt_succ_self n), fun k hk => h k (Nat.lt_succ_of_lt hk)⟩

/-- f 0 + ... + f (n - 1), by the recursor of ℕ. -/
noncomputable def sumR (n : ℕ) (f : ℕ → ℕ) : ℕ := Nat.rec 0 (fun k acc => Nat.add (f k) acc) n

theorem sumR_eq (n : ℕ) (f : ℕ → ℕ) : sumR n f = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show Nat.add (f n) (sumR n f) = _
    rw [Finset.sum_range_succ, ← ih, Nat.add_eq, Nat.add_comm]

/-- The largest of f 0, ..., f (n - 1), and 0 for n = 0, by the recursor of ℕ. -/
noncomputable def maxR (n : ℕ) (f : ℕ → ℕ) : ℕ :=
  Nat.rec 0 (fun k acc => cond (Nat.ble (f k) acc) acc (f k)) n

theorem maxR_succ (n : ℕ) (f : ℕ → ℕ) : maxR (n + 1) f = max (f n) (maxR n f) := by
  show cond (Nat.ble (f n) (maxR n f)) (maxR n f) (f n) = _
  cases hb : Nat.ble (f n) (maxR n f)
  · have h : ¬ f n ≤ maxR n f := fun h => by
      rw [Nat.ble_eq_true_of_le h] at hb
      exact Bool.noConfusion hb
    exact (max_eq_left (not_le.mp h).le).symm
  · exact (max_eq_right (Nat.le_of_ble_eq_true hb)).symm

theorem maxR_le (n : ℕ) (f : ℕ → ℕ) (c : ℕ) (h : ∀ k, k < n → f k ≤ c) : maxR n f ≤ c := by
  induction n with
  | zero => exact Nat.zero_le c
  | succ n ih =>
    rw [maxR_succ]
    exact max_le (h n (Nat.lt_succ_self n)) (ih (fun k hk => h k (Nat.lt_succ_of_lt hk)))

theorem le_maxR (n : ℕ) (f : ℕ → ℕ) (k : ℕ) (hk : k < n) : f k ≤ maxR n f := by
  induction n with
  | zero => exact absurd hk (Nat.not_lt_zero k)
  | succ n ih =>
    rw [maxR_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h | h
    · exact le_trans (ih h) (le_max_right _ _)
    · rw [h]
      exact le_max_left _ _

theorem nmod (x y : ℕ) : Nat.mod x y = x % y := rfl

theorem ndiv (x y : ℕ) : Nat.div x y = x / y := rfl

/-- f a && ... && f (a + w - 1): one piece of a kernel check. -/
noncomputable def allI (a w : ℕ) (f : ℕ → Bool) : Bool := allR w fun t => f (Nat.add a t)

theorem allI_get (a w : ℕ) (f : ℕ → Bool) (h : allI a w f = true) (k : ℕ) (h1 : a ≤ k)
    (h2 : k < a + w) : f k = true := by
  have := (allR_iff _ _).1 h (k - a) (by omega)
  rwa [Nat.add_eq, Nat.add_sub_cancel' h1] at this

/-- The potential tables of the distance part as natural numbers. -/
def AW (i : ℕ) : ℕ := tgetN 24395748638872627 4 i

def BW (i : ℕ) : ℕ := tgetN 48376087756092502 4 i

def CW (s i : ℕ) : ℕ := tgetN (CcT s) 4 i

theorem A_W (i : Fin 14) : Ac i = (AW i.val : ℤ) - 8 := by rw [Ac, tget, Int.subNatNat_eq_coe]; rfl

theorem B_W (i : Fin 14) : Bc i = (BW i.val : ℤ) - 8 := by rw [Bc, tget, Int.subNatNat_eq_coe]; rfl

theorem C_W (s : Fin 17) (i : Fin 14) : Cc s i = (CW s.val i.val : ℤ) - 8 := by rw [Cc, tget, Int.subNatNat_eq_coe]; rfl

def gcV (k : ℕ) : ℕ := ctabN 628695012105 3 k

def gcN (k : ℕ) : ℤ := (gcV k : ℤ)

def gc (i : Fin 14) : ℤ := gcN i.val

def ApV (k : ℕ) : ℕ := ctabN 9984023672857600 4 k

def ApN (k : ℕ) : ℤ := (ApV k : ℤ) - 5

def Ap (i : Fin 14) : ℤ := ApN i.val

def BpV (k : ℕ) : ℕ := ctabN 33964362790077475 4 k

def BpN (k : ℕ) : ℤ := (BpV k : ℤ) - 5

def Bp (i : Fin 14) : ℤ := BpN i.val

def alV (k : ℕ) : ℕ := ctabN 1860012654745 3 k

def alN (k : ℕ) : ℤ := (alV k : ℤ) - 2

def al (i : Fin 14) : ℤ := alN i.val

def beV (k : ℕ) : ℕ := ctabN 2432495031876 3 k

def beN (k : ℕ) : ℤ := (beV k : ℤ) - 2

def be (i : Fin 14) : ℤ := beN i.val

def primK : PLift (∀ i : Fin 14, Ac i = gc i * Ap i ∧ Bc i = gc i * Bp i ∧ 0 < gc i ∧ al i * Ap i + be i * Bp i = 1) :=
  ⟨by decide +kernel⟩

theorem prim : ∀ i : Fin 14, Ac i = gc i * Ap i ∧ Bc i = gc i * Bp i ∧ 0 < gc i ∧ al i * Ap i + be i * Bp i = 1 := primK.down

/-- Potential j changes by Dm i j along the line of facet i, per lattice step. -/
def Dm (i j : Fin 14) : ℤ := Ac j * Bp i - Bc j * Ap i

def ka (i j : Fin 14) : ℤ := Ac j * al i + Bc j * be i

def orientK : PLift (∀ i : Fin 14, 0 < Dm i (i - 1) ∧ Dm i (i + 1) < 0) :=
  ⟨by decide +kernel⟩

theorem orient : ∀ i : Fin 14, 0 < Dm i (i - 1) ∧ Dm i (i + 1) < 0 := orientK.down

/-- The point with parameter u on the line Ap i x + Bp i y = c, in class s. -/
def par (s : Fin 17) (i : Fin 14) (c u : ℤ) : V :=
  (al i * c + Bp i * u, be i * c - Ap i * u, s)

theorem pot_par (s : Fin 17) (i j : Fin 14) (c u : ℤ) :
    pot (par s i c u) j = ka i j * c + Dm i j * u + Cc s j := by
  simp only [pot, par, ka, Dm]
  ring

theorem par_inv (v : V) (i : Fin 14) :
    v = par v.2.2 i (Ap i * v.1 + Bp i * v.2.1) (be i * v.1 - al i * v.2.1) := by
  obtain ⟨x, y, s⟩ := v
  have hb := (prim i).2.2.2
  simp only [par, Prod.mk.injEq, and_true]
  constructor
  · linear_combination (-x) * hb
  · linear_combination (-y) * hb

theorem pot_lev (v : V) (i : Fin 14) : pot v i = gc i * (Ap i * v.1 + Bp i * v.2.1) + Cc v.2.2 i := by
  obtain ⟨h1, h2, -, -⟩ := prim i
  simp only [pot]
  rw [h1, h2]
  ring

theorem par_inj (s : Fin 17) (i : Fin 14) (c : ℤ) : Function.Injective (par s i c) := by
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
theorem F_attained (v : V) : ∃ k : Fin 14, pot v k = F v := by
  by_contra hne
  have h : ∀ k, pot v k ≤ F v - 1 := fun k => by
    have h1 := le_F v k
    have h2 : pot v k ≠ F v := fun e => hne ⟨k, e⟩
    omega
  have := F_le v (F v - 1) (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7) (h 8) (h 9) (h 10) (h 11) (h 12) (h 13)
  omega

/-- The first facet attaining the maximum. -/
noncomputable def fi (v : V) : Fin 14 := Fin.find (fun k => pot v k = F v) (F_attained v)

theorem fi_spec (v : V) : pot v (fi v) = F v ∧ ∀ j, j < fi v → pot v j < F v :=
  ⟨Fin.find_spec (F_attained v), fun j hj =>
    lt_of_le_of_ne (le_F v j) (Fin.find_min (F_attained v) hj)⟩

theorem fi_iff (v : V) (i : Fin 14) : fi v = i ↔ pot v i = F v ∧ ∀ j, j < i → pot v j < F v := by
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
theorem piece_iff (v : V) (i : Fin 14) (n : ℤ) :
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

/-- The previous and the next facet around the growth polygon, and [i - 1 < i], [i + 1 < i]. -/
def prevF (i : ℕ) : ℕ := Nat.mod (Nat.add i 13) 14

def nextF (i : ℕ) : ℕ := Nat.mod (Nat.add i 1) 14

def ehV (k : ℕ) : ℕ := ctabN 16382 1 k

def ekV (k : ℕ) : ℕ := ctabN 8192 1 k

def fin_prevK : PLift (∀ i : Fin 14, (i - 1).val = prevF i.val ∧ (if i - 1 < i then (1 : ℤ) else 0) = (ehV i.val : ℤ)) :=
  ⟨by decide +kernel⟩

theorem fin_prev : ∀ i : Fin 14, (i - 1).val = prevF i.val ∧ (if i - 1 < i then (1 : ℤ) else 0) = (ehV i.val : ℤ) := fin_prevK.down

def fin_nextK : PLift (∀ i : Fin 14, (i + 1).val = nextF i.val ∧ (if i + 1 < i then (1 : ℤ) else 0) = (ekV i.val : ℤ)) :=
  ⟨by decide +kernel⟩

theorem fin_next : ∀ i : Fin 14, (i + 1).val = nextF i.val ∧ (if i + 1 < i then (1 : ℤ) else 0) = (ekV i.val : ℤ) := fin_nextK.down

/-! The Farkas multipliers (cf1, cf2, cf3, cf0) of the facet pair (i, j): cf1 times
(pot_(i-1) ≤ pot_i - [i-1 < i]) plus cf2 times (pot_(i+1) ≤ pot_i - [i+1 < i]) plus cf3 times
(pot_i ≤ pot_j) plus cf0 times (13 ≤ pot_i) is a contradiction, for every class. -/

def cf1V (k : ℕ) : ℕ := ctabN 2365746506159336693031147999156331781375617219039763465134067219812300404200834468179054830404007754246122850650500728382001076653325734619675751110555265401356368108029277910088229160652602968783644537688049802292016964363939238483454915689178282425817889286084213271915729956570557717676032 5 k

def cf2V (k : ℕ) : ℕ := ctabN 342619450185724219389298914554008507857316362694757138811790834934065018785720676861707159804819176687843043303783938638644324010300839559248260388405154773161920643473074879190746892319279570784784781538864046379152342516355842715244676033742787922433965232455607901499648171772965042106368 5 k

def cf3V (k : ℕ) : ℕ := ctabN 331959582427934684350404766892353890586957013377618753384350220588651563097370460982414019792121169955162784670094816736388183153006067048089860794003947119345625658062588293068246469504392165155094460406420942732476224125991582568892411174642700905197755601112982839866116894905928116245504 5 k

def cf0V (k : ℕ) : ℕ := ctabN 9516926366319682668853838419785403713795133327726674556858773936668688889011905302823855836950717927394067644486648915812382396307459354572784385318691336349344501399019089123358939607420346902682320562427574086827156756022586720946840761225332960761031038771773908301146853531467187200 5 k

def cf1 (i j : Fin 14) : ℤ := (cf1V (j.val + 14 * i.val) : ℤ)

def cf2 (i j : Fin 14) : ℤ := (cf2V (j.val + 14 * i.val) : ℤ)

def cf3 (i j : Fin 14) : ℤ := (cf3V (j.val + 14 * i.val) : ℤ)

def cf0 (i j : Fin 14) : ℤ := (cf0V (j.val + 14 * i.val) : ℤ)

/-- The class-independent part of the certificate of (i, j): nonnegative multipliers whose
combination of the gradients vanishes. -/
def certG (i j : Fin 14) : Prop :=
  let h := i - 1
  let k := i + 1
  0 ≤ cf1 i j ∧ 0 ≤ cf2 i j ∧ 0 ≤ cf3 i j ∧ 0 ≤ cf0 i j ∧
    cf1 i j * (Ac h - Ac i) + cf2 i j * (Ac k - Ac i) + cf3 i j * (Ac i - Ac j) - cf0 i j * Ac i = 0 ∧
    cf1 i j * (Bc h - Bc i) + cf2 i j * (Bc k - Bc i) + cf3 i j * (Bc i - Bc j) - cf0 i j * Bc i = 0

/-- The part of the certificate of (i, j) for class s: the combination of the constants is positive. -/
def certC (s : Fin 17) (i j : Fin 14) : Prop :=
  let h := i - 1
  let k := i + 1
  0 < cf1 i j * (Cc s h - Cc s i + (if h < i then 1 else 0)) +
    cf2 i j * (Cc s k - Cc s i + (if k < i then 1 else 0)) + cf3 i j * (Cc s i - Cc s j) +
    cf0 i j * (13 - Cc s i)

/-- j is i or a neighbour of i around the growth polygon. -/
def nearB (i j : ℕ) : Bool := Nat.beq j i || Nat.beq j (nextF i) || Nat.beq j (prevF i)

/-- certG in natural numbers: Ac = AW - 8, Bc = BW - 8, the negative terms moved across. -/
def certGN (i j : ℕ) : Bool :=
  Nat.beq (Nat.add (Nat.add (Nat.add (Nat.mul (cf1V (Nat.add j (Nat.mul 14 i))) (AW (prevF i))) (Nat.mul (cf2V (Nat.add j (Nat.mul 14 i))) (AW (nextF i)))) (Nat.mul (cf3V (Nat.add j (Nat.mul 14 i))) (AW i))) (Nat.mul (cf0V (Nat.add j (Nat.mul 14 i))) 8))
      (Nat.add (Nat.mul (Nat.add (Nat.add (cf1V (Nat.add j (Nat.mul 14 i))) (cf2V (Nat.add j (Nat.mul 14 i)))) (cf0V (Nat.add j (Nat.mul 14 i)))) (AW i)) (Nat.mul (cf3V (Nat.add j (Nat.mul 14 i))) (AW j))) &&
    Nat.beq (Nat.add (Nat.add (Nat.add (Nat.mul (cf1V (Nat.add j (Nat.mul 14 i))) (BW (prevF i))) (Nat.mul (cf2V (Nat.add j (Nat.mul 14 i))) (BW (nextF i)))) (Nat.mul (cf3V (Nat.add j (Nat.mul 14 i))) (BW i))) (Nat.mul (cf0V (Nat.add j (Nat.mul 14 i))) 8))
      (Nat.add (Nat.mul (Nat.add (Nat.add (cf1V (Nat.add j (Nat.mul 14 i))) (cf2V (Nat.add j (Nat.mul 14 i)))) (cf0V (Nat.add j (Nat.mul 14 i)))) (BW i)) (Nat.mul (cf3V (Nat.add j (Nat.mul 14 i))) (BW j)))

/-- certC in natural numbers: Cc = CW - 8, the negative terms moved across. -/
def certCN (s i j : ℕ) : Bool :=
  Nat.blt (Nat.add (Nat.mul (Nat.add (Nat.add (cf1V (Nat.add j (Nat.mul 14 i))) (cf2V (Nat.add j (Nat.mul 14 i)))) (cf0V (Nat.add j (Nat.mul 14 i)))) (CW s i)) (Nat.mul (cf3V (Nat.add j (Nat.mul 14 i))) (CW s j)))
    (Nat.add (Nat.add (Nat.add (Nat.mul (cf1V (Nat.add j (Nat.mul 14 i))) (Nat.add (CW s (prevF i)) (ehV i))) (Nat.mul (cf2V (Nat.add j (Nat.mul 14 i))) (Nat.add (CW s (nextF i)) (ekV i)))) (Nat.mul (cf3V (Nat.add j (Nat.mul 14 i))) (CW s i))) (Nat.mul (cf0V (Nat.add j (Nat.mul 14 i))) 21))

def certGK : PLift ((allR 14 fun i => allR 14 fun j => nearB i j || certGN i j) = true) :=
  ⟨by decide +kernel⟩

/-- The constant parts of the certificates for class s. -/
noncomputable def certS (s : ℕ) : Bool := allR 14 fun i => allR 14 fun j => nearB i j || certCN s i j

/-! The constant parts, checked by the kernel in pieces of consecutive classes. -/

def certCK0 : PLift (allI 0 7 certS = true) :=
  ⟨by decide +kernel⟩

def certCK1 : PLift (allI 7 7 certS = true) :=
  ⟨by decide +kernel⟩

def certCK2 : PLift (allI 14 3 certS = true) :=
  ⟨by decide +kernel⟩

theorem cert_ok (s : ℕ) (hs : s < 17) : certS s = true := by
  rcases (show s < 7 ∨ (7 ≤ s ∧ s < 14) ∨ 14 ≤ s by omega) with h | h | h
  · exact allI_get _ _ _ certCK0.down s (by omega) (by omega)
  · exact allI_get _ _ _ certCK1.down s (by omega) (by omega)
  · exact allI_get _ _ _ certCK2.down s (by omega) (by omega)

theorem beq_ff (x y : ℕ) (h : x ≠ y) : Nat.beq x y = false := by
  cases hb : Nat.beq x y
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true hb) h

theorem near_false (i j : Fin 14) (e1 : j ≠ i - 1) (e2 : j ≠ i) (e3 : j ≠ i + 1) :
    nearB i.val j.val = false := by
  obtain ⟨a1, -⟩ := fin_prev i
  obtain ⟨b1, -⟩ := fin_next i
  have n1 : j.val ≠ i.val := fun h => e2 (Fin.ext h)
  have n2 : j.val ≠ nextF i.val := fun h => e3 (Fin.ext (h.trans b1.symm))
  have n3 : j.val ≠ prevF i.val := fun h => e1 (Fin.ext (h.trans a1.symm))
  rw [nearB, beq_ff _ _ n1, beq_ff _ _ n2, beq_ff _ _ n3]
  rfl

/-- The gradient parts of the certificates hold in the integers: the natural-number check moved
across. -/
theorem certG_ok (i j : Fin 14) (e1 : j ≠ i - 1) (e2 : j ≠ i) (e3 : j ≠ i + 1) : certG i j := by
  obtain ⟨a1, -⟩ := fin_prev i
  obtain ⟨b1, -⟩ := fin_next i
  have hk := (allR_iff _ _).1 ((allR_iff _ _).1 certGK.down i.val i.isLt) j.val j.isLt
  rw [near_false i j e1 e2 e3, Bool.false_or] at hk
  simp only [certGN, Bool.and_eq_true, Nat.beq_eq, Nat.add_eq, Nat.mul_eq] at hk
  obtain ⟨hA, hB⟩ := hk
  have cA := congrArg (Nat.cast : ℕ → ℤ) hA
  have cB := congrArg (Nat.cast : ℕ → ℤ) hB
  push_cast at cA cB
  simp only [certG, cf1, cf2, cf3, cf0, A_W, B_W, a1, b1]
  refine ⟨by positivity, by positivity, by positivity, by positivity, by linear_combination cA,
    by linear_combination cB⟩

/-- The constant parts of the certificates hold in the integers: the natural-number check moved
across. -/
theorem certC_ok (s : Fin 17) (i j : Fin 14) (e1 : j ≠ i - 1) (e2 : j ≠ i) (e3 : j ≠ i + 1) :
    certC s i j := by
  obtain ⟨a1, a2⟩ := fin_prev i
  obtain ⟨b1, b2⟩ := fin_next i
  have hk := (allR_iff _ _).1 ((allR_iff _ _).1 (cert_ok s.val s.isLt) i.val i.isLt) j.val j.isLt
  rw [near_false i j e1 e2 e3, Bool.false_or] at hk
  simp only [certCN, Nat.blt_eq, Nat.add_eq, Nat.mul_eq] at hk
  have ck := (Nat.cast_lt (α := ℤ)).mpr hk
  push_cast at ck
  simp only [certC, cf1, cf2, cf3, cf0, a2, b2, C_W, a1, b1]
  ring_nf at ck ⊢
  linarith

theorem farkas4 (v : V) (h i k j : Fin 14) (e1 e2 r l1 l2 l3 l0 : ℤ)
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
def lev (s : Fin 17) (i : Fin 14) (n : ℤ) : ℤ := (n - Cc s i) / gc i

theorem lev_mul (s : Fin 17) (i : Fin 14) (n : ℤ) (hd : (n - Cc s i) % gc i = 0) :
    gc i * lev s i n = n - Cc s i :=
  Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hd)

/-- The bound R in Dm i j * u ≤ R that says pot_j ≤ n - [j < i] on the piece (s, i). -/
def Rb (s : Fin 17) (i j : Fin 14) (n : ℤ) : ℤ :=
  n - (if j < i then 1 else 0) - ka i j * lev s i n - Cc s j

def hi (s : Fin 17) (i : Fin 14) (n : ℤ) : ℤ := Rb s i (i - 1) n / Dm i (i - 1)

def lo (s : Fin 17) (i : Fin 14) (n : ℤ) : ℤ := -(Rb s i (i + 1) n / (-Dm i (i + 1)))

theorem pot_le_iff (s : Fin 17) (i j : Fin 14) (n u : ℤ) :
    pot (par s i (lev s i n) u) j ≤ n - (if j < i then 1 else 0) ↔ Dm i j * u ≤ Rb s i j n := by
  rw [pot_par, Rb]
  constructor <;> intro h <;> linarith

theorem le_hi_iff (s : Fin 17) (i : Fin 14) (n u : ℤ) :
    u ≤ hi s i n ↔ Dm i (i - 1) * u ≤ Rb s i (i - 1) n := by
  rw [hi, Int.le_ediv_iff_mul_le (orient i).1, mul_comm]

theorem lo_le_iff (s : Fin 17) (i : Fin 14) (n u : ℤ) :
    lo s i n ≤ u ↔ Dm i (i + 1) * u ≤ Rb s i (i + 1) n := by
  have hd : 0 < -Dm i (i + 1) := by linarith [(orient i).2]
  rw [lo, neg_le, Int.le_ediv_iff_mul_le hd]
  constructor <;> intro h <;> linarith

theorem ka_self (i : Fin 14) : ka i i = gc i := by
  obtain ⟨h1, h2, -, hb⟩ := prim i
  rw [ka, h1, h2]
  linear_combination (gc i) * hb

theorem Dm_self (i : Fin 14) : Dm i i = 0 := by
  obtain ⟨h1, h2, -, -⟩ := prim i
  rw [Dm, h1, h2]
  ring

theorem pot_par_self (s : Fin 17) (i : Fin 14) (n u : ℤ) (hd : (n - Cc s i) % gc i = 0) :
    pot (par s i (lev s i n) u) i = n := by
  rw [pot_par, ka_self, Dm_self, lev_mul s i n hd]
  ring

/-- From n = 13 on, the points of the interval [lo, hi] are the piece. -/
theorem par_piece (s : Fin 17) (i : Fin 14) (n u : ℤ) (hn : 13 ≤ n)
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
  simp only [certC] at cc
  by_contra hne
  have f3 : pot (par s i (lev s i n) u) i ≤ pot (par s i (lev s i n) u) j := by
    have := (ite01 (j < i)).2
    rw [hi']
    linarith [not_le.1 hne]
  exact farkas4 (par s i (lev s i n) u) (i - 1) i (i + 1) j _ _ 13 _ _ _ _ ⟨c1, c2, c3, c0⟩ cx cy cc
    (by rw [hi']; exact hh) (by rw [hi']; exact hk) f3 (by rw [hi']; exact hn)

/-- The class constants lie in [-7, 7]: a natural-number check. -/
def cbK : PLift ((allR 17 fun s => allR 14 fun i => Nat.ble (CW s i) 15 && Nat.ble 8 (Nat.add (CW s i) 7)) = true) :=
  ⟨by decide +kernel⟩

theorem Cbound (s : Fin 17) (j : Fin 14) : -7 ≤ Cc s j ∧ Cc s j ≤ 7 := by
  have h := (allR_iff _ _).1 ((allR_iff _ _).1 cbK.down s.val s.isLt) j.val j.isLt
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.add_eq] at h
  rw [C_W]
  omega

/-- The box that holds the sphere F = n. -/
noncomputable def Bx (n : ℤ) : Finset V :=
  Finset.Icc (-(1 * n + 7)) (1 * n + 7) ×ˢ
    (Finset.Icc (-(1 * n + 7)) (1 * n + 7) ×ˢ Finset.univ)

/-! Weighted pairs of facets whose gradients add up to a multiple of an axis direction. -/

def box_pairsK : PLift (1 * Ac 6 + 1 * Ac 7 = 8 ∧ 1 * Bc 6 + 1 * Bc 7 = 0 ∧
    1 * Ac 0 + 1 * Ac 13 = (-8) ∧ 1 * Bc 0 + 1 * Bc 13 = 0 ∧
    1 * Ac 11 + 1 * Ac 12 = 0 ∧ 1 * Bc 11 + 1 * Bc 12 = 8 ∧
    1 * Ac 4 + 1 * Ac 5 = 0 ∧ 1 * Bc 4 + 1 * Bc 5 = (-8)) :=
  ⟨by decide +kernel⟩

theorem box_pairs : 1 * Ac 6 + 1 * Ac 7 = 8 ∧ 1 * Bc 6 + 1 * Bc 7 = 0 ∧
    1 * Ac 0 + 1 * Ac 13 = (-8) ∧ 1 * Bc 0 + 1 * Bc 13 = 0 ∧
    1 * Ac 11 + 1 * Ac 12 = 0 ∧ 1 * Bc 11 + 1 * Bc 12 = 8 ∧
    1 * Ac 4 + 1 * Ac 5 = 0 ∧ 1 * Bc 4 + 1 * Bc 5 = (-8) := box_pairsK.down

/-- Each weighted pair of facets bounds one coordinate by F. -/
theorem coord_le (x y : ℤ) (s : Fin 17) :
    8 * x ≤ 2 * F (x, y, s) + 14 ∧
    8 * (-x) ≤ 2 * F (x, y, s) + 14 ∧
    8 * y ≤ 2 * F (x, y, s) + 14 ∧
    8 * (-y) ≤ 2 * F (x, y, s) + 14 := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩ := box_pairs
  have e0 : 1 * pot (x, y, s) 6 + 1 * pot (x, y, s) 7 =
      8 * x + 1 * Cc s 6 + 1 * Cc s 7 := by
    simp only [pot]; linear_combination x * p1 + y * p2
  have q0 := le_F (x, y, s) 6
  have r0 := le_F (x, y, s) 7
  have k0 := Cbound s 6
  have l0 := Cbound s 7
  have e1 : 1 * pot (x, y, s) 0 + 1 * pot (x, y, s) 13 =
      8 * (-x) + 1 * Cc s 0 + 1 * Cc s 13 := by
    simp only [pot]; linear_combination x * p3 + y * p4
  have q1 := le_F (x, y, s) 0
  have r1 := le_F (x, y, s) 13
  have k1 := Cbound s 0
  have l1 := Cbound s 13
  have e2 : 1 * pot (x, y, s) 11 + 1 * pot (x, y, s) 12 =
      8 * y + 1 * Cc s 11 + 1 * Cc s 12 := by
    simp only [pot]; linear_combination x * p5 + y * p6
  have q2 := le_F (x, y, s) 11
  have r2 := le_F (x, y, s) 12
  have k2 := Cbound s 11
  have l2 := Cbound s 12
  have e3 : 1 * pot (x, y, s) 4 + 1 * pot (x, y, s) 5 =
      8 * (-y) + 1 * Cc s 4 + 1 * Cc s 5 := by
    simp only [pot]; linear_combination x * p7 + y * p8
  have q3 := le_F (x, y, s) 4
  have r3 := le_F (x, y, s) 5
  have k3 := Cbound s 4
  have l3 := Cbound s 5
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem mem_Bx (v : V) (n : ℤ) (h : F v ≤ n) : v ∈ Bx n := by
  obtain ⟨x, y, s⟩ := v
  obtain ⟨b1, b2, b3, b4⟩ := coord_le x y s
  have h0 := F_nonneg (x, y, s)
  simp only [Bx, Finset.mem_product, Finset.mem_Icc, Finset.mem_univ, and_true]
  omega

/-- The piece of the sphere F = n with class s and first maximal facet i. -/
noncomputable def PF (s : Fin 17) (i : Fin 14) (n : ℤ) : Finset V :=
  (Bx n).filter (fun v => v.2.2 = s ∧ F v = n ∧ fi v = i)

theorem piece_eq (s : Fin 17) (i : Fin 14) (n : ℤ) (hn : 13 ≤ n) :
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
def inner (s : Fin 17) (i : Fin 14) (n : ℤ) : ℤ :=
  if (n - Cc s i) % gc i = 0 then hi s i n + 1 - lo s i n else 0

theorem card_piece (s : Fin 17) (i : Fin 14) (n : ℤ) (hn : 13 ≤ n) :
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

theorem cnt_eq_sum (n : ℤ) : cnt n = ∑ p : Fin 17 × Fin 14, (PF p.1 p.2 n).card := by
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
def S (n : ℤ) : ℤ := ∑ p : Fin 17 × Fin 14, inner p.1 p.2 n

/-! Shifting n by 40 = gc i * Lq i moves each quotient of a piece length by an integer. -/

def LqV (k : ℕ) : ℕ := ctabN 12281150642954753791797800 6 k

def LqN (k : ℕ) : ℤ := (LqV k : ℤ)

def Lq (i : Fin 14) : ℤ := LqN i.val

def mhV (k : ℕ) : ℕ := ctabN 45463687407310396054025 6 k

def mhN (k : ℕ) : ℤ := (mhV k : ℤ) - 24

def mh (i : Fin 14) : ℤ := mhN i.val

def mkV (k : ℕ) : ℕ := ctabN 12235687477965000170840095 6 k

def mkN (k : ℕ) : ℤ := (mkV k : ℤ) - 15

def mk (i : Fin 14) : ℤ := mkN i.val

def shift_okK : PLift (∀ i : Fin 14, (40 : ℤ) = gc i * Lq i ∧ 40 - ka i (i - 1) * Lq i = Dm i (i - 1) * mh i ∧ 40 - ka i (i + 1) * Lq i = (-Dm i (i + 1)) * mk i) :=
  ⟨by decide +kernel⟩

theorem shift_ok : ∀ i : Fin 14, (40 : ℤ) = gc i * Lq i ∧ 40 - ka i (i - 1) * Lq i = Dm i (i - 1) * mh i ∧ 40 - ka i (i + 1) * Lq i = (-Dm i (i + 1)) * mk i := shift_okK.down

theorem inner_shift (s : Fin 17) (i : Fin 14) (n : ℤ) :
    inner s i (n + 40) = inner s i n + (if (n - Cc s i) % gc i = 0 then mh i + mk i else 0) := by
  obtain ⟨e0, e1, e2⟩ := shift_ok i
  have hg := (prim i).2.2.1
  have hx : n + 40 - Cc s i = (n - Cc s i) + gc i * Lq i := by linear_combination e0
  have hm : (n + 40 - Cc s i) % gc i = (n - Cc s i) % gc i := by
    rw [hx, Int.add_mul_emod_self_left]
  have hl : lev s i (n + 40) = lev s i n + Lq i := by
    rw [lev, lev, hx, Int.add_mul_ediv_left _ _ (ne_of_gt hg)]
  have r1 : Rb s i (i - 1) (n + 40) = Rb s i (i - 1) n + Dm i (i - 1) * mh i := by
    rw [← e1]; simp only [Rb, hl]; ring
  have r2 : Rb s i (i + 1) (n + 40) = Rb s i (i + 1) n + (-Dm i (i + 1)) * mk i := by
    rw [← e2]; simp only [Rb, hl]; ring
  rw [inner, inner, hm]
  split_ifs
  · simp only [hi, lo, r1, r2]
    rw [Int.add_mul_ediv_left _ _ (ne_of_gt (orient i).1),
      Int.add_mul_ediv_left _ _ (ne_of_gt (show 0 < -Dm i (i + 1) by linarith [(orient i).2]))]
    ring
  · ring

/-- The growth of S over one period. -/
def Gs (n : ℤ) : ℤ :=
  ∑ q : Fin 17 × Fin 14, (if (n - Cc q.1 q.2) % gc q.2 = 0 then mh q.2 + mk q.2 else 0)

theorem S_shift (n : ℤ) : S (n + 40) = S n + Gs n := by
  simp only [S, Gs, inner_shift, Finset.sum_add_distrib]

theorem Gs_periodic (x q : ℤ) : Gs (x + 40 * q) = Gs x := by
  simp only [Gs]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  have e : x + 40 * q - Cc r.1 r.2 = (x - Cc r.1 r.2) + gc r.2 * (Lq r.2 * q) := by
    linear_combination q * (shift_ok r.2).1
  rw [e, Int.add_mul_emod_self_left]

/-! ## The period in natural numbers

On the line of facet i a piece length is (uh i c + vh)/dh i + (uk i c + vk)/dk i + 1 at level c. From
the window start, n = 13 + r with r < 40: the level is QQ - 0 + tauN with tauN = (PP + r) / gc i, on
the levels with gc i ∣ PP + r, and the two numerators plus dh i WH, dk i WK are the natural numbers
numH, numK (`piece_facts`, `inner_nat`). -/

def uhPV (k : ℕ) : ℕ := ctabN 8782360 2 k

def uhMV (k : ℕ) : ℕ := ctabN 2064819095046 3 k

def ukPV (k : ℕ) : ℕ := ctabN 45601145957130242 4 k

def ukMV (k : ℕ) : ℕ := ctabN 51724181592 3 k

def dhV (k : ℕ) : ℕ := ctabN 203103412417123846320 5 k

def dkV (k : ℕ) : ℕ := ctabN 596642587487577999621 5 k

def mhkV (k : ℕ) : ℕ := ctabN 15867 1 k

def uh (i : Fin 14) : ℤ := (uhPV i.val : ℤ) - uhMV i.val

def uk (i : Fin 14) : ℤ := (ukPV i.val : ℤ) - ukMV i.val

def dh (i : Fin 14) : ℤ := dhV i.val

def dk (i : Fin 14) : ℤ := dkV i.val

def tab_facetK : PLift (∀ i : Fin 14, uh i = gc i - ka i (i - 1) ∧ dh i = Dm i (i - 1) ∧ uk i = gc i - ka i (i + 1) ∧ dk i = -Dm i (i + 1) ∧ (mhkV i.val : ℤ) = mh i + mk i) :=
  ⟨by decide +kernel⟩

theorem tab_facet : ∀ i : Fin 14, uh i = gc i - ka i (i - 1) ∧ dh i = Dm i (i - 1) ∧ uk i = gc i - ka i (i + 1) ∧ dk i = -Dm i (i + 1) ∧ (mhkV i.val : ℤ) = mh i + mk i := tab_facetK.down

def PP (s i : ℕ) : ℕ := ctabN 709933415875772459125553745274617051309916903166512576750063848715157591416596777086570154906760312440045449924703194283359452266528 2 (Nat.add i (Nat.mul 14 s))

def QQ (s i : ℕ) : ℕ := ctabN 7069951750339604027141711520663018694109122698232434542491807286669893081957740831868634983643376750196189173764882108779257382764612298668020910982430139882828171616274833613214423834380181060923890462462581779793268405353603892633500718212510042226665400272327050885643154946515606426012467604757375946839234807771161880308353337264596941349725809456415976 5 (Nat.add i (Nat.mul 14 s))

def AH (s i : ℕ) : ℕ := ctabN 142375118499969041630336840002522882088870319363308106852309515608023999721045670946295776797863529152551659167782396241909384856790989081280336989776291556037859249023225300967137768091527435376457490026250795460723959954175006469621567634337610415123706019010821380939200866171294118918200792008912386559358114433296514984975897095878307358499986832756781714031318716886976217616927316008820680012164776886449267132912978105220 6 (Nat.add i (Nat.mul 14 s))

def AK (s i : ℕ) : ℕ := ctabN 713848538234675717570389343393838401603074247798749092688174604258483712627969388624467114588203417308868214722476291887089378409289236571482900235289167768957429831719670778580379930052155781692094478786839416469816915072733355907444215630570359583575290494836485464720672771071449149951902416943968027646127923567400445400489162797944856698120860198848766513453675875250125927271376216274251471838868052160478005951582673534895756013196471025995435495473558236965076276178999974861113766687978715906629554433455085315758633936135784730498830768615447952166366316586861071 8 (Nat.add i (Nat.mul 14 s))

def WH (s i : ℕ) : ℕ := ctabN 3751763710347796934942612599517748997587115346412006682976486152663961713256762312154125488251368964476152156141952648948330613039510487968126212277894260641171813670016236812608137960659818296998538788125968040316556801862202417797969176573482659421225329562068113422877002219954297649494098467859102243367946066302139910494592875623500762340491224321681116232458271730415227666980479954356259228279990831283312619201077090713618 6 (Nat.add i (Nat.mul 14 s))

def WK (s i : ℕ) : ℕ := ctabN 11293167256052615193952399605198290581662157021650069379875690261060312807275095436214666267588498791939157113449893819371717129173459903548788188964473207523710137061435565549559668645557875554109240264646825837252902242911397480049176276781881060500602346206513135898600456239838379995689553766947784914825092215798166476419747452159051676997520292058688 5 (Nat.add i (Nat.mul 14 s))

/-- The constants of every piece at the window start, a natural-number check. -/
noncomputable def pieceOK : Bool :=
  allR 17 fun s => allR 14 fun i =>
    Nat.blt (PP s i) (gcV i) &&
    Nat.beq 21 (Nat.add (Nat.add (Nat.mul (gcV i) (QQ s i)) (PP s i)) (CW s i)) &&
    Nat.beq (Nat.add (Nat.add (Nat.add (Nat.add (AH s i) (Nat.mul (uhMV i) (QQ s i))) (CW s (prevF i))) (ehV i)) (Nat.mul (uhMV i) (LqV i)))
      (Nat.add (Nat.add (Nat.mul (uhPV i) (QQ s i)) (CW s i)) (Nat.mul (dhV i) (WH s i))) &&
    Nat.beq (Nat.add (Nat.add (Nat.add (Nat.add (AK s i) (Nat.mul (ukMV i) (QQ s i))) (CW s (nextF i))) (ekV i)) (Nat.mul (ukMV i) (LqV i)))
      (Nat.add (Nat.add (Nat.mul (ukPV i) (QQ s i)) (CW s i)) (Nat.mul (dkV i) (WK s i)))

def pieceOK_eqK : PLift (pieceOK = true) :=
  ⟨by decide +kernel⟩

theorem pieceOK_eq : pieceOK = true := pieceOK_eqK.down

theorem piece_facts (s : Fin 17) (i : Fin 14) :
    PP s.val i.val < gcV i.val ∧
    (13 : ℤ) - Cc s i = gc i * ((QQ s.val i.val : ℤ) - 0) + PP s.val i.val ∧
    (AH s.val i.val : ℤ) = uh i * ((QQ s.val i.val : ℤ) - 0) +
      (Cc s i - Cc s (i - 1) - (if i - 1 < i then 1 else 0)) + dh i * WH s.val i.val -
      (uhMV i.val : ℤ) * LqV i.val ∧
    (AK s.val i.val : ℤ) = uk i * ((QQ s.val i.val : ℤ) - 0) +
      (Cc s i - Cc s (i + 1) - (if i + 1 < i then 1 else 0)) + dk i * WK s.val i.val -
      (ukMV i.val : ℤ) * LqV i.val := by
  have h := (allR_iff _ _).1 ((allR_iff _ _).1 pieceOK_eq s.val s.isLt) i.val i.isLt
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, Nat.add_eq, Nat.mul_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  obtain ⟨a1, a2⟩ := fin_prev i
  obtain ⟨b1, b2⟩ := fin_next i
  have c2 := congrArg (Nat.cast : ℕ → ℤ) h2
  have c3 := congrArg (Nat.cast : ℕ → ℤ) h3
  have c4 := congrArg (Nat.cast : ℕ → ℤ) h4
  push_cast at c2 c3 c4
  refine ⟨h1, ?_, ?_, ?_⟩
  · rw [C_W, show gc i = ((gcV i.val : ℕ) : ℤ) from rfl]
    linear_combination c2
  · rw [a2, C_W, C_W, a1, show uh i = (uhPV i.val : ℤ) - uhMV i.val from rfl,
      show dh i = ((dhV i.val : ℕ) : ℤ) from rfl]
    linear_combination c3
  · rw [b2, C_W, C_W, b1, show uk i = (ukPV i.val : ℤ) - ukMV i.val from rfl,
      show dk i = ((dkV i.val : ℕ) : ℤ) from rfl]
    linear_combination c4

/-- Piece (s, i) at n = 13 + r: the level step, whether the level has points, the two numerators
shifted by WH and WK, and the length plus WH + WK. -/
def tauN (s i r : ℕ) : ℕ := Nat.div (Nat.add (PP s i) r) (gcV i)

def divN (s i r : ℕ) : Bool := Nat.beq (Nat.mod (Nat.add (PP s i) r) (gcV i)) 0

def numH (s i r : ℕ) : ℕ :=
  Nat.add (Nat.add (AH s i) (Nat.mul (uhPV i) (tauN s i r))) (Nat.mul (uhMV i) (Nat.sub (LqV i) (tauN s i r)))

def numK (s i r : ℕ) : ℕ :=
  Nat.add (Nat.add (AK s i) (Nat.mul (ukPV i) (tauN s i r))) (Nat.mul (ukMV i) (Nat.sub (LqV i) (tauN s i r)))

def lenN (s i r : ℕ) : ℕ := Nat.add (Nat.add (Nat.div (numH s i r) (dhV i)) (Nat.div (numK s i r) (dkV i))) 1

def wN (s i : ℕ) : ℕ := Nat.add (WH s i) (WK s i)

/-- The length of piece (s, i) at 13 + r from its natural-number form. -/
def innerZ (s i r : ℕ) : ℤ := if divN s i r = true then (lenN s i r : ℤ) - (wN s i : ℤ) else 0

theorem ediv_shift (X : ℤ) (N W d : ℕ) (hd : 0 < d) (h : X + d * W = N) :
    X / d = ((N / d : ℕ) : ℤ) - W := by
  rw [Int.natCast_ediv, show X = (N : ℤ) + (-(W : ℤ)) * d by linear_combination h,
    Int.add_mul_ediv_right _ _ (by exact_mod_cast hd.ne')]
  ring

theorem div_nat (s : Fin 17) (i : Fin 14) (r : ℕ) :
    ((13 : ℤ) + r - Cc s i) % gc i = 0 ↔ divN s.val i.val r = true := by
  obtain ⟨-, hQ, -, -⟩ := piece_facts s i
  rw [show (13 : ℤ) + r - Cc s i = ((PP s.val i.val + r : ℕ) : ℤ) + gc i * ((QQ s.val i.val : ℤ) - 0) by
    push_cast; linear_combination hQ, Int.add_mul_emod_self_left]
  simp only [divN, Nat.beq_eq, Nat.add_eq, nmod]
  rw [show gc i = ((gcV i.val : ℕ) : ℤ) from rfl, ← Int.natCast_emod, Nat.cast_eq_zero]

theorem inner_nat (s : Fin 17) (i : Fin 14) (r : ℕ) (hr : r < 40) :
    inner s i ((13 : ℤ) + r) = innerZ s.val i.val r := by
  obtain ⟨hP, hQ, hAh, hAk⟩ := piece_facts s i
  obtain ⟨f1, f2, f3, f4, -⟩ := tab_facet i
  obtain ⟨o1, o2⟩ := orient i
  have hL : (40 : ℤ) = gc i * Lq i := (shift_ok i).1
  rw [inner, innerZ]
  by_cases hd : divN s.val i.val r = true
  · rw [if_pos ((div_nat s i r).2 hd), if_pos hd]
    have hg0 : 0 < gcV i.val := by
      have := (prim i).2.2.1
      rw [show gc i = ((gcV i.val : ℕ) : ℤ) from rfl] at this
      exact_mod_cast this
    have hd' : (PP s.val i.val + r) % gcV i.val = 0 := by
      simpa only [divN, Nat.beq_eq, Nat.add_eq, nmod] using hd
    have hτ : tauN s.val i.val r ≤ LqV i.val := by
      have h2 : 40 = gcV i.val * LqV i.val := by
        rw [show gc i = ((gcV i.val : ℕ) : ℤ) from rfl, show Lq i = ((LqV i.val : ℕ) : ℤ) from rfl] at hL
        exact_mod_cast hL
      simp only [tauN, Nat.add_eq, ndiv]
      apply Nat.lt_succ_iff.1
      rw [Nat.div_lt_iff_lt_mul hg0, Nat.succ_eq_add_one]
      nlinarith
    have hτg : ((PP s.val i.val : ℕ) : ℤ) + r = gc i * (tauN s.val i.val r : ℤ) := by
      have := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hd')
      simp only [tauN, Nat.add_eq, ndiv]
      rw [show gc i = ((gcV i.val : ℕ) : ℤ) from rfl]
      exact_mod_cast this.symm
    have hl : lev s i ((13 : ℤ) + r) = ((QQ s.val i.val : ℤ) - 0) + tauN s.val i.val r := by
      rw [lev, show (13 : ℤ) + r - Cc s i = gc i * (((QQ s.val i.val : ℤ) - 0) + tauN s.val i.val r) by
        linear_combination hQ + hτg, Int.mul_ediv_cancel_left _ (ne_of_gt (prim i).2.2.1)]
    have hka : ka i (i - 1) = gc i - uh i := by linarith
    have hkb : ka i (i + 1) = gc i - uk i := by linarith
    have kh : Rb s i (i - 1) ((13 : ℤ) + r) + (dhV i.val : ℤ) * (WH s.val i.val : ℤ) =
        (numH s.val i.val r : ℤ) := by
      simp only [numH, Nat.add_eq, Nat.mul_eq, Nat.sub_eq]
      push_cast [Nat.cast_sub hτ]
      rw [Rb, hl, hka]
      simp only [uh, dh] at hAh ⊢
      linear_combination hQ + hτg - hAh
    have kk : Rb s i (i + 1) ((13 : ℤ) + r) + (dkV i.val : ℤ) * (WK s.val i.val : ℤ) =
        (numK s.val i.val r : ℤ) := by
      simp only [numK, Nat.add_eq, Nat.mul_eq, Nat.sub_eq]
      push_cast [Nat.cast_sub hτ]
      rw [Rb, hl, hkb]
      simp only [uk, dk] at hAk ⊢
      linear_combination hQ + hτg - hAk
    have dh0 : 0 < dhV i.val := by
      have : (0 : ℤ) < dhV i.val := by rw [show ((dhV i.val : ℕ) : ℤ) = dh i from rfl, f2]; exact o1
      exact_mod_cast this
    have dk0 : 0 < dkV i.val := by
      have : (0 : ℤ) < dkV i.val := by rw [show ((dkV i.val : ℕ) : ℤ) = dk i from rfl, f4]; linarith
      exact_mod_cast this
    rw [hi, lo, ← f2, ← f4, show dh i = ((dhV i.val : ℕ) : ℤ) from rfl,
      show dk i = ((dkV i.val : ℕ) : ℤ) from rfl, ediv_shift _ _ _ _ dh0 kh, ediv_shift _ _ _ _ dk0 kk]
    simp only [lenN, wN, Nat.add_eq, ndiv]
    push_cast
    ring
  · rw [if_neg (fun h => hd ((div_nat s i r).1 h)), if_neg hd]

def dtabV (k : ℕ) : ℕ := ctabN 1708789628736728065916017364935641691682163617885322215957633286257775780624512440018369669549260 8 k

def tblV (k : ℕ) : ℕ := ctabN 1792389455883847875635974934788942120108770665104073766395092647669388444918111048052579942077455 8 k

def initV (k : ℕ) : ℕ := ctabN 2369 4 k

/-- The step of the closed form at residue t mod 40. -/
def dv (t : ℕ) : ℕ := dtabV (t % 40)

/-- The sequence in closed form: b(n + 40) = b(n) + dv (n - 3) for n ≥ 3. -/
def b (n : ℕ) : ℕ :=
  if n < 3 then initV n else dv (n - 3) * ((n - 3) / 40) + tblV ((n - 3) % 40)

theorem b_step (n : ℕ) (hn : 3 ≤ n) : b (n + 40) = b n + dv (n - 3) := by
  rw [b, b, if_neg (show ¬ (n + 40 < 3) by omega), if_neg (show ¬ (n < 3) by omega),
    show n + 40 - 3 = n - 3 + 40 by omega, dv, dv, Nat.add_mod_right,
    Nat.add_div_right _ (by norm_num : 0 < 40)]
  ring

theorem b_shift (n : ℕ) (hn : 3 ≤ n) : b (n + 40) = b n + 1 * dv (n - 3) := by
  rw [b, b, if_neg (show ¬ (n + 40 < 3) by omega), if_neg (show ¬ (n < 3) by omega),
    show n + 40 - 3 = n - 3 + 40 * 1 by omega, dv, dv, Nat.add_mul_mod_self_left,
    Nat.add_mul_div_left _ _ (by norm_num : 0 < 40)]
  ring

/-- b on the residue class of 3 + j mod 40. -/
theorem b_res (k j : ℕ) (hj : j < 40) : b (40 * k + (3 + j)) = dv j * k + tblV j := by
  rw [b, if_neg (show ¬ (40 * k + (3 + j) < 3) by omega),
    show 40 * k + (3 + j) - 3 = j + 40 * k by omega, dv, dv, Nat.add_mul_mod_self_left,
    Nat.add_mul_div_left _ _ (by norm_num : 0 < 40), Nat.mod_eq_of_lt hj, Nat.div_eq_of_lt hj]
  ring

/-- The window at n = 13 + r: every piece length is nonnegative, the closed form agrees with b, and
the growth over 40 terms agrees with the steps. -/
noncomputable def periodR (r : ℕ) : Bool :=
  (allR 17 fun s => allR 14 fun i => !divN s i r || Nat.ble (wN s i) (lenN s i r)) &&
    Nat.beq (sumR 17 fun s => sumR 14 fun i => cond (divN s i r) (Nat.sub (lenN s i r) (wN s i)) 0)
      (b (Nat.add 13 r)) &&
    Nat.beq (sumR 17 fun s => sumR 14 fun i => cond (divN s i r) (mhkV i) 0)
      (Nat.mul 1 (dv (Nat.add 10 r)))

/-! The window n = 13, ..., 52, checked by the kernel in pieces of consecutive levels. -/

def periodK0 : PLift (allI 0 6 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK1 : PLift (allI 6 6 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK2 : PLift (allI 12 6 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK3 : PLift (allI 18 6 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK4 : PLift (allI 24 6 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK5 : PLift (allI 30 6 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK6 : PLift (allI 36 4 periodR = true) :=
  ⟨by decide +kernel⟩

theorem period_facts (r : ℕ) (hr : r < 40) :
    (∀ s, s < 17 → ∀ i, i < 14 → divN s i r = true → wN s i ≤ lenN s i r) ∧
    (sumR 17 fun s => sumR 14 fun i => cond (divN s i r) (lenN s i r - wN s i) 0) = b (13 + r) ∧
    (sumR 17 fun s => sumR 14 fun i => cond (divN s i r) (mhkV i) 0) = 1 * dv (10 + r) := by
  have h : periodR r = true := by
    rcases (show r < 6 ∨ (6 ≤ r ∧ r < 12) ∨ (12 ≤ r ∧ r < 18) ∨ (18 ≤ r ∧ r < 24) ∨ (24 ≤ r ∧ r < 30) ∨ (30 ≤ r ∧ r < 36) ∨ 36 ≤ r by omega) with h | h | h | h | h | h | h
    · exact allI_get _ _ _ periodK0.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK1.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK2.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK3.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK4.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK5.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK6.down r (by omega) (by omega)
  simp only [periodR, Bool.and_eq_true, Nat.beq_eq, Nat.add_eq, Nat.mul_eq, Nat.sub_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨fun s hs i hi hd => ?_, h2, h3⟩
  have h4 := (allR_iff _ _).1 ((allR_iff _ _).1 h1 s hs) i hi
  rw [hd] at h4
  simpa using h4

theorem innerZ_eq (s i r : ℕ) (hs : s < 17) (hi : i < 14) (hr : r < 40) :
    innerZ s i r = ((cond (divN s i r) (lenN s i r - wN s i) 0 : ℕ) : ℤ) := by
  rw [innerZ]
  cases hd : divN s i r
  · simp
  · rw [if_pos rfl, cond_true, Nat.cast_sub ((period_facts r hr).1 s hs i hi hd)]

theorem sumR2 (f : ℕ → ℕ → ℕ) :
    ((sumR 17 fun s => sumR 14 fun i => f s i : ℕ) : ℤ) = ∑ q : Fin 17 × Fin 14, (f q.1.val q.2.val : ℤ) := by
  rw [Fintype.sum_prod_type, sumR_eq, Nat.cast_sum,
    ← Fin.sum_univ_eq_sum_range (fun s => ((sumR 14 fun i => f s i : ℕ) : ℤ)) 17]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [sumR_eq, Nat.cast_sum, ← Fin.sum_univ_eq_sum_range (fun i => (f s.val i : ℤ)) 14]

theorem S_window (r : ℕ) (hr : r < 40) : S ((13 : ℤ) + r) = b (13 + r) := by
  have h := congrArg (Nat.cast : ℕ → ℤ) (period_facts r hr).2.1
  rw [sumR2] at h
  rw [← h, S]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  rw [inner_nat q.1 q.2 r hr, innerZ_eq _ _ _ q.1.isLt q.2.isLt hr]

theorem Gs_window (r : ℕ) (hr : r < 40) : Gs ((13 : ℤ) + r) = ((1 * dv (10 + r) : ℕ) : ℤ) := by
  have h := congrArg (Nat.cast : ℕ → ℤ) (period_facts r hr).2.2
  rw [sumR2] at h
  rw [← h, Gs]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  rcases Bool.eq_false_or_eq_true (divN q.1.val q.2.val r) with hd | hd
  · rw [if_pos ((div_nat q.1 q.2 r).2 hd), hd, cond_true, (tab_facet q.2).2.2.2.2]
  · rw [if_neg (fun h' => by
      have := (div_nat q.1 q.2 r).1 h'
      rw [hd] at this
      exact Bool.noConfusion this), hd]
    rfl

/-- Every piece length is nonnegative from n = 13 on: checked on one period, then shifted. -/
theorem inner_nonneg (s : Fin 17) (i : Fin 14) (n : ℤ) (hn : 13 ≤ n) : 0 ≤ inner s i n := by
  obtain ⟨t, rfl⟩ : ∃ t : ℕ, n = 13 + t := ⟨(n - 13).toNat, by omega⟩
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    by_cases ht : t < 40
    · rw [inner_nat s i t ht, innerZ_eq _ _ _ s.isLt i.isLt ht]
      exact Nat.cast_nonneg _
    · have := ih (t - 40) (by omega) (by omega)
      have e : (13 : ℤ) + t = (13 + (t - 40 : ℕ)) + 40 := by
        push_cast [Nat.cast_sub (by omega : 40 ≤ t)]; ring
      rw [e, inner_shift]
      have hpos : 0 ≤ mh i + mk i := by
        rw [← (tab_facet i).2.2.2.2]
        exact Nat.cast_nonneg _
      split_ifs <;> linarith

theorem cnt_eq_S (n : ℤ) (hn : 13 ≤ n) : (cnt n : ℤ) = S n := by
  rw [cnt_eq_sum, S, Nat.cast_sum]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [card_piece p.1 p.2 n hn]
  exact Int.toNat_of_nonneg (inner_nonneg p.1 p.2 n hn)

/-- The growth of b over 40 terms is that of S, from the window by periodicity. -/
theorem grow (n : ℕ) (hn : 13 ≤ n) : (1 : ℤ) * (dv (n - 3) : ℤ) = Gs n := by
  have hr : (n - 13) % 40 < 40 := Nat.mod_lt _ (by norm_num)
  have e1 : (n : ℤ) = ((13 : ℤ) + (((n - 13) % 40 : ℕ) : ℤ)) + 40 * (((n - 13) / 40 : ℕ) : ℤ) := by
    omega
  have e2 : dv (n - 3) = dv (10 + (n - 13) % 40) := by
    simp only [dv]
    congr 1
    omega
  rw [e1, Gs_periodic, Gs_window _ hr, e2]
  push_cast
  ring

theorem S_eq_b (n : ℕ) (hn : 13 ≤ n) : S n = b n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n < 53
    · obtain ⟨r, rfl⟩ : ∃ r, n = 13 + r := ⟨n - 13, by omega⟩
      push_cast
      exact S_window r (by omega)
    · have h1 := ih (n - 40) (by omega) (by omega)
      have h2 := S_shift ((n - 40 : ℕ) : ℤ)
      have h3 := b_shift (n - 40) (by omega)
      have h4 := grow (n - 40) (by omega)
      rw [show n - 40 + 40 = n by omega] at h3
      rw [show ((n - 40 : ℕ) : ℤ) + 40 = n by omega] at h2
      rw [h2, h1, h3]
      push_cast
      linarith

/-! ## The small spheres

The points with F ≤ 12 lie in the box -4 ≤ x ≤ 4, -4 ≤ y ≤ 4 (`small_box`). In natural-number
coordinates a = x + 4, b = y + 4 every potential is PtN - NtN (`pot_box`), so F is their largest
difference FN (`F_FN`), and the kernel counts the box points on each level (`smallOK`). -/

theorem small_box (x y : ℤ) (s : Fin 17) (h : F (x, y, s) ≤ 12) :
    -4 ≤ x ∧ x ≤ 4 ∧ -4 ≤ y ∧ y ≤ 4 := by
  obtain ⟨b1, b2, b3, b4⟩ := coord_le x y s
  omega

/-- Potential i at the box point ((a : ℤ) - 4, (b : ℤ) - 4, s) is PtN i a b s - NtN i a b. -/
def PtN (i a b s : ℕ) : ℕ := Nat.add (Nat.add (Nat.add (Nat.mul (AW i) a) 64) (Nat.mul (BW i) b)) (CW s i)

def NtN (i a b : ℕ) : ℕ := Nat.add (Nat.add (Nat.add (Nat.mul (AW i) 4) (Nat.mul (BW i) 4)) 8) (Nat.add (Nat.mul 8 a) (Nat.mul 8 b))

theorem pot_box (a b : ℕ) (s : Fin 17) (i : Fin 14) :
    pot ((a : ℤ) - 4, (b : ℤ) - 4, s) i = (PtN i.val a b s.val : ℤ) - NtN i.val a b := by
  simp only [pot, PtN, NtN, A_W, B_W, C_W, Nat.add_eq, Nat.mul_eq]
  push_cast
  ring

/-- F at the box point (a, b, s), in natural numbers. -/
noncomputable def FN (a b s : ℕ) : ℕ := maxR 14 fun i => Nat.sub (PtN i a b s) (NtN i a b)

theorem F_FN (a b : ℕ) (s : Fin 17) : F ((a : ℤ) - 4, (b : ℤ) - 4, s) = (FN a b s.val : ℤ) := by
  have h0 := F_nonneg ((a : ℤ) - 4, (b : ℤ) - 4, s)
  simp only [FN, Nat.sub_eq]
  apply le_antisymm
  · obtain ⟨k, hk⟩ := F_attained ((a : ℤ) - 4, (b : ℤ) - 4, s)
    have h1 := pot_box a b s k
    have h2 := le_maxR 14 (fun i => PtN i a b s.val - NtN i a b) k.val k.isLt
    omega
  · have h3 : (maxR 14 fun i => PtN i a b s.val - NtN i a b) ≤
        (F ((a : ℤ) - 4, (b : ℤ) - 4, s)).toNat := by
      apply maxR_le
      intro k hk
      have h1 : pot ((a : ℤ) - 4, (b : ℤ) - 4, s) ⟨k, hk⟩ = (PtN k a b s.val : ℤ) - NtN k a b :=
        pot_box a b s ⟨k, hk⟩
      have h2 := le_F ((a : ℤ) - 4, (b : ℤ) - 4, s) ⟨k, hk⟩
      omega
    omega

/-- The number of box points with FN = f. -/
noncomputable def cntB (f : ℕ) : ℕ :=
  sumR 9 fun a => sumR 9 fun b => sumR 17 fun s => cond (Nat.beq (FN a b s) f) 1 0

/-- The small sphere f agrees with b. -/
noncomputable def smallR (f : ℕ) : Bool := Nat.beq (cntB f) (b f)

/-! The small spheres 3 .. 12, checked by the kernel in pieces of consecutive levels. -/

def smallK0 : PLift (allI 3 10 smallR = true) :=
  ⟨by decide +kernel⟩

theorem small_eq (n : ℕ) (h1 : 3 ≤ n) (h2 : n < 13) : cntB n = b n := by
  have h : smallR n = true := by
    exact allI_get _ _ _ smallK0.down n (by omega) (by omega)
  simpa only [smallR, Nat.beq_eq] using h

/-- The box points by natural-number coordinates. -/
def ib (q : ℕ × ℕ × Fin 17) : V := ((q.1 : ℤ) - 4, (q.2.1 : ℤ) - 4, q.2.2)

theorem ib_inj : Function.Injective ib := by
  rintro ⟨a, b, s⟩ ⟨a', b', s'⟩ h
  simp only [ib, Prod.mk.injEq] at h
  obtain ⟨h1, h2, rfl⟩ := h
  have e1 : a = a' := by omega
  have e2 : b = b' := by omega
  rw [e1, e2]

theorem cnt_small (f : ℕ) (hf : f ≤ 12) : cnt f = cntB f := by
  have hs : {v : V | F v = (f : ℤ)} = ↑(((Finset.range 9 ×ˢ (Finset.range 9 ×ˢ Finset.univ)).filter
      (fun q : ℕ × ℕ × Fin 17 => FN q.1 q.2.1 q.2.2.val = f)).image ib) := by
    ext ⟨x, y, s⟩
    simp only [Set.mem_ofPred_eq, Finset.coe_image, Finset.coe_filter, Set.mem_image, Finset.mem_product,
      Finset.mem_range, Finset.mem_univ, and_true, Prod.exists]
    constructor
    · intro h
      obtain ⟨hx1, hx2, hy1, hy2⟩ := small_box x y s (by omega)
      refine ⟨(x + 4).toNat, (y + 4).toNat, s, ⟨⟨by omega, by omega⟩, ?_⟩, ?_⟩
      · have e := F_FN (x + 4).toNat (y + 4).toNat s
        rw [show (((x + 4).toNat : ℕ) : ℤ) - 4 = x by omega,
          show (((y + 4).toNat : ℕ) : ℤ) - 4 = y by omega, h] at e
        exact_mod_cast e.symm
      · simp only [ib, Prod.mk.injEq]
        exact ⟨by omega, by omega, by trivial⟩
    · rintro ⟨a, b, s', ⟨-, hF⟩, he⟩
      rw [← he, ib, F_FN, hF]
  rw [cnt, hs, Set.ncard_coe_finset, Finset.card_image_of_injective _ ib_inj, Finset.card_filter,
    Finset.sum_product, cntB, sumR_eq]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Finset.sum_product, sumR_eq]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [sumR_eq, ← Fin.sum_univ_eq_sum_range (fun s => cond (Nat.beq (FN a b s) f) 1 0) 17]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  dsimp only
  cases h : Nat.beq (FN a b s.val) f
  · rw [if_neg (Nat.ne_of_beq_eq_false h)]
    rfl
  · rw [if_pos (Nat.eq_of_beq_eq_true h)]
    rfl

/-! ## The coordination sequence

`a n` counts the level set F = n from n = 3 on (`a_eq_cnt`, from `a_eq_F`), and `small_vals`
lists the terms below 3. The terms from 3 to 12 are counted in the box, those from 13 on
are S(n), and all agree with the closed form b (`a_eq_b`). The step from n to n + 40, the closed form
per residue (`a_closed`), the controls, the recurrence and the g.f. follow, their base cases checked by
the kernel on b. -/

theorem a_eq_cnt (n : ℕ) (hn : 3 ≤ n) : a n = cnt n := by
  rw [a_eq_F n hn, cnt]
  congr 1
  ext v
  simp only [Set.mem_ofPred_eq]
  have := F_nonneg v
  omega

theorem a_eq_S (n : ℕ) (hn : 13 ≤ n) : (a n : ℤ) = S n := by
  rw [a_eq_cnt n (by omega)]
  exact cnt_eq_S n (by exact_mod_cast hn)

def smallR0K : PLift ((List.range 3).map b = [1, 4, 9]) :=
  ⟨by decide +kernel⟩

theorem a_lt_R0 (n : ℕ) (hn : n < 3) : a n = b n := by
  have h : (List.range 3).map a = (List.range 3).map b := by
    rw [small_vals]
    exact smallR0K.down.symm
  exact List.map_inj_left.1 h n (List.mem_range.2 hn)

/-- The coordination sequence in closed form. -/
theorem a_eq_b (n : ℕ) : a n = b n := by
  rcases (show n < 3 ∨ (3 ≤ n ∧ n < 13) ∨ 13 ≤ n by omega) with h | ⟨h1, h2⟩ | h
  · exact a_lt_R0 n h
  · rw [a_eq_cnt n h1, cnt_small _ (by omega)]
    exact small_eq n h1 h2
  · have h1 := a_eq_S n h
    rw [S_eq_b n h] at h1
    exact_mod_cast h1

def dconst_baseK : PLift (∀ r : ℕ, r < 40 → dtabV r = 204) :=
  ⟨by decide +kernel⟩

theorem dconst_base : ∀ r : ℕ, r < 40 → dtabV r = 204 := dconst_baseK.down

theorem dv_const : ∀ t : ℕ, dv t = 204 := by
  intro t
  rw [dv]
  exact dconst_base _ (Nat.mod_lt _ (by norm_num))

/-- The step a(n + 40) = a(n) + 204 for n ≥ 3. -/
theorem a_step (n : ℕ) (hn : 3 ≤ n) : a (n + 40) = a n + 204 := by
  rw [a_eq_b, a_eq_b, b_step n hn, dv_const]

/-! The steps and the values on one period, by the kernel in pieces of 8 residues, and the closed form
per residue on each piece. -/

def closedK0 : PLift (dv 0 = 204 ∧ tblV 0 = 15 ∧ dv 1 = 204 ∧ tblV 1 = 20 ∧ dv 2 = 204 ∧ tblV 2 = 25 ∧ dv 3 = 204 ∧ tblV 3 = 32 ∧ dv 4 = 204 ∧ tblV 4 = 37 ∧ dv 5 = 204 ∧ tblV 5 = 40 ∧ dv 6 = 204 ∧ tblV 6 = 45 ∧ dv 7 = 204 ∧ tblV 7 = 51) :=
  ⟨by decide +kernel⟩

def closedK1 : PLift (dv 8 = 204 ∧ tblV 8 = 56 ∧ dv 9 = 204 ∧ tblV 9 = 61 ∧ dv 10 = 204 ∧ tblV 10 = 66 ∧ dv 11 = 204 ∧ tblV 11 = 72 ∧ dv 12 = 204 ∧ tblV 12 = 78 ∧ dv 13 = 204 ∧ tblV 13 = 81 ∧ dv 14 = 204 ∧ tblV 14 = 86 ∧ dv 15 = 204 ∧ tblV 15 = 92) :=
  ⟨by decide +kernel⟩

def closedK2 : PLift (dv 16 = 204 ∧ tblV 16 = 96 ∧ dv 17 = 204 ∧ tblV 17 = 102 ∧ dv 18 = 204 ∧ tblV 18 = 107 ∧ dv 19 = 204 ∧ tblV 19 = 113 ∧ dv 20 = 204 ∧ tblV 20 = 119 ∧ dv 21 = 204 ∧ tblV 21 = 121 ∧ dv 22 = 204 ∧ tblV 22 = 127 ∧ dv 23 = 204 ∧ tblV 23 = 133) :=
  ⟨by decide +kernel⟩

def closedK3 : PLift (dv 24 = 204 ∧ tblV 24 = 137 ∧ dv 25 = 204 ∧ tblV 25 = 143 ∧ dv 26 = 204 ∧ tblV 26 = 147 ∧ dv 27 = 204 ∧ tblV 27 = 154 ∧ dv 28 = 204 ∧ tblV 28 = 160 ∧ dv 29 = 204 ∧ tblV 29 = 162 ∧ dv 30 = 204 ∧ tblV 30 = 168 ∧ dv 31 = 204 ∧ tblV 31 = 173) :=
  ⟨by decide +kernel⟩

def closedK4 : PLift (dv 32 = 204 ∧ tblV 32 = 178 ∧ dv 33 = 204 ∧ tblV 33 = 184 ∧ dv 34 = 204 ∧ tblV 34 = 188 ∧ dv 35 = 204 ∧ tblV 35 = 195 ∧ dv 36 = 204 ∧ tblV 36 = 200 ∧ dv 37 = 204 ∧ tblV 37 = 203 ∧ dv 38 = 204 ∧ tblV 38 = 209 ∧ dv 39 = 204 ∧ tblV 39 = 214) :=
  ⟨by decide +kernel⟩

theorem a_closed0 (k : ℕ) :
    a (40 * k + 3) = 204 * k + 15 ∧
    a (40 * k + 4) = 204 * k + 20 ∧
    a (40 * k + 5) = 204 * k + 25 ∧
    a (40 * k + 6) = 204 * k + 32 ∧
    a (40 * k + 7) = 204 * k + 37 ∧
    a (40 * k + 8) = 204 * k + 40 ∧
    a (40 * k + 9) = 204 * k + 45 ∧
    a (40 * k + 10) = 204 * k + 51 := by
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15⟩ := closedK0.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 40 * k + 3 = 40 * k + (3 + 0) from rfl, b_res k 0 (by decide), c0, c1]
  · rw [show 40 * k + 4 = 40 * k + (3 + 1) from rfl, b_res k 1 (by decide), c2, c3]
  · rw [show 40 * k + 5 = 40 * k + (3 + 2) from rfl, b_res k 2 (by decide), c4, c5]
  · rw [show 40 * k + 6 = 40 * k + (3 + 3) from rfl, b_res k 3 (by decide), c6, c7]
  · rw [show 40 * k + 7 = 40 * k + (3 + 4) from rfl, b_res k 4 (by decide), c8, c9]
  · rw [show 40 * k + 8 = 40 * k + (3 + 5) from rfl, b_res k 5 (by decide), c10, c11]
  · rw [show 40 * k + 9 = 40 * k + (3 + 6) from rfl, b_res k 6 (by decide), c12, c13]
  · rw [show 40 * k + 10 = 40 * k + (3 + 7) from rfl, b_res k 7 (by decide), c14, c15]

theorem a_closed1 (k : ℕ) :
    a (40 * k + 11) = 204 * k + 56 ∧
    a (40 * k + 12) = 204 * k + 61 ∧
    a (40 * k + 13) = 204 * k + 66 ∧
    a (40 * k + 14) = 204 * k + 72 ∧
    a (40 * k + 15) = 204 * k + 78 ∧
    a (40 * k + 16) = 204 * k + 81 ∧
    a (40 * k + 17) = 204 * k + 86 ∧
    a (40 * k + 18) = 204 * k + 92 := by
  obtain ⟨c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30, c31⟩ := closedK1.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 40 * k + 11 = 40 * k + (3 + 8) from rfl, b_res k 8 (by decide), c16, c17]
  · rw [show 40 * k + 12 = 40 * k + (3 + 9) from rfl, b_res k 9 (by decide), c18, c19]
  · rw [show 40 * k + 13 = 40 * k + (3 + 10) from rfl, b_res k 10 (by decide), c20, c21]
  · rw [show 40 * k + 14 = 40 * k + (3 + 11) from rfl, b_res k 11 (by decide), c22, c23]
  · rw [show 40 * k + 15 = 40 * k + (3 + 12) from rfl, b_res k 12 (by decide), c24, c25]
  · rw [show 40 * k + 16 = 40 * k + (3 + 13) from rfl, b_res k 13 (by decide), c26, c27]
  · rw [show 40 * k + 17 = 40 * k + (3 + 14) from rfl, b_res k 14 (by decide), c28, c29]
  · rw [show 40 * k + 18 = 40 * k + (3 + 15) from rfl, b_res k 15 (by decide), c30, c31]

theorem a_closed2 (k : ℕ) :
    a (40 * k + 19) = 204 * k + 96 ∧
    a (40 * k + 20) = 204 * k + 102 ∧
    a (40 * k + 21) = 204 * k + 107 ∧
    a (40 * k + 22) = 204 * k + 113 ∧
    a (40 * k + 23) = 204 * k + 119 ∧
    a (40 * k + 24) = 204 * k + 121 ∧
    a (40 * k + 25) = 204 * k + 127 ∧
    a (40 * k + 26) = 204 * k + 133 := by
  obtain ⟨c32, c33, c34, c35, c36, c37, c38, c39, c40, c41, c42, c43, c44, c45, c46, c47⟩ := closedK2.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 40 * k + 19 = 40 * k + (3 + 16) from rfl, b_res k 16 (by decide), c32, c33]
  · rw [show 40 * k + 20 = 40 * k + (3 + 17) from rfl, b_res k 17 (by decide), c34, c35]
  · rw [show 40 * k + 21 = 40 * k + (3 + 18) from rfl, b_res k 18 (by decide), c36, c37]
  · rw [show 40 * k + 22 = 40 * k + (3 + 19) from rfl, b_res k 19 (by decide), c38, c39]
  · rw [show 40 * k + 23 = 40 * k + (3 + 20) from rfl, b_res k 20 (by decide), c40, c41]
  · rw [show 40 * k + 24 = 40 * k + (3 + 21) from rfl, b_res k 21 (by decide), c42, c43]
  · rw [show 40 * k + 25 = 40 * k + (3 + 22) from rfl, b_res k 22 (by decide), c44, c45]
  · rw [show 40 * k + 26 = 40 * k + (3 + 23) from rfl, b_res k 23 (by decide), c46, c47]

theorem a_closed3 (k : ℕ) :
    a (40 * k + 27) = 204 * k + 137 ∧
    a (40 * k + 28) = 204 * k + 143 ∧
    a (40 * k + 29) = 204 * k + 147 ∧
    a (40 * k + 30) = 204 * k + 154 ∧
    a (40 * k + 31) = 204 * k + 160 ∧
    a (40 * k + 32) = 204 * k + 162 ∧
    a (40 * k + 33) = 204 * k + 168 ∧
    a (40 * k + 34) = 204 * k + 173 := by
  obtain ⟨c48, c49, c50, c51, c52, c53, c54, c55, c56, c57, c58, c59, c60, c61, c62, c63⟩ := closedK3.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 40 * k + 27 = 40 * k + (3 + 24) from rfl, b_res k 24 (by decide), c48, c49]
  · rw [show 40 * k + 28 = 40 * k + (3 + 25) from rfl, b_res k 25 (by decide), c50, c51]
  · rw [show 40 * k + 29 = 40 * k + (3 + 26) from rfl, b_res k 26 (by decide), c52, c53]
  · rw [show 40 * k + 30 = 40 * k + (3 + 27) from rfl, b_res k 27 (by decide), c54, c55]
  · rw [show 40 * k + 31 = 40 * k + (3 + 28) from rfl, b_res k 28 (by decide), c56, c57]
  · rw [show 40 * k + 32 = 40 * k + (3 + 29) from rfl, b_res k 29 (by decide), c58, c59]
  · rw [show 40 * k + 33 = 40 * k + (3 + 30) from rfl, b_res k 30 (by decide), c60, c61]
  · rw [show 40 * k + 34 = 40 * k + (3 + 31) from rfl, b_res k 31 (by decide), c62, c63]

theorem a_closed4 (k : ℕ) :
    a (40 * k + 35) = 204 * k + 178 ∧
    a (40 * k + 36) = 204 * k + 184 ∧
    a (40 * k + 37) = 204 * k + 188 ∧
    a (40 * k + 38) = 204 * k + 195 ∧
    a (40 * k + 39) = 204 * k + 200 ∧
    a (40 * k + 40) = 204 * k + 203 ∧
    a (40 * k + 41) = 204 * k + 209 ∧
    a (40 * k + 42) = 204 * k + 214 := by
  obtain ⟨c64, c65, c66, c67, c68, c69, c70, c71, c72, c73, c74, c75, c76, c77, c78, c79⟩ := closedK4.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 40 * k + 35 = 40 * k + (3 + 32) from rfl, b_res k 32 (by decide), c64, c65]
  · rw [show 40 * k + 36 = 40 * k + (3 + 33) from rfl, b_res k 33 (by decide), c66, c67]
  · rw [show 40 * k + 37 = 40 * k + (3 + 34) from rfl, b_res k 34 (by decide), c68, c69]
  · rw [show 40 * k + 38 = 40 * k + (3 + 35) from rfl, b_res k 35 (by decide), c70, c71]
  · rw [show 40 * k + 39 = 40 * k + (3 + 36) from rfl, b_res k 36 (by decide), c72, c73]
  · rw [show 40 * k + 40 = 40 * k + (3 + 37) from rfl, b_res k 37 (by decide), c74, c75]
  · rw [show 40 * k + 41 = 40 * k + (3 + 38) from rfl, b_res k 38 (by decide), c76, c77]
  · rw [show 40 * k + 42 = 40 * k + (3 + 39) from rfl, b_res k 39 (by decide), c78, c79]

/-- The closed form per residue of n mod 40, for n ≥ 3. -/
theorem a_closed (k : ℕ) :
    a (40 * k + 3) = 204 * k + 15 ∧
    a (40 * k + 4) = 204 * k + 20 ∧
    a (40 * k + 5) = 204 * k + 25 ∧
    a (40 * k + 6) = 204 * k + 32 ∧
    a (40 * k + 7) = 204 * k + 37 ∧
    a (40 * k + 8) = 204 * k + 40 ∧
    a (40 * k + 9) = 204 * k + 45 ∧
    a (40 * k + 10) = 204 * k + 51 ∧
    a (40 * k + 11) = 204 * k + 56 ∧
    a (40 * k + 12) = 204 * k + 61 ∧
    a (40 * k + 13) = 204 * k + 66 ∧
    a (40 * k + 14) = 204 * k + 72 ∧
    a (40 * k + 15) = 204 * k + 78 ∧
    a (40 * k + 16) = 204 * k + 81 ∧
    a (40 * k + 17) = 204 * k + 86 ∧
    a (40 * k + 18) = 204 * k + 92 ∧
    a (40 * k + 19) = 204 * k + 96 ∧
    a (40 * k + 20) = 204 * k + 102 ∧
    a (40 * k + 21) = 204 * k + 107 ∧
    a (40 * k + 22) = 204 * k + 113 ∧
    a (40 * k + 23) = 204 * k + 119 ∧
    a (40 * k + 24) = 204 * k + 121 ∧
    a (40 * k + 25) = 204 * k + 127 ∧
    a (40 * k + 26) = 204 * k + 133 ∧
    a (40 * k + 27) = 204 * k + 137 ∧
    a (40 * k + 28) = 204 * k + 143 ∧
    a (40 * k + 29) = 204 * k + 147 ∧
    a (40 * k + 30) = 204 * k + 154 ∧
    a (40 * k + 31) = 204 * k + 160 ∧
    a (40 * k + 32) = 204 * k + 162 ∧
    a (40 * k + 33) = 204 * k + 168 ∧
    a (40 * k + 34) = 204 * k + 173 ∧
    a (40 * k + 35) = 204 * k + 178 ∧
    a (40 * k + 36) = 204 * k + 184 ∧
    a (40 * k + 37) = 204 * k + 188 ∧
    a (40 * k + 38) = 204 * k + 195 ∧
    a (40 * k + 39) = 204 * k + 200 ∧
    a (40 * k + 40) = 204 * k + 203 ∧
    a (40 * k + 41) = 204 * k + 209 ∧
    a (40 * k + 42) = 204 * k + 214 := by
  obtain ⟨x0, x1, x2, x3, x4, x5, x6, x7⟩ := a_closed0 k
  obtain ⟨x8, x9, x10, x11, x12, x13, x14, x15⟩ := a_closed1 k
  obtain ⟨x16, x17, x18, x19, x20, x21, x22, x23⟩ := a_closed2 k
  obtain ⟨x24, x25, x26, x27, x28, x29, x30, x31⟩ := a_closed3 k
  obtain ⟨x32, x33, x34, x35, x36, x37, x38, x39⟩ := a_closed4 k
  exact ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39⟩

def controlsK : PLift ((List.range 50).map b = [1, 4, 9, 15, 20, 25, 32, 37, 40, 45, 51, 56, 61, 66, 72, 78, 81, 86, 92, 96, 102, 107, 113, 119, 121, 127, 133, 137, 143, 147, 154, 160, 162, 168, 173, 178, 184, 188, 195, 200, 203, 209, 214, 219, 224, 229, 236, 241, 244, 249]) :=
  ⟨by decide +kernel⟩

/-- Controls: the entry's data a(0..49). -/
theorem controls : (List.range 50).map a =
    [1, 4, 9, 15, 20, 25, 32, 37, 40, 45, 51, 56, 61, 66, 72, 78, 81, 86, 92, 96, 102, 107, 113, 119, 121, 127, 133, 137, 143, 147, 154, 160, 162, 168, 173, 178, 184, 188, 195, 200, 203, 209, 214, 219, 224, 229, 236, 241, 244, 249] := by
  rw [show a = b from funext a_eq_b]
  exact controlsK.down

/-! The steps satisfy the recurrence, on one period of the residues (negative terms moved across). -/

def drec_baseK : PLift (∀ t : ℕ, t < 40 → dv (t + 12) + dv (t + 10) + dv (t + 8) + 2 * dv (t + 6) + dv (t + 4) + dv (t + 2) + dv (t + 0) = dv (t + 11) + dv (t + 9) + 2 * dv (t + 7) + 2 * dv (t + 5) + dv (t + 3) + dv (t + 1)) :=
  ⟨by decide +kernel⟩

theorem drec_base : ∀ t : ℕ, t < 40 → dv (t + 12) + dv (t + 10) + dv (t + 8) + 2 * dv (t + 6) + dv (t + 4) + dv (t + 2) + dv (t + 0) = dv (t + 11) + dv (t + 9) + 2 * dv (t + 7) + 2 * dv (t + 5) + dv (t + 3) + dv (t + 1) := drec_baseK.down

theorem drec (t : ℕ) : (dv (t + 12) : ℤ) = (dv (t + 11) : ℤ) - (dv (t + 10) : ℤ) + (dv (t + 9) : ℤ) - (dv (t + 8) : ℤ) + 2 * (dv (t + 7) : ℤ) - 2 * (dv (t + 6) : ℤ) + 2 * (dv (t + 5) : ℤ) - (dv (t + 4) : ℤ) + (dv (t + 3) : ℤ) - (dv (t + 2) : ℤ) + (dv (t + 1) : ℤ) - (dv (t + 0) : ℤ) := by
  have e : ∀ o : ℕ, dv (t + o) = dv (t % 40 + o) := fun o => by
    rw [dv, dv, Nat.mod_add_mod]
  rw [e 0, e 1, e 2, e 3, e 4, e 5, e 6, e 7, e 8, e 9, e 10, e 11, e 12]
  have h := congrArg (Nat.cast : ℕ → ℤ) (drec_base (t % 40) (Nat.mod_lt _ (by norm_num)))
  push_cast at h
  linarith

/-! The recurrence on its first 40 terms, by the kernel (negative terms moved across). -/

def recur_baseK : PLift (∀ q : ℕ, q < 40 → b (q + 15) + b (q + 13) + b (q + 11) + 2 * b (q + 9) + b (q + 7) + b (q + 5) + b (q + 3) = b (q + 14) + b (q + 12) + 2 * b (q + 10) + 2 * b (q + 8) + b (q + 6) + b (q + 4)) :=
  ⟨by decide +kernel⟩

theorem recur_base : ∀ q : ℕ, q < 40 → b (q + 15) + b (q + 13) + b (q + 11) + 2 * b (q + 9) + b (q + 7) + b (q + 5) + b (q + 3) = b (q + 14) + b (q + 12) + 2 * b (q + 10) + 2 * b (q + 8) + b (q + 6) + b (q + 4) := recur_baseK.down

theorem b_recur (q : ℕ) : (b (q + 15) : ℤ) = b (q + 14) - b (q + 13) + b (q + 12) - b (q + 11) + 2 * b (q + 10) - 2 * b (q + 9) + 2 * b (q + 8) - b (q + 7) + b (q + 6) - b (q + 5) + b (q + 4) - b (q + 3) := by
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    rcases (show q < 40 ∨ 40 ≤ q by omega) with hq | hq
    · have h := congrArg (Nat.cast : ℕ → ℤ) (recur_base q hq)
      push_cast at h
      linarith
    · obtain ⟨v, rfl⟩ : ∃ v, q = v + 40 := ⟨q - 40, by omega⟩
      have h0 : (b (v + 15) : ℤ) = b (v + 14) - b (v + 13) + b (v + 12) - b (v + 11) + 2 * b (v + 10) - 2 * b (v + 9) + 2 * b (v + 8) - b (v + 7) + b (v + 6) - b (v + 5) + b (v + 4) - b (v + 3) := ih (v + 0) (by omega)
      have hd := drec v
      have s3 : (b (v + 43) : ℤ) = b (v + 3) + dv (v + 0) := by
        have h := b_step (v + 3) (le_trans (by decide : 3 ≤ 3) (Nat.le_add_left _ v))
        rw [show v + 3 + 40 = v + 43 from Nat.add_assoc _ _ _,
          show v + 3 - 3 = v + 0 from Nat.add_sub_assoc (by decide : 3 ≤ 3) v] at h
        exact_mod_cast h
      have s4 : (b (v + 44) : ℤ) = b (v + 4) + dv (v + 1) := by
        have h := b_step (v + 4) (le_trans (by decide : 3 ≤ 4) (Nat.le_add_left _ v))
        rw [show v + 4 + 40 = v + 44 from Nat.add_assoc _ _ _,
          show v + 4 - 3 = v + 1 from Nat.add_sub_assoc (by decide : 3 ≤ 4) v] at h
        exact_mod_cast h
      have s5 : (b (v + 45) : ℤ) = b (v + 5) + dv (v + 2) := by
        have h := b_step (v + 5) (le_trans (by decide : 3 ≤ 5) (Nat.le_add_left _ v))
        rw [show v + 5 + 40 = v + 45 from Nat.add_assoc _ _ _,
          show v + 5 - 3 = v + 2 from Nat.add_sub_assoc (by decide : 3 ≤ 5) v] at h
        exact_mod_cast h
      have s6 : (b (v + 46) : ℤ) = b (v + 6) + dv (v + 3) := by
        have h := b_step (v + 6) (le_trans (by decide : 3 ≤ 6) (Nat.le_add_left _ v))
        rw [show v + 6 + 40 = v + 46 from Nat.add_assoc _ _ _,
          show v + 6 - 3 = v + 3 from Nat.add_sub_assoc (by decide : 3 ≤ 6) v] at h
        exact_mod_cast h
      have s7 : (b (v + 47) : ℤ) = b (v + 7) + dv (v + 4) := by
        have h := b_step (v + 7) (le_trans (by decide : 3 ≤ 7) (Nat.le_add_left _ v))
        rw [show v + 7 + 40 = v + 47 from Nat.add_assoc _ _ _,
          show v + 7 - 3 = v + 4 from Nat.add_sub_assoc (by decide : 3 ≤ 7) v] at h
        exact_mod_cast h
      have s8 : (b (v + 48) : ℤ) = b (v + 8) + dv (v + 5) := by
        have h := b_step (v + 8) (le_trans (by decide : 3 ≤ 8) (Nat.le_add_left _ v))
        rw [show v + 8 + 40 = v + 48 from Nat.add_assoc _ _ _,
          show v + 8 - 3 = v + 5 from Nat.add_sub_assoc (by decide : 3 ≤ 8) v] at h
        exact_mod_cast h
      have s9 : (b (v + 49) : ℤ) = b (v + 9) + dv (v + 6) := by
        have h := b_step (v + 9) (le_trans (by decide : 3 ≤ 9) (Nat.le_add_left _ v))
        rw [show v + 9 + 40 = v + 49 from Nat.add_assoc _ _ _,
          show v + 9 - 3 = v + 6 from Nat.add_sub_assoc (by decide : 3 ≤ 9) v] at h
        exact_mod_cast h
      have s10 : (b (v + 50) : ℤ) = b (v + 10) + dv (v + 7) := by
        have h := b_step (v + 10) (le_trans (by decide : 3 ≤ 10) (Nat.le_add_left _ v))
        rw [show v + 10 + 40 = v + 50 from Nat.add_assoc _ _ _,
          show v + 10 - 3 = v + 7 from Nat.add_sub_assoc (by decide : 3 ≤ 10) v] at h
        exact_mod_cast h
      have s11 : (b (v + 51) : ℤ) = b (v + 11) + dv (v + 8) := by
        have h := b_step (v + 11) (le_trans (by decide : 3 ≤ 11) (Nat.le_add_left _ v))
        rw [show v + 11 + 40 = v + 51 from Nat.add_assoc _ _ _,
          show v + 11 - 3 = v + 8 from Nat.add_sub_assoc (by decide : 3 ≤ 11) v] at h
        exact_mod_cast h
      have s12 : (b (v + 52) : ℤ) = b (v + 12) + dv (v + 9) := by
        have h := b_step (v + 12) (le_trans (by decide : 3 ≤ 12) (Nat.le_add_left _ v))
        rw [show v + 12 + 40 = v + 52 from Nat.add_assoc _ _ _,
          show v + 12 - 3 = v + 9 from Nat.add_sub_assoc (by decide : 3 ≤ 12) v] at h
        exact_mod_cast h
      have s13 : (b (v + 53) : ℤ) = b (v + 13) + dv (v + 10) := by
        have h := b_step (v + 13) (le_trans (by decide : 3 ≤ 13) (Nat.le_add_left _ v))
        rw [show v + 13 + 40 = v + 53 from Nat.add_assoc _ _ _,
          show v + 13 - 3 = v + 10 from Nat.add_sub_assoc (by decide : 3 ≤ 13) v] at h
        exact_mod_cast h
      have s14 : (b (v + 54) : ℤ) = b (v + 14) + dv (v + 11) := by
        have h := b_step (v + 14) (le_trans (by decide : 3 ≤ 14) (Nat.le_add_left _ v))
        rw [show v + 14 + 40 = v + 54 from Nat.add_assoc _ _ _,
          show v + 14 - 3 = v + 11 from Nat.add_sub_assoc (by decide : 3 ≤ 14) v] at h
        exact_mod_cast h
      have s15 : (b (v + 55) : ℤ) = b (v + 15) + dv (v + 12) := by
        have h := b_step (v + 15) (le_trans (by decide : 3 ≤ 15) (Nat.le_add_left _ v))
        rw [show v + 15 + 40 = v + 55 from Nat.add_assoc _ _ _,
          show v + 15 - 3 = v + 12 from Nat.add_sub_assoc (by decide : 3 ≤ 15) v] at h
        exact_mod_cast h
      show (b (v + 55) : ℤ) = b (v + 54) - b (v + 53) + b (v + 52) - b (v + 51) + 2 * b (v + 50) - 2 * b (v + 49) + 2 * b (v + 48) - b (v + 47) + b (v + 46) - b (v + 45) + b (v + 44) - b (v + 43)
      linear_combination s15 - (1) * s14 - (-1) * s13 - (1) * s12 - (-1) * s11 - (2) * s10 - (-2) * s9 - (2) * s8 - (-1) * s7 - (1) * s6 - (-1) * s5 - (1) * s4 - (-1) * s3 + h0 + hd

/-- The recurrence. -/
theorem recur : ∀ n : ℕ, 14 < n → (a n : ℤ) = a (n - 1) - a (n - 2) + a (n - 3) - a (n - 4) + 2 * a (n - 5) - 2 * a (n - 6) + 2 * a (n - 7) - a (n - 8) + a (n - 9) - a (n - 10) + a (n - 11) - a (n - 12) := by
  intro n hn
  obtain ⟨q, rfl⟩ : ∃ q, n = q + 15 := ⟨n - 15, by omega⟩
  rw [show q + 15 - 1 = q + 14 from Nat.add_sub_assoc (by decide : 1 ≤ 15) q, show q + 15 - 2 = q + 13 from Nat.add_sub_assoc (by decide : 2 ≤ 15) q, show q + 15 - 3 = q + 12 from Nat.add_sub_assoc (by decide : 3 ≤ 15) q, show q + 15 - 4 = q + 11 from Nat.add_sub_assoc (by decide : 4 ≤ 15) q, show q + 15 - 5 = q + 10 from Nat.add_sub_assoc (by decide : 5 ≤ 15) q, show q + 15 - 6 = q + 9 from Nat.add_sub_assoc (by decide : 6 ≤ 15) q, show q + 15 - 7 = q + 8 from Nat.add_sub_assoc (by decide : 7 ≤ 15) q, show q + 15 - 8 = q + 7 from Nat.add_sub_assoc (by decide : 8 ≤ 15) q, show q + 15 - 9 = q + 6 from Nat.add_sub_assoc (by decide : 9 ≤ 15) q, show q + 15 - 10 = q + 5 from Nat.add_sub_assoc (by decide : 10 ≤ 15) q, show q + 15 - 11 = q + 4 from Nat.add_sub_assoc (by decide : 11 ≤ 15) q, show q + 15 - 12 = q + 3 from Nat.add_sub_assoc (by decide : 12 ≤ 15) q]
  simp only [a_eq_b]
  exact b_recur q

/-- b (n - k) for k ≤ n, and [n = j]: the shapes of the coefficients of the g.f. -/
def bk (n k : ℕ) : ℕ := cond (Nat.ble k n) (b (Nat.sub n k)) 0

def ind (n j : ℕ) : ℕ := cond (Nat.beq n j) 1 0

theorem cast_bk (n k : ℕ) : ((bk n k : ℕ) : ℚ) = if k ≤ n then ((b (n - k) : ℕ) : ℚ) else 0 := by
  rw [bk]
  by_cases h : k ≤ n
  · rw [if_pos h, Nat.ble_eq_true_of_le h]
    rfl
  · rw [if_neg h]
    cases hb : Nat.ble k n
    · simp
    · exact absurd (Nat.le_of_ble_eq_true hb) h

theorem cast_ind (n j : ℕ) : ((ind n j : ℕ) : ℚ) = if n = j then 1 else 0 := by
  rw [ind]
  by_cases h : n = j
  · subst h
    rw [Nat.beq_refl, if_pos rfl]
    simp
  · rw [if_neg h, beq_ff _ _ h]
    simp

/-- The coefficients of A * DEN and NUM agree below 15, in natural numbers (negative terms moved
across). -/
def gfL (n : ℕ) : ℕ := Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (b n) (bk n 2)) (bk n 4)) (Nat.mul 2 (bk n 6))) (bk n 8)) (bk n 10)) (bk n 12)) (ind n 14)

def gfR (n : ℕ) : ℕ := Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (bk n 1) (bk n 3)) (Nat.mul 2 (bk n 5))) (Nat.mul 2 (bk n 7))) (bk n 9)) (bk n 11)) (ind n 0)) (Nat.mul 3 (ind n 1))) (Nat.mul 6 (ind n 2))) (Nat.mul 9 (ind n 3))) (Nat.mul 11 (ind n 4))) (Nat.mul 13 (ind n 5))) (Nat.mul 15 (ind n 6))) (Nat.mul 13 (ind n 7))) (Nat.mul 11 (ind n 8))) (Nat.mul 10 (ind n 9))) (Nat.mul 7 (ind n 10))) (Nat.mul 2 (ind n 11))) (Nat.mul 2 (ind n 12))

def gfK : PLift ((allR 15 fun n => Nat.beq (gfL n) (gfR n)) = true) :=
  ⟨by decide +kernel⟩

/-- The coefficient identity of the g.f. below 15, from the kernel check. -/
theorem gf_low (n : ℕ) (hn : n < 15) :
    1 * (b (n) : ℚ) - 1 * (if 1 ≤ n then (b (n - 1) : ℚ) else 0) + 1 * (if 2 ≤ n then (b (n - 2) : ℚ) else 0) - 1 * (if 3 ≤ n then (b (n - 3) : ℚ) else 0) + 1 * (if 4 ≤ n then (b (n - 4) : ℚ) else 0) - 2 * (if 5 ≤ n then (b (n - 5) : ℚ) else 0) + 2 * (if 6 ≤ n then (b (n - 6) : ℚ) else 0) - 2 * (if 7 ≤ n then (b (n - 7) : ℚ) else 0) + 1 * (if 8 ≤ n then (b (n - 8) : ℚ) else 0) - 1 * (if 9 ≤ n then (b (n - 9) : ℚ) else 0) + 1 * (if 10 ≤ n then (b (n - 10) : ℚ) else 0) - 1 * (if 11 ≤ n then (b (n - 11) : ℚ) else 0) + 1 * (if 12 ≤ n then (b (n - 12) : ℚ) else 0) =
      (if n = 0 then (1 : ℚ) else 0) * 1 + (if n = 1 then (1 : ℚ) else 0) * 3 + (if n = 2 then (1 : ℚ) else 0) * 6 + (if n = 3 then (1 : ℚ) else 0) * 9 + (if n = 4 then (1 : ℚ) else 0) * 11 + (if n = 5 then (1 : ℚ) else 0) * 13 + (if n = 6 then (1 : ℚ) else 0) * 15 + (if n = 7 then (1 : ℚ) else 0) * 13 + (if n = 8 then (1 : ℚ) else 0) * 11 + (if n = 9 then (1 : ℚ) else 0) * 10 + (if n = 10 then (1 : ℚ) else 0) * 7 + (if n = 11 then (1 : ℚ) else 0) * 2 + (if n = 12 then (1 : ℚ) else 0) * 2 - (if n = 14 then (1 : ℚ) else 0) * 1 := by
  have h := (allR_iff _ _).1 gfK.down n hn
  rw [Nat.beq_eq] at h
  have hq := congrArg (Nat.cast : ℕ → ℚ) h
  simp only [gfL, gfR, Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
    Nat.cast_zero, cast_bk, cast_ind] at hq
  linarith

/-- The coefficient identity of the g.f. from 15 on, from the recurrence. -/
theorem gf_high (q : ℕ) :
    1 * (b (q + 15) : ℚ) - 1 * (if 1 ≤ q + 15 then (b (q + 15 - 1) : ℚ) else 0) + 1 * (if 2 ≤ q + 15 then (b (q + 15 - 2) : ℚ) else 0) - 1 * (if 3 ≤ q + 15 then (b (q + 15 - 3) : ℚ) else 0) + 1 * (if 4 ≤ q + 15 then (b (q + 15 - 4) : ℚ) else 0) - 2 * (if 5 ≤ q + 15 then (b (q + 15 - 5) : ℚ) else 0) + 2 * (if 6 ≤ q + 15 then (b (q + 15 - 6) : ℚ) else 0) - 2 * (if 7 ≤ q + 15 then (b (q + 15 - 7) : ℚ) else 0) + 1 * (if 8 ≤ q + 15 then (b (q + 15 - 8) : ℚ) else 0) - 1 * (if 9 ≤ q + 15 then (b (q + 15 - 9) : ℚ) else 0) + 1 * (if 10 ≤ q + 15 then (b (q + 15 - 10) : ℚ) else 0) - 1 * (if 11 ≤ q + 15 then (b (q + 15 - 11) : ℚ) else 0) + 1 * (if 12 ≤ q + 15 then (b (q + 15 - 12) : ℚ) else 0) =
      (if q + 15 = 0 then (1 : ℚ) else 0) * 1 + (if q + 15 = 1 then (1 : ℚ) else 0) * 3 + (if q + 15 = 2 then (1 : ℚ) else 0) * 6 + (if q + 15 = 3 then (1 : ℚ) else 0) * 9 + (if q + 15 = 4 then (1 : ℚ) else 0) * 11 + (if q + 15 = 5 then (1 : ℚ) else 0) * 13 + (if q + 15 = 6 then (1 : ℚ) else 0) * 15 + (if q + 15 = 7 then (1 : ℚ) else 0) * 13 + (if q + 15 = 8 then (1 : ℚ) else 0) * 11 + (if q + 15 = 9 then (1 : ℚ) else 0) * 10 + (if q + 15 = 10 then (1 : ℚ) else 0) * 7 + (if q + 15 = 11 then (1 : ℚ) else 0) * 2 + (if q + 15 = 12 then (1 : ℚ) else 0) * 2 - (if q + 15 = 14 then (1 : ℚ) else 0) * 1 := by
  have h : (b (q + 15) : ℤ) = b (q + 14) - b (q + 13) + b (q + 12) - b (q + 11) + 2 * b (q + 10) - 2 * b (q + 9) + 2 * b (q + 8) - b (q + 7) + b (q + 6) - b (q + 5) + b (q + 4) - b (q + 3) := b_recur (q + 0)
  have hq := congrArg (fun z : ℤ => (z : ℚ)) h
  push_cast at hq
  simp only [show q + 15 - 1 = q + 14 from Nat.add_sub_assoc (by decide : 1 ≤ 15) q, show q + 15 - 2 = q + 13 from Nat.add_sub_assoc (by decide : 2 ≤ 15) q, show q + 15 - 3 = q + 12 from Nat.add_sub_assoc (by decide : 3 ≤ 15) q, show q + 15 - 4 = q + 11 from Nat.add_sub_assoc (by decide : 4 ≤ 15) q, show q + 15 - 5 = q + 10 from Nat.add_sub_assoc (by decide : 5 ≤ 15) q, show q + 15 - 6 = q + 9 from Nat.add_sub_assoc (by decide : 6 ≤ 15) q, show q + 15 - 7 = q + 8 from Nat.add_sub_assoc (by decide : 7 ≤ 15) q, show q + 15 - 8 = q + 7 from Nat.add_sub_assoc (by decide : 8 ≤ 15) q, show q + 15 - 9 = q + 6 from Nat.add_sub_assoc (by decide : 9 ≤ 15) q, show q + 15 - 10 = q + 5 from Nat.add_sub_assoc (by decide : 10 ≤ 15) q, show q + 15 - 11 = q + 4 from Nat.add_sub_assoc (by decide : 11 ≤ 15) q, show q + 15 - 12 = q + 3 from Nat.add_sub_assoc (by decide : 12 ≤ 15) q, show 1 ≤ q + 15 from le_trans (by decide : 1 ≤ 15) (Nat.le_add_left 15 q), show 2 ≤ q + 15 from le_trans (by decide : 2 ≤ 15) (Nat.le_add_left 15 q), show 3 ≤ q + 15 from le_trans (by decide : 3 ≤ 15) (Nat.le_add_left 15 q), show 4 ≤ q + 15 from le_trans (by decide : 4 ≤ 15) (Nat.le_add_left 15 q), show 5 ≤ q + 15 from le_trans (by decide : 5 ≤ 15) (Nat.le_add_left 15 q), show 6 ≤ q + 15 from le_trans (by decide : 6 ≤ 15) (Nat.le_add_left 15 q), show 7 ≤ q + 15 from le_trans (by decide : 7 ≤ 15) (Nat.le_add_left 15 q), show 8 ≤ q + 15 from le_trans (by decide : 8 ≤ 15) (Nat.le_add_left 15 q), show 9 ≤ q + 15 from le_trans (by decide : 9 ≤ 15) (Nat.le_add_left 15 q), show 10 ≤ q + 15 from le_trans (by decide : 10 ≤ 15) (Nat.le_add_left 15 q), show 11 ≤ q + 15 from le_trans (by decide : 11 ≤ 15) (Nat.le_add_left 15 q), show 12 ≤ q + 15 from le_trans (by decide : 12 ≤ 15) (Nat.le_add_left 15 q), show ¬ q + 15 = 0 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0 < 15) (Nat.le_add_left 15 q)), show ¬ q + 15 = 1 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 1 < 15) (Nat.le_add_left 15 q)), show ¬ q + 15 = 2 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 2 < 15) (Nat.le_add_left 15 q)), show ¬ q + 15 = 3 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 3 < 15) (Nat.le_add_left 15 q)), show ¬ q + 15 = 4 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 4 < 15) (Nat.le_add_left 15 q)), show ¬ q + 15 = 5 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 5 < 15) (Nat.le_add_left 15 q)), show ¬ q + 15 = 6 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 6 < 15) (Nat.le_add_left 15 q)), show ¬ q + 15 = 7 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 7 < 15) (Nat.le_add_left 15 q)), show ¬ q + 15 = 8 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 8 < 15) (Nat.le_add_left 15 q)), show ¬ q + 15 = 9 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 9 < 15) (Nat.le_add_left 15 q)), show ¬ q + 15 = 10 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 10 < 15) (Nat.le_add_left 15 q)), show ¬ q + 15 = 11 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 11 < 15) (Nat.le_add_left 15 q)), show ¬ q + 15 = 12 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 12 < 15) (Nat.le_add_left 15 q)), show ¬ q + 15 = 14 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 14 < 15) (Nat.le_add_left 15 q)), if_true, if_false]
  linear_combination (1) * hq

open PowerSeries in
/-- The denominator times A, as a sum of monomials. -/
theorem gf_den (A : ℚ⟦X⟧) : A * ((X - 1) ^ 2 * (X ^ 2 + 1) * (X ^ 4 + 1) * (X ^ 4 + X ^ 3 + X ^ 2 + X + 1)) = C 1 * A - C 1 * (A * X ^ 1) + C 1 * (A * X ^ 2) - C 1 * (A * X ^ 3) + C 1 * (A * X ^ 4) - C 2 * (A * X ^ 5) + C 2 * (A * X ^ 6) - C 2 * (A * X ^ 7) + C 1 * (A * X ^ 8) - C 1 * (A * X ^ 9) + C 1 * (A * X ^ 10) - C 1 * (A * X ^ 11) + C 1 * (A * X ^ 12) := by
  simp only [map_ofNat, map_one]
  ring

open PowerSeries in
/-- The numerator as a sum of monomials. -/
theorem gf_num : (-X ^ 14 + 2 * X ^ 12 + 2 * X ^ 11 + 7 * X ^ 10 + 10 * X ^ 9 + 11 * X ^ 8 + 13 * X ^ 7 + 15 * X ^ 6 + 13 * X ^ 5 + 11 * X ^ 4 + 9 * X ^ 3 + 6 * X ^ 2 + 3 * X + 1 : ℚ⟦X⟧) = X ^ 0 * C 1 + X ^ 1 * C 3 + X ^ 2 * C 6 + X ^ 3 * C 9 + X ^ 4 * C 11 + X ^ 5 * C 13 + X ^ 6 * C 15 + X ^ 7 * C 13 + X ^ 8 * C 11 + X ^ 9 * C 10 + X ^ 10 * C 7 + X ^ 11 * C 2 + X ^ 12 * C 2 - X ^ 14 * C 1 := by
  simp only [map_ofNat, map_one]
  ring

open PowerSeries in
/-- The generating function. -/
theorem gf : PowerSeries.mk (fun n => (a n : ℚ)) * ((X - 1) ^ 2 * (X ^ 2 + 1) * (X ^ 4 + 1) * (X ^ 4 + X ^ 3 + X ^ 2 + X + 1)) =
      -X ^ 14 + 2 * X ^ 12 + 2 * X ^ 11 + 7 * X ^ 10 + 10 * X ^ 9 + 11 * X ^ 8 + 13 * X ^ 7 + 15 * X ^ 6 + 13 * X ^ 5 + 11 * X ^ 4 + 9 * X ^ 3 + 6 * X ^ 2 + 3 * X + 1 := by
  set A : ℚ⟦X⟧ := PowerSeries.mk (fun n => (a n : ℚ)) with hA
  rw [gf_den A, gf_num]
  ext n
  have hc : ∀ k, coeff k A = (b k : ℚ) := fun k => by rw [hA, coeff_mk, a_eq_b]
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_C, coeff_X_pow, coeff_mul_X_pow', hc]
  rcases Nat.lt_or_ge n 15 with hn | hn
  · linarith [gf_low n hn]
  · obtain ⟨q, rfl⟩ : ∃ q, n = q + 15 := ⟨n - 15, by omega⟩
    linarith [gf_high q]

end Count

open PowerSeries in
/-- The generating function. -/
theorem gf : PowerSeries.mk (fun n => (a n : ℚ)) * ((X - 1) ^ 2 * (X ^ 2 + 1) * (X ^ 4 + 1) * (X ^ 4 + X ^ 3 + X ^ 2 + X + 1)) =
      -X ^ 14 + 2 * X ^ 12 + 2 * X ^ 11 + 7 * X ^ 10 + 10 * X ^ 9 + 11 * X ^ 8 + 13 * X ^ 7 + 15 * X ^ 6 + 13 * X ^ 5 + 11 * X ^ 4 + 9 * X ^ 3 + 6 * X ^ 2 + 3 * X + 1 := Count.gf

/-- The recurrence. -/
theorem recur : ∀ n : ℕ, 14 < n → (a n : ℤ) = a (n - 1) - a (n - 2) + a (n - 3) - a (n - 4) + 2 * a (n - 5) - 2 * a (n - 6) + 2 * a (n - 7) - a (n - 8) + a (n - 9) - a (n - 10) + a (n - 11) - a (n - 12) := Count.recur

/-- Controls: the entry's data a(0..49). -/
theorem controls : (List.range 50).map a =
    [1, 4, 9, 15, 20, 25, 32, 37, 40, 45, 51, 56, 61, 66, 72, 78, 81, 86, 92, 96, 102, 107, 113, 119, 121, 127, 133, 137, 143, 147, 154, 160, 162, 168, 173, 178, 184, 188, 195, 200, 203, 209, 214, 219, 224, 229, 236, 241, 244, 249] := Count.controls

/-- The step a(n + 40) = a(n) + 204 for n ≥ 3. -/
theorem a_step (n : ℕ) (hn : 3 ≤ n) : a (n + 40) = a n + 204 := Count.a_step n hn

/-- The closed form per residue of n mod 40, for n ≥ 3. -/
theorem a_closed (k : ℕ) :
    a (40 * k + 3) = 204 * k + 15 ∧
    a (40 * k + 4) = 204 * k + 20 ∧
    a (40 * k + 5) = 204 * k + 25 ∧
    a (40 * k + 6) = 204 * k + 32 ∧
    a (40 * k + 7) = 204 * k + 37 ∧
    a (40 * k + 8) = 204 * k + 40 ∧
    a (40 * k + 9) = 204 * k + 45 ∧
    a (40 * k + 10) = 204 * k + 51 ∧
    a (40 * k + 11) = 204 * k + 56 ∧
    a (40 * k + 12) = 204 * k + 61 ∧
    a (40 * k + 13) = 204 * k + 66 ∧
    a (40 * k + 14) = 204 * k + 72 ∧
    a (40 * k + 15) = 204 * k + 78 ∧
    a (40 * k + 16) = 204 * k + 81 ∧
    a (40 * k + 17) = 204 * k + 86 ∧
    a (40 * k + 18) = 204 * k + 92 ∧
    a (40 * k + 19) = 204 * k + 96 ∧
    a (40 * k + 20) = 204 * k + 102 ∧
    a (40 * k + 21) = 204 * k + 107 ∧
    a (40 * k + 22) = 204 * k + 113 ∧
    a (40 * k + 23) = 204 * k + 119 ∧
    a (40 * k + 24) = 204 * k + 121 ∧
    a (40 * k + 25) = 204 * k + 127 ∧
    a (40 * k + 26) = 204 * k + 133 ∧
    a (40 * k + 27) = 204 * k + 137 ∧
    a (40 * k + 28) = 204 * k + 143 ∧
    a (40 * k + 29) = 204 * k + 147 ∧
    a (40 * k + 30) = 204 * k + 154 ∧
    a (40 * k + 31) = 204 * k + 160 ∧
    a (40 * k + 32) = 204 * k + 162 ∧
    a (40 * k + 33) = 204 * k + 168 ∧
    a (40 * k + 34) = 204 * k + 173 ∧
    a (40 * k + 35) = 204 * k + 178 ∧
    a (40 * k + 36) = 204 * k + 184 ∧
    a (40 * k + 37) = 204 * k + 188 ∧
    a (40 * k + 38) = 204 * k + 195 ∧
    a (40 * k + 39) = 204 * k + 200 ∧
    a (40 * k + 40) = 204 * k + 203 ∧
    a (40 * k + 41) = 204 * k + 209 ∧
    a (40 * k + 42) = 204 * k + 214 := Count.a_closed k

open PowerSeries in
/-- main of the statement, word for word. -/
theorem conjecture :
    PowerSeries.mk (fun n => (a n : ℚ)) * ((X - 1) ^ 2 * (X ^ 2 + 1) * (X ^ 4 + 1) * (X ^ 4 + X ^ 3 + X ^ 2 + X + 1)) =
      -X ^ 14 + 2 * X ^ 12 + 2 * X ^ 11 + 7 * X ^ 10 + 10 * X ^ 9 + 11 * X ^ 8 + 13 * X ^ 7 + 15 * X ^ 6 + 13 * X ^ 5 + 11 * X ^ 4 + 9 * X ^ 3 + 6 * X ^ 2 + 3 * X + 1 ∧
    ∀ n : ℕ, 14 < n → (a n : ℤ) = a (n - 1) - a (n - 2) + a (n - 3) - a (n - 4) + 2 * a (n - 5) - 2 * a (n - 6) + 2 * a (n - 7) - a (n - 8) + a (n - 9) - a (n - 10) + a (n - 11) - a (n - 12) :=
  ⟨gf, recur⟩

end OMA.S_oeis_a313265

theorem OMA.solution : type_of% @OMA.S_oeis_a313265.main :=
  OMA.S_oeis_a313265.conjecture
