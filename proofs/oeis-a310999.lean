import OMAStatements.S_oeis_a310999

namespace OMA.S_oeis_a310999






/-- The vertex of class s in the cell (x, y) of the translation lattice is (x, y, s). -/
abbrev V := ℤ × ℤ × Fin 20

/-- Field k of the B-bit fields packed in the natural number T, as stored. The table accessors call
the kernel's natural number primitives directly: through the operators' type-class instances the
kernel decisions take more memory. -/
def tgetN (T B k : ℕ) : ℕ := Nat.mod (Nat.shiftRight T (Nat.mul B k)) (Nat.pow 2 B)

/-- Field k of the B-bit fields packed in T, each stored as value + off. -/
def tget (T B off k : ℕ) : ℤ := Int.subNatNat (tgetN T B k) off

def CcT (s : ℕ) : ℕ :=
  match s with
  | 0 => 10904418003982273706
  | 1 => 9838865149560514135
  | 2 => 8609082220475807590
  | 3 => 9761703485393897591
  | 4 => 10991186110365337992
  | 5 => 6159763196762993427
  | 6 => 9684542984894982792
  | 7 => 8454760119966349960
  | 8 => 6072993926712227396
  | 9 => 10914024510354795161
  | 10 => 7388944482265613365
  | 11 => 6159161553180906820
  | 12 => 7379336812225390165
  | 13 => 7302476551683667797
  | 14 => 7302176311726475366
  | 15 => 8531921719976892791
  | 16 => 9761403245436705160
  | 17 => 4929680027721094451
  | 18 => 7225314951673124966
  | 19 => 6072693686755034965
  | _ => 0

/-- The potential t is Ac t * x + Bc t * y + Cc s t at (x, y, s) (packed tables). -/
def Ac (i : Fin 16) : ℤ := tget 3777057663291376418 4 8 i.val

def Bc (i : Fin 16) : ℤ := tget 10002193276528108358 4 8 i.val

def Cc (s : Fin 20) (i : Fin 16) : ℤ := tget (CcT s.val) 4 8 i.val

/-- The potential t at v. -/
def pot (v : V) (i : Fin 16) : ℤ := Ac i * v.1 + Bc i * v.2.1 + Cc v.2.2 i

/-- The largest potential at v. -/
def F (v : V) : ℤ := max (max (max (max (max (max (max (max (max (max (max (max (max (max (max (pot v 0) (pot v 1)) (pot v 2)) (pot v 3)) (pot v 4)) (pot v 5)) (pot v 6)) (pot v 7)) (pot v 8)) (pot v 9)) (pot v 10)) (pot v 11)) (pot v 12)) (pot v 13)) (pot v 14)) (pot v 15)

theorem le_F0 (v : V) : pot v 0 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_refl _)))))))))))))))
theorem le_F1 (v : V) : pot v 1 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_right _ _))))))))))))))
theorem le_F2 (v : V) : pot v 2 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_right _ _)))))))))))))
theorem le_F3 (v : V) : pot v 3 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_right _ _))))))))))))
theorem le_F4 (v : V) : pot v 4 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_right _ _)))))))))))
theorem le_F5 (v : V) : pot v 5 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_right _ _))))))))))
theorem le_F6 (v : V) : pot v 6 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_right _ _)))))))))
theorem le_F7 (v : V) : pot v 7 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_right _ _))))))))
theorem le_F8 (v : V) : pot v 8 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_right _ _)))))))
theorem le_F9 (v : V) : pot v 9 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_right _ _))))))
theorem le_F10 (v : V) : pot v 10 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_right _ _)))))
theorem le_F11 (v : V) : pot v 11 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_right _ _))))
theorem le_F12 (v : V) : pot v 12 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_right _ _)))
theorem le_F13 (v : V) : pot v 13 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_right _ _))
theorem le_F14 (v : V) : pot v 14 ≤ F v := le_max_of_le_left (le_max_right _ _)
theorem le_F15 (v : V) : pot v 15 ≤ F v := le_max_right _ _

theorem le_F (v : V) (i : Fin 16) : pot v i ≤ F v := by
  fin_cases i
  exacts [le_F0 v, le_F1 v, le_F2 v, le_F3 v, le_F4 v, le_F5 v, le_F6 v, le_F7 v, le_F8 v, le_F9 v, le_F10 v, le_F11 v, le_F12 v, le_F13 v, le_F14 v, le_F15 v]

theorem F_le (v : V) (t : ℤ) (h0 : pot v 0 ≤ t) (h1 : pot v 1 ≤ t) (h2 : pot v 2 ≤ t) (h3 : pot v 3 ≤ t) (h4 : pot v 4 ≤ t) (h5 : pot v 5 ≤ t) (h6 : pot v 6 ≤ t) (h7 : pot v 7 ≤ t) (h8 : pot v 8 ≤ t) (h9 : pot v 9 ≤ t) (h10 : pot v 10 ≤ t) (h11 : pot v 11 ≤ t) (h12 : pot v 12 ≤ t) (h13 : pot v 13 ≤ t) (h14 : pot v 14 ≤ t) (h15 : pot v 15 ≤ t) : F v ≤ t :=
  max_le (max_le (max_le (max_le (max_le (max_le (max_le (max_le (max_le (max_le (max_le (max_le (max_le (max_le (max_le (h0) h1) h2) h3) h4) h5) h6) h7) h8) h9) h10) h11) h12) h13) h14) h15

theorem F_le_all (v : V) (t : ℤ) (h : ∀ i, pot v i ≤ t) : F v ≤ t :=
  F_le v t (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7) (h 8) (h 9) (h 10) (h 11) (h 12) (h 13) (h 14) (h 15)

theorem max_ex {v : V} {a b : ℤ} (ha : ∃ i, a = pot v i) (hb : ∃ i, b = pot v i) :
    ∃ i, max a b = pot v i := by
  rcases max_choice a b with h | h <;> rw [h] <;> assumption

theorem exists_F (v : V) : ∃ i, F v = pot v i :=
  max_ex (max_ex (max_ex (max_ex (max_ex (max_ex (max_ex (max_ex (max_ex (max_ex (max_ex (max_ex (max_ex (max_ex (max_ex (⟨0, rfl⟩) ⟨1, rfl⟩) ⟨2, rfl⟩) ⟨3, rfl⟩) ⟨4, rfl⟩) ⟨5, rfl⟩) ⟨6, rfl⟩) ⟨7, rfl⟩) ⟨8, rfl⟩) ⟨9, rfl⟩) ⟨10, rfl⟩) ⟨11, rfl⟩) ⟨12, rfl⟩) ⟨13, rfl⟩) ⟨14, rfl⟩) ⟨15, rfl⟩

/-- The level of class s beyond which the far argument runs (the near box of class s covers the rest). -/
def R0N (s : Fin 20) : ℕ := tgetN 823947875825185987473522117401 5 s.val

def R0c (s : Fin 20) : ℤ := (R0N s : ℤ)

/-- The pairs (class s, potential t) and the classes whose rule, far, side and near checks are made;
the others follow by the symmetry sig. -/
def repB (s : Fin 20) (t : Fin 16) : Bool := decide (tgetN 234633951898112278947995067615998210405967646624810563061076459174928367805449957024653438353407 1 (s.val * 16 + t.val) = 1)

def repC (s : Fin 20) : Bool := decide (tgetN 603135 1 s.val = 1)

/-- A symmetry of order 2 of the graph that fixes v0 and permutes the potentials:
(x, y, s) ↦ ((-1) x + (-1) y + tauX s, 0 x + 1 y + tauY s, piS s), and potential t goes to rhoP t. -/
def piS (s : Fin 20) : Fin 20 := ⟨tgetN 752803293525951908831532985682 5 s.val % 20, Nat.mod_lt _ (by norm_num)⟩

def tauX (s : Fin 20) : ℤ := tget 568907348635343913514872 4 8 s.val

def tauY (s : Fin 20) : ℤ := tget 644760437127802226509960 4 8 s.val

def rhoP (t : Fin 16) : Fin 16 := ⟨tgetN 12379813738877118345 4 t.val % 16, Nat.mod_lt _ (by norm_num)⟩

def sig (v : V) : V :=
  ((-1) * v.1 + (-1) * v.2.1 + tauX v.2.2, 0 * v.1 + 1 * v.2.1 + tauY v.2.2, piS v.2.2)

/-- The change of the potential j along the edge e. -/
def dl (e : Fin 20 × Fin 20 × ℤ × ℤ) (j : Fin 16) : ℤ := Ac j * e.2.2.1 + Bc j * e.2.2.2 + Cc e.2.1 j - Cc e.1 j

/-- Along an edge e the potential j changes by dl e j. -/
theorem shift (x y : ℤ) (e : Fin 20 × Fin 20 × ℤ × ℤ) (j : Fin 16) :
    pot (x + e.2.2.1, y + e.2.2.2, e.2.1) j = pot (x, y, e.1) j + dl e j := by
  simp only [pot, dl]
  ring

theorem pair_of {a f b : ℤ} (hl : a ≤ f) (hf : f = b) : a ≤ b + 0 := by omega

theorem bound_of {r f b : ℤ} (hr : r < f) (hf : f = b) : r + 1 ≤ b := by omega

theorem not_pair2 {a b : ℤ} (h : ¬ a ≤ b + (-2)) : b ≤ a + 1 := by omega

/-- Three facts pot a_k ≤ pot b_k + t_k and a bound r ≤ pot i0 at (x, y, s), with multipliers
whose x and y parts cancel and whose constants add up to a positive number, cannot hold together. -/
theorem farkas (x y : ℤ) (s : Fin 20) (a1 b1 a2 b2 a3 b3 i0 : Fin 16) (t1 t2 t3 r l1 l2 l3 l0 : ℤ)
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
def nb (t : Fin 16) (k : Fin 4) : Fin 16 :=
  ⟨(tget 109003972753610367004718047107273285645172858510188119363137771851434179953135 4 0 (t.val * 4 + k.val)).toNat % 16, Nat.mod_lt _ (by norm_num)⟩

/-- The slot k of t holds another potential. -/
def real (t : Fin 16) (k : Fin 4) : Bool := decide (nb t k ≠ t)

/-- The potential t is a facet: a slot on each side cannot both come within 1 of t beyond R0c. -/
def facetB (t : Fin 16) : Bool := decide (tget 31611 1 0 t.val = 1)

/-- The potential j is neither t nor in a slot of t. -/
def nonadj (t j : Fin 16) : Bool :=
  decide (j ≠ t) && decide (j ≠ nb t 0) && decide (j ≠ nb t 1) && decide (j ≠ nb t 2) && decide (j ≠ nb t 3)

/-- Certificates of the far facts, the same for every class: for maximal potential t and a potential
j that is not a neighbor of t, the fields k1, k2, m1, m2, m0, mj of entry t * 16 + j give the facts
pot k1 ≤ pot t, pot k2 ≤ pot t, R0c s + 1 ≤ pot t and pot t ≤ pot j + 1 with multipliers m1, m2, m0, mj. -/
def fd (t j : Fin 16) (f : ℕ) : ℤ := tget 238171412419969650024985075326586655610281790470698294824333002716889371913453527488920781904466167065378735452266945964885349194589929246666001946646051584514945956925981985672721805755802961706604319715949183122007665578864847378774132048754962839586715054387859964439988976439054059995986182400868114956597043579409217097011780215382289672400186472918505558561557079172440292686871451110049550577198765547851721625326818831837692412087867625229960722019593677930954985765940754490391804491475125555926843347127424474582065162040375433193177147274650993916644154922201959621637073070353596472797783252941944593111490406030558683727685151416561050072905406241537813496343829477184083444744759735957285549262468094324998959001189338456356303063279617818440021994000598639144987236249905506835345415282620410375702547511159081316074776244870004441659720064295355025976390940588183022213426279958541410663794777847909248856857628861647260673898207792934379250353990117590523060399497612020567206410617404579938256258855755215893107750457947415407498517175245245290906614677033963393801780181406796185322064933505322049730078611409783299827502012470367145887297094214983666294964661130474635118331334767314611301902274682018913016446984532983889490426448914021090295068703753848408547229703255391229046416663736334179265058230678977926181252051768162755824712753196508481669521694680838743933831028591286384858333774554399639577188745257483413032622056889208322955303780236485176627592019812071243300564242915131137991801795721331489872080944335902001891026601318745059364263804665067459720817618185451440849853819137260761305919690089483573292733432697510846958973988189614275809017285202276240308282442641832026422618377026142623822722895060029343809072915473617223784806274589942624072190052890833869676493029012038307431175821364487640127386777573557497401905616196897053275185867194609240717683522693642390787894781464726723274564034305763113967823045797230999002881981829940313072517244751030958900883875364803637027434056537226124596845303017133976373153526063913780755129673519256503410572559964032753373891698911376278372039532266801009784103650473566223752959929380582539882665133812302017518947495399792236148150660338922952263016583126104960757851689954385767878878265720145244814980694500019372669148370327834232724728370633318115473796456497124375312700806878342877147655718476351333330997481427631879903246122567239833408898252410000989977603178881468268310183862419519300565153473681796479505761498664662639993596356607565075767592238008269311977314147041204008590138859728753165122986724484200436720449182394726514278377817889774996036402803333333042622133035177335849775649583346745608312450178276905700597574502577644392293571010378394994229415230717020267924612992586370670954010991712447968057811127192064648164700926627119704933773958902929130560590292824660233538975048200445371727391332211256066522878987525894732028105548599598177095039097375924123547286592660555176328059136613373368591007180036511364326112144396273043021549965450153175944590400332072619124537379281128023736451721401526491240999554982770974253255359304916795373421400970063917838520410348587453342858924627867506347465982059005435495414695469120 7 64 ((t.val * 16 + j.val) * 6 + f)

def fk1 (t j : Fin 16) : Fin 16 := ⟨(fd t j 0).toNat % 16, Nat.mod_lt _ (by norm_num)⟩

def fk2 (t j : Fin 16) : Fin 16 := ⟨(fd t j 1).toNat % 16, Nat.mod_lt _ (by norm_num)⟩

/-- The x and y parts of the far certificate of (t, j) cancel. -/
def farXY (t j : Fin 16) : Bool :=
  decide (0 ≤ fd t j 2 ∧ 0 ≤ fd t j 3 ∧ 0 ≤ fd t j 5 ∧ 0 ≤ fd t j 4 ∧
    fd t j 2 * (Ac (fk1 t j) - Ac t) + fd t j 3 * (Ac (fk2 t j) - Ac t) + fd t j 5 * (Ac t - Ac j) -
      fd t j 4 * Ac t = 0 ∧
    fd t j 2 * (Bc (fk1 t j) - Bc t) + fd t j 3 * (Bc (fk2 t j) - Bc t) + fd t j 5 * (Bc t - Bc j) -
      fd t j 4 * Bc t = 0)

/-- The constants of the far certificate of (t, j) at class s add up to a positive number. -/
def farC (s : Fin 20) (t j : Fin 16) : Bool :=
  decide (0 < fd t j 2 * (Cc s (fk1 t j) - Cc s t - 0) + fd t j 3 * (Cc s (fk2 t j) - Cc s t - 0) +
    fd t j 5 * (Cc s t - Cc s j - 1) + fd t j 4 * (R0c s + 1 - Cc s t))

/-- The far certificates of the maximal potential t are valid. -/
def farsOK (t : Fin 16) : Bool :=
  (List.finRange 16).all fun j => !nonadj t j || (farXY t j && (List.finRange 20).all fun s => !repB s t || farC s t j)

/-- Beyond F = R0c s, a potential that is not a neighbor of a maximal potential t has slack at least 2. -/
theorem far (s : Fin 20) (t j : Fin 16) (hxy : farXY t j = true) (hc0 : farC s t j = true) (x y : ℤ)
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
def sd (t : Fin 16) (i f : ℕ) : ℤ := tget 48239311837861151190079930766163794280986651750951170413101264514762986971986502381011217967827683350375070232801723944368901895485803549582674624176157272805118827238901623625461880375845566122371348300434348838933026136053713037332508549939638457701780367176901302103584405473084066814763497081510691057970917868571856955272295257825961127311937133139231424506674195752731569033371814857376914761852434635220893929875121252718830399261987792649558570050599942640513664306741904645738799042442889076899979765938257068949872331043303985746203434466398779117575117517169900570656 6 32 ((t.val * 4 + i) * 5 + f)

def sk (t : Fin 16) (i : ℕ) : Fin 16 := ⟨(sd t i 0).toNat % 16, Nat.mod_lt _ (by norm_num)⟩

def sideXY (t : Fin 16) (kl kr : Fin 4) (i : ℕ) : Bool :=
  decide (0 ≤ sd t i 1 ∧ 0 ≤ sd t i 2 ∧ 0 ≤ sd t i 3 ∧ 0 ≤ sd t i 4 ∧
    sd t i 1 * (Ac (sk t i) - Ac t) + sd t i 2 * (Ac t - Ac (nb t kl)) + sd t i 3 * (Ac t - Ac (nb t kr)) -
      sd t i 4 * Ac t = 0 ∧
    sd t i 1 * (Bc (sk t i) - Bc t) + sd t i 2 * (Bc t - Bc (nb t kl)) + sd t i 3 * (Bc t - Bc (nb t kr)) -
      sd t i 4 * Bc t = 0)

def sideC (s : Fin 20) (t : Fin 16) (kl kr : Fin 4) (i : ℕ) : Bool :=
  decide (0 < sd t i 1 * (Cc s (sk t i) - Cc s t - 0) + sd t i 2 * (Cc s t - Cc s (nb t kl) - 1) +
    sd t i 3 * (Cc s t - Cc s (nb t kr) - 1) + sd t i 4 * (R0c s + 1 - Cc s t))

def sideOK (t : Fin 16) (kl kr : Fin 4) (i : ℕ) : Bool :=
  !(real t kl && real t kr) || (sideXY t kl kr i && (List.finRange 20).all fun s => !repB s t || sideC s t kl kr i)

/-- All side certificates are valid. -/
def sidesOK : Bool :=
  (List.finRange 16).all fun t =>
    !facetB t || (sideOK t 0 2 0 && sideOK t 0 3 1 && sideOK t 1 2 2 && sideOK t 1 3 3)

/-- Beyond F = R0c s, a facet t has no slot on each side within 1 of it. -/
theorem side (s : Fin 20) (t : Fin 16) (kl kr : Fin 4) (i : ℕ) (hxy : sideXY t kl kr i = true)
    (hc0 : sideC s t kl kr i = true) (x y : ℤ) (hL : pot (x, y, s) t ≤ pot (x, y, s) (nb t kl) + 1)
    (hR : pot (x, y, s) t ≤ pot (x, y, s) (nb t kr) + 1) (h : F (x, y, s) = pot (x, y, s) t)
    (hF : R0c s < F (x, y, s)) : False := by
  have q := of_decide_eq_true hxy
  exact farkas x y s (sk t i) t t (nb t kl) t (nb t kr) t 0 1 1 (R0c s + 1) (sd t i 1) (sd t i 2) (sd t i 3)
    (sd t i 4) ⟨q.1, q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2.1, q.2.2.2.2.2, of_decide_eq_true hc0⟩
    (pair_of (le_F _ _) h) hL hR (bound_of hF h)

/-- The edges of E by position p: source and target class, cell offset, and the potential changes dl
(entry p * 16 + j). -/
def srcv (p : ℕ) : ℕ := tgetN 1545575468789262641922922624807839775090973283531416871884978281043052089620130970251978521719955486287668702413324288 5 p

def tgtv (p : ℕ) : ℕ := tgetN 1453969036510563277325694382867412923391533996759341826255329984148373556687982396163725102446468025454837153697210529 5 p

def tgtF (p : ℕ) : Fin 20 := ⟨tgtv p % 20, Nat.mod_lt _ (by norm_num)⟩

def dxv (p : ℕ) : ℤ := tget 4449973488825608660402298214081663319064628692354494605498871037159760395869474564162907043704 4 8 p

def dyv (p : ℕ) : ℤ := tget 4449965034201108092278989247288184372372193511975425514926737538568279928509289205625730467959 4 8 p

/-- dlv p j + 8, as a natural number (the rule checks compare naturals). -/
def dlvN (p : ℕ) (j : Fin 16) : ℕ := tgetN 328739043215912700191221926749019897150635806690859256381519245995628183368442270950367275083449549190898891280556617210813415397761494818836644324233772589671402331188673824419113170618007276361552460522631602661113507011375848380504123616757763857216234730935743170264857075683476376561970101562320212543422335039443322703178143284504758408613172308188449898531373205070290674818548823318258721360155082831333359186715781699982158031696867116150226618827529983015635235548573613635052351675670127414086278972192326622344524320629669492464389732451803593295984852404117592875197398059828209594702238350483088239102568898795512841481775964075323235043393344126863677694712451577052802969769122965503916772630820972355307344216511479400821592863789614045610182129329986936313862210476796644135881001562001231130564640447989690246341531893081262361625323889015093463352195565524623610877338106474575578110823409951386514087011204471741538621581983944064278301163188835548286989077697088377125713020403589692035384695823191543912619031770083093608445974859177914027119843309167580696509539067221900477712146188583353302955290134850085677024684043773853402666466452060372227022454924367586184356928131355561157339845551029080044439925357091485753525214424036212173620200900350938762221766412289453304005842695438717664055378386599414521634568746289691495010253152661313299080171051222756451589235503992414194378327599411917997313043551520873527685404867511824620386162039369396258082470249329722511922333559 4 (p * 16 + j.val)

def dlv (p : ℕ) (j : Fin 16) : ℤ := (dlvN p j : ℤ) - 8

/-- The edge tables agree with the edges of a list l from position p on, every edge moves, and every
potential changes by at most one along every edge. -/
def dlOKl : List (Fin 20 × Fin 20 × ℤ × ℤ) → ℕ → Bool
  | [], _ => true
  | e :: l, p => decide (srcv p = e.1.val ∧ tgtv p = e.2.1.val ∧ dxv p = e.2.2.1 ∧ dyv p = e.2.2.2 ∧
        (e.2.2.1 ≠ 0 ∨ e.2.2.2 ≠ 0 ∨ e.1 ≠ e.2.1)) &&
      ((List.finRange 16).all fun j => decide (dlv p j = dl e j ∧ dl e j ≤ 1 ∧ -dl e j ≤ 1)) && dlOKl l (p + 1)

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
def padOK (t : Fin 16) (c0 c1 c2 c3 : ℕ) : Bool :=
  (real t 0 || decide (c0 = 0)) && (real t 1 || decide (c1 = 0)) && (real t 2 || decide (c2 = 0)) &&
    (real t 3 || decide (c3 = 0))

def closeL (t : Fin 16) (c0 c1 : ℕ) : Bool := (real t 0 && decide (c0 ≤ 1)) || (real t 1 && decide (c1 ≤ 1))

def closeR (t : Fin 16) (c2 c3 : ℕ) : Bool := (real t 2 && decide (c2 ≤ 1)) || (real t 3 && decide (c3 ≤ 1))

def adm (t : Fin 16) (c0 c1 c2 c3 : ℕ) : Bool :=
  padOK t c0 c1 c2 c3 && (!facetB t || !closeL t c0 c1 || !closeR t c2 c3)

/-- Descent rules beyond F = R0c s, one word of 29 bits per class s, potential t and admissible
pattern (c0, c1, c2, c3), at position POFF t + (the rank of the pattern among the admissible patterns
of t): kind 0 names an edge by its position in E; kind 1 is a Farkas certificate: multipliers m1, m2,
m3 of the slot facts of slots k1, k2, k3 (slack ≥ c for a multiplier ≥ 0, slack ≤ c for a negative
multiplier, where c ≤ 1) and l0 ≥ 0 of the bound R0c s + 1 ≤ pot t, whose x and y parts cancel and
whose constants add up to a positive number; kind 2 is a line of slot k1 without lattice points
(modulus l0). Fields from bit 0: kind (2 bits), edge position (7), k1, k2, k3 (2 each), m1, m2, m3
(4 each, stored as value + 8), l0 (2). -/
def ruleT : ℕ := 39906580477275088838416497949953352666461690715710750620205775418490280205738437366884172623982703908050950476917653184046416000781294177968071655262277390761302659959932685718627637775949089986177455857198497393735961581951531646296883333037359694941134964539345104371467516176401010529361122186345373668882155776684897649177083537276313385346981876067704656114475369206589993313236936274291228185399684461032770084168794452177146001646145499748316977619539066192494119164056278140297192324819809261671508685605479460527753164083065159304115456424432029403512237623858714924212476710361337009319763694747434698042437949166739664564733165530264870534717262422669270062087019304034569676129870079049391128622055987787818308723820446664762352087142917047777462075972738751188979041391733222909805097018434379720387972745986518633839462475928488568746414205311134666901083190139238092604712921144301163143785425689106411501846169779255226440738248245471943201115544743716593773074213118881546685828625767303690654194724257880536115790943000675374878810805758880528137926087829132874556930334690790907298979387337427793555628625918111911395185342835137714738962041658467843662077333794573620729579007950800966519358548157942047345416896440486475226822661988331441013290684731520051394561625624815171532984721717274009471361429208345687871996778495802667453921584547379187282828185496780100993344773113378518605705407015223477125516479147887391437678200405952281799640268152483046824815211078344976035450501991664670451738743386666339660265622407376122329960403380714304582589382367284046554530647111552633720407102198853322253359025999900575454460687210946012046027266187131757175144512346357358482758150063097255819753404925346768243522772961626646743662366218522860738540419458755552104656249543461470260231348754995589145858242817288050077934369399816715349464501521706207735585812705483128113123717740962510077112272872991400894987148435257932545144052203362179553857020030818069516098560268654512501898502810234811168390911398144246561476903616565814308226656640491516287375603141520447061695516693061065931968472292787019346878453557250320131454566328245834257918303149741096904053186059297491570447747182400020431002655715956805904061377822417454650301135300708283975508334726360145201908077233361051471540805768677730759836700489139874293310814999829663620625109332671496977397953253091901844788425028624055506582354001342740421254947539489881398767482212401902995820566943502267884820487486628579529593362753134017119111285624950042835763594647909531077363008731396306927396483120660193809475986931200865259722704000089222739328723944949821431982354958505442936229873527119907669738273839282257905881040799045741448561419396608265368440113667522996769049615958576661896774647746880673402002274714283362926750238508019081913991782465151293089591221583253229568336592611709795254422925111090383658838084484606384688509112800720571242951702482271352624685272301927352386914254270346972848172704655774374401935253543884311214157163259310102884224337239318091467049206614867209367677533461258645057269611859220334176859583000532551062465320848945700455109564794822698372151662562650737980170301020887953180011186791930776724760547572958659373876472338951080080381616131024445464520601805179075470751541833596100712829253593443255109378198879598797735222731421236527637969386124345551555042578764358887252369632699254813234454486419588863123265622039731689535183874745577630059560655417596698174091661310810695958382239168572566222181511546861724954056970425622571068076135175248285047035594280458771354650540581791824937750639639522270363216467474573588187130469076890114458174072431373473914821151792009390383884355876384948000698801731267731564461163516290680192949521677112614150489551761536682002024055129823129267628427169906868041211425076409201322285781121087821042682820383465750445086030203231637893943652550117239713467344761977981506039854038234269549279317070396893340180096797357891010594551363602538797290749895416557328108995227074112056512575835905438509169361457885614589093455455856252517245643871513262878584460409916414023599466494792131798034248030514760576973094810628825131480368843332587064198426394694022824556196972213687973641905040386251742501269901877185967488574819581125453850389694390143768784221832048636118606977831844419896457285778124559812167521646827903960249927335828870574780108671446158929367369886699614419720708093783379862834614994882299987915666298910736957578030448222221598457814150886764710999645343120496387161308037488076572303699548569906851579099577042896973744322281892717427387656597505948881283768792256449733374653262432024961656960527989932099596484013577483095165891522386940005169566946745679450766003448660219496981138118149977588220922795944934062680553044440223100239408217796106979117378359023580510562281904043879069925938934261892753565906776236937008338491342923808412565174522451846609147655061905887266605980916368219005353792709571695911694134687564739678015621386915942575262066461255158691789374646862498915238604415733939109367976426996040618132517337861756168688791828660258857970478577384127715452522013093598502327266946597124
def ruleV : ℕ := 73102783921817803392499932089200215228856000257918904964470555033269585566282787052104784043100730767812698330144604575784634104997315753889237870493771523048985042863419071038109752262158192817016687601503307337412473703321262045430929251358878078552729819141362962152438032616816222605518832237426490704632559116909195209472615944645551830154138899081289236386173291792860872560394799896321108414238163834905677264057175932394736124808107273787245224142441526121732557966753615223830381609903802580420259724918784

def rword (s : Fin 20) (t : Fin 16) (c0 c1 c2 c3 : ℕ) : ℕ :=
  tgetN ruleV 29 (tgetN ruleT 6 (Nat.add (Nat.mul s.val 144) (Nat.add (tgetN 180092046912166310970646955759433550592 8 t.val) (tgetN 1036566256427458733412297240872716937992970192223541539750793635796262310216861269235426944863295538625203893575110286766384006468835559178205008380432960121823603837665687636912476269634691838297175127106621340259063080168307254893907807673591993681876496748062415748092401081386980677045183584595580688701067629055921065596848267752186906281565900589311824771377949009984678709013145681130550075643832689373122890678397063758632545381705879703404104889323609963324231995071105386466805714111151811043462027930314655302169175805334119068940983618163366489131608214162387430903578375132467487247162091956254767757979794640732579263431544118304781709525321896799805546047325828789086232800262128476693934417906269296955040843722731712090188125593076851660291801095585957129821044926476631746467382182813937637719699049506965464946930506152991906587453017629859618788791097983525711827245354225512333704474926007389327769907902171163787500628859747752546810797435640035738156327299976402919955616316445616217710188522155914103727393202459903736566623961611929801496987354666535907981880677452928854696341053104217978891186239772082599755751087167643957094303537757050089506927857493257214833205763254443204627969326617245701024863344888999225287235794631888970607456201887919644451273453263353738652081133236014834073821621110302753440929209022781212354738823187644268223452191001719536779765098029222562764354960952991153989877222405149458518360454669748735140619094825126905251365434425344 4
    (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul t.val 81) c0) (Nat.mul 3 c1)) (Nat.mul 9 c2)) (Nat.mul 27 c3))))))

/-- The field of B bits from bit o of the word w. -/
def fld (w o B : ℕ) : ℕ := Nat.mod (Nat.shiftRight w o) (Nat.pow 2 B)

def rk (s : Fin 20) (t : Fin 16) (c0 c1 c2 c3 : ℕ) : ℕ := fld (rword s t c0 c1 c2 c3) 0 2

def re (s : Fin 20) (t : Fin 16) (c0 c1 c2 c3 : ℕ) : ℕ := fld (rword s t c0 c1 c2 c3) 2 7

def rsl (s : Fin 20) (t : Fin 16) (c0 c1 c2 c3 : ℕ) (i : ℕ) : Fin 4 :=
  ⟨fld (rword s t c0 c1 c2 c3) (Nat.add 9 (Nat.mul 2 i)) 2 % 4, Nat.mod_lt _ (by norm_num)⟩

def rm (s : Fin 20) (t : Fin 16) (c0 c1 c2 c3 : ℕ) (i : ℕ) : ℤ := Int.subNatNat (fld (rword s t c0 c1 c2 c3) (Nat.add 15 (Nat.mul 4 i)) 4) 8

def rl0 (s : Fin 20) (t : Fin 16) (c0 c1 c2 c3 : ℕ) : ℤ := Int.ofNat (fld (rword s t c0 c1 c2 c3) 27 2)

/-- The class of slot k in the pattern (c0, c1, c2, c3). -/
def cv (c0 c1 c2 c3 : ℕ) (k : Fin 4) : ℕ := if k.val = 0 then c0 else if k.val = 1 then c1 else if k.val = 2 then c2 else c3

/-- The slack of the slot k below t in x and y, and its constant: pot t - pot (nb t k) at (x, y, s)
is dA t k * x + dB t k * y + dC s t k. -/
def dA (t : Fin 16) (k : Fin 4) : ℤ := Ac t - Ac (nb t k)

def dB (t : Fin 16) (k : Fin 4) : ℤ := Bc t - Bc (nb t k)

def dC (s : Fin 20) (t : Fin 16) (k : Fin 4) : ℤ := Cc s t - Cc s (nb t k)

/-- Kind 0: the edge at position re descends from class s for this pattern. -/
def ok0 (s : Fin 20) (t : Fin 16) (c0 c1 c2 c3 : ℕ) : Bool :=
  Nat.blt (re s t c0 c1 c2 c3) 78 && Nat.beq (srcv (re s t c0 c1 c2 c3)) s.val && Nat.ble (Nat.add (dlvN (re s t c0 c1 c2 c3) t) 1) 8 &&
    Nat.ble (Nat.add (dlvN (re s t c0 c1 c2 c3) (nb t 0)) 1) (Nat.add c0 8) &&
    Nat.ble (Nat.add (dlvN (re s t c0 c1 c2 c3) (nb t 1)) 1) (Nat.add c1 8) &&
    Nat.ble (Nat.add (dlvN (re s t c0 c1 c2 c3) (nb t 2)) 1) (Nat.add c2 8) &&
    Nat.ble (Nat.add (dlvN (re s t c0 c1 c2 c3) (nb t 3)) 1) (Nat.add c3 8)

/-- Kind 1: the Farkas certificate over the slot facts and the bound is valid. -/
def ok1 (s : Fin 20) (t : Fin 16) (c0 c1 c2 c3 : ℕ) : Bool :=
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
def ok2 (s : Fin 20) (t : Fin 16) (c0 c1 c2 c3 : ℕ) : Bool :=
  decide (cv c0 c1 c2 c3 (rsl s t c0 c1 c2 c3 0) ≤ 1 ∧ rl0 s t c0 c1 c2 c3 ∣ dA t (rsl s t c0 c1 c2 c3 0) ∧ rl0 s t c0 c1 c2 c3 ∣ dB t (rsl s t c0 c1 c2 c3 0) ∧
    ¬ rl0 s t c0 c1 c2 c3 ∣ (cv c0 c1 c2 c3 (rsl s t c0 c1 c2 c3 0) : ℤ) - dC s t (rsl s t c0 c1 c2 c3 0))

def ruleOK (s : Fin 20) (t : Fin 16) (c0 c1 c2 c3 : ℕ) : Bool :=
  if rk s t c0 c1 c2 c3 = 0 then ok0 s t c0 c1 c2 c3 else if rk s t c0 c1 c2 c3 = 1 then ok1 s t c0 c1 c2 c3 else if rk s t c0 c1 c2 c3 = 2 then ok2 s t c0 c1 c2 c3 else false

/-- Every pattern of slack classes that can occur at the maximal potential t has a valid rule. -/
def rulesOK (t : Fin 16) : Bool :=
  (List.range 3).all fun c0 => (List.range 3).all fun c1 => (List.range 3).all fun c2 => (List.range 3).all fun c3 =>
    !adm t c0 c1 c2 c3 || (List.finRange 20).all fun s => !repB s t || ruleOK s t c0 c1 c2 c3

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

def farsOK14_dec : PLift (farsOK 14 = true) := ⟨by
  decide +kernel⟩

def farsOK15_dec : PLift (farsOK 15 = true) := ⟨by
  decide +kernel⟩

theorem farsOK_all (k : Fin 16) : farsOK k = true := by
  fin_cases k
  exacts [farsOK0_dec.down, farsOK1_dec.down, farsOK2_dec.down, farsOK3_dec.down, farsOK4_dec.down, farsOK5_dec.down, farsOK6_dec.down, farsOK7_dec.down, farsOK8_dec.down, farsOK9_dec.down, farsOK10_dec.down, farsOK11_dec.down, farsOK12_dec.down, farsOK13_dec.down, farsOK14_dec.down, farsOK15_dec.down]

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

def rulesOK14_dec : PLift (rulesOK 14 = true) := ⟨by
  decide +kernel⟩

def rulesOK15_dec : PLift (rulesOK 15 = true) := ⟨by
  decide +kernel⟩

theorem rulesOK_all (k : Fin 16) : rulesOK k = true := by
  fin_cases k
  exacts [rulesOK0_dec.down, rulesOK1_dec.down, rulesOK2_dec.down, rulesOK3_dec.down, rulesOK4_dec.down, rulesOK5_dec.down, rulesOK6_dec.down, rulesOK7_dec.down, rulesOK8_dec.down, rulesOK9_dec.down, rulesOK10_dec.down, rulesOK11_dec.down, rulesOK12_dec.down, rulesOK13_dec.down, rulesOK14_dec.down, rulesOK15_dec.down]

theorem far_ok (s : Fin 20) (t j : Fin 16) (hrep : repB s t = true) (hjt : j ≠ t) (hjn : ∀ k, j ≠ nb t k) :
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

theorem side_ok (s : Fin 20) (t : Fin 16) (kl kr : Fin 4) (i : ℕ) (hrep : repB s t = true) (hsp : facetB t = true)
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

theorem rule_ok (s : Fin 20) (t : Fin 16) (c0 c1 c2 c3 : ℕ) (hrep : repB s t = true) (h0 : c0 < 3) (h1 : c1 < 3) (h2 : c2 < 3) (h3 : c3 < 3)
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

theorem dlOKl_spec : ∀ (l : List (Fin 20 × Fin 20 × ℤ × ℤ)) (p : ℕ), dlOKl l p = true →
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

theorem E_step : ∀ e ∈ E, ∀ j : Fin 16, dl e j ≤ 1 ∧ -dl e j ≤ 1 := by
  intro e he j
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
  exact ((dlOKl_spec E 0 tables_ok.2 i hi).2 j).2

theorem E_move : ∀ e ∈ E, e.2.2.1 ≠ 0 ∨ e.2.2.2 ≠ 0 ∨ e.1 ≠ e.2.1 := by
  intro e he
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
  exact (dlOKl_spec E 0 tables_ok.2 i hi).1.2.2.2.2

theorem adj_of_mem (e : Fin 20 × Fin 20 × ℤ × ℤ) (he : e ∈ E) (x y : ℤ) :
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
theorem farkas_slot (x y : ℤ) (s : Fin 20) (t : Fin 16) (k1 k2 k3 : Fin 4) (c1 c2 c3 m1 m2 m3 l0 : ℤ)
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
theorem far_step (s : Fin 20) (t : Fin 16) (x y : ℤ) (h : F (x, y, s) = pot (x, y, s) t)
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

theorem far_step' (v : V) (t : Fin 16) (h : F v = pot v t) (hF : R0c v.2.2 < F v) (hrep : repB v.2.2 t = true) :
    ∃ w, G.Adj v w ∧ F w + 1 = F v := by
  obtain ⟨x, y, s⟩ := v
  exact far_step s t x y h hF hrep

/-- The symmetry maps the edge table onto itself, is an involution, permutes the potentials with F
invariant, keeps R0c, fixes v0, and every pair and class has its checked representative. -/
def sym_ok_dec : PLift ((∀ e ∈ E, (piS e.1, piS e.2.1, (-1) * e.2.2.1 + (-1) * e.2.2.2 + tauX e.2.1 - tauX e.1,
      0 * e.2.2.1 + 1 * e.2.2.2 + tauY e.2.1 - tauY e.1) ∈ E) ∧
    (∀ s, piS (piS s) = s ∧ (-1) * tauX s + (-1) * tauY s + tauX (piS s) = 0 ∧
      0 * tauX s + 1 * tauY s + tauY (piS s) = 0 ∧ R0c (piS s) = R0c s ∧
      (repC s = true ∨ repC (piS s) = true)) ∧
    (∀ t, rhoP (rhoP t) = t ∧ Ac (rhoP t) * (-1) + Bc (rhoP t) * 0 = Ac t ∧
      Ac (rhoP t) * (-1) + Bc (rhoP t) * 1 = Bc t) ∧
    (∀ s t, Ac (rhoP t) * tauX s + Bc (rhoP t) * tauY s + Cc (piS s) (rhoP t) = Cc s t ∧
      (repB s t = true ∨ repB (piS s) (rhoP t) = true)) ∧
    sig v0 = v0) := ⟨by
  decide +kernel⟩

theorem sym_ok : (∀ e ∈ E, (piS e.1, piS e.2.1, (-1) * e.2.2.1 + (-1) * e.2.2.2 + tauX e.2.1 - tauX e.1,
      0 * e.2.2.1 + 1 * e.2.2.2 + tauY e.2.1 - tauY e.1) ∈ E) ∧
    (∀ s, piS (piS s) = s ∧ (-1) * tauX s + (-1) * tauY s + tauX (piS s) = 0 ∧
      0 * tauX s + 1 * tauY s + tauY (piS s) = 0 ∧ R0c (piS s) = R0c s ∧
      (repC s = true ∨ repC (piS s) = true)) ∧
    (∀ t, rhoP (rhoP t) = t ∧ Ac (rhoP t) * (-1) + Bc (rhoP t) * 0 = Ac t ∧
      Ac (rhoP t) * (-1) + Bc (rhoP t) * 1 = Bc t) ∧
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

theorem sig_pot (v : V) (t : Fin 16) : pot (sig v) (rhoP t) = pot v t := by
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
theorem farkas_ub (x y : ℤ) (s : Fin 20) (a1 a2 a3 : Fin 16) (t l1 l2 l3 px py q lq : ℤ)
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
def BXn (s : Fin 20) : ℕ := tgetN 676545212953310949 3 s.val

def BYn (s : Fin 20) : ℕ := tgetN 674293404552050413 3 s.val

theorem nb_c0 : ∀ s : Fin 20, 0 < 1 * (Cc s 15 - (R0c s)) + 0 * (Cc s 0 - (R0c s)) + 0 * (Cc s 0 - (R0c s)) + 5 * ((BXn s : ℤ) + 1) := by
  decide +kernel

theorem sb_c0 : ∀ s : Fin 20, 0 < 1 * (Cc s 15 - (4)) + 0 * (Cc s 0 - (4)) + 0 * (Cc s 0 - (4)) + 5 * (2) := by
  decide +kernel

theorem nb_c1 : ∀ s : Fin 20, 0 < 1 * (Cc s 7 - (R0c s)) + 0 * (Cc s 0 - (R0c s)) + 0 * (Cc s 0 - (R0c s)) + 5 * ((BXn s : ℤ) + 1) := by
  decide +kernel

theorem sb_c1 : ∀ s : Fin 20, 0 < 1 * (Cc s 7 - (4)) + 0 * (Cc s 0 - (4)) + 0 * (Cc s 0 - (4)) + 5 * (2) := by
  decide +kernel

theorem nb_c2 : ∀ s : Fin 20, 0 < 4 * (Cc s 4 - (R0c s)) + 2 * (Cc s 6 - (R0c s)) + 0 * (Cc s 0 - (R0c s)) + 28 * ((BYn s : ℤ) + 1) := by
  decide +kernel

theorem sb_c2 : ∀ s : Fin 20, 0 < 5 * (Cc s 5 - (4)) + 2 * (Cc s 15 - (4)) + 0 * (Cc s 0 - (4)) + 20 * (2) := by
  decide +kernel

theorem nb_c3 : ∀ s : Fin 20, 0 < 2 * (Cc s 12 - (R0c s)) + 2 * (Cc s 13 - (R0c s)) + 0 * (Cc s 0 - (R0c s)) + 20 * ((BYn s : ℤ) + 1) := by
  decide +kernel

theorem sb_c3 : ∀ s : Fin 20, 0 < 5 * (Cc s 12 - (4)) + 2 * (Cc s 15 - (4)) + 0 * (Cc s 0 - (4)) + 30 * (2) := by
  decide +kernel

theorem nn_c : ∀ s : Fin 20, 0 < 5 * (Cc s 7 - (-1)) + 5 * (Cc s 15 - (-1)) + 0 * (Cc s 0 - (-1)) + 0 * (0) := by
  decide +kernel

/-- Every vertex of class s with F at most R0c s lies in the near box of class s. -/
theorem near_box (x y : ℤ) (s : Fin 20) (hF : F (x, y, s) ≤ R0c s) :
    -(BXn s : ℤ) ≤ x ∧ x ≤ BXn s ∧ -(BYn s : ℤ) ≤ y ∧ y ≤ BYn s := by
  have u := fun k => (le_F (x, y, s) k).trans hF
  refine ⟨?_, ?_, ?_, ?_⟩ <;> by_contra hc
  · exact farkas_ub x y s 15 0 0 (R0c s) 1 0 0 (1) (0) ((BXn s : ℤ) + 1) 5 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, nb_c0 s⟩ (u _) (u _) (u _) (by omega)
  · exact farkas_ub x y s 7 0 0 (R0c s) 1 0 0 (-1) (0) ((BXn s : ℤ) + 1) 5 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, nb_c1 s⟩ (u _) (u _) (u _) (by omega)
  · exact farkas_ub x y s 4 6 0 (R0c s) 4 2 0 (0) (1) ((BYn s : ℤ) + 1) 28 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, nb_c2 s⟩ (u _) (u _) (u _) (by omega)
  · exact farkas_ub x y s 12 13 0 (R0c s) 2 2 0 (0) (-1) ((BYn s : ℤ) + 1) 20 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, nb_c3 s⟩ (u _) (u _) (u _) (by omega)

/-- Every vertex with F at most 4 lies in the cells |x| ≤ 1, |y| ≤ 1. -/
theorem small_box (x y : ℤ) (s : Fin 20) (hF : F (x, y, s) ≤ 4) :
    -1 ≤ x ∧ x ≤ 1 ∧ -1 ≤ y ∧ y ≤ 1 := by
  have u := fun k => (le_F (x, y, s) k).trans hF
  refine ⟨?_, ?_, ?_, ?_⟩ <;> by_contra hc
  · exact farkas_ub x y s 15 0 0 (4) 1 0 0 (1) (0) (2) 5 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, sb_c0 s⟩ (u _) (u _) (u _) (by omega)
  · exact farkas_ub x y s 7 0 0 (4) 1 0 0 (-1) (0) (2) 5 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, sb_c1 s⟩ (u _) (u _) (u _) (by omega)
  · exact farkas_ub x y s 5 15 0 (4) 5 2 0 (0) (1) (2) 20 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, sb_c2 s⟩ (u _) (u _) (u _) (by omega)
  · exact farkas_ub x y s 12 15 0 (4) 5 2 0 (0) (-1) (2) 30 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, sb_c3 s⟩ (u _) (u _) (u _) (by omega)

theorem F_nonneg (v : V) : 0 ≤ F v := by
  obtain ⟨x, y, s⟩ := v
  by_contra hc
  have u := fun k => (le_F (x, y, s) k).trans (show F (x, y, s) ≤ -1 by omega)
  exact farkas_ub x y s 7 15 0 (-1) 5 5 0 (0) (0) (0) 0 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, nn_c s⟩ (u _) (u _) (u _) (by norm_num)

/-- The vertices near v0 where the graph distance is not the largest potential, with the distance. -/
def O : List (V × ℤ) :=
  [((0, 0, 4), 0),
    (((-1), 0, 5), 1),
    (((-1), 0, 17), 1),
    ((0, 0, 3), 1),
    (((-1), 1, 18), 2),
    ((0, 1, 0), 2)]

/-- The cells (x, y) of the vertices of O. -/
def obox (x y : ℤ) : Bool := decide ((-1) ≤ x ∧ x ≤ 0 ∧ 0 ≤ y ∧ y ≤ 1)

/-- The distance formula: the value listed in O, and the largest potential off O. -/
def fv (v : V) : ℤ :=
  if obox v.1 v.2.1 then ((O.find? fun o => decide (o.1 = v)).map Prod.snd).getD (F v) else F v

theorem fv_out (x y : ℤ) (s : Fin 20) (h : ¬ obox x y = true) : fv (x, y, s) = F (x, y, s) := by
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

/-- The vertex o of O has F and fv below 4 and fv nonnegative, and fv changes by at most one
along the edges at o. -/
def OokB (o : V × ℤ) : Bool :=
  decide (F o.1 < 4 ∧ 0 ≤ fv o.1 ∧ fv o.1 < 4) && E.all fun e =>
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

def Ook2_dec : PLift (Ook 2 = true) := ⟨by
  decide +kernel⟩

def Ook3_dec : PLift (Ook 3 = true) := ⟨by
  decide +kernel⟩

def Ook4_dec : PLift (Ook 4 = true) := ⟨by
  decide +kernel⟩

def Ook5_dec : PLift (Ook 5 = true) := ⟨by
  decide +kernel⟩

theorem Ook_all (k : Fin 6) : Ook k = true := by
  fin_cases k
  exacts [Ook0_dec.down, Ook1_dec.down, Ook2_dec.down, Ook3_dec.down, Ook4_dec.down, Ook5_dec.down]

theorem O_len : O.length = 6 := by
  decide +kernel

/-- The vertices of O have F and fv below 4 and fv nonnegative, and fv changes by at most one
along the edges at the vertices of O. -/
theorem O_ok : ∀ o ∈ O, F o.1 < 4 ∧ 0 ≤ fv o.1 ∧ fv o.1 < 4 ∧ ∀ e ∈ E,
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

def R0c_ge_dec : PLift (∀ s, 4 ≤ R0c s) := ⟨by
  decide +kernel⟩

theorem R0c_ge : ∀ s, 4 ≤ R0c s := R0c_ge_dec.down

/-- The near check computes the potentials as differences of natural numbers: at the cell (a, b) of
the near box of class s, pot = potP - potQ. -/
def apN (i : Fin 16) : ℕ := tgetN 178084970496 3 i.val

def amN (i : Fin 16) : ℕ := tgetN 194613558126966 3 i.val

def bpN (i : Fin 16) : ℕ := tgetN 11464911880192 3 i.val

def bmN (i : Fin 16) : ℕ := tgetN 683362 3 i.val

def kpN (s : Fin 20) (i : Fin 16) : ℕ := tgetN 25319455697612730097873435039774430404410204987036666563424295781612058654843573081396548678903781997216179279116988188049562255475493856497720229924637883073347618185908841740336959583770398503468669631828201410107522811077040932686634170488509236261684937462374946774405168203523272625035020931733249560252386929252147709212442229490109674122016407139018859717311294818398894879128671037592271879280516220825726695421964779824511162890540329406944083526373025890268033246747360600044971453019975482388697205716296900171818589149356841340552633631040462755067978100755629042986 6 (Nat.add (Nat.mul s.val 16) i.val)

def kmN (s : Fin 20) (i : Fin 16) : ℕ := tgetN 4543489816836172105227538358716175726444722060646178028176124042339157029816488789589236431597369421154674458300635311214022814448895977586582979105481012877123619306252774538372870710423157922925560904684933736505693185733288700039565026529623265692439319033565853299999169781799315139473220635941294522441988552248712579103285678182002502375434362592550261106927283302542792940692542878211391495990654108549220078635817518827938784325724659552612137871332775478118247030971543381377663673562744522532661774700770112879106452062457178296624156924769733911279649151250333696 6 (Nat.add (Nat.mul s.val 16) i.val)

def pqOK : Bool :=
  (List.finRange 16).all fun i => decide ((apN i : ℤ) - amN i = Ac i ∧ (bpN i : ℤ) - bmN i = Bc i) &&
    (List.finRange 20).all fun s => decide ((kpN s i : ℤ) - kmN s i = Cc s i - Ac i * BXn s - Bc i * BYn s)

def pq_ok_dec : PLift (pqOK = true) := ⟨by
  decide +kernel⟩

theorem pq_ok : pqOK = true := pq_ok_dec.down

def potP (s : Fin 20) (a b : ℕ) (i : Fin 16) : ℕ :=
  Nat.add (Nat.add (Nat.mul (apN i) a) (Nat.mul (bpN i) b)) (kpN s i)

def potQ (s : Fin 20) (a b : ℕ) (i : Fin 16) : ℕ :=
  Nat.add (Nat.add (Nat.mul (amN i) a) (Nat.mul (bmN i) b)) (kmN s i)

theorem potPQ_val (s : Fin 20) (a b : ℕ) (i : Fin 16) :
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
def FP (s : Fin 20) (a b : ℕ) : ℕ × ℕ :=
  pmax (pmax (pmax (pmax (pmax (pmax (pmax (pmax (pmax (pmax (pmax (pmax (pmax (pmax (pmax ((potP s a b 0, potQ s a b 0)) (potP s a b 1, potQ s a b 1)) (potP s a b 2, potQ s a b 2)) (potP s a b 3, potQ s a b 3)) (potP s a b 4, potQ s a b 4)) (potP s a b 5, potQ s a b 5)) (potP s a b 6, potQ s a b 6)) (potP s a b 7, potQ s a b 7)) (potP s a b 8, potQ s a b 8)) (potP s a b 9, potQ s a b 9)) (potP s a b 10, potQ s a b 10)) (potP s a b 11, potQ s a b 11)) (potP s a b 12, potQ s a b 12)) (potP s a b 13, potQ s a b 13)) (potP s a b 14, potQ s a b 14)) (potP s a b 15, potQ s a b 15)

def FPn (s : Fin 20) (a b p : ℕ) : ℕ × ℕ :=
  pmax (pmax (pmax (pmax (pmax (pmax (pmax (pmax (pmax (pmax (pmax (pmax (pmax (pmax (pmax ((Nat.add (potP s a b 0) (dlvN p 0), Nat.add (potQ s a b 0) 8)) (Nat.add (potP s a b 1) (dlvN p 1), Nat.add (potQ s a b 1) 8)) (Nat.add (potP s a b 2) (dlvN p 2), Nat.add (potQ s a b 2) 8)) (Nat.add (potP s a b 3) (dlvN p 3), Nat.add (potQ s a b 3) 8)) (Nat.add (potP s a b 4) (dlvN p 4), Nat.add (potQ s a b 4) 8)) (Nat.add (potP s a b 5) (dlvN p 5), Nat.add (potQ s a b 5) 8)) (Nat.add (potP s a b 6) (dlvN p 6), Nat.add (potQ s a b 6) 8)) (Nat.add (potP s a b 7) (dlvN p 7), Nat.add (potQ s a b 7) 8)) (Nat.add (potP s a b 8) (dlvN p 8), Nat.add (potQ s a b 8) 8)) (Nat.add (potP s a b 9) (dlvN p 9), Nat.add (potQ s a b 9) 8)) (Nat.add (potP s a b 10) (dlvN p 10), Nat.add (potQ s a b 10) 8)) (Nat.add (potP s a b 11) (dlvN p 11), Nat.add (potQ s a b 11) 8)) (Nat.add (potP s a b 12) (dlvN p 12), Nat.add (potQ s a b 12) 8)) (Nat.add (potP s a b 13) (dlvN p 13), Nat.add (potQ s a b 13) 8)) (Nat.add (potP s a b 14) (dlvN p 14), Nat.add (potQ s a b 14) 8)) (Nat.add (potP s a b 15) (dlvN p 15), Nat.add (potQ s a b 15) 8)

theorem FP_val (s : Fin 20) (a b : ℕ) :
    ((FP s a b).1 : ℤ) - (FP s a b).2 = F ((a : ℤ) - BXn s, (b : ℤ) - BYn s, s) := by
  simp only [FP, F, pmax_val, potPQ_val]

theorem FPn_val (s : Fin 20) (a b p : ℕ) (hp : p < 78) (hs : srcv p = s.val) :
    ((FPn s a b p).1 : ℤ) - (FPn s a b p).2 = F ((a : ℤ) - BXn s + dxv p, (b : ℤ) - BYn s + dyv p, tgtF p) := by
  obtain ⟨e, -, h1, h2, h3, h4, h5⟩ := edge_of p hp
  have hs' : e.1 = s := Fin.ext (h1.trans hs)
  have ht' : e.2.1 = tgtF p := Fin.ext (by
    show e.2.1.val = tgtv p % 20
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
def fvN (s : Fin 20) (a b : ℕ) : ℤ :=
  if obox ((a : ℤ) - BXn s) ((b : ℤ) - BYn s) then fv ((a : ℤ) - BXn s, (b : ℤ) - BYn s, s)
  else Int.subNatNat (FP s a b).1 (FP s a b).2

def fvNn (s : Fin 20) (a b p : ℕ) : ℤ :=
  if obox ((a : ℤ) - BXn s + dxv p) ((b : ℤ) - BYn s + dyv p) then
    fv ((a : ℤ) - BXn s + dxv p, (b : ℤ) - BYn s + dyv p, tgtF p)
  else Int.subNatNat (FPn s a b p).1 (FPn s a b p).2

theorem fvN_eq (s : Fin 20) (a b : ℕ) : fvN s a b = fv ((a : ℤ) - BXn s, (b : ℤ) - BYn s, s) := by
  unfold fvN
  split_ifs with h
  · rfl
  · rw [fv_out _ _ _ h, ← FP_val, Int.subNatNat_eq_coe]

theorem fvNn_eq (s : Fin 20) (a b p : ℕ) (hp : p < 78) (hs : srcv p = s.val) :
    fvNn s a b p = fv ((a : ℤ) - BXn s + dxv p, (b : ℤ) - BYn s + dyv p, tgtF p) := by
  unfold fvNn
  split_ifs with h
  · rfl
  · rw [fv_out _ _ _ h, ← FPn_val s a b p hp hs, Int.subNatNat_eq_coe]

/-- For each class s and each cell of its near box with F at most R0c s, other than v0, the position
in E of an edge along which fv decreases. -/
def nearT (s : ℕ) : ℕ :=
  match s with
  | 0 => 39070397067655396138631906189918103311052993895532999253715361280557502278178937803714757131127884418941477871953875092981001304507680769272790537904311346495677466701411301353445474847257076657599295851632593301363004952057729049331499008
  | 1 => 294295381104932167261271982412606391479164549286584855139041419723866488921944734448305613635916828401423030033505843345569389282958819275889448746343719977317343499640249343176615073201023614976
  | 2 => 3678886973382453781771790972377416918832468477512610344809793255514298560512561376946632523776
  | 3 => 5781108101005534172781556200810954697057643589947139909404655060045256839254246122452988985344
  | 4 => 7883329228674501579250992034662142380972067025216570881854673790164411668040321267935477760000
  | 5 => 1737107280127334867210269665140773211695566160968893018624239002326420534614777432181255464866139701259415009285896719303150325304090344439775902382842891614194393420529992426366521341882524382718392929462592536051712
  | 6 => 1692095164060631651897013042581419151982622083899517490986630467644661405027228813821354220072096324079153584807195224457544592440535052693947454193742246700958784898378921888334449696081446961152
  | 7 => 1912803228938105345622710395991088340206882386657345128237655384783232509318623062012438532943351183664159057032943518709315457160076942213885975803342525511081551896162129213826054316375769350144
  | 8 => 372048391482641551210308205794188378410061904313901959032664702405573810425380808598872817530224350859216996086838168227028001639288373510144
  | 9 => 3763625317166613462188479442658720797306275149014714776009820423347095883207735811764297593967070991180422073256292410197023921753817449978481287622818481045504
  | 10 => 0
  | 11 => 0
  | 12 => 516067123669470538775588910894278081875533520174738845512895265843878568753406105293209810231418473217094578578307738273593711752677372723200
  | 13 => 575981893390606112577830901080258628326336663562854857207508747555431976953234618901735716553228811242154702141063783145969552944923857125376
  | 14 => 0
  | 15 => 0
  | 16 => 33093686472463155728062936472544827000729045821193091458421688028439371663255033585592659083264
  | 17 => 0
  | 18 => 0
  | 19 => 912025601826540416898110154043483452759102320224453307030206626919223321109639680510806626907714343203797062948505276679091956386042193379328
  | _ => 0

def nearE (s : Fin 20) (a b : ℕ) : ℕ := tgetN (nearT s.val) 7 (a * (2 * BYn s + 1) + b)

/-- The near check of class s. -/
def nearOK (s : Fin 20) : Bool :=
  !repC s || (List.range (2 * BXn s + 1)).all fun a => (List.range (2 * BYn s + 1)).all fun b =>
    Nat.blt (Nat.add (R0N s) (FP s a b).2) (FP s a b).1 ||
      (Nat.beq a (BXn s) && Nat.beq b (BYn s) && Nat.beq s.val 4) ||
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

def nearOK17_dec : PLift (nearOK 17 = true) := ⟨by
  decide +kernel⟩

def nearOK18_dec : PLift (nearOK 18 = true) := ⟨by
  decide +kernel⟩

def nearOK19_dec : PLift (nearOK 19 = true) := ⟨by
  decide +kernel⟩

theorem nearOK_all (k : Fin 20) : nearOK k = true := by
  fin_cases k
  exacts [nearOK0_dec.down, nearOK1_dec.down, nearOK2_dec.down, nearOK3_dec.down, nearOK4_dec.down, nearOK5_dec.down, nearOK6_dec.down, nearOK7_dec.down, nearOK8_dec.down, nearOK9_dec.down, nearOK10_dec.down, nearOK11_dec.down, nearOK12_dec.down, nearOK13_dec.down, nearOK14_dec.down, nearOK15_dec.down, nearOK16_dec.down, nearOK17_dec.down, nearOK18_dec.down, nearOK19_dec.down]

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
    have hs0 : s = 4 := Fin.ext h4
    rw [hx0, hy0, hs0]
    rfl
  · rw [fvNn_eq _ _ _ _ hlt hs, fvN_eq, ex, ey] at hfe
    obtain ⟨e, hmem, h1, h2, h3, h4, -⟩ := edge_of _ hlt
    have ha := adj_of_mem e hmem x y
    have hs' : e.1 = s := Fin.ext (h1.trans hs)
    have ht' : e.2.1 = tgtF (nearE s (x + BXn s).toNat (y + BYn s).toNat) := Fin.ext (by
      show e.2.1.val = tgtv (nearE s (x + BXn s).toNat (y + BYn s).toNat) % 20
      rw [← h2, Nat.mod_eq_of_lt e.2.1.isLt])
    rw [hs', ht', h3, h4] at ha
    exact ⟨_, ha, hfe⟩

/-- The image of entry k of O under sig is in O, with the same fv; one definition per entry. -/
def symOk (k : ℕ) : Bool :=
  O.any (fun o' => decide (o'.1 = sig (O.getD k ((0, 0, 0), 0)).1)) &&
    decide (fv (sig (O.getD k ((0, 0, 0), 0)).1) = fv (O.getD k ((0, 0, 0), 0)).1)

def symOk0_dec : PLift (symOk 0 = true) := ⟨by
  decide +kernel⟩

def symOk1_dec : PLift (symOk 1 = true) := ⟨by
  decide +kernel⟩

def symOk2_dec : PLift (symOk 2 = true) := ⟨by
  decide +kernel⟩

def symOk3_dec : PLift (symOk 3 = true) := ⟨by
  decide +kernel⟩

def symOk4_dec : PLift (symOk 4 = true) := ⟨by
  decide +kernel⟩

def symOk5_dec : PLift (symOk 5 = true) := ⟨by
  decide +kernel⟩

theorem symOk_all (k : Fin 6) : symOk k = true := by
  fin_cases k
  exacts [symOk0_dec.down, symOk1_dec.down, symOk2_dec.down, symOk3_dec.down, symOk4_dec.down, symOk5_dec.down]

theorem sym_O : ∀ o ∈ O, (∃ o' ∈ O, o'.1 = sig o.1) ∧ fv (sig o.1) = fv o.1 := by
  intro o ho
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ho
  have h := symOk_all ⟨i, O_len ▸ hi⟩
  change symOk i = true at h
  unfold symOk at h
  rw [List.getD_eq_getElem _ _ hi] at h
  simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at h
  exact h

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

/-- From n = 4 on, the coordination sequence counts the level set F = n. -/
theorem a_eq_F (n : ℕ) (hn : 4 ≤ n) : a n = Set.ncard {v : V | (F v).toNat = n} := by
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
def boxS (s : Fin 20) : Finset V :=
  (Finset.range 3 ×ˢ Finset.range 3).map
    ⟨fun p => ((p.1 : ℤ) - 1, (p.2 : ℤ) - 1, s), fun a b h => by
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (by omega) (by omega)⟩

theorem boxS_cls (s : Fin 20) (v : V) (h : v ∈ boxS s) : v.2.2 = s := by
  rw [boxS, Finset.mem_map] at h
  obtain ⟨p, -, rfl⟩ := h
  rfl

theorem mem_boxS (v : V) (h : (fv v).toNat ≤ 4) : v ∈ boxS v.2.2 := by
  obtain ⟨x, y, s⟩ := v
  have hb : F (x, y, s) ≤ 4 := by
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

/-- Up to n = 4, a n counts the cells of the boxes where fv = n. -/
theorem a_small (n : ℕ) (hn : n ≤ 4) : a n = ∑ s : Fin 20, ((boxS s).filter fun v => (fv v).toNat = n).card := by
  have hd : ((Finset.univ : Finset (Fin 20)) : Set (Fin 20)).PairwiseDisjoint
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

/-- The number of vertices of class s at distance n, for n < 4. -/
def smallT (s : Fin 20) (n : ℕ) : ℕ := tgetN 91701014088564687233635070655141682199034609680 2 (Nat.add (Nat.mul s.val 4) n)

/-- The kernel's count of the cells of the box of class s by fv. -/
def smallOK (s : Fin 20) : Bool :=
  (List.range 4).all fun n => decide (((boxS s).filter fun v => (fv v).toNat = n).card = smallT s n)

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

def smallOK17_dec : PLift (smallOK 17 = true) := ⟨by
  decide +kernel⟩

def smallOK18_dec : PLift (smallOK 18 = true) := ⟨by
  decide +kernel⟩

def smallOK19_dec : PLift (smallOK 19 = true) := ⟨by
  decide +kernel⟩

theorem smallOK_all (k : Fin 20) : smallOK k = true := by
  fin_cases k
  exacts [smallOK0_dec.down, smallOK1_dec.down, smallOK2_dec.down, smallOK3_dec.down, smallOK4_dec.down, smallOK5_dec.down, smallOK6_dec.down, smallOK7_dec.down, smallOK8_dec.down, smallOK9_dec.down, smallOK10_dec.down, smallOK11_dec.down, smallOK12_dec.down, smallOK13_dec.down, smallOK14_dec.down, smallOK15_dec.down, smallOK16_dec.down, smallOK17_dec.down, smallOK18_dec.down, smallOK19_dec.down]

/-- The coordination sequence below n = 4. -/
theorem small_vals : (List.range 4).map a = [1, 4, 8, 10] := by
  have hc : ∀ n ∈ List.range 4, a n = ∑ s : Fin 20, smallT s n := by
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
from below, and for n ≥ 16 the other facets lie below by Farkas certificates (`certG_ok`,
`certC_ok`). So each piece is an interval of integers (`piece_eq`), the sphere size is a sum of floor
quotients (`cnt_eq_S`), and shifting n by 30 moves every quotient by an integer (`inner_shift`,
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
def AW (i : ℕ) : ℕ := tgetN 3777057663291376418 4 i

def BW (i : ℕ) : ℕ := tgetN 10002193276528108358 4 i

def CW (s i : ℕ) : ℕ := tgetN (CcT s) 4 i

theorem A_W (i : Fin 16) : Ac i = (AW i.val : ℤ) - 8 := by rw [Ac, tget, Int.subNatNat_eq_coe]; rfl

theorem B_W (i : Fin 16) : Bc i = (BW i.val : ℤ) - 8 := by rw [Bc, tget, Int.subNatNat_eq_coe]; rfl

theorem C_W (s : Fin 20) (i : Fin 16) : Cc s i = (CW s.val i.val : ℤ) - 8 := by rw [Cc, tget, Int.subNatNat_eq_coe]; rfl

def gcV (k : ℕ) : ℕ := ctabN 185977765700946 3 k

def gcN (k : ℕ) : ℤ := (gcV k : ℤ)

def gc (i : Fin 16) : ℤ := gcN i.val

def ApV (k : ℕ) : ℕ := ctabN 76189340672640 3 k

def ApN (k : ℕ) : ℤ := (ApV k : ℤ) - 3

def Ap (i : Fin 16) : ℤ := ApN i.val

def BpV (k : ℕ) : ℕ := ctabN 126362977861770 3 k

def BpN (k : ℕ) : ℤ := (BpV k : ℤ) - 3

def Bp (i : Fin 16) : ℤ := BpN i.val

def alV (k : ℕ) : ℕ := ctabN 437883025 2 k

def alN (k : ℕ) : ℤ := (alV k : ℤ) - 1

def al (i : Fin 16) : ℤ := alN i.val

def beV (k : ℕ) : ℕ := ctabN 1772241160 2 k

def beN (k : ℕ) : ℤ := (beV k : ℤ) - 1

def be (i : Fin 16) : ℤ := beN i.val

def primK : PLift (∀ i : Fin 16, Ac i = gc i * Ap i ∧ Bc i = gc i * Bp i ∧ 0 < gc i ∧ al i * Ap i + be i * Bp i = 1) :=
  ⟨by decide +kernel⟩

theorem prim : ∀ i : Fin 16, Ac i = gc i * Ap i ∧ Bc i = gc i * Bp i ∧ 0 < gc i ∧ al i * Ap i + be i * Bp i = 1 := primK.down

/-- Potential j changes by Dm i j along the line of facet i, per lattice step. -/
def Dm (i j : Fin 16) : ℤ := Ac j * Bp i - Bc j * Ap i

def ka (i j : Fin 16) : ℤ := Ac j * al i + Bc j * be i

def orientK : PLift (∀ i : Fin 16, 0 < Dm i (i - 1) ∧ Dm i (i + 1) < 0) :=
  ⟨by decide +kernel⟩

theorem orient : ∀ i : Fin 16, 0 < Dm i (i - 1) ∧ Dm i (i + 1) < 0 := orientK.down

/-- The point with parameter u on the line Ap i x + Bp i y = c, in class s. -/
def par (s : Fin 20) (i : Fin 16) (c u : ℤ) : V :=
  (al i * c + Bp i * u, be i * c - Ap i * u, s)

theorem pot_par (s : Fin 20) (i j : Fin 16) (c u : ℤ) :
    pot (par s i c u) j = ka i j * c + Dm i j * u + Cc s j := by
  simp only [pot, par, ka, Dm]
  ring

theorem par_inv (v : V) (i : Fin 16) :
    v = par v.2.2 i (Ap i * v.1 + Bp i * v.2.1) (be i * v.1 - al i * v.2.1) := by
  obtain ⟨x, y, s⟩ := v
  have hb := (prim i).2.2.2
  simp only [par, Prod.mk.injEq, and_true]
  constructor
  · linear_combination (-x) * hb
  · linear_combination (-y) * hb

theorem pot_lev (v : V) (i : Fin 16) : pot v i = gc i * (Ap i * v.1 + Bp i * v.2.1) + Cc v.2.2 i := by
  obtain ⟨h1, h2, -, -⟩ := prim i
  simp only [pot]
  rw [h1, h2]
  ring

theorem par_inj (s : Fin 20) (i : Fin 16) (c : ℤ) : Function.Injective (par s i c) := by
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
theorem F_attained (v : V) : ∃ k : Fin 16, pot v k = F v := by
  by_contra hne
  have h : ∀ k, pot v k ≤ F v - 1 := fun k => by
    have h1 := le_F v k
    have h2 : pot v k ≠ F v := fun e => hne ⟨k, e⟩
    omega
  have := F_le v (F v - 1) (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7) (h 8) (h 9) (h 10) (h 11) (h 12) (h 13) (h 14) (h 15)
  omega

/-- The first facet attaining the maximum. -/
noncomputable def fi (v : V) : Fin 16 := Fin.find (fun k => pot v k = F v) (F_attained v)

theorem fi_spec (v : V) : pot v (fi v) = F v ∧ ∀ j, j < fi v → pot v j < F v :=
  ⟨Fin.find_spec (F_attained v), fun j hj =>
    lt_of_le_of_ne (le_F v j) (Fin.find_min (F_attained v) hj)⟩

theorem fi_iff (v : V) (i : Fin 16) : fi v = i ↔ pot v i = F v ∧ ∀ j, j < i → pot v j < F v := by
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
theorem piece_iff (v : V) (i : Fin 16) (n : ℤ) :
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
def prevF (i : ℕ) : ℕ := Nat.mod (Nat.add i 15) 16

def nextF (i : ℕ) : ℕ := Nat.mod (Nat.add i 1) 16

def ehV (k : ℕ) : ℕ := ctabN 65534 1 k

def ekV (k : ℕ) : ℕ := ctabN 32768 1 k

def fin_prevK : PLift (∀ i : Fin 16, (i - 1).val = prevF i.val ∧ (if i - 1 < i then (1 : ℤ) else 0) = (ehV i.val : ℤ)) :=
  ⟨by decide +kernel⟩

theorem fin_prev : ∀ i : Fin 16, (i - 1).val = prevF i.val ∧ (if i - 1 < i then (1 : ℤ) else 0) = (ehV i.val : ℤ) := fin_prevK.down

def fin_nextK : PLift (∀ i : Fin 16, (i + 1).val = nextF i.val ∧ (if i + 1 < i then (1 : ℤ) else 0) = (ekV i.val : ℤ)) :=
  ⟨by decide +kernel⟩

theorem fin_next : ∀ i : Fin 16, (i + 1).val = nextF i.val ∧ (if i + 1 < i then (1 : ℤ) else 0) = (ekV i.val : ℤ) := fin_nextK.down

/-! The Farkas multipliers (cf1, cf2, cf3, cf0) of the facet pair (i, j): cf1 times
(pot_(i-1) ≤ pot_i - [i-1 < i]) plus cf2 times (pot_(i+1) ≤ pot_i - [i+1 < i]) plus cf3 times
(pot_i ≤ pot_j) plus cf0 times (16 ≤ pot_i) is a contradiction, for every class. -/

def cf1V (k : ℕ) : ℕ := ctabN 482667790891653997106194847053703989239591998693926723539016403025258625323571067306123066156158082186732468469819065458432120135629083359341775313023187721933728328573691569097296153700933030249709265709843239348234727811708991578982223346880574117857059395672389997321261528639801025598074006971143553024 4 k

def cf2V (k : ℕ) : ℕ := ctabN 275879080836400049567050771946827341171672982757907976685358534234831965065938415261407353462596456600613765283430549553758493808053392292656444304665481834382297362743304896651718067546102277336448532141345876266237913629390587232531018665788192437318165196351646785627051746019188564400005413376 4 k

def cf3V (k : ℕ) : ℕ := ctabN 17309021489532409254634138180942839434966866512425109958002120284842832063030730883588007299328235098898820027285278786200241997233842805593618639380901418482578918137835181844502316523637271936469497189808568950136226027747452800 3 k

def cf0V (k : ℕ) : ℕ := ctabN 55928150811513400809819114116719006272584931786609615229928555836976723454658754453427691391202152259573487735210722673760836950473754813143765756003691079090097847644420675496957702313639313988795693259406887567308766905258091441824939114380689552018483769322653744844428268043088432597163222053239722240 4 k

def cf1 (i j : Fin 16) : ℤ := (cf1V (j.val + 16 * i.val) : ℤ)

def cf2 (i j : Fin 16) : ℤ := (cf2V (j.val + 16 * i.val) : ℤ)

def cf3 (i j : Fin 16) : ℤ := (cf3V (j.val + 16 * i.val) : ℤ)

def cf0 (i j : Fin 16) : ℤ := (cf0V (j.val + 16 * i.val) : ℤ)

/-- The class-independent part of the certificate of (i, j): nonnegative multipliers whose
combination of the gradients vanishes. -/
def certG (i j : Fin 16) : Prop :=
  let h := i - 1
  let k := i + 1
  0 ≤ cf1 i j ∧ 0 ≤ cf2 i j ∧ 0 ≤ cf3 i j ∧ 0 ≤ cf0 i j ∧
    cf1 i j * (Ac h - Ac i) + cf2 i j * (Ac k - Ac i) + cf3 i j * (Ac i - Ac j) - cf0 i j * Ac i = 0 ∧
    cf1 i j * (Bc h - Bc i) + cf2 i j * (Bc k - Bc i) + cf3 i j * (Bc i - Bc j) - cf0 i j * Bc i = 0

/-- The part of the certificate of (i, j) for class s: the combination of the constants is positive. -/
def certC (s : Fin 20) (i j : Fin 16) : Prop :=
  let h := i - 1
  let k := i + 1
  0 < cf1 i j * (Cc s h - Cc s i + (if h < i then 1 else 0)) +
    cf2 i j * (Cc s k - Cc s i + (if k < i then 1 else 0)) + cf3 i j * (Cc s i - Cc s j) +
    cf0 i j * (16 - Cc s i)

/-- j is i or a neighbour of i around the growth polygon. -/
def nearB (i j : ℕ) : Bool := Nat.beq j i || Nat.beq j (nextF i) || Nat.beq j (prevF i)

/-- certG in natural numbers: Ac = AW - 8, Bc = BW - 8, the negative terms moved across. -/
def certGN (i j : ℕ) : Bool :=
  Nat.beq (Nat.add (Nat.add (Nat.add (Nat.mul (cf1V (Nat.add j (Nat.mul 16 i))) (AW (prevF i))) (Nat.mul (cf2V (Nat.add j (Nat.mul 16 i))) (AW (nextF i)))) (Nat.mul (cf3V (Nat.add j (Nat.mul 16 i))) (AW i))) (Nat.mul (cf0V (Nat.add j (Nat.mul 16 i))) 8))
      (Nat.add (Nat.mul (Nat.add (Nat.add (cf1V (Nat.add j (Nat.mul 16 i))) (cf2V (Nat.add j (Nat.mul 16 i)))) (cf0V (Nat.add j (Nat.mul 16 i)))) (AW i)) (Nat.mul (cf3V (Nat.add j (Nat.mul 16 i))) (AW j))) &&
    Nat.beq (Nat.add (Nat.add (Nat.add (Nat.mul (cf1V (Nat.add j (Nat.mul 16 i))) (BW (prevF i))) (Nat.mul (cf2V (Nat.add j (Nat.mul 16 i))) (BW (nextF i)))) (Nat.mul (cf3V (Nat.add j (Nat.mul 16 i))) (BW i))) (Nat.mul (cf0V (Nat.add j (Nat.mul 16 i))) 8))
      (Nat.add (Nat.mul (Nat.add (Nat.add (cf1V (Nat.add j (Nat.mul 16 i))) (cf2V (Nat.add j (Nat.mul 16 i)))) (cf0V (Nat.add j (Nat.mul 16 i)))) (BW i)) (Nat.mul (cf3V (Nat.add j (Nat.mul 16 i))) (BW j)))

/-- certC in natural numbers: Cc = CW - 8, the negative terms moved across. -/
def certCN (s i j : ℕ) : Bool :=
  Nat.blt (Nat.add (Nat.mul (Nat.add (Nat.add (cf1V (Nat.add j (Nat.mul 16 i))) (cf2V (Nat.add j (Nat.mul 16 i)))) (cf0V (Nat.add j (Nat.mul 16 i)))) (CW s i)) (Nat.mul (cf3V (Nat.add j (Nat.mul 16 i))) (CW s j)))
    (Nat.add (Nat.add (Nat.add (Nat.mul (cf1V (Nat.add j (Nat.mul 16 i))) (Nat.add (CW s (prevF i)) (ehV i))) (Nat.mul (cf2V (Nat.add j (Nat.mul 16 i))) (Nat.add (CW s (nextF i)) (ekV i)))) (Nat.mul (cf3V (Nat.add j (Nat.mul 16 i))) (CW s i))) (Nat.mul (cf0V (Nat.add j (Nat.mul 16 i))) 24))

def certGK : PLift ((allR 16 fun i => allR 16 fun j => nearB i j || certGN i j) = true) :=
  ⟨by decide +kernel⟩

/-- The constant parts of the certificates for class s. -/
noncomputable def certS (s : ℕ) : Bool := allR 16 fun i => allR 16 fun j => nearB i j || certCN s i j

/-! The constant parts, checked by the kernel in pieces of consecutive classes. -/

def certCK0 : PLift (allI 0 5 certS = true) :=
  ⟨by decide +kernel⟩

def certCK1 : PLift (allI 5 5 certS = true) :=
  ⟨by decide +kernel⟩

def certCK2 : PLift (allI 10 5 certS = true) :=
  ⟨by decide +kernel⟩

def certCK3 : PLift (allI 15 5 certS = true) :=
  ⟨by decide +kernel⟩

theorem cert_ok (s : ℕ) (hs : s < 20) : certS s = true := by
  rcases (show s < 5 ∨ (5 ≤ s ∧ s < 10) ∨ (10 ≤ s ∧ s < 15) ∨ 15 ≤ s by omega) with h | h | h | h
  · exact allI_get _ _ _ certCK0.down s (by omega) (by omega)
  · exact allI_get _ _ _ certCK1.down s (by omega) (by omega)
  · exact allI_get _ _ _ certCK2.down s (by omega) (by omega)
  · exact allI_get _ _ _ certCK3.down s (by omega) (by omega)

theorem beq_ff (x y : ℕ) (h : x ≠ y) : Nat.beq x y = false := by
  cases hb : Nat.beq x y
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true hb) h

theorem near_false (i j : Fin 16) (e1 : j ≠ i - 1) (e2 : j ≠ i) (e3 : j ≠ i + 1) :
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
theorem certG_ok (i j : Fin 16) (e1 : j ≠ i - 1) (e2 : j ≠ i) (e3 : j ≠ i + 1) : certG i j := by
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
theorem certC_ok (s : Fin 20) (i j : Fin 16) (e1 : j ≠ i - 1) (e2 : j ≠ i) (e3 : j ≠ i + 1) :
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

theorem farkas4 (v : V) (h i k j : Fin 16) (e1 e2 r l1 l2 l3 l0 : ℤ)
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
def lev (s : Fin 20) (i : Fin 16) (n : ℤ) : ℤ := (n - Cc s i) / gc i

theorem lev_mul (s : Fin 20) (i : Fin 16) (n : ℤ) (hd : (n - Cc s i) % gc i = 0) :
    gc i * lev s i n = n - Cc s i :=
  Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hd)

/-- The bound R in Dm i j * u ≤ R that says pot_j ≤ n - [j < i] on the piece (s, i). -/
def Rb (s : Fin 20) (i j : Fin 16) (n : ℤ) : ℤ :=
  n - (if j < i then 1 else 0) - ka i j * lev s i n - Cc s j

def hi (s : Fin 20) (i : Fin 16) (n : ℤ) : ℤ := Rb s i (i - 1) n / Dm i (i - 1)

def lo (s : Fin 20) (i : Fin 16) (n : ℤ) : ℤ := -(Rb s i (i + 1) n / (-Dm i (i + 1)))

theorem pot_le_iff (s : Fin 20) (i j : Fin 16) (n u : ℤ) :
    pot (par s i (lev s i n) u) j ≤ n - (if j < i then 1 else 0) ↔ Dm i j * u ≤ Rb s i j n := by
  rw [pot_par, Rb]
  constructor <;> intro h <;> linarith

theorem le_hi_iff (s : Fin 20) (i : Fin 16) (n u : ℤ) :
    u ≤ hi s i n ↔ Dm i (i - 1) * u ≤ Rb s i (i - 1) n := by
  rw [hi, Int.le_ediv_iff_mul_le (orient i).1, mul_comm]

theorem lo_le_iff (s : Fin 20) (i : Fin 16) (n u : ℤ) :
    lo s i n ≤ u ↔ Dm i (i + 1) * u ≤ Rb s i (i + 1) n := by
  have hd : 0 < -Dm i (i + 1) := by linarith [(orient i).2]
  rw [lo, neg_le, Int.le_ediv_iff_mul_le hd]
  constructor <;> intro h <;> linarith

theorem ka_self (i : Fin 16) : ka i i = gc i := by
  obtain ⟨h1, h2, -, hb⟩ := prim i
  rw [ka, h1, h2]
  linear_combination (gc i) * hb

theorem Dm_self (i : Fin 16) : Dm i i = 0 := by
  obtain ⟨h1, h2, -, -⟩ := prim i
  rw [Dm, h1, h2]
  ring

theorem pot_par_self (s : Fin 20) (i : Fin 16) (n u : ℤ) (hd : (n - Cc s i) % gc i = 0) :
    pot (par s i (lev s i n) u) i = n := by
  rw [pot_par, ka_self, Dm_self, lev_mul s i n hd]
  ring

/-- From n = 16 on, the points of the interval [lo, hi] are the piece. -/
theorem par_piece (s : Fin 20) (i : Fin 16) (n u : ℤ) (hn : 16 ≤ n)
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
  exact farkas4 (par s i (lev s i n) u) (i - 1) i (i + 1) j _ _ 16 _ _ _ _ ⟨c1, c2, c3, c0⟩ cx cy cc
    (by rw [hi']; exact hh) (by rw [hi']; exact hk) f3 (by rw [hi']; exact hn)

/-- The class constants lie in [-7, 7]: a natural-number check. -/
def cbK : PLift ((allR 20 fun s => allR 16 fun i => Nat.ble (CW s i) 15 && Nat.ble 8 (Nat.add (CW s i) 7)) = true) :=
  ⟨by decide +kernel⟩

theorem Cbound (s : Fin 20) (j : Fin 16) : -7 ≤ Cc s j ∧ Cc s j ≤ 7 := by
  have h := (allR_iff _ _).1 ((allR_iff _ _).1 cbK.down s.val s.isLt) j.val j.isLt
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.add_eq] at h
  rw [C_W]
  omega

/-- The box that holds the sphere F = n. -/
noncomputable def Bx (n : ℤ) : Finset V :=
  Finset.Icc (-(1 * n + 7)) (1 * n + 7) ×ˢ
    (Finset.Icc (-(1 * n + 7)) (1 * n + 7) ×ˢ Finset.univ)

/-! Weighted pairs of facets whose gradients add up to a multiple of an axis direction. -/

def box_pairsK : PLift (1 * Ac 6 + 1 * Ac 8 = 10 ∧ 1 * Bc 6 + 1 * Bc 8 = 0 ∧
    1 * Ac 0 + 1 * Ac 14 = (-10) ∧ 1 * Bc 0 + 1 * Bc 14 = 0 ∧
    1 * Ac 12 + 1 * Ac 13 = 0 ∧ 1 * Bc 12 + 1 * Bc 13 = 10 ∧
    1 * Ac 4 + 1 * Ac 5 = 0 ∧ 1 * Bc 4 + 1 * Bc 5 = (-10)) :=
  ⟨by decide +kernel⟩

theorem box_pairs : 1 * Ac 6 + 1 * Ac 8 = 10 ∧ 1 * Bc 6 + 1 * Bc 8 = 0 ∧
    1 * Ac 0 + 1 * Ac 14 = (-10) ∧ 1 * Bc 0 + 1 * Bc 14 = 0 ∧
    1 * Ac 12 + 1 * Ac 13 = 0 ∧ 1 * Bc 12 + 1 * Bc 13 = 10 ∧
    1 * Ac 4 + 1 * Ac 5 = 0 ∧ 1 * Bc 4 + 1 * Bc 5 = (-10) := box_pairsK.down

/-- Each weighted pair of facets bounds one coordinate by F. -/
theorem coord_le (x y : ℤ) (s : Fin 20) :
    10 * x ≤ 2 * F (x, y, s) + 14 ∧
    10 * (-x) ≤ 2 * F (x, y, s) + 14 ∧
    10 * y ≤ 2 * F (x, y, s) + 14 ∧
    10 * (-y) ≤ 2 * F (x, y, s) + 14 := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩ := box_pairs
  have e0 : 1 * pot (x, y, s) 6 + 1 * pot (x, y, s) 8 =
      10 * x + 1 * Cc s 6 + 1 * Cc s 8 := by
    simp only [pot]; linear_combination x * p1 + y * p2
  have q0 := le_F (x, y, s) 6
  have r0 := le_F (x, y, s) 8
  have k0 := Cbound s 6
  have l0 := Cbound s 8
  have e1 : 1 * pot (x, y, s) 0 + 1 * pot (x, y, s) 14 =
      10 * (-x) + 1 * Cc s 0 + 1 * Cc s 14 := by
    simp only [pot]; linear_combination x * p3 + y * p4
  have q1 := le_F (x, y, s) 0
  have r1 := le_F (x, y, s) 14
  have k1 := Cbound s 0
  have l1 := Cbound s 14
  have e2 : 1 * pot (x, y, s) 12 + 1 * pot (x, y, s) 13 =
      10 * y + 1 * Cc s 12 + 1 * Cc s 13 := by
    simp only [pot]; linear_combination x * p5 + y * p6
  have q2 := le_F (x, y, s) 12
  have r2 := le_F (x, y, s) 13
  have k2 := Cbound s 12
  have l2 := Cbound s 13
  have e3 : 1 * pot (x, y, s) 4 + 1 * pot (x, y, s) 5 =
      10 * (-y) + 1 * Cc s 4 + 1 * Cc s 5 := by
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
noncomputable def PF (s : Fin 20) (i : Fin 16) (n : ℤ) : Finset V :=
  (Bx n).filter (fun v => v.2.2 = s ∧ F v = n ∧ fi v = i)

theorem piece_eq (s : Fin 20) (i : Fin 16) (n : ℤ) (hn : 16 ≤ n) :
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
def inner (s : Fin 20) (i : Fin 16) (n : ℤ) : ℤ :=
  if (n - Cc s i) % gc i = 0 then hi s i n + 1 - lo s i n else 0

theorem card_piece (s : Fin 20) (i : Fin 16) (n : ℤ) (hn : 16 ≤ n) :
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

theorem cnt_eq_sum (n : ℤ) : cnt n = ∑ p : Fin 20 × Fin 16, (PF p.1 p.2 n).card := by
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
def S (n : ℤ) : ℤ := ∑ p : Fin 20 × Fin 16, inner p.1 p.2 n

/-! Shifting n by 30 = gc i * Lq i moves each quotient of a piece length by an integer. -/

def LqV (k : ℕ) : ℕ := ctabN 8070440634227357439 4 k

def LqN (k : ℕ) : ℤ := (LqV k : ℤ)

def Lq (i : Fin 16) : ℤ := LqN i.val

def mhV (k : ℕ) : ℕ := ctabN 14124691750861995087 4 k

def mhN (k : ℕ) : ℤ := (mhV k : ℤ) - 9

def mh (i : Fin 16) : ℤ := mhN i.val

def mkV (k : ℕ) : ℕ := ctabN 3169129718460646064 4 k

def mkN (k : ℕ) : ℤ := (mkV k : ℤ) - 5

def mk (i : Fin 16) : ℤ := mkN i.val

def shift_okK : PLift (∀ i : Fin 16, (30 : ℤ) = gc i * Lq i ∧ 30 - ka i (i - 1) * Lq i = Dm i (i - 1) * mh i ∧ 30 - ka i (i + 1) * Lq i = (-Dm i (i + 1)) * mk i) :=
  ⟨by decide +kernel⟩

theorem shift_ok : ∀ i : Fin 16, (30 : ℤ) = gc i * Lq i ∧ 30 - ka i (i - 1) * Lq i = Dm i (i - 1) * mh i ∧ 30 - ka i (i + 1) * Lq i = (-Dm i (i + 1)) * mk i := shift_okK.down

theorem inner_shift (s : Fin 20) (i : Fin 16) (n : ℤ) :
    inner s i (n + 30) = inner s i n + (if (n - Cc s i) % gc i = 0 then mh i + mk i else 0) := by
  obtain ⟨e0, e1, e2⟩ := shift_ok i
  have hg := (prim i).2.2.1
  have hx : n + 30 - Cc s i = (n - Cc s i) + gc i * Lq i := by linear_combination e0
  have hm : (n + 30 - Cc s i) % gc i = (n - Cc s i) % gc i := by
    rw [hx, Int.add_mul_emod_self_left]
  have hl : lev s i (n + 30) = lev s i n + Lq i := by
    rw [lev, lev, hx, Int.add_mul_ediv_left _ _ (ne_of_gt hg)]
  have r1 : Rb s i (i - 1) (n + 30) = Rb s i (i - 1) n + Dm i (i - 1) * mh i := by
    rw [← e1]; simp only [Rb, hl]; ring
  have r2 : Rb s i (i + 1) (n + 30) = Rb s i (i + 1) n + (-Dm i (i + 1)) * mk i := by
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
  ∑ q : Fin 20 × Fin 16, (if (n - Cc q.1 q.2) % gc q.2 = 0 then mh q.2 + mk q.2 else 0)

theorem S_shift (n : ℤ) : S (n + 30) = S n + Gs n := by
  simp only [S, Gs, inner_shift, Finset.sum_add_distrib]

theorem Gs_periodic (x q : ℤ) : Gs (x + 30 * q) = Gs x := by
  simp only [Gs]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  have e : x + 30 * q - Cc r.1 r.2 = (x - Cc r.1 r.2) + gc r.2 * (Lq r.2 * q) := by
    linear_combination q * (shift_ok r.2).1
  rw [e, Int.add_mul_emod_self_left]

/-! ## The period in natural numbers

On the line of facet i a piece length is (uh i c + vh)/dh i + (uk i c + vk)/dk i + 1 at level c. From
the window start, n = 16 + r with r < 30: the level is QQ - 0 + tauN with tauN = (PP + r) / gc i, on
the levels with gc i ∣ PP + r, and the two numerators plus dh i WH, dk i WK are the natural numbers
numH, numK (`piece_facts`, `inner_nat`). -/

def uhPV (k : ℕ) : ℕ := ctabN 1083326610 2 k

def uhMV (k : ℕ) : ℕ := ctabN 12232336023568 3 k

def ukPV (k : ℕ) : ℕ := ctabN 11270263291920 3 k

def ukMV (k : ℕ) : ℕ := ctabN 1083326610 2 k

def dhV (k : ℕ) : ℕ := ctabN 2785004013968839269 4 k

def dkV (k : ℕ) : ℕ := ctabN 2696075449069101654 4 k

def mhkV (k : ℕ) : ℕ := ctabN 31611 1 k

def uh (i : Fin 16) : ℤ := (uhPV i.val : ℤ) - uhMV i.val

def uk (i : Fin 16) : ℤ := (ukPV i.val : ℤ) - ukMV i.val

def dh (i : Fin 16) : ℤ := dhV i.val

def dk (i : Fin 16) : ℤ := dkV i.val

def tab_facetK : PLift (∀ i : Fin 16, uh i = gc i - ka i (i - 1) ∧ dh i = Dm i (i - 1) ∧ uk i = gc i - ka i (i + 1) ∧ dk i = -Dm i (i + 1) ∧ (mhkV i.val : ℤ) = mh i + mk i) :=
  ⟨by decide +kernel⟩

theorem tab_facet : ∀ i : Fin 16, uh i = gc i - ka i (i - 1) ∧ dh i = Dm i (i - 1) ∧ uk i = gc i - ka i (i + 1) ∧ dk i = -Dm i (i + 1) ∧ (mhkV i.val : ℤ) = mh i + mk i := tab_facetK.down

def PP (s i : ℕ) : ℕ := ctabN 4872811080405917403622542067038216590466595548275170672347937538819471668537512418987118479351459001174405023928721173023006335937651057562420977519206006746071379230500752869611339208769913110700256788583363285727700335908324021653972617387556574262943214515765783833516340141818298794112 3 (Nat.add i (Nat.mul 16 s))

def QQ (s i : ℕ) : ℕ := ctabN 4769934670045060039843888281360910980752685854535293633240343435749552668213722034297491648890658130374101404174336964802301909479971718975687587076630955983379854971686286769481912238853497401857341502147184831490951340114199849280507515562559583101587481413074940660099170210932148552572003427193913616353951443512717101670666402249604303145497879517260275886745031088585038977458807 4 (Nat.add i (Nat.mul 16 s))

def AH (s i : ℕ) : ℕ := ctabN 4308255168331977695416050420319483670510196867648654491163740108301671632934047487830349511771897659094051223518168716981651438707810187003382918902753001320945101428675716590784938725974063387557633207973293258084980481764254936056687317311320791124017527426634635200698056206310676464374554341492618395557479268904061016489539529581959420912979834638977966570445612793002023171829693601083903199588179689877482871789657199544422385800923739107068945975814471143444517730873871471 5 (Nat.add i (Nat.mul 16 s))

def AK (s i : ℕ) : ℕ := ctabN 455246888288010589553285192260789614088362816312662686043850721728608466743248171134599754955267364252956920499532959704712810194986385258595585932590565328879186242046999331446199510129245810040224989872162982132512784066361170700055746670767858425789918729009199029946830773913527283028919055987921816800057436504613675068127139678382042543218782965350312257532907718086596325379322451199287615325488789236400493006201679996574816434258358381903363176134252040343826679328155283059750435519749552765221704784694931277387606900518570527086023782429444410627563532160109380356 6 (Nat.add i (Nat.mul 16 s))

def WH (s i : ℕ) : ℕ := ctabN 412874755947966839670757605276559980919400663887414858790985511745221318053069529550571055609072810637485511717284678989171646770877574700895314815728561222177299989754427652575915533961518296087146734167660854496852866781970617212037841724769387285461789536894862232884655414233975373653351348564913725010417040877157427057273187219660818270636869053059441960539552233548732888535204135698777010814721579766005904576617942906661194553951646287754325622434265072317073906303238400 5 (Nat.add i (Nat.mul 16 s))

def WK (s i : ℕ) : ℕ := ctabN 6505120191411471402918675623940746447750084272107962557407758908068807339846261760984767526132500442223705574650676710191565174194521609569640548063598722030126484156765546540698660379214054805651010462873777623895505264655632126843883854168838621076500584570115596352526594944105871207071677014127124260405825378801783577200233557667971678741976117328307434771040062089354711429837832 4 (Nat.add i (Nat.mul 16 s))

/-- The constants of every piece at the window start, a natural-number check. -/
noncomputable def pieceOK : Bool :=
  allR 20 fun s => allR 16 fun i =>
    Nat.blt (PP s i) (gcV i) &&
    Nat.beq 24 (Nat.add (Nat.add (Nat.mul (gcV i) (QQ s i)) (PP s i)) (CW s i)) &&
    Nat.beq (Nat.add (Nat.add (Nat.add (Nat.add (AH s i) (Nat.mul (uhMV i) (QQ s i))) (CW s (prevF i))) (ehV i)) (Nat.mul (uhMV i) (LqV i)))
      (Nat.add (Nat.add (Nat.mul (uhPV i) (QQ s i)) (CW s i)) (Nat.mul (dhV i) (WH s i))) &&
    Nat.beq (Nat.add (Nat.add (Nat.add (Nat.add (AK s i) (Nat.mul (ukMV i) (QQ s i))) (CW s (nextF i))) (ekV i)) (Nat.mul (ukMV i) (LqV i)))
      (Nat.add (Nat.add (Nat.mul (ukPV i) (QQ s i)) (CW s i)) (Nat.mul (dkV i) (WK s i)))

def pieceOK_eqK : PLift (pieceOK = true) :=
  ⟨by decide +kernel⟩

theorem pieceOK_eq : pieceOK = true := pieceOK_eqK.down

theorem piece_facts (s : Fin 20) (i : Fin 16) :
    PP s.val i.val < gcV i.val ∧
    (16 : ℤ) - Cc s i = gc i * ((QQ s.val i.val : ℤ) - 0) + PP s.val i.val ∧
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

/-- Piece (s, i) at n = 16 + r: the level step, whether the level has points, the two numerators
shifted by WH and WK, and the length plus WH + WK. -/
def tauN (s i r : ℕ) : ℕ := Nat.div (Nat.add (PP s i) r) (gcV i)

def divN (s i r : ℕ) : Bool := Nat.beq (Nat.mod (Nat.add (PP s i) r) (gcV i)) 0

def numH (s i r : ℕ) : ℕ :=
  Nat.add (Nat.add (AH s i) (Nat.mul (uhPV i) (tauN s i r))) (Nat.mul (uhMV i) (Nat.sub (LqV i) (tauN s i r)))

def numK (s i r : ℕ) : ℕ :=
  Nat.add (Nat.add (AK s i) (Nat.mul (ukPV i) (tauN s i r))) (Nat.mul (ukMV i) (Nat.sub (LqV i) (tauN s i r)))

def lenN (s i r : ℕ) : ℕ := Nat.add (Nat.add (Nat.div (numH s i r) (dhV i)) (Nat.div (numK s i r) (dkV i))) 1

def wN (s i : ℕ) : ℕ := Nat.add (WH s i) (WK s i)

/-- The length of piece (s, i) at 16 + r from its natural-number form. -/
def innerZ (s i r : ℕ) : ℤ := if divN s i r = true then (lenN s i r : ℤ) - (wN s i : ℤ) else 0

theorem ediv_shift (X : ℤ) (N W d : ℕ) (hd : 0 < d) (h : X + d * W = N) :
    X / d = ((N / d : ℕ) : ℤ) - W := by
  rw [Int.natCast_ediv, show X = (N : ℤ) + (-(W : ℤ)) * d by linear_combination h,
    Int.add_mul_ediv_right _ _ (by exact_mod_cast hd.ne')]
  ring

theorem div_nat (s : Fin 20) (i : Fin 16) (r : ℕ) :
    ((16 : ℤ) + r - Cc s i) % gc i = 0 ↔ divN s.val i.val r = true := by
  obtain ⟨-, hQ, -, -⟩ := piece_facts s i
  rw [show (16 : ℤ) + r - Cc s i = ((PP s.val i.val + r : ℕ) : ℤ) + gc i * ((QQ s.val i.val : ℤ) - 0) by
    push_cast; linear_combination hQ, Int.add_mul_emod_self_left]
  simp only [divN, Nat.beq_eq, Nat.add_eq, nmod]
  rw [show gc i = ((gcV i.val : ℕ) : ℤ) from rfl, ← Int.natCast_emod, Nat.cast_eq_zero]

theorem inner_nat (s : Fin 20) (i : Fin 16) (r : ℕ) (hr : r < 30) :
    inner s i ((16 : ℤ) + r) = innerZ s.val i.val r := by
  obtain ⟨hP, hQ, hAh, hAk⟩ := piece_facts s i
  obtain ⟨f1, f2, f3, f4, -⟩ := tab_facet i
  obtain ⟨o1, o2⟩ := orient i
  have hL : (30 : ℤ) = gc i * Lq i := (shift_ok i).1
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
      have h2 : 30 = gcV i.val * LqV i.val := by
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
    have hl : lev s i ((16 : ℤ) + r) = ((QQ s.val i.val : ℤ) - 0) + tauN s.val i.val r := by
      rw [lev, show (16 : ℤ) + r - Cc s i = gc i * (((QQ s.val i.val : ℤ) - 0) + tauN s.val i.val r) by
        linear_combination hQ + hτg, Int.mul_ediv_cancel_left _ (ne_of_gt (prim i).2.2.1)]
    have hka : ka i (i - 1) = gc i - uh i := by linarith
    have hkb : ka i (i + 1) = gc i - uk i := by linarith
    have kh : Rb s i (i - 1) ((16 : ℤ) + r) + (dhV i.val : ℤ) * (WH s.val i.val : ℤ) =
        (numH s.val i.val r : ℤ) := by
      simp only [numH, Nat.add_eq, Nat.mul_eq, Nat.sub_eq]
      push_cast [Nat.cast_sub hτ]
      rw [Rb, hl, hka]
      simp only [uh, dh] at hAh ⊢
      linear_combination hQ + hτg - hAh
    have kk : Rb s i (i + 1) ((16 : ℤ) + r) + (dkV i.val : ℤ) * (WK s.val i.val : ℤ) =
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

def dtabV (k : ℕ) : ℕ := ctabN 732013653718633000 6 k

def tblV (k : ℕ) : ℕ := ctabN 951018771206206735 6 k

def initV (k : ℕ) : ℕ := ctabN 43073 4 k

/-- The step of the closed form at residue t mod 10. -/
def dv (t : ℕ) : ℕ := dtabV (t % 10)

/-- The sequence in closed form: b(n + 10) = b(n) + dv (n - 4) for n ≥ 4. -/
def b (n : ℕ) : ℕ :=
  if n < 4 then initV n else dv (n - 4) * ((n - 4) / 10) + tblV ((n - 4) % 10)

theorem b_step (n : ℕ) (hn : 4 ≤ n) : b (n + 10) = b n + dv (n - 4) := by
  rw [b, b, if_neg (show ¬ (n + 10 < 4) by omega), if_neg (show ¬ (n < 4) by omega),
    show n + 10 - 4 = n - 4 + 10 by omega, dv, dv, Nat.add_mod_right,
    Nat.add_div_right _ (by norm_num : 0 < 10)]
  ring

theorem b_shift (n : ℕ) (hn : 4 ≤ n) : b (n + 30) = b n + 3 * dv (n - 4) := by
  rw [b, b, if_neg (show ¬ (n + 30 < 4) by omega), if_neg (show ¬ (n < 4) by omega),
    show n + 30 - 4 = n - 4 + 10 * 3 by omega, dv, dv, Nat.add_mul_mod_self_left,
    Nat.add_mul_div_left _ _ (by norm_num : 0 < 10)]
  ring

/-- b on the residue class of 4 + j mod 10. -/
theorem b_res (k j : ℕ) (hj : j < 10) : b (10 * k + (4 + j)) = dv j * k + tblV j := by
  rw [b, if_neg (show ¬ (10 * k + (4 + j) < 4) by omega),
    show 10 * k + (4 + j) - 4 = j + 10 * k by omega, dv, dv, Nat.add_mul_mod_self_left,
    Nat.add_mul_div_left _ _ (by norm_num : 0 < 10), Nat.mod_eq_of_lt hj, Nat.div_eq_of_lt hj]
  ring

/-- The window at n = 16 + r: every piece length is nonnegative, the closed form agrees with b, and
the growth over 30 terms agrees with the steps. -/
noncomputable def periodR (r : ℕ) : Bool :=
  (allR 20 fun s => allR 16 fun i => !divN s i r || Nat.ble (wN s i) (lenN s i r)) &&
    Nat.beq (sumR 20 fun s => sumR 16 fun i => cond (divN s i r) (Nat.sub (lenN s i r) (wN s i)) 0)
      (b (Nat.add 16 r)) &&
    Nat.beq (sumR 20 fun s => sumR 16 fun i => cond (divN s i r) (mhkV i) 0)
      (Nat.mul 3 (dv (Nat.add 12 r)))

/-! The window n = 16, ..., 45, checked by the kernel in pieces of consecutive levels. -/

def periodK0 : PLift (allI 0 4 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK1 : PLift (allI 4 4 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK2 : PLift (allI 8 4 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK3 : PLift (allI 12 4 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK4 : PLift (allI 16 4 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK5 : PLift (allI 20 4 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK6 : PLift (allI 24 4 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK7 : PLift (allI 28 2 periodR = true) :=
  ⟨by decide +kernel⟩

theorem period_facts (r : ℕ) (hr : r < 30) :
    (∀ s, s < 20 → ∀ i, i < 16 → divN s i r = true → wN s i ≤ lenN s i r) ∧
    (sumR 20 fun s => sumR 16 fun i => cond (divN s i r) (lenN s i r - wN s i) 0) = b (16 + r) ∧
    (sumR 20 fun s => sumR 16 fun i => cond (divN s i r) (mhkV i) 0) = 3 * dv (12 + r) := by
  have h : periodR r = true := by
    rcases (show r < 4 ∨ (4 ≤ r ∧ r < 8) ∨ (8 ≤ r ∧ r < 12) ∨ (12 ≤ r ∧ r < 16) ∨ (16 ≤ r ∧ r < 20) ∨ (20 ≤ r ∧ r < 24) ∨ (24 ≤ r ∧ r < 28) ∨ 28 ≤ r by omega) with h | h | h | h | h | h | h | h
    · exact allI_get _ _ _ periodK0.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK1.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK2.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK3.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK4.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK5.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK6.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK7.down r (by omega) (by omega)
  simp only [periodR, Bool.and_eq_true, Nat.beq_eq, Nat.add_eq, Nat.mul_eq, Nat.sub_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨fun s hs i hi hd => ?_, h2, h3⟩
  have h4 := (allR_iff _ _).1 ((allR_iff _ _).1 h1 s hs) i hi
  rw [hd] at h4
  simpa using h4

theorem innerZ_eq (s i r : ℕ) (hs : s < 20) (hi : i < 16) (hr : r < 30) :
    innerZ s i r = ((cond (divN s i r) (lenN s i r - wN s i) 0 : ℕ) : ℤ) := by
  rw [innerZ]
  cases hd : divN s i r
  · simp
  · rw [if_pos rfl, cond_true, Nat.cast_sub ((period_facts r hr).1 s hs i hi hd)]

theorem sumR2 (f : ℕ → ℕ → ℕ) :
    ((sumR 20 fun s => sumR 16 fun i => f s i : ℕ) : ℤ) = ∑ q : Fin 20 × Fin 16, (f q.1.val q.2.val : ℤ) := by
  rw [Fintype.sum_prod_type, sumR_eq, Nat.cast_sum,
    ← Fin.sum_univ_eq_sum_range (fun s => ((sumR 16 fun i => f s i : ℕ) : ℤ)) 20]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [sumR_eq, Nat.cast_sum, ← Fin.sum_univ_eq_sum_range (fun i => (f s.val i : ℤ)) 16]

theorem S_window (r : ℕ) (hr : r < 30) : S ((16 : ℤ) + r) = b (16 + r) := by
  have h := congrArg (Nat.cast : ℕ → ℤ) (period_facts r hr).2.1
  rw [sumR2] at h
  rw [← h, S]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  rw [inner_nat q.1 q.2 r hr, innerZ_eq _ _ _ q.1.isLt q.2.isLt hr]

theorem Gs_window (r : ℕ) (hr : r < 30) : Gs ((16 : ℤ) + r) = ((3 * dv (12 + r) : ℕ) : ℤ) := by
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

/-- Every piece length is nonnegative from n = 16 on: checked on one period, then shifted. -/
theorem inner_nonneg (s : Fin 20) (i : Fin 16) (n : ℤ) (hn : 16 ≤ n) : 0 ≤ inner s i n := by
  obtain ⟨t, rfl⟩ : ∃ t : ℕ, n = 16 + t := ⟨(n - 16).toNat, by omega⟩
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    by_cases ht : t < 30
    · rw [inner_nat s i t ht, innerZ_eq _ _ _ s.isLt i.isLt ht]
      exact Nat.cast_nonneg _
    · have := ih (t - 30) (by omega) (by omega)
      have e : (16 : ℤ) + t = (16 + (t - 30 : ℕ)) + 30 := by
        push_cast [Nat.cast_sub (by omega : 30 ≤ t)]; ring
      rw [e, inner_shift]
      have hpos : 0 ≤ mh i + mk i := by
        rw [← (tab_facet i).2.2.2.2]
        exact Nat.cast_nonneg _
      split_ifs <;> linarith

theorem cnt_eq_S (n : ℤ) (hn : 16 ≤ n) : (cnt n : ℤ) = S n := by
  rw [cnt_eq_sum, S, Nat.cast_sum]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [card_piece p.1 p.2 n hn]
  exact Int.toNat_of_nonneg (inner_nonneg p.1 p.2 n hn)

/-- The growth of b over 30 terms is that of S, from the window by periodicity. -/
theorem grow (n : ℕ) (hn : 16 ≤ n) : (3 : ℤ) * (dv (n - 4) : ℤ) = Gs n := by
  have hr : (n - 16) % 30 < 30 := Nat.mod_lt _ (by norm_num)
  have e1 : (n : ℤ) = ((16 : ℤ) + (((n - 16) % 30 : ℕ) : ℤ)) + 30 * (((n - 16) / 30 : ℕ) : ℤ) := by
    omega
  have e2 : dv (n - 4) = dv (12 + (n - 16) % 30) := by
    simp only [dv]
    congr 1
    omega
  rw [e1, Gs_periodic, Gs_window _ hr, e2]
  push_cast
  ring

theorem S_eq_b (n : ℕ) (hn : 16 ≤ n) : S n = b n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n < 46
    · obtain ⟨r, rfl⟩ : ∃ r, n = 16 + r := ⟨n - 16, by omega⟩
      push_cast
      exact S_window r (by omega)
    · have h1 := ih (n - 30) (by omega) (by omega)
      have h2 := S_shift ((n - 30 : ℕ) : ℤ)
      have h3 := b_shift (n - 30) (by omega)
      have h4 := grow (n - 30) (by omega)
      rw [show n - 30 + 30 = n by omega] at h3
      rw [show ((n - 30 : ℕ) : ℤ) + 30 = n by omega] at h2
      rw [h2, h1, h3]
      push_cast
      linarith

/-! ## The small spheres

The points with F ≤ 15 lie in the box -4 ≤ x ≤ 4, -4 ≤ y ≤ 4 (`small_box`). In natural-number
coordinates a = x + 4, b = y + 4 every potential is PtN - NtN (`pot_box`), so F is their largest
difference FN (`F_FN`), and the kernel counts the box points on each level (`smallOK`). -/

theorem small_box (x y : ℤ) (s : Fin 20) (h : F (x, y, s) ≤ 15) :
    -4 ≤ x ∧ x ≤ 4 ∧ -4 ≤ y ∧ y ≤ 4 := by
  obtain ⟨b1, b2, b3, b4⟩ := coord_le x y s
  omega

/-- Potential i at the box point ((a : ℤ) - 4, (b : ℤ) - 4, s) is PtN i a b s - NtN i a b. -/
def PtN (i a b s : ℕ) : ℕ := Nat.add (Nat.add (Nat.add (Nat.mul (AW i) a) 64) (Nat.mul (BW i) b)) (CW s i)

def NtN (i a b : ℕ) : ℕ := Nat.add (Nat.add (Nat.add (Nat.mul (AW i) 4) (Nat.mul (BW i) 4)) 8) (Nat.add (Nat.mul 8 a) (Nat.mul 8 b))

theorem pot_box (a b : ℕ) (s : Fin 20) (i : Fin 16) :
    pot ((a : ℤ) - 4, (b : ℤ) - 4, s) i = (PtN i.val a b s.val : ℤ) - NtN i.val a b := by
  simp only [pot, PtN, NtN, A_W, B_W, C_W, Nat.add_eq, Nat.mul_eq]
  push_cast
  ring

/-- F at the box point (a, b, s), in natural numbers. -/
noncomputable def FN (a b s : ℕ) : ℕ := maxR 16 fun i => Nat.sub (PtN i a b s) (NtN i a b)

theorem F_FN (a b : ℕ) (s : Fin 20) : F ((a : ℤ) - 4, (b : ℤ) - 4, s) = (FN a b s.val : ℤ) := by
  have h0 := F_nonneg ((a : ℤ) - 4, (b : ℤ) - 4, s)
  simp only [FN, Nat.sub_eq]
  apply le_antisymm
  · obtain ⟨k, hk⟩ := F_attained ((a : ℤ) - 4, (b : ℤ) - 4, s)
    have h1 := pot_box a b s k
    have h2 := le_maxR 16 (fun i => PtN i a b s.val - NtN i a b) k.val k.isLt
    omega
  · have h3 : (maxR 16 fun i => PtN i a b s.val - NtN i a b) ≤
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
  sumR 9 fun a => sumR 9 fun b => sumR 20 fun s => cond (Nat.beq (FN a b s) f) 1 0

/-- The small sphere f agrees with b. -/
noncomputable def smallR (f : ℕ) : Bool := Nat.beq (cntB f) (b f)

/-! The small spheres 4 .. 15, checked by the kernel in pieces of consecutive levels. -/

def smallK0 : PLift (allI 4 12 smallR = true) :=
  ⟨by decide +kernel⟩

theorem small_eq (n : ℕ) (h1 : 4 ≤ n) (h2 : n < 16) : cntB n = b n := by
  have h : smallR n = true := by
    exact allI_get _ _ _ smallK0.down n (by omega) (by omega)
  simpa only [smallR, Nat.beq_eq] using h

/-- The box points by natural-number coordinates. -/
def ib (q : ℕ × ℕ × Fin 20) : V := ((q.1 : ℤ) - 4, (q.2.1 : ℤ) - 4, q.2.2)

theorem ib_inj : Function.Injective ib := by
  rintro ⟨a, b, s⟩ ⟨a', b', s'⟩ h
  simp only [ib, Prod.mk.injEq] at h
  obtain ⟨h1, h2, rfl⟩ := h
  have e1 : a = a' := by omega
  have e2 : b = b' := by omega
  rw [e1, e2]

theorem cnt_small (f : ℕ) (hf : f ≤ 15) : cnt f = cntB f := by
  have hs : {v : V | F v = (f : ℤ)} = ↑(((Finset.range 9 ×ˢ (Finset.range 9 ×ˢ Finset.univ)).filter
      (fun q : ℕ × ℕ × Fin 20 => FN q.1 q.2.1 q.2.2.val = f)).image ib) := by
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
  rw [sumR_eq, ← Fin.sum_univ_eq_sum_range (fun s => cond (Nat.beq (FN a b s) f) 1 0) 20]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  dsimp only
  cases h : Nat.beq (FN a b s.val) f
  · rw [if_neg (Nat.ne_of_beq_eq_false h)]
    rfl
  · rw [if_pos (Nat.eq_of_beq_eq_true h)]
    rfl

/-! ## The coordination sequence

`a n` counts the level set F = n from n = 4 on (`a_eq_cnt`, from `a_eq_F`), and `small_vals`
lists the terms below 4. The terms from 4 to 15 are counted in the box, those from 16 on
are S(n), and all agree with the closed form b (`a_eq_b`). The step from n to n + 10, the closed form
per residue (`a_closed`), the controls, the recurrence and the g.f. follow, their base cases checked by
the kernel on b. -/

theorem a_eq_cnt (n : ℕ) (hn : 4 ≤ n) : a n = cnt n := by
  rw [a_eq_F n hn, cnt]
  congr 1
  ext v
  simp only [Set.mem_ofPred_eq]
  have := F_nonneg v
  omega

theorem a_eq_S (n : ℕ) (hn : 16 ≤ n) : (a n : ℤ) = S n := by
  rw [a_eq_cnt n (by omega)]
  exact cnt_eq_S n (by exact_mod_cast hn)

def smallR0K : PLift ((List.range 4).map b = [1, 4, 8, 10]) :=
  ⟨by decide +kernel⟩

theorem a_lt_R0 (n : ℕ) (hn : n < 4) : a n = b n := by
  have h : (List.range 4).map a = (List.range 4).map b := by
    rw [small_vals]
    exact smallR0K.down.symm
  exact List.map_inj_left.1 h n (List.mem_range.2 hn)

/-- The coordination sequence in closed form. -/
theorem a_eq_b (n : ℕ) : a n = b n := by
  rcases (show n < 4 ∨ (4 ≤ n ∧ n < 16) ∨ 16 ≤ n by omega) with h | ⟨h1, h2⟩ | h
  · exact a_lt_R0 n h
  · rw [a_eq_cnt n h1, cnt_small _ (by omega)]
    exact small_eq n h1 h2
  · have h1 := a_eq_S n h
    rw [S_eq_b n h] at h1
    exact_mod_cast h1

def dconst_baseK : PLift (∀ r : ℕ, r < 10 → dtabV r = 40) :=
  ⟨by decide +kernel⟩

theorem dconst_base : ∀ r : ℕ, r < 10 → dtabV r = 40 := dconst_baseK.down

theorem dv_const : ∀ t : ℕ, dv t = 40 := by
  intro t
  rw [dv]
  exact dconst_base _ (Nat.mod_lt _ (by norm_num))

/-- The step a(n + 10) = a(n) + 40 for n ≥ 4. -/
theorem a_step (n : ℕ) (hn : 4 ≤ n) : a (n + 10) = a n + 40 := by
  rw [a_eq_b, a_eq_b, b_step n hn, dv_const]

/-! The steps and the values on one period, by the kernel in pieces of 8 residues, and the closed form
per residue on each piece. -/

def closedK0 : PLift (dv 0 = 40 ∧ tblV 0 = 15 ∧ dv 1 = 40 ∧ tblV 1 = 20 ∧ dv 2 = 40 ∧ tblV 2 = 23 ∧ dv 3 = 40 ∧ tblV 3 = 30 ∧ dv 4 = 40 ∧ tblV 4 = 32 ∧ dv 5 = 40 ∧ tblV 5 = 34 ∧ dv 6 = 40 ∧ tblV 6 = 40 ∧ dv 7 = 40 ∧ tblV 7 = 44) :=
  ⟨by decide +kernel⟩

def closedK1 : PLift (dv 8 = 40 ∧ tblV 8 = 50 ∧ dv 9 = 40 ∧ tblV 9 = 52) :=
  ⟨by decide +kernel⟩

theorem a_closed0 (k : ℕ) :
    a (10 * k + 4) = 40 * k + 15 ∧
    a (10 * k + 5) = 40 * k + 20 ∧
    a (10 * k + 6) = 40 * k + 23 ∧
    a (10 * k + 7) = 40 * k + 30 ∧
    a (10 * k + 8) = 40 * k + 32 ∧
    a (10 * k + 9) = 40 * k + 34 ∧
    a (10 * k + 10) = 40 * k + 40 ∧
    a (10 * k + 11) = 40 * k + 44 := by
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15⟩ := closedK0.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 10 * k + 4 = 10 * k + (4 + 0) from rfl, b_res k 0 (by decide), c0, c1]
  · rw [show 10 * k + 5 = 10 * k + (4 + 1) from rfl, b_res k 1 (by decide), c2, c3]
  · rw [show 10 * k + 6 = 10 * k + (4 + 2) from rfl, b_res k 2 (by decide), c4, c5]
  · rw [show 10 * k + 7 = 10 * k + (4 + 3) from rfl, b_res k 3 (by decide), c6, c7]
  · rw [show 10 * k + 8 = 10 * k + (4 + 4) from rfl, b_res k 4 (by decide), c8, c9]
  · rw [show 10 * k + 9 = 10 * k + (4 + 5) from rfl, b_res k 5 (by decide), c10, c11]
  · rw [show 10 * k + 10 = 10 * k + (4 + 6) from rfl, b_res k 6 (by decide), c12, c13]
  · rw [show 10 * k + 11 = 10 * k + (4 + 7) from rfl, b_res k 7 (by decide), c14, c15]

theorem a_closed1 (k : ℕ) :
    a (10 * k + 12) = 40 * k + 50 ∧
    a (10 * k + 13) = 40 * k + 52 := by
  obtain ⟨c16, c17, c18, c19⟩ := closedK1.down
  simp only [a_eq_b]
  refine ⟨?_, ?_⟩
  · rw [show 10 * k + 12 = 10 * k + (4 + 8) from rfl, b_res k 8 (by decide), c16, c17]
  · rw [show 10 * k + 13 = 10 * k + (4 + 9) from rfl, b_res k 9 (by decide), c18, c19]

/-- The closed form per residue of n mod 10, for n ≥ 4. -/
theorem a_closed (k : ℕ) :
    a (10 * k + 4) = 40 * k + 15 ∧
    a (10 * k + 5) = 40 * k + 20 ∧
    a (10 * k + 6) = 40 * k + 23 ∧
    a (10 * k + 7) = 40 * k + 30 ∧
    a (10 * k + 8) = 40 * k + 32 ∧
    a (10 * k + 9) = 40 * k + 34 ∧
    a (10 * k + 10) = 40 * k + 40 ∧
    a (10 * k + 11) = 40 * k + 44 ∧
    a (10 * k + 12) = 40 * k + 50 ∧
    a (10 * k + 13) = 40 * k + 52 := by
  obtain ⟨x0, x1, x2, x3, x4, x5, x6, x7⟩ := a_closed0 k
  obtain ⟨x8, x9⟩ := a_closed1 k
  exact ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9⟩

def controlsK : PLift ((List.range 50).map b = [1, 4, 8, 10, 15, 20, 23, 30, 32, 34, 40, 44, 50, 52, 55, 60, 63, 70, 72, 74, 80, 84, 90, 92, 95, 100, 103, 110, 112, 114, 120, 124, 130, 132, 135, 140, 143, 150, 152, 154, 160, 164, 170, 172, 175, 180, 183, 190, 192, 194]) :=
  ⟨by decide +kernel⟩

/-- Controls: the entry's data a(0..49). -/
theorem controls : (List.range 50).map a =
    [1, 4, 8, 10, 15, 20, 23, 30, 32, 34, 40, 44, 50, 52, 55, 60, 63, 70, 72, 74, 80, 84, 90, 92, 95, 100, 103, 110, 112, 114, 120, 124, 130, 132, 135, 140, 143, 150, 152, 154, 160, 164, 170, 172, 175, 180, 183, 190, 192, 194] := by
  rw [show a = b from funext a_eq_b]
  exact controlsK.down

/-! The steps satisfy the recurrence, on one period of the residues (negative terms moved across). -/

def drec_baseK : PLift (∀ t : ℕ, t < 10 → dv (t + 10) + 2 * dv (t + 8) + 2 * dv (t + 6) + 2 * dv (t + 4) + 2 * dv (t + 2) + dv (t + 0) = 2 * dv (t + 9) + 2 * dv (t + 7) + 2 * dv (t + 5) + 2 * dv (t + 3) + 2 * dv (t + 1)) :=
  ⟨by decide +kernel⟩

theorem drec_base : ∀ t : ℕ, t < 10 → dv (t + 10) + 2 * dv (t + 8) + 2 * dv (t + 6) + 2 * dv (t + 4) + 2 * dv (t + 2) + dv (t + 0) = 2 * dv (t + 9) + 2 * dv (t + 7) + 2 * dv (t + 5) + 2 * dv (t + 3) + 2 * dv (t + 1) := drec_baseK.down

theorem drec (t : ℕ) : (dv (t + 10) : ℤ) = 2 * (dv (t + 9) : ℤ) - 2 * (dv (t + 8) : ℤ) + 2 * (dv (t + 7) : ℤ) - 2 * (dv (t + 6) : ℤ) + 2 * (dv (t + 5) : ℤ) - 2 * (dv (t + 4) : ℤ) + 2 * (dv (t + 3) : ℤ) - 2 * (dv (t + 2) : ℤ) + 2 * (dv (t + 1) : ℤ) - (dv (t + 0) : ℤ) := by
  have e : ∀ o : ℕ, dv (t + o) = dv (t % 10 + o) := fun o => by
    rw [dv, dv, Nat.mod_add_mod]
  rw [e 0, e 1, e 2, e 3, e 4, e 5, e 6, e 7, e 8, e 9, e 10]
  have h := congrArg (Nat.cast : ℕ → ℤ) (drec_base (t % 10) (Nat.mod_lt _ (by norm_num)))
  push_cast at h
  linarith

/-! The recurrence on its first 10 terms, by the kernel (negative terms moved across). -/

def recur_baseK : PLift (∀ q : ℕ, q < 10 → b (q + 14) + 2 * b (q + 12) + 2 * b (q + 10) + 2 * b (q + 8) + 2 * b (q + 6) + b (q + 4) = 2 * b (q + 13) + 2 * b (q + 11) + 2 * b (q + 9) + 2 * b (q + 7) + 2 * b (q + 5)) :=
  ⟨by decide +kernel⟩

theorem recur_base : ∀ q : ℕ, q < 10 → b (q + 14) + 2 * b (q + 12) + 2 * b (q + 10) + 2 * b (q + 8) + 2 * b (q + 6) + b (q + 4) = 2 * b (q + 13) + 2 * b (q + 11) + 2 * b (q + 9) + 2 * b (q + 7) + 2 * b (q + 5) := recur_baseK.down

theorem b_recur (q : ℕ) : (b (q + 14) : ℤ) = 2 * b (q + 13) - 2 * b (q + 12) + 2 * b (q + 11) - 2 * b (q + 10) + 2 * b (q + 9) - 2 * b (q + 8) + 2 * b (q + 7) - 2 * b (q + 6) + 2 * b (q + 5) - b (q + 4) := by
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    rcases (show q < 10 ∨ 10 ≤ q by omega) with hq | hq
    · have h := congrArg (Nat.cast : ℕ → ℤ) (recur_base q hq)
      push_cast at h
      linarith
    · obtain ⟨v, rfl⟩ : ∃ v, q = v + 10 := ⟨q - 10, by omega⟩
      have h0 : (b (v + 14) : ℤ) = 2 * b (v + 13) - 2 * b (v + 12) + 2 * b (v + 11) - 2 * b (v + 10) + 2 * b (v + 9) - 2 * b (v + 8) + 2 * b (v + 7) - 2 * b (v + 6) + 2 * b (v + 5) - b (v + 4) := ih (v + 0) (by omega)
      have hd := drec v
      have s4 : (b (v + 14) : ℤ) = b (v + 4) + dv (v + 0) := by
        have h := b_step (v + 4) (le_trans (by decide : 4 ≤ 4) (Nat.le_add_left _ v))
        rw [show v + 4 + 10 = v + 14 from Nat.add_assoc _ _ _,
          show v + 4 - 4 = v + 0 from Nat.add_sub_assoc (by decide : 4 ≤ 4) v] at h
        exact_mod_cast h
      have s5 : (b (v + 15) : ℤ) = b (v + 5) + dv (v + 1) := by
        have h := b_step (v + 5) (le_trans (by decide : 4 ≤ 5) (Nat.le_add_left _ v))
        rw [show v + 5 + 10 = v + 15 from Nat.add_assoc _ _ _,
          show v + 5 - 4 = v + 1 from Nat.add_sub_assoc (by decide : 4 ≤ 5) v] at h
        exact_mod_cast h
      have s6 : (b (v + 16) : ℤ) = b (v + 6) + dv (v + 2) := by
        have h := b_step (v + 6) (le_trans (by decide : 4 ≤ 6) (Nat.le_add_left _ v))
        rw [show v + 6 + 10 = v + 16 from Nat.add_assoc _ _ _,
          show v + 6 - 4 = v + 2 from Nat.add_sub_assoc (by decide : 4 ≤ 6) v] at h
        exact_mod_cast h
      have s7 : (b (v + 17) : ℤ) = b (v + 7) + dv (v + 3) := by
        have h := b_step (v + 7) (le_trans (by decide : 4 ≤ 7) (Nat.le_add_left _ v))
        rw [show v + 7 + 10 = v + 17 from Nat.add_assoc _ _ _,
          show v + 7 - 4 = v + 3 from Nat.add_sub_assoc (by decide : 4 ≤ 7) v] at h
        exact_mod_cast h
      have s8 : (b (v + 18) : ℤ) = b (v + 8) + dv (v + 4) := by
        have h := b_step (v + 8) (le_trans (by decide : 4 ≤ 8) (Nat.le_add_left _ v))
        rw [show v + 8 + 10 = v + 18 from Nat.add_assoc _ _ _,
          show v + 8 - 4 = v + 4 from Nat.add_sub_assoc (by decide : 4 ≤ 8) v] at h
        exact_mod_cast h
      have s9 : (b (v + 19) : ℤ) = b (v + 9) + dv (v + 5) := by
        have h := b_step (v + 9) (le_trans (by decide : 4 ≤ 9) (Nat.le_add_left _ v))
        rw [show v + 9 + 10 = v + 19 from Nat.add_assoc _ _ _,
          show v + 9 - 4 = v + 5 from Nat.add_sub_assoc (by decide : 4 ≤ 9) v] at h
        exact_mod_cast h
      have s10 : (b (v + 20) : ℤ) = b (v + 10) + dv (v + 6) := by
        have h := b_step (v + 10) (le_trans (by decide : 4 ≤ 10) (Nat.le_add_left _ v))
        rw [show v + 10 + 10 = v + 20 from Nat.add_assoc _ _ _,
          show v + 10 - 4 = v + 6 from Nat.add_sub_assoc (by decide : 4 ≤ 10) v] at h
        exact_mod_cast h
      have s11 : (b (v + 21) : ℤ) = b (v + 11) + dv (v + 7) := by
        have h := b_step (v + 11) (le_trans (by decide : 4 ≤ 11) (Nat.le_add_left _ v))
        rw [show v + 11 + 10 = v + 21 from Nat.add_assoc _ _ _,
          show v + 11 - 4 = v + 7 from Nat.add_sub_assoc (by decide : 4 ≤ 11) v] at h
        exact_mod_cast h
      have s12 : (b (v + 22) : ℤ) = b (v + 12) + dv (v + 8) := by
        have h := b_step (v + 12) (le_trans (by decide : 4 ≤ 12) (Nat.le_add_left _ v))
        rw [show v + 12 + 10 = v + 22 from Nat.add_assoc _ _ _,
          show v + 12 - 4 = v + 8 from Nat.add_sub_assoc (by decide : 4 ≤ 12) v] at h
        exact_mod_cast h
      have s13 : (b (v + 23) : ℤ) = b (v + 13) + dv (v + 9) := by
        have h := b_step (v + 13) (le_trans (by decide : 4 ≤ 13) (Nat.le_add_left _ v))
        rw [show v + 13 + 10 = v + 23 from Nat.add_assoc _ _ _,
          show v + 13 - 4 = v + 9 from Nat.add_sub_assoc (by decide : 4 ≤ 13) v] at h
        exact_mod_cast h
      have s14 : (b (v + 24) : ℤ) = b (v + 14) + dv (v + 10) := by
        have h := b_step (v + 14) (le_trans (by decide : 4 ≤ 14) (Nat.le_add_left _ v))
        rw [show v + 14 + 10 = v + 24 from Nat.add_assoc _ _ _,
          show v + 14 - 4 = v + 10 from Nat.add_sub_assoc (by decide : 4 ≤ 14) v] at h
        exact_mod_cast h
      show (b (v + 24) : ℤ) = 2 * b (v + 23) - 2 * b (v + 22) + 2 * b (v + 21) - 2 * b (v + 20) + 2 * b (v + 19) - 2 * b (v + 18) + 2 * b (v + 17) - 2 * b (v + 16) + 2 * b (v + 15) - b (v + 14)
      linear_combination s14 - (2) * s13 - (-2) * s12 - (2) * s11 - (-2) * s10 - (2) * s9 - (-2) * s8 - (2) * s7 - (-2) * s6 - (2) * s5 - (-1) * s4 + h0 + hd

/-- The recurrence. -/
theorem recur : ∀ n : ℕ, 13 < n → (a n : ℤ) = 2 * a (n - 1) - 2 * a (n - 2) + 2 * a (n - 3) - 2 * a (n - 4) + 2 * a (n - 5) - 2 * a (n - 6) + 2 * a (n - 7) - 2 * a (n - 8) + 2 * a (n - 9) - a (n - 10) := by
  intro n hn
  obtain ⟨q, rfl⟩ : ∃ q, n = q + 14 := ⟨n - 14, by omega⟩
  rw [show q + 14 - 1 = q + 13 from Nat.add_sub_assoc (by decide : 1 ≤ 14) q, show q + 14 - 2 = q + 12 from Nat.add_sub_assoc (by decide : 2 ≤ 14) q, show q + 14 - 3 = q + 11 from Nat.add_sub_assoc (by decide : 3 ≤ 14) q, show q + 14 - 4 = q + 10 from Nat.add_sub_assoc (by decide : 4 ≤ 14) q, show q + 14 - 5 = q + 9 from Nat.add_sub_assoc (by decide : 5 ≤ 14) q, show q + 14 - 6 = q + 8 from Nat.add_sub_assoc (by decide : 6 ≤ 14) q, show q + 14 - 7 = q + 7 from Nat.add_sub_assoc (by decide : 7 ≤ 14) q, show q + 14 - 8 = q + 6 from Nat.add_sub_assoc (by decide : 8 ≤ 14) q, show q + 14 - 9 = q + 5 from Nat.add_sub_assoc (by decide : 9 ≤ 14) q, show q + 14 - 10 = q + 4 from Nat.add_sub_assoc (by decide : 10 ≤ 14) q]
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

/-- The coefficients of A * DEN and NUM agree below 14, in natural numbers (negative terms moved
across). -/
def gfL (n : ℕ) : ℕ := Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (b n) (Nat.mul 2 (bk n 2))) (Nat.mul 2 (bk n 4))) (Nat.mul 2 (bk n 6))) (Nat.mul 2 (bk n 8))) (bk n 10)) (Nat.mul 2 (ind n 8))) (Nat.mul 2 (ind n 13))

def gfR (n : ℕ) : ℕ := Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul 2 (bk n 1)) (Nat.mul 2 (bk n 3))) (Nat.mul 2 (bk n 5))) (Nat.mul 2 (bk n 7))) (Nat.mul 2 (bk n 9))) (ind n 0)) (Nat.mul 2 (ind n 1))) (Nat.mul 2 (ind n 2))) (Nat.mul 5 (ind n 4))) (Nat.mul 3 (ind n 6))) (Nat.mul 4 (ind n 7))) (Nat.mul 4 (ind n 9))) (ind n 10)) (Nat.mul 2 (ind n 12))

def gfK : PLift ((allR 14 fun n => Nat.beq (gfL n) (gfR n)) = true) :=
  ⟨by decide +kernel⟩

/-- The coefficient identity of the g.f. below 14, from the kernel check. -/
theorem gf_low (n : ℕ) (hn : n < 14) :
    1 * (b (n) : ℚ) - 2 * (if 1 ≤ n then (b (n - 1) : ℚ) else 0) + 2 * (if 2 ≤ n then (b (n - 2) : ℚ) else 0) - 2 * (if 3 ≤ n then (b (n - 3) : ℚ) else 0) + 2 * (if 4 ≤ n then (b (n - 4) : ℚ) else 0) - 2 * (if 5 ≤ n then (b (n - 5) : ℚ) else 0) + 2 * (if 6 ≤ n then (b (n - 6) : ℚ) else 0) - 2 * (if 7 ≤ n then (b (n - 7) : ℚ) else 0) + 2 * (if 8 ≤ n then (b (n - 8) : ℚ) else 0) - 2 * (if 9 ≤ n then (b (n - 9) : ℚ) else 0) + 1 * (if 10 ≤ n then (b (n - 10) : ℚ) else 0) =
      (if n = 0 then (1 : ℚ) else 0) * 1 + (if n = 1 then (1 : ℚ) else 0) * 2 + (if n = 2 then (1 : ℚ) else 0) * 2 + (if n = 4 then (1 : ℚ) else 0) * 5 + (if n = 6 then (1 : ℚ) else 0) * 3 + (if n = 7 then (1 : ℚ) else 0) * 4 - (if n = 8 then (1 : ℚ) else 0) * 2 + (if n = 9 then (1 : ℚ) else 0) * 4 + (if n = 10 then (1 : ℚ) else 0) * 1 + (if n = 12 then (1 : ℚ) else 0) * 2 - (if n = 13 then (1 : ℚ) else 0) * 2 := by
  have h := (allR_iff _ _).1 gfK.down n hn
  rw [Nat.beq_eq] at h
  have hq := congrArg (Nat.cast : ℕ → ℚ) h
  simp only [gfL, gfR, Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
    Nat.cast_zero, cast_bk, cast_ind] at hq
  linarith

/-- The coefficient identity of the g.f. from 14 on, from the recurrence. -/
theorem gf_high (q : ℕ) :
    1 * (b (q + 14) : ℚ) - 2 * (if 1 ≤ q + 14 then (b (q + 14 - 1) : ℚ) else 0) + 2 * (if 2 ≤ q + 14 then (b (q + 14 - 2) : ℚ) else 0) - 2 * (if 3 ≤ q + 14 then (b (q + 14 - 3) : ℚ) else 0) + 2 * (if 4 ≤ q + 14 then (b (q + 14 - 4) : ℚ) else 0) - 2 * (if 5 ≤ q + 14 then (b (q + 14 - 5) : ℚ) else 0) + 2 * (if 6 ≤ q + 14 then (b (q + 14 - 6) : ℚ) else 0) - 2 * (if 7 ≤ q + 14 then (b (q + 14 - 7) : ℚ) else 0) + 2 * (if 8 ≤ q + 14 then (b (q + 14 - 8) : ℚ) else 0) - 2 * (if 9 ≤ q + 14 then (b (q + 14 - 9) : ℚ) else 0) + 1 * (if 10 ≤ q + 14 then (b (q + 14 - 10) : ℚ) else 0) =
      (if q + 14 = 0 then (1 : ℚ) else 0) * 1 + (if q + 14 = 1 then (1 : ℚ) else 0) * 2 + (if q + 14 = 2 then (1 : ℚ) else 0) * 2 + (if q + 14 = 4 then (1 : ℚ) else 0) * 5 + (if q + 14 = 6 then (1 : ℚ) else 0) * 3 + (if q + 14 = 7 then (1 : ℚ) else 0) * 4 - (if q + 14 = 8 then (1 : ℚ) else 0) * 2 + (if q + 14 = 9 then (1 : ℚ) else 0) * 4 + (if q + 14 = 10 then (1 : ℚ) else 0) * 1 + (if q + 14 = 12 then (1 : ℚ) else 0) * 2 - (if q + 14 = 13 then (1 : ℚ) else 0) * 2 := by
  have h : (b (q + 14) : ℤ) = 2 * b (q + 13) - 2 * b (q + 12) + 2 * b (q + 11) - 2 * b (q + 10) + 2 * b (q + 9) - 2 * b (q + 8) + 2 * b (q + 7) - 2 * b (q + 6) + 2 * b (q + 5) - b (q + 4) := b_recur (q + 0)
  have hq := congrArg (fun z : ℤ => (z : ℚ)) h
  push_cast at hq
  simp only [show q + 14 - 1 = q + 13 from Nat.add_sub_assoc (by decide : 1 ≤ 14) q, show q + 14 - 2 = q + 12 from Nat.add_sub_assoc (by decide : 2 ≤ 14) q, show q + 14 - 3 = q + 11 from Nat.add_sub_assoc (by decide : 3 ≤ 14) q, show q + 14 - 4 = q + 10 from Nat.add_sub_assoc (by decide : 4 ≤ 14) q, show q + 14 - 5 = q + 9 from Nat.add_sub_assoc (by decide : 5 ≤ 14) q, show q + 14 - 6 = q + 8 from Nat.add_sub_assoc (by decide : 6 ≤ 14) q, show q + 14 - 7 = q + 7 from Nat.add_sub_assoc (by decide : 7 ≤ 14) q, show q + 14 - 8 = q + 6 from Nat.add_sub_assoc (by decide : 8 ≤ 14) q, show q + 14 - 9 = q + 5 from Nat.add_sub_assoc (by decide : 9 ≤ 14) q, show q + 14 - 10 = q + 4 from Nat.add_sub_assoc (by decide : 10 ≤ 14) q, show 1 ≤ q + 14 from le_trans (by decide : 1 ≤ 14) (Nat.le_add_left 14 q), show 2 ≤ q + 14 from le_trans (by decide : 2 ≤ 14) (Nat.le_add_left 14 q), show 3 ≤ q + 14 from le_trans (by decide : 3 ≤ 14) (Nat.le_add_left 14 q), show 4 ≤ q + 14 from le_trans (by decide : 4 ≤ 14) (Nat.le_add_left 14 q), show 5 ≤ q + 14 from le_trans (by decide : 5 ≤ 14) (Nat.le_add_left 14 q), show 6 ≤ q + 14 from le_trans (by decide : 6 ≤ 14) (Nat.le_add_left 14 q), show 7 ≤ q + 14 from le_trans (by decide : 7 ≤ 14) (Nat.le_add_left 14 q), show 8 ≤ q + 14 from le_trans (by decide : 8 ≤ 14) (Nat.le_add_left 14 q), show 9 ≤ q + 14 from le_trans (by decide : 9 ≤ 14) (Nat.le_add_left 14 q), show 10 ≤ q + 14 from le_trans (by decide : 10 ≤ 14) (Nat.le_add_left 14 q), show ¬ q + 14 = 0 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0 < 14) (Nat.le_add_left 14 q)), show ¬ q + 14 = 1 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 1 < 14) (Nat.le_add_left 14 q)), show ¬ q + 14 = 2 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 2 < 14) (Nat.le_add_left 14 q)), show ¬ q + 14 = 4 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 4 < 14) (Nat.le_add_left 14 q)), show ¬ q + 14 = 6 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 6 < 14) (Nat.le_add_left 14 q)), show ¬ q + 14 = 7 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 7 < 14) (Nat.le_add_left 14 q)), show ¬ q + 14 = 8 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 8 < 14) (Nat.le_add_left 14 q)), show ¬ q + 14 = 9 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 9 < 14) (Nat.le_add_left 14 q)), show ¬ q + 14 = 10 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 10 < 14) (Nat.le_add_left 14 q)), show ¬ q + 14 = 12 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 12 < 14) (Nat.le_add_left 14 q)), show ¬ q + 14 = 13 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 13 < 14) (Nat.le_add_left 14 q)), if_true, if_false]
  linear_combination (1) * hq

open PowerSeries in
/-- The denominator times A, as a sum of monomials. -/
theorem gf_den (A : ℚ⟦X⟧) : A * ((X - 1) ^ 2 * (X ^ 4 - X ^ 3 + X ^ 2 - X + 1) * (X ^ 4 + X ^ 3 + X ^ 2 + X + 1)) = C 1 * A - C 2 * (A * X ^ 1) + C 2 * (A * X ^ 2) - C 2 * (A * X ^ 3) + C 2 * (A * X ^ 4) - C 2 * (A * X ^ 5) + C 2 * (A * X ^ 6) - C 2 * (A * X ^ 7) + C 2 * (A * X ^ 8) - C 2 * (A * X ^ 9) + C 1 * (A * X ^ 10) := by
  simp only [map_ofNat, map_one]
  ring

open PowerSeries in
/-- The numerator as a sum of monomials. -/
theorem gf_num : (-2 * X ^ 13 + 2 * X ^ 12 + X ^ 10 + 4 * X ^ 9 - 2 * X ^ 8 + 4 * X ^ 7 + 3 * X ^ 6 + 5 * X ^ 4 + 2 * X ^ 2 + 2 * X + 1 : ℚ⟦X⟧) = X ^ 0 * C 1 + X ^ 1 * C 2 + X ^ 2 * C 2 + X ^ 4 * C 5 + X ^ 6 * C 3 + X ^ 7 * C 4 - X ^ 8 * C 2 + X ^ 9 * C 4 + X ^ 10 * C 1 + X ^ 12 * C 2 - X ^ 13 * C 2 := by
  simp only [map_ofNat, map_one]
  ring

open PowerSeries in
/-- The generating function. -/
theorem gf : PowerSeries.mk (fun n => (a n : ℚ)) * ((X - 1) ^ 2 * (X ^ 4 - X ^ 3 + X ^ 2 - X + 1) * (X ^ 4 + X ^ 3 + X ^ 2 + X + 1)) =
      -2 * X ^ 13 + 2 * X ^ 12 + X ^ 10 + 4 * X ^ 9 - 2 * X ^ 8 + 4 * X ^ 7 + 3 * X ^ 6 + 5 * X ^ 4 + 2 * X ^ 2 + 2 * X + 1 := by
  set A : ℚ⟦X⟧ := PowerSeries.mk (fun n => (a n : ℚ)) with hA
  rw [gf_den A, gf_num]
  ext n
  have hc : ∀ k, coeff k A = (b k : ℚ) := fun k => by rw [hA, coeff_mk, a_eq_b]
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_C, coeff_X_pow, coeff_mul_X_pow', hc]
  rcases Nat.lt_or_ge n 14 with hn | hn
  · linarith [gf_low n hn]
  · obtain ⟨q, rfl⟩ : ∃ q, n = q + 14 := ⟨n - 14, by omega⟩
    linarith [gf_high q]

end Count

open PowerSeries in
/-- The generating function. -/
theorem gf : PowerSeries.mk (fun n => (a n : ℚ)) * ((X - 1) ^ 2 * (X ^ 4 - X ^ 3 + X ^ 2 - X + 1) * (X ^ 4 + X ^ 3 + X ^ 2 + X + 1)) =
      -2 * X ^ 13 + 2 * X ^ 12 + X ^ 10 + 4 * X ^ 9 - 2 * X ^ 8 + 4 * X ^ 7 + 3 * X ^ 6 + 5 * X ^ 4 + 2 * X ^ 2 + 2 * X + 1 := Count.gf

/-- The recurrence. -/
theorem recur : ∀ n : ℕ, 13 < n → (a n : ℤ) = 2 * a (n - 1) - 2 * a (n - 2) + 2 * a (n - 3) - 2 * a (n - 4) + 2 * a (n - 5) - 2 * a (n - 6) + 2 * a (n - 7) - 2 * a (n - 8) + 2 * a (n - 9) - a (n - 10) := Count.recur

/-- Controls: the entry's data a(0..49). -/
theorem controls : (List.range 50).map a =
    [1, 4, 8, 10, 15, 20, 23, 30, 32, 34, 40, 44, 50, 52, 55, 60, 63, 70, 72, 74, 80, 84, 90, 92, 95, 100, 103, 110, 112, 114, 120, 124, 130, 132, 135, 140, 143, 150, 152, 154, 160, 164, 170, 172, 175, 180, 183, 190, 192, 194] := Count.controls

/-- The step a(n + 10) = a(n) + 40 for n ≥ 4. -/
theorem a_step (n : ℕ) (hn : 4 ≤ n) : a (n + 10) = a n + 40 := Count.a_step n hn

/-- The closed form per residue of n mod 10, for n ≥ 4. -/
theorem a_closed (k : ℕ) :
    a (10 * k + 4) = 40 * k + 15 ∧
    a (10 * k + 5) = 40 * k + 20 ∧
    a (10 * k + 6) = 40 * k + 23 ∧
    a (10 * k + 7) = 40 * k + 30 ∧
    a (10 * k + 8) = 40 * k + 32 ∧
    a (10 * k + 9) = 40 * k + 34 ∧
    a (10 * k + 10) = 40 * k + 40 ∧
    a (10 * k + 11) = 40 * k + 44 ∧
    a (10 * k + 12) = 40 * k + 50 ∧
    a (10 * k + 13) = 40 * k + 52 := Count.a_closed k

open PowerSeries in
/-- main of the statement, word for word. -/
theorem conjecture :
    PowerSeries.mk (fun n => (a n : ℚ)) * ((X - 1) ^ 2 * (X ^ 4 - X ^ 3 + X ^ 2 - X + 1) * (X ^ 4 + X ^ 3 + X ^ 2 + X + 1)) =
      -2 * X ^ 13 + 2 * X ^ 12 + X ^ 10 + 4 * X ^ 9 - 2 * X ^ 8 + 4 * X ^ 7 + 3 * X ^ 6 + 5 * X ^ 4 + 2 * X ^ 2 + 2 * X + 1 ∧
    ∀ n : ℕ, 13 < n → (a n : ℤ) = 2 * a (n - 1) - 2 * a (n - 2) + 2 * a (n - 3) - 2 * a (n - 4) + 2 * a (n - 5) - 2 * a (n - 6) + 2 * a (n - 7) - 2 * a (n - 8) + 2 * a (n - 9) - a (n - 10) :=
  ⟨gf, recur⟩

end OMA.S_oeis_a310999

theorem OMA.solution : type_of% @OMA.S_oeis_a310999.main :=
  OMA.S_oeis_a310999.conjecture
