import OMAStatements.S_oeis_a315431

namespace OMA.S_oeis_a315431






/-- The vertex of class s in the cell (x, y) of the translation lattice is (x, y, s). -/
abbrev V := ℤ × ℤ × Fin 15

/-- Field k of the B-bit fields packed in the natural number T, as stored. The table accessors call
the kernel's natural number primitives directly: through the operators' type-class instances the
kernel decisions take more memory. -/
def tgetN (T B k : ℕ) : ℕ := Nat.mod (Nat.shiftRight T (Nat.mul B k)) (Nat.pow 2 B)

/-- Field k of the B-bit fields packed in T, each stored as value + off. -/
def tget (T B off k : ℕ) : ℤ := Int.subNatNat (tgetN T B k) off

def CcT (s : ℕ) : ℕ :=
  match s with
  | 0 => 130113477458857
  | 1 => 151297093761143
  | 2 => 92661666859927
  | 3 => 93834478074502
  | 4 => 112599172295303
  | 5 => 131286288673432
  | 6 => 95080572164197
  | 7 => 132532382763127
  | 8 => 75074062044038
  | 9 => 95007272511862
  | 10 => 131359588325767
  | 11 => 150124282546568
  | 12 => 113845266384998
  | 13 => 76246873258613
  | 14 => 113771983509878
  | _ => 0

/-- The potential t is Ac t * x + Bc t * y + Cc s t at (x, y, s) (packed tables). -/
def Ac (i : Fin 12) : ℤ := tget 76315861166181 4 8 i.val

def Bc (i : Fin 12) : ℤ := tget 190064003134551 4 8 i.val

def Cc (s : Fin 15) (i : Fin 12) : ℤ := tget (CcT s.val) 4 8 i.val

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
def R0N (s : Fin 15) : ℕ := tgetN 692315853002742940 4 s.val

def R0c (s : Fin 15) : ℤ := (R0N s : ℤ)

/-- The pairs (class s, potential t) and the classes whose rule, far, side and near checks are made;
the others follow by the symmetry sig. -/
def repB (s : Fin 15) (t : Fin 12) : Bool := decide (tgetN 182252827448518981192266103922441636005958467991797759 1 (s.val * 12 + t.val) = 1)

def repC (s : Fin 15) : Bool := decide (tgetN 31579 1 s.val = 1)

/-- A symmetry of order 2 of the graph that fixes v0 and permutes the potentials:
(x, y, s) ↦ ((-1) x + 1 y + tauX s, 0 x + 1 y + tauY s, piS s), and potential t goes to rhoP t. -/
def piS (s : Fin 15) : Fin 15 := ⟨tgetN 1070934944344461330 4 s.val % 15, Nat.mod_lt _ (by norm_num)⟩

def tauX (s : Fin 15) : ℤ := tget 533544023746901895 4 8 s.val

def tauY (s : Fin 15) : ℤ := tget 614891469123651720 4 8 s.val

def rhoP (t : Fin 12) : Fin 12 := ⟨tgetN 95075991294516 4 t.val % 12, Nat.mod_lt _ (by norm_num)⟩

def sig (v : V) : V :=
  ((-1) * v.1 + 1 * v.2.1 + tauX v.2.2, 0 * v.1 + 1 * v.2.1 + tauY v.2.2, piS v.2.2)

/-- The change of the potential j along the edge e. -/
def dl (e : Fin 15 × Fin 15 × ℤ × ℤ) (j : Fin 12) : ℤ := Ac j * e.2.2.1 + Bc j * e.2.2.2 + Cc e.2.1 j - Cc e.1 j

/-- Along an edge e the potential j changes by dl e j. -/
theorem shift (x y : ℤ) (e : Fin 15 × Fin 15 × ℤ × ℤ) (j : Fin 12) :
    pot (x + e.2.2.1, y + e.2.2.2, e.2.1) j = pot (x, y, e.1) j + dl e j := by
  simp only [pot, dl]
  ring

theorem pair_of {a f b : ℤ} (hl : a ≤ f) (hf : f = b) : a ≤ b + 0 := by omega

theorem bound_of {r f b : ℤ} (hr : r < f) (hf : f = b) : r + 1 ≤ b := by omega

theorem not_pair2 {a b : ℤ} (h : ¬ a ≤ b + (-2)) : b ≤ a + 1 := by omega

/-- Three facts pot a_k ≤ pot b_k + t_k and a bound r ≤ pot i0 at (x, y, s), with multipliers
whose x and y parts cancel and whose constants add up to a positive number, cannot hold together. -/
theorem farkas (x y : ℤ) (s : Fin 15) (a1 b1 a2 b2 a3 b3 i0 : Fin 12) (t1 t2 t3 r l1 l2 l3 l0 : ℤ)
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
  ⟨(tget 407133354613826883184820980521576527150549845030739116299 4 0 (t.val * 4 + k.val)).toNat % 12, Nat.mod_lt _ (by norm_num)⟩

/-- The slot k of t holds another potential. -/
def real (t : Fin 12) (k : Fin 4) : Bool := decide (nb t k ≠ t)

/-- The potential t is a facet: a slot on each side cannot both come within 1 of t beyond R0c. -/
def facetB (t : Fin 12) : Bool := decide (tget 2730 1 0 t.val = 1)

/-- The potential j is neither t nor in a slot of t. -/
def nonadj (t j : Fin 12) : Bool :=
  decide (j ≠ t) && decide (j ≠ nb t 0) && decide (j ≠ nb t 1) && decide (j ≠ nb t 2) && decide (j ≠ nb t 3)

/-- Certificates of the far facts, the same for every class: for maximal potential t and a potential
j that is not a neighbor of t, the fields k1, k2, m1, m2, m0, mj of entry t * 12 + j give the facts
pot k1 ≤ pot t, pot k2 ≤ pot t, R0c s + 1 ≤ pot t and pot t ≤ pot j + 1 with multipliers m1, m2, m0, mj. -/
def fd (t j : Fin 12) (f : ℕ) : ℤ := tget 1759166519567235271548216725855753863706201573887622844656183384773169552208657515571859918256160901704370302592473294280777403187386942222859234368894328184714242317186585568189971115700628790186572532199824569358534047807145563797926994179833886688795142923615374094339538793792105728224340999597672001984722264024883877958295249280168959572292699057513669732063057476497887290635930257602999711005222420023057627165632918335025549491117143255145694125569750720442537061153788573966575234920536194947623414696760380519761584635834850574504240965967953571338538491868108692276168188531233484541935628915383910323332546743026092527362807012767057077179160521565075988315248300227075985904702958746273078047001384035716776485668260906541763432822481565644505375237456892549544472457908141511445235689128758492497573334556096881850831152732292600146781126363923249111439988662815323998633363375259812668911807339554345387832517983533057685512004885458312348139881600672944833365277579643349256206647753717021911582571301409658302025830755060992155691711124886556389426693441169116103079989462314352803850518064680960521456768297024036752406008714183021597603163878405735351815325432349647427941815201547315454108853782246768175487170326568493409663895519942392622023929377908192841800613091553356520836761827850401391457563227732853229424273328467512074281202066684931383570056139885385166311014569781301087237227196928615336948441056034194322710095582425485545871456727401879473406955838599591839576498614289468320184728714179885556403512235387678571463010551840 6 32 ((t.val * 12 + j.val) * 6 + f)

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
def farC (s : Fin 15) (t j : Fin 12) : Bool :=
  decide (0 < fd t j 2 * (Cc s (fk1 t j) - Cc s t - 0) + fd t j 3 * (Cc s (fk2 t j) - Cc s t - 0) +
    fd t j 5 * (Cc s t - Cc s j - 1) + fd t j 4 * (R0c s + 1 - Cc s t))

/-- The far certificates of the maximal potential t are valid. -/
def farsOK (t : Fin 12) : Bool :=
  (List.finRange 12).all fun j => !nonadj t j || (farXY t j && (List.finRange 15).all fun s => !repB s t || farC s t j)

/-- Beyond F = R0c s, a potential that is not a neighbor of a maximal potential t has slack at least 2. -/
theorem far (s : Fin 15) (t j : Fin 12) (hxy : farXY t j = true) (hc0 : farC s t j = true) (x y : ℤ)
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
def sd (t : Fin 12) (i f : ℕ) : ℤ := tget 23178957423077956390691266143245105356378440337604947096297107857874329225166457056576355947103660255727492806878748389178769777406453752572779774264483910948236374895789639354642465016197271466149752422129393424020240342264802514426848622964201110953052481588188837460147583676108676829230639862563455038350893504937312264561828486640289734297712472174621235942345641954157424261868929383945974940504148365910281654137857296363030560 6 32 ((t.val * 4 + i) * 5 + f)

def sk (t : Fin 12) (i : ℕ) : Fin 12 := ⟨(sd t i 0).toNat % 12, Nat.mod_lt _ (by norm_num)⟩

def sideXY (t : Fin 12) (kl kr : Fin 4) (i : ℕ) : Bool :=
  decide (0 ≤ sd t i 1 ∧ 0 ≤ sd t i 2 ∧ 0 ≤ sd t i 3 ∧ 0 ≤ sd t i 4 ∧
    sd t i 1 * (Ac (sk t i) - Ac t) + sd t i 2 * (Ac t - Ac (nb t kl)) + sd t i 3 * (Ac t - Ac (nb t kr)) -
      sd t i 4 * Ac t = 0 ∧
    sd t i 1 * (Bc (sk t i) - Bc t) + sd t i 2 * (Bc t - Bc (nb t kl)) + sd t i 3 * (Bc t - Bc (nb t kr)) -
      sd t i 4 * Bc t = 0)

def sideC (s : Fin 15) (t : Fin 12) (kl kr : Fin 4) (i : ℕ) : Bool :=
  decide (0 < sd t i 1 * (Cc s (sk t i) - Cc s t - 0) + sd t i 2 * (Cc s t - Cc s (nb t kl) - 1) +
    sd t i 3 * (Cc s t - Cc s (nb t kr) - 1) + sd t i 4 * (R0c s + 1 - Cc s t))

def sideOK (t : Fin 12) (kl kr : Fin 4) (i : ℕ) : Bool :=
  !(real t kl && real t kr) || (sideXY t kl kr i && (List.finRange 15).all fun s => !repB s t || sideC s t kl kr i)

/-- All side certificates are valid. -/
def sidesOK : Bool :=
  (List.finRange 12).all fun t =>
    !facetB t || (sideOK t 0 2 0 && sideOK t 0 3 1 && sideOK t 1 2 2 && sideOK t 1 3 3)

/-- Beyond F = R0c s, a facet t has no slot on each side within 1 of it. -/
theorem side (s : Fin 15) (t : Fin 12) (kl kr : Fin 4) (i : ℕ) (hxy : sideXY t kl kr i = true)
    (hc0 : sideC s t kl kr i = true) (x y : ℤ) (hL : pot (x, y, s) t ≤ pot (x, y, s) (nb t kl) + 1)
    (hR : pot (x, y, s) t ≤ pot (x, y, s) (nb t kr) + 1) (h : F (x, y, s) = pot (x, y, s) t)
    (hF : R0c s < F (x, y, s)) : False := by
  have q := of_decide_eq_true hxy
  exact farkas x y s (sk t i) t t (nb t kl) t (nb t kr) t 0 1 1 (R0c s + 1) (sd t i 1) (sd t i 2) (sd t i 3)
    (sd t i 4) ⟨q.1, q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2.1, q.2.2.2.2.2, of_decide_eq_true hc0⟩
    (pair_of (le_F _ _) h) hL hR (bound_of hF h)

/-- The edges of E by position p: source and target class, cell offset, and the potential changes dl
(entry p * 12 + j). -/
def srcv (p : ℕ) : ℕ := tgetN 130651776070791921856562728905238763208883973276350592286098078585395506855026097500052002120049623040 4 p

def tgtv (p : ℕ) : ℕ := tgetN 110779536095514702979589987970361187274522515388635006017934319890839424529252661327615798730795288145 4 p

def tgtF (p : ℕ) : Fin 15 := ⟨tgtv p % 15, Nat.mod_lt _ (by norm_num)⟩

def dxv (p : ℕ) : ℤ := tget 74658158626675216420038630906374779739240273083599002355715680886903375195056121955718534865030182792 4 8 p

def dyv (p : ℕ) : ℤ := tget 74658158072593475628420895417038013606000137633578438927219830248302950224162034417829987642051626887 4 8 p

/-- dlv p j + 8, as a natural number (the rule checks compare naturals). -/
def dlvN (p : ℕ) (j : Fin 12) : ℕ := tgetN 30210172106693051600857469015102497204788621647477847397342211173036093566883952162233233804387297613129889250310780942636660261027851098123640849553337807268681650308558389075086226255890433281892878183533406489491598232071272664364702074898840470954625024981202282685920755564662733932090005671348851527360339837885826450466028019576107458003423548810808595459979970533992288380911985081309266124710422343525517785165825382543505665428658721164409647749339307381715600424756778193235791856705217429694806141591627672114395642080735372830819009838907837583860413320195180196785655699072920013149730282764164351783291258997785383167970394293447824581435558434056546133003309636252880834659025610229499522510437948967348075723529710249156877539826160372648656822702560003302469432632621651064866561219704987003240832092167247774759435159231773354720550925639022028001837358319796027427931559750327420889087657652987429974413182737705780053215730069100610108473477252023700102222536892020659321295997364967609847869331879893800907892122667446501615699844024157848340314888666280129372432251404514228219197716112961330652669690021822291679607349050652153223700922136005539163252452209360609710871052783278879437068679 4 (p * 12 + j.val)

def dlv (p : ℕ) (j : Fin 12) : ℤ := (dlvN p j : ℤ) - 8

/-- The edge tables agree with the edges of a list l from position p on, every edge moves, and every
potential changes by at most one along every edge. -/
def dlOKl : List (Fin 15 × Fin 15 × ℤ × ℤ) → ℕ → Bool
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

/-- Descent rules beyond F = R0c s, one word of 34 bits per class s, potential t and admissible
pattern (c0, c1, c2, c3), at position POFF t + (the rank of the pattern among the admissible patterns
of t): kind 0 names an edge by its position in E; kind 1 is a Farkas certificate: multipliers m1, m2,
m3 of the slot facts of slots k1, k2, k3 (slack ≥ c for a multiplier ≥ 0, slack ≤ c for a negative
multiplier, where c ≤ 1) and l0 ≥ 0 of the bound R0c s + 1 ≤ pot t, whose x and y parts cancel and
whose constants add up to a positive number; kind 2 is a line of slot k1 without lattice points
(modulus l0). Fields from bit 0: kind (2 bits), edge position (7), k1, k2, k3 (2 each), m1, m2, m3
(6 each, stored as value + 32), l0 (1). -/
def ruleT : ℕ := 88481397454316722306102290066422536792198785728183444996420837978851024298872653303724285326766584205631296674465174775629010155824200215923847490766751950950614594090414536573844792495974540882088809378226795062649866334845027089509819912679023683647472036351523103680359941397659596778179491187617135971806158318556401016756711602953848991456306555775175337027060162097917684700252279862512181510750094122586194608003772447184196643407894747976751735930515807257985257816840296860250081512479006673199597346850615195256837510533366226307076265247282639404531815017840923106745160964482676088549784951316107348622023673568614463872367647533151997306053592333154946284282756976983877098829015675601360410611407605007625351916099551835988021614811063442957772079304714037900833970862814168932955389863253886122098013038158655151684156151250970522942010241593511892263236454373903538965078914747498724881909276471962018378298298557329367196316951465493767610275782880610918686949968584908842358018416336342618866473109471754934697297009167500582344986418007673870808274076010869553456545125969460096234705248914310295366333694533505130423700812695149000489133559914036952982707232120951616091167832776481506191636971524127267472541181609708812353231482399006009619952238829773881089281030952747204018350123383844819456332044939965595201791103768477340705026785766565498647697041279141336859559295973896165933721499806739932363514610509796053611124052709348871846212747469807494075886212940231953378152430617834676915410282468994486828725065124417473647930249366455641910957189995756337799564898647396371126631158790664435732376854909305118309180324373660859517363703752694168690511530305777511086531736782268410839545562399988542513285941813935152863121412371157033575331689429978421272776495343312923989209151756210801223198010563675086275598441642400137929901411425934133794199190505729831363694410404699311796247872537730191298226221357598750616942507831949469668508320206742390080682341719431932652442735265555761297707662246353998100764552432369137963607098236725844661894763722365561480685063328018730607772984063395741566611831228140595443484851874835058198936418672999778175451409803747038849537271738224632703072292391696114397280845516266149419700842624020998949243508395705764291603560871642383225282687213809492512666788842962014959898787574294775957189540595554533307812255165925575759785908211042596385040320446480198475160713853577438374454187272472847490747114083138555900381103700974749059114942146166256326343255889134774505863407818597373552091406823010347575814988403907725754480631426428952110870190641098659592326003176580145262882684917008404256863866064623587418905901275880120701153463173521660104729150886743420713519019687455577788907560192718841485956681824207172060363761745499970992381013702421795997808798834440750926392615282996248485763844521450779698747657002226223885689075615814587965202853589500999189798171897433025693005307570385758607559359230547261209041848152681038428117088920066459807765114778376241043512175506164764519799525631704376377199011481772179546982415114141135354726988611849744245330192030029849363901566046261142214373432286687614039338350920860098754853905644639625603056285983459048036950516079812315920333788777748653237982438364045311700810054573673367308821150629358259899023956294558857874261824189408972566408304438236142963595064486109247953235538195600880250605052479018823800484398713556072069888067786010015692701663655013202176940788561734848638882305996159603623258797224144524613584216234179056701000720432472124230321760517082058126286755198899154531538140691020276719853591613806142013795511464928878247773369352654362897502230466811778252194175425933581442853263848269755027521898848520182638664896641655958661777822806572623589437150296671647825881582667382862148843602013742680085198055219110346016463852772222056702166154671078790404447601930346164190781364591084898547946126699719910873156379646653116056356344192525477698038415118617388461299296450302292901442481813412938586554546885559353803481845013194812943607055376929156724095071295289185136209294632944467754949084931862631126361296371206519849865077860241372141346417401151499574391017433150272367283961792912390773784347924758347865522775694187131505359856916161970716258560545180721252681307973580559361442301631306601580079308344932826536760154841983794534024277921689961952628043731156277052121363052039013287320180619930450022008195183198550056612712916620800497425677757120491847527584116670058817887454429760
def ruleV : ℕ := 41995989104304640308295372196758284898096987154151934476718350865645494317717262063844334746518633458483082300297798757198085595454877581756552353865824087596344544921790619890483353629464057604646555598313441329937929763653437752096232719651122501859070944858214278145092033531020921994104957800561794060357647863637130570890693255165638469411577877576166741508828090517914155583503508762880286296979260686035676144328471373756838346876734910900157315314920891717389765182008712001998176822032363987391405638031154525975676941338646455172763617428982379081747889435820618627198850886291138434457899354912399842271272426486133088109571851826619751373390975733245563694495005419782537216

def rword (s : Fin 15) (t : Fin 12) (c0 c1 c2 c3 : ℕ) : ℕ :=
  tgetN ruleV 34 (tgetN ruleT 7 (Nat.add (Nat.mul s.val 144) (Nat.add (tgetN 19332001209400855412245632 7 t.val) (tgetN 52198826334992915593856716782760690209796262827394802764059524877321563248581934549249330045065779226513549512482489982943246911245552691429096939213032718922270983775281566102015974948970640434970526537249099304212343012375766866605995119913923464009416010772290742682247159620126817729787478145462940271204234194521288186760519014186569667730486248828676833562747305119266644808099754235127557108719684081630930339583237115197152402167256852765526180083655316070331151308138784368320945124633452029527497962032625735558397797570417610618114036291070419853193387665593386146778922407914884842228407555121948423312518572935403514484624543757031524321128824399935223654421530793118721014317081830389691145342006466983828175233642640219957232477741879293560541332941500387494558364005390924408861662151648643244765811822423934257997968726874904333354868466703466775382553726261441566309405800911274576938298217345563099822725078167834356365633175833826100173823934647039997236122459695075831564638443085518599224992462526517249751270383197605171709650265496959638870020000602264427812445953804834189635559856112864946679549673700121180697810002337450923896717188152926772257523371526616142106726453325026418058306820252049873542561426201868108297588612860108772087170710410929748231602988276361869717793635509256353107977529926930030344421345224724623294101710756603339713667834983882748452039218120582830386607998916975924299090416369389970953932756843752400619552 5
    (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul t.val 81) c0) (Nat.mul 3 c1)) (Nat.mul 9 c2)) (Nat.mul 27 c3))))))

/-- The field of B bits from bit o of the word w. -/
def fld (w o B : ℕ) : ℕ := Nat.mod (Nat.shiftRight w o) (Nat.pow 2 B)

def rk (s : Fin 15) (t : Fin 12) (c0 c1 c2 c3 : ℕ) : ℕ := fld (rword s t c0 c1 c2 c3) 0 2

def re (s : Fin 15) (t : Fin 12) (c0 c1 c2 c3 : ℕ) : ℕ := fld (rword s t c0 c1 c2 c3) 2 7

def rsl (s : Fin 15) (t : Fin 12) (c0 c1 c2 c3 : ℕ) (i : ℕ) : Fin 4 :=
  ⟨fld (rword s t c0 c1 c2 c3) (Nat.add 9 (Nat.mul 2 i)) 2 % 4, Nat.mod_lt _ (by norm_num)⟩

def rm (s : Fin 15) (t : Fin 12) (c0 c1 c2 c3 : ℕ) (i : ℕ) : ℤ := Int.subNatNat (fld (rword s t c0 c1 c2 c3) (Nat.add 15 (Nat.mul 6 i)) 6) 32

def rl0 (s : Fin 15) (t : Fin 12) (c0 c1 c2 c3 : ℕ) : ℤ := Int.ofNat (fld (rword s t c0 c1 c2 c3) 33 1)

/-- The class of slot k in the pattern (c0, c1, c2, c3). -/
def cv (c0 c1 c2 c3 : ℕ) (k : Fin 4) : ℕ := if k.val = 0 then c0 else if k.val = 1 then c1 else if k.val = 2 then c2 else c3

/-- The slack of the slot k below t in x and y, and its constant: pot t - pot (nb t k) at (x, y, s)
is dA t k * x + dB t k * y + dC s t k. -/
def dA (t : Fin 12) (k : Fin 4) : ℤ := Ac t - Ac (nb t k)

def dB (t : Fin 12) (k : Fin 4) : ℤ := Bc t - Bc (nb t k)

def dC (s : Fin 15) (t : Fin 12) (k : Fin 4) : ℤ := Cc s t - Cc s (nb t k)

/-- Kind 0: the edge at position re descends from class s for this pattern. -/
def ok0 (s : Fin 15) (t : Fin 12) (c0 c1 c2 c3 : ℕ) : Bool :=
  Nat.blt (re s t c0 c1 c2 c3) 84 && Nat.beq (srcv (re s t c0 c1 c2 c3)) s.val && Nat.ble (Nat.add (dlvN (re s t c0 c1 c2 c3) t) 1) 8 &&
    Nat.ble (Nat.add (dlvN (re s t c0 c1 c2 c3) (nb t 0)) 1) (Nat.add c0 8) &&
    Nat.ble (Nat.add (dlvN (re s t c0 c1 c2 c3) (nb t 1)) 1) (Nat.add c1 8) &&
    Nat.ble (Nat.add (dlvN (re s t c0 c1 c2 c3) (nb t 2)) 1) (Nat.add c2 8) &&
    Nat.ble (Nat.add (dlvN (re s t c0 c1 c2 c3) (nb t 3)) 1) (Nat.add c3 8)

/-- Kind 1: the Farkas certificate over the slot facts and the bound is valid. -/
def ok1 (s : Fin 15) (t : Fin 12) (c0 c1 c2 c3 : ℕ) : Bool :=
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
def ok2 (s : Fin 15) (t : Fin 12) (c0 c1 c2 c3 : ℕ) : Bool :=
  decide (cv c0 c1 c2 c3 (rsl s t c0 c1 c2 c3 0) ≤ 1 ∧ rl0 s t c0 c1 c2 c3 ∣ dA t (rsl s t c0 c1 c2 c3 0) ∧ rl0 s t c0 c1 c2 c3 ∣ dB t (rsl s t c0 c1 c2 c3 0) ∧
    ¬ rl0 s t c0 c1 c2 c3 ∣ (cv c0 c1 c2 c3 (rsl s t c0 c1 c2 c3 0) : ℤ) - dC s t (rsl s t c0 c1 c2 c3 0))

def ruleOK (s : Fin 15) (t : Fin 12) (c0 c1 c2 c3 : ℕ) : Bool :=
  if rk s t c0 c1 c2 c3 = 0 then ok0 s t c0 c1 c2 c3 else if rk s t c0 c1 c2 c3 = 1 then ok1 s t c0 c1 c2 c3 else if rk s t c0 c1 c2 c3 = 2 then ok2 s t c0 c1 c2 c3 else false

/-- Every pattern of slack classes that can occur at the maximal potential t has a valid rule. -/
def rulesOK (t : Fin 12) : Bool :=
  (List.range 3).all fun c0 => (List.range 3).all fun c1 => (List.range 3).all fun c2 => (List.range 3).all fun c3 =>
    !adm t c0 c1 c2 c3 || (List.finRange 15).all fun s => !repB s t || ruleOK s t c0 c1 c2 c3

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

theorem far_ok (s : Fin 15) (t j : Fin 12) (hrep : repB s t = true) (hjt : j ≠ t) (hjn : ∀ k, j ≠ nb t k) :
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

theorem side_ok (s : Fin 15) (t : Fin 12) (kl kr : Fin 4) (i : ℕ) (hrep : repB s t = true) (hsp : facetB t = true)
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

theorem rule_ok (s : Fin 15) (t : Fin 12) (c0 c1 c2 c3 : ℕ) (hrep : repB s t = true) (h0 : c0 < 3) (h1 : c1 < 3) (h2 : c2 < 3) (h3 : c3 < 3)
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

theorem dlOKl_spec : ∀ (l : List (Fin 15 × Fin 15 × ℤ × ℤ)) (p : ℕ), dlOKl l p = true →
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

theorem E_len : E.length = 84 := by
  decide +kernel

/-- The edge at position p of E, read from the tables. -/
theorem edge_of (p : ℕ) (hp : p < 84) : ∃ e ∈ E, e.1.val = srcv p ∧ e.2.1.val = tgtv p ∧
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

theorem adj_of_mem (e : Fin 15 × Fin 15 × ℤ × ℤ) (he : e ∈ E) (x y : ℤ) :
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
theorem farkas_slot (x y : ℤ) (s : Fin 15) (t : Fin 12) (k1 k2 k3 : Fin 4) (c1 c2 c3 m1 m2 m3 l0 : ℤ)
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
theorem far_step (s : Fin 15) (t : Fin 12) (x y : ℤ) (h : F (x, y, s) = pot (x, y, s) t)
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
def sym_ok_dec : PLift ((∀ e ∈ E, (piS e.1, piS e.2.1, (-1) * e.2.2.1 + 1 * e.2.2.2 + tauX e.2.1 - tauX e.1,
      0 * e.2.2.1 + 1 * e.2.2.2 + tauY e.2.1 - tauY e.1) ∈ E) ∧
    (∀ s, piS (piS s) = s ∧ (-1) * tauX s + 1 * tauY s + tauX (piS s) = 0 ∧
      0 * tauX s + 1 * tauY s + tauY (piS s) = 0 ∧ R0c (piS s) = R0c s ∧
      (repC s = true ∨ repC (piS s) = true)) ∧
    (∀ t, rhoP (rhoP t) = t ∧ Ac (rhoP t) * (-1) + Bc (rhoP t) * 0 = Ac t ∧
      Ac (rhoP t) * 1 + Bc (rhoP t) * 1 = Bc t) ∧
    (∀ s t, Ac (rhoP t) * tauX s + Bc (rhoP t) * tauY s + Cc (piS s) (rhoP t) = Cc s t ∧
      (repB s t = true ∨ repB (piS s) (rhoP t) = true)) ∧
    sig v0 = v0) := ⟨by
  decide +kernel⟩

theorem sym_ok : (∀ e ∈ E, (piS e.1, piS e.2.1, (-1) * e.2.2.1 + 1 * e.2.2.2 + tauX e.2.1 - tauX e.1,
      0 * e.2.2.1 + 1 * e.2.2.2 + tauY e.2.1 - tauY e.1) ∈ E) ∧
    (∀ s, piS (piS s) = s ∧ (-1) * tauX s + 1 * tauY s + tauX (piS s) = 0 ∧
      0 * tauX s + 1 * tauY s + tauY (piS s) = 0 ∧ R0c (piS s) = R0c s ∧
      (repC s = true ∨ repC (piS s) = true)) ∧
    (∀ t, rhoP (rhoP t) = t ∧ Ac (rhoP t) * (-1) + Bc (rhoP t) * 0 = Ac t ∧
      Ac (rhoP t) * 1 + Bc (rhoP t) * 1 = Bc t) ∧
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
theorem farkas_ub (x y : ℤ) (s : Fin 15) (a1 a2 a3 : Fin 12) (t l1 l2 l3 px py q lq : ℤ)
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
def BXn (s : Fin 15) : ℕ := tgetN 15070426642195 3 s.val

def BYn (s : Fin 15) : ℕ := tgetN 10052677739731 3 s.val

theorem nb_c0 : ∀ s : Fin 15, 0 < 2 * (Cc s 0 - (R0c s)) + 1 * (Cc s 11 - (R0c s)) + 0 * (Cc s 0 - (R0c s)) + 10 * ((BXn s : ℤ) + 1) := by
  decide +kernel

theorem sb_c0 : ∀ s : Fin 15, 0 < 2 * (Cc s 3 - (7)) + 5 * (Cc s 11 - (7)) + 0 * (Cc s 0 - (7)) + 16 * (4) := by
  decide +kernel

theorem nb_c1 : ∀ s : Fin 15, 0 < 3 * (Cc s 5 - (R0c s)) + 2 * (Cc s 7 - (R0c s)) + 0 * (Cc s 0 - (R0c s)) + 16 * ((BXn s : ℤ) + 1) := by
  decide +kernel

theorem sb_c1 : ∀ s : Fin 15, 0 < 5 * (Cc s 5 - (7)) + 2 * (Cc s 9 - (7)) + 0 * (Cc s 0 - (7)) + 16 * (4) := by
  decide +kernel

theorem nb_c2 : ∀ s : Fin 15, 0 < 1 * (Cc s 2 - (R0c s)) + 0 * (Cc s 0 - (R0c s)) + 0 * (Cc s 0 - (R0c s)) + 4 * ((BYn s : ℤ) + 1) := by
  decide +kernel

theorem sb_c2 : ∀ s : Fin 15, 0 < 4 * (Cc s 3 - (7)) + 2 * (Cc s 11 - (7)) + 0 * (Cc s 0 - (7)) + 16 * (3) := by
  decide +kernel

theorem nb_c3 : ∀ s : Fin 15, 0 < 1 * (Cc s 8 - (R0c s)) + 0 * (Cc s 0 - (R0c s)) + 0 * (Cc s 0 - (R0c s)) + 4 * ((BYn s : ℤ) + 1) := by
  decide +kernel

theorem sb_c3 : ∀ s : Fin 15, 0 < 1 * (Cc s 8 - (7)) + 0 * (Cc s 0 - (7)) + 0 * (Cc s 0 - (7)) + 4 * (3) := by
  decide +kernel

theorem nn_c : ∀ s : Fin 15, 0 < 4 * (Cc s 5 - (-1)) + 4 * (Cc s 11 - (-1)) + 0 * (Cc s 0 - (-1)) + 0 * (0) := by
  decide +kernel

/-- Every vertex of class s with F at most R0c s lies in the near box of class s. -/
theorem near_box (x y : ℤ) (s : Fin 15) (hF : F (x, y, s) ≤ R0c s) :
    -(BXn s : ℤ) ≤ x ∧ x ≤ BXn s ∧ -(BYn s : ℤ) ≤ y ∧ y ≤ BYn s := by
  have u := fun k => (le_F (x, y, s) k).trans hF
  refine ⟨?_, ?_, ?_, ?_⟩ <;> by_contra hc
  · exact farkas_ub x y s 0 11 0 (R0c s) 2 1 0 (1) (0) ((BXn s : ℤ) + 1) 10 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, nb_c0 s⟩ (u _) (u _) (u _) (by omega)
  · exact farkas_ub x y s 5 7 0 (R0c s) 3 2 0 (-1) (0) ((BXn s : ℤ) + 1) 16 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, nb_c1 s⟩ (u _) (u _) (u _) (by omega)
  · exact farkas_ub x y s 2 0 0 (R0c s) 1 0 0 (0) (1) ((BYn s : ℤ) + 1) 4 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, nb_c2 s⟩ (u _) (u _) (u _) (by omega)
  · exact farkas_ub x y s 8 0 0 (R0c s) 1 0 0 (0) (-1) ((BYn s : ℤ) + 1) 4 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, nb_c3 s⟩ (u _) (u _) (u _) (by omega)

/-- Every vertex with F at most 7 lies in the cells |x| ≤ 3, |y| ≤ 2. -/
theorem small_box (x y : ℤ) (s : Fin 15) (hF : F (x, y, s) ≤ 7) :
    -3 ≤ x ∧ x ≤ 3 ∧ -2 ≤ y ∧ y ≤ 2 := by
  have u := fun k => (le_F (x, y, s) k).trans hF
  refine ⟨?_, ?_, ?_, ?_⟩ <;> by_contra hc
  · exact farkas_ub x y s 3 11 0 (7) 2 5 0 (1) (0) (4) 16 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, sb_c0 s⟩ (u _) (u _) (u _) (by omega)
  · exact farkas_ub x y s 5 9 0 (7) 5 2 0 (-1) (0) (4) 16 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, sb_c1 s⟩ (u _) (u _) (u _) (by omega)
  · exact farkas_ub x y s 3 11 0 (7) 4 2 0 (0) (1) (3) 16 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, sb_c2 s⟩ (u _) (u _) (u _) (by omega)
  · exact farkas_ub x y s 8 0 0 (7) 1 0 0 (0) (-1) (3) 4 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, sb_c3 s⟩ (u _) (u _) (u _) (by omega)

theorem F_nonneg (v : V) : 0 ≤ F v := by
  obtain ⟨x, y, s⟩ := v
  by_contra hc
  have u := fun k => (le_F (x, y, s) k).trans (show F (x, y, s) ≤ -1 by omega)
  exact farkas_ub x y s 5 11 0 (-1) 4 4 0 (0) (0) (0) 0 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, nn_c s⟩ (u _) (u _) (u _) (by norm_num)

/-- The vertices near v0 where the graph distance is not the largest potential, with the distance. -/
def O : List (V × ℤ) :=
  [((0, 0, 11), 0),
    (((-1), 0, 13), 1),
    ((0, 0, 1), 1),
    (((-1), 0, 8), 2),
    (((-1), (-1), 12), 3),
    (((-1), (-1), 14), 4),
    (((-1), (-1), 4), 5)]

/-- The cells (x, y) of the vertices of O. -/
def obox (x y : ℤ) : Bool := decide ((-1) ≤ x ∧ x ≤ 0 ∧ (-1) ≤ y ∧ y ≤ 0)

/-- The distance formula: the value listed in O, and the largest potential off O. -/
def fv (v : V) : ℤ :=
  if obox v.1 v.2.1 then ((O.find? fun o => decide (o.1 = v)).map Prod.snd).getD (F v) else F v

theorem fv_out (x y : ℤ) (s : Fin 15) (h : ¬ obox x y = true) : fv (x, y, s) = F (x, y, s) := by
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

/-- The vertex o of O has F and fv below 7 and fv nonnegative, and fv changes by at most one
along the edges at o. -/
def OokB (o : V × ℤ) : Bool :=
  decide (F o.1 < 7 ∧ 0 ≤ fv o.1 ∧ fv o.1 < 7) && E.all fun e =>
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

def Ook6_dec : PLift (Ook 6 = true) := ⟨by
  decide +kernel⟩

theorem Ook_all (k : Fin 7) : Ook k = true := by
  fin_cases k
  exacts [Ook0_dec.down, Ook1_dec.down, Ook2_dec.down, Ook3_dec.down, Ook4_dec.down, Ook5_dec.down, Ook6_dec.down]

theorem O_len : O.length = 7 := by
  decide +kernel

/-- The vertices of O have F and fv below 7 and fv nonnegative, and fv changes by at most one
along the edges at the vertices of O. -/
theorem O_ok : ∀ o ∈ O, F o.1 < 7 ∧ 0 ≤ fv o.1 ∧ fv o.1 < 7 ∧ ∀ e ∈ E,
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

def R0c_ge_dec : PLift (∀ s, 7 ≤ R0c s) := ⟨by
  decide +kernel⟩

theorem R0c_ge : ∀ s, 7 ≤ R0c s := R0c_ge_dec.down

/-- The near check computes the potentials as differences of natural numbers: at the cell (a, b) of
the near box of class s, pot = potP - potQ. -/
def apN (i : Fin 12) : ℕ := tgetN 5125120 3 i.val

def amN (i : Fin 12) : ℕ := tgetN 37849399315 3 i.val

def bpN (i : Fin 12) : ℕ := tgetN 22219587584 3 i.val

def bmN (i : Fin 12) : ℕ := tgetN 84761 3 i.val

def kpN (s : Fin 15) (i : Fin 12) : ℕ := tgetN 1584883593408267157010476804276490436139630489707986848821272018049524341293113307331323552757464259113189981800298933951311089756307629669886884112490687714099930753489528814033536929155695183058196072913079397602224131362666215764263710146397696653632572860383817514541 5 (Nat.add (Nat.mul s.val 12) i.val)

def kmN (s : Fin 15) (i : Fin 12) : ℕ := tgetN 1349052854797428944846599893780294682702548782836338400336430884643486644189265671288815062578502764154955013135883558818765633377708235731892400886607029280183016411362286508659841929185960932366149316631808259753333766832791178010191353566042880435277474244656627712 5 (Nat.add (Nat.mul s.val 12) i.val)

def pqOK : Bool :=
  (List.finRange 12).all fun i => decide ((apN i : ℤ) - amN i = Ac i ∧ (bpN i : ℤ) - bmN i = Bc i) &&
    (List.finRange 15).all fun s => decide ((kpN s i : ℤ) - kmN s i = Cc s i - Ac i * BXn s - Bc i * BYn s)

def pq_ok_dec : PLift (pqOK = true) := ⟨by
  decide +kernel⟩

theorem pq_ok : pqOK = true := pq_ok_dec.down

def potP (s : Fin 15) (a b : ℕ) (i : Fin 12) : ℕ :=
  Nat.add (Nat.add (Nat.mul (apN i) a) (Nat.mul (bpN i) b)) (kpN s i)

def potQ (s : Fin 15) (a b : ℕ) (i : Fin 12) : ℕ :=
  Nat.add (Nat.add (Nat.mul (amN i) a) (Nat.mul (bmN i) b)) (kmN s i)

theorem potPQ_val (s : Fin 15) (a b : ℕ) (i : Fin 12) :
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
def FP (s : Fin 15) (a b : ℕ) : ℕ × ℕ :=
  pmax (pmax (pmax (pmax (pmax (pmax (pmax (pmax (pmax (pmax (pmax ((potP s a b 0, potQ s a b 0)) (potP s a b 1, potQ s a b 1)) (potP s a b 2, potQ s a b 2)) (potP s a b 3, potQ s a b 3)) (potP s a b 4, potQ s a b 4)) (potP s a b 5, potQ s a b 5)) (potP s a b 6, potQ s a b 6)) (potP s a b 7, potQ s a b 7)) (potP s a b 8, potQ s a b 8)) (potP s a b 9, potQ s a b 9)) (potP s a b 10, potQ s a b 10)) (potP s a b 11, potQ s a b 11)

def FPn (s : Fin 15) (a b p : ℕ) : ℕ × ℕ :=
  pmax (pmax (pmax (pmax (pmax (pmax (pmax (pmax (pmax (pmax (pmax ((Nat.add (potP s a b 0) (dlvN p 0), Nat.add (potQ s a b 0) 8)) (Nat.add (potP s a b 1) (dlvN p 1), Nat.add (potQ s a b 1) 8)) (Nat.add (potP s a b 2) (dlvN p 2), Nat.add (potQ s a b 2) 8)) (Nat.add (potP s a b 3) (dlvN p 3), Nat.add (potQ s a b 3) 8)) (Nat.add (potP s a b 4) (dlvN p 4), Nat.add (potQ s a b 4) 8)) (Nat.add (potP s a b 5) (dlvN p 5), Nat.add (potQ s a b 5) 8)) (Nat.add (potP s a b 6) (dlvN p 6), Nat.add (potQ s a b 6) 8)) (Nat.add (potP s a b 7) (dlvN p 7), Nat.add (potQ s a b 7) 8)) (Nat.add (potP s a b 8) (dlvN p 8), Nat.add (potQ s a b 8) 8)) (Nat.add (potP s a b 9) (dlvN p 9), Nat.add (potQ s a b 9) 8)) (Nat.add (potP s a b 10) (dlvN p 10), Nat.add (potQ s a b 10) 8)) (Nat.add (potP s a b 11) (dlvN p 11), Nat.add (potQ s a b 11) 8)

theorem FP_val (s : Fin 15) (a b : ℕ) :
    ((FP s a b).1 : ℤ) - (FP s a b).2 = F ((a : ℤ) - BXn s, (b : ℤ) - BYn s, s) := by
  simp only [FP, F, pmax_val, potPQ_val]

theorem FPn_val (s : Fin 15) (a b p : ℕ) (hp : p < 84) (hs : srcv p = s.val) :
    ((FPn s a b p).1 : ℤ) - (FPn s a b p).2 = F ((a : ℤ) - BXn s + dxv p, (b : ℤ) - BYn s + dyv p, tgtF p) := by
  obtain ⟨e, -, h1, h2, h3, h4, h5⟩ := edge_of p hp
  have hs' : e.1 = s := Fin.ext (h1.trans hs)
  have ht' : e.2.1 = tgtF p := Fin.ext (by
    show e.2.1.val = tgtv p % 15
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
def fvN (s : Fin 15) (a b : ℕ) : ℤ :=
  if obox ((a : ℤ) - BXn s) ((b : ℤ) - BYn s) then fv ((a : ℤ) - BXn s, (b : ℤ) - BYn s, s)
  else Int.subNatNat (FP s a b).1 (FP s a b).2

def fvNn (s : Fin 15) (a b p : ℕ) : ℤ :=
  if obox ((a : ℤ) - BXn s + dxv p) ((b : ℤ) - BYn s + dyv p) then
    fv ((a : ℤ) - BXn s + dxv p, (b : ℤ) - BYn s + dyv p, tgtF p)
  else Int.subNatNat (FPn s a b p).1 (FPn s a b p).2

theorem fvN_eq (s : Fin 15) (a b : ℕ) : fvN s a b = fv ((a : ℤ) - BXn s, (b : ℤ) - BYn s, s) := by
  unfold fvN
  split_ifs with h
  · rfl
  · rw [fv_out _ _ _ h, ← FP_val, Int.subNatNat_eq_coe]

theorem fvNn_eq (s : Fin 15) (a b p : ℕ) (hp : p < 84) (hs : srcv p = s.val) :
    fvNn s a b p = fv ((a : ℤ) - BXn s + dxv p, (b : ℤ) - BYn s + dyv p, tgtF p) := by
  unfold fvNn
  split_ifs with h
  · rfl
  · rw [fv_out _ _ _ h, ← FPn_val s a b p hp hs, Int.subNatNat_eq_coe]

/-- For each class s and each cell of its near box with F at most R0c s, other than v0, the position
in E of an edge along which fv decreases. -/
def nearT (s : ℕ) : ℕ :=
  match s with
  | 0 => 4400133293997576024195880750091467310874924758738567049054514027256524003888734056922746677656305664
  | 1 => 20575202738647960818941629697893995437973552857862
  | 2 => 0
  | 3 => 1606938049915366987586511423422485002467553448430440108280064
  | 4 => 2109106191008824266489020521388868494662799330188188945746688
  | 5 => 0
  | 6 => 3213876100584920557786578875184059854185899087581189551673246
  | 7 => 0
  | 8 => 16214881111422645683026373295987059151922115939833472
  | 9 => 4921247778646445417061658031891084750497325681444367641663744
  | 10 => 0
  | 11 => 185542200743184336521035316585903826964136242159104
  | 12 => 6982491068919953125908862650534498391840782645565824636592450
  | 13 => 27150498605191033771978477220650127184665381174404608
  | 14 => 7833822995175677693293780092834081893407477076378638853613440
  | _ => 0

def nearE (s : Fin 15) (a b : ℕ) : ℕ := tgetN (nearT s.val) 7 (a * (2 * BYn s + 1) + b)

/-- The near check of class s. -/
def nearOK (s : Fin 15) : Bool :=
  !repC s || (List.range (2 * BXn s + 1)).all fun a => (List.range (2 * BYn s + 1)).all fun b =>
    Nat.blt (Nat.add (R0N s) (FP s a b).2) (FP s a b).1 ||
      (Nat.beq a (BXn s) && Nat.beq b (BYn s) && Nat.beq s.val 11) ||
      (Nat.blt (nearE s a b) 84 && Nat.beq (srcv (nearE s a b)) s.val &&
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

theorem nearOK_all (k : Fin 15) : nearOK k = true := by
  fin_cases k
  exacts [nearOK0_dec.down, nearOK1_dec.down, nearOK2_dec.down, nearOK3_dec.down, nearOK4_dec.down, nearOK5_dec.down, nearOK6_dec.down, nearOK7_dec.down, nearOK8_dec.down, nearOK9_dec.down, nearOK10_dec.down, nearOK11_dec.down, nearOK12_dec.down, nearOK13_dec.down, nearOK14_dec.down]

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
    have hs0 : s = 11 := Fin.ext h4
    rw [hx0, hy0, hs0]
    rfl
  · rw [fvNn_eq _ _ _ _ hlt hs, fvN_eq, ex, ey] at hfe
    obtain ⟨e, hmem, h1, h2, h3, h4, -⟩ := edge_of _ hlt
    have ha := adj_of_mem e hmem x y
    have hs' : e.1 = s := Fin.ext (h1.trans hs)
    have ht' : e.2.1 = tgtF (nearE s (x + BXn s).toNat (y + BYn s).toNat) := Fin.ext (by
      show e.2.1.val = tgtv (nearE s (x + BXn s).toNat (y + BYn s).toNat) % 15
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

def symOk6_dec : PLift (symOk 6 = true) := ⟨by
  decide +kernel⟩

theorem symOk_all (k : Fin 7) : symOk k = true := by
  fin_cases k
  exacts [symOk0_dec.down, symOk1_dec.down, symOk2_dec.down, symOk3_dec.down, symOk4_dec.down, symOk5_dec.down, symOk6_dec.down]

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

/-- From n = 7 on, the coordination sequence counts the level set F = n. -/
theorem a_eq_F (n : ℕ) (hn : 7 ≤ n) : a n = Set.ncard {v : V | (F v).toNat = n} := by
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

/-- The cells |x| ≤ 3, |y| ≤ 2 of class s. -/
def boxS (s : Fin 15) : Finset V :=
  (Finset.range 7 ×ˢ Finset.range 5).map
    ⟨fun p => ((p.1 : ℤ) - 3, (p.2 : ℤ) - 2, s), fun a b h => by
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (by omega) (by omega)⟩

theorem boxS_cls (s : Fin 15) (v : V) (h : v ∈ boxS s) : v.2.2 = s := by
  rw [boxS, Finset.mem_map] at h
  obtain ⟨p, -, rfl⟩ := h
  rfl

theorem mem_boxS (v : V) (h : (fv v).toNat ≤ 7) : v ∈ boxS v.2.2 := by
  obtain ⟨x, y, s⟩ := v
  have hb : F (x, y, s) ≤ 7 := by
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
  refine ⟨((x + 3).toNat, (y + 2).toNat), ?_, ?_⟩
  · simp only [Finset.mem_product, Finset.mem_range]
    omega
  · show ((((x + 3).toNat : ℕ) : ℤ) - 3, (((y + 2).toNat : ℕ) : ℤ) - 2, s) = (x, y, s)
    rw [Prod.mk.injEq, Prod.mk.injEq]
    exact ⟨by omega, by omega, rfl⟩

/-- Up to n = 7, a n counts the cells of the boxes where fv = n. -/
theorem a_small (n : ℕ) (hn : n ≤ 7) : a n = ∑ s : Fin 15, ((boxS s).filter fun v => (fv v).toNat = n).card := by
  have hd : ((Finset.univ : Finset (Fin 15)) : Set (Fin 15)).PairwiseDisjoint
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

/-- The number of vertices of class s at distance n, for n < 7. -/
def smallT (s : Fin 15) (n : ℕ) : ℕ := tgetN 51239611154678650910572051466977798757958448102709073367230554581519396368093772320183924626496 3 (Nat.add (Nat.mul s.val 7) n)

/-- The kernel's count of the cells of the box of class s by fv. -/
def smallOK (s : Fin 15) : Bool :=
  (List.range 7).all fun n => decide (((boxS s).filter fun v => (fv v).toNat = n).card = smallT s n)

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

theorem smallOK_all (k : Fin 15) : smallOK k = true := by
  fin_cases k
  exacts [smallOK0_dec.down, smallOK1_dec.down, smallOK2_dec.down, smallOK3_dec.down, smallOK4_dec.down, smallOK5_dec.down, smallOK6_dec.down, smallOK7_dec.down, smallOK8_dec.down, smallOK9_dec.down, smallOK10_dec.down, smallOK11_dec.down, smallOK12_dec.down, smallOK13_dec.down, smallOK14_dec.down]

/-- The coordination sequence below n = 7. -/
theorem small_vals : (List.range 7).map a = [1, 6, 11, 15, 22, 28, 33] := by
  have hc : ∀ n ∈ List.range 7, a n = ∑ s : Fin 15, smallT s n := by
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
from below, and for n ≥ 12 the other facets lie below by Farkas certificates (`certG_ok`,
`certC_ok`). So each piece is an interval of integers (`piece_eq`), the sphere size is a sum of floor
quotients (`cnt_eq_S`), and shifting n by 280 moves every quotient by an integer (`inner_shift`,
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
def AW (i : ℕ) : ℕ := tgetN 76315861166181 4 i

def BW (i : ℕ) : ℕ := tgetN 190064003134551 4 i

def CW (s i : ℕ) : ℕ := tgetN (CcT s) 4 i

theorem A_W (i : Fin 12) : Ac i = (AW i.val : ℤ) - 8 := by rw [Ac, tget, Int.subNatNat_eq_coe]; rfl

theorem B_W (i : Fin 12) : Bc i = (BW i.val : ℤ) - 8 := by rw [Bc, tget, Int.subNatNat_eq_coe]; rfl

theorem C_W (s : Fin 15) (i : Fin 12) : Cc s i = (CW s.val i.val : ℤ) - 8 := by rw [Cc, tget, Int.subNatNat_eq_coe]; rfl

def gcV (k : ℕ) : ℕ := ctabN 18457367305 3 k

def gcN (k : ℕ) : ℤ := (gcV k : ℤ)

def gc (i : Fin 12) : ℤ := gcN i.val

def ApV (k : ℕ) : ℕ := ctabN 8786733768 3 k

def ApN (k : ℕ) : ℤ := (ApV k : ℤ) - 3

def Ap (i : Fin 12) : ℤ := ApN i.val

def BpV (k : ℕ) : ℕ := ctabN 116163937895460 4 k

def BpN (k : ℕ) : ℤ := (BpV k : ℤ) - 5

def Bp (i : Fin 12) : ℤ := BpN i.val

def alV (k : ℕ) : ℕ := ctabN 20974211226 3 k

def alN (k : ℕ) : ℤ := (alV k : ℤ) - 2

def al (i : Fin 12) : ℤ := alN i.val

def beV (k : ℕ) : ℕ := ctabN 11182080 2 k

def beN (k : ℕ) : ℤ := (beV k : ℤ) - 1

def be (i : Fin 12) : ℤ := beN i.val

def primK : PLift (∀ i : Fin 12, Ac i = gc i * Ap i ∧ Bc i = gc i * Bp i ∧ 0 < gc i ∧ al i * Ap i + be i * Bp i = 1) :=
  ⟨by decide +kernel⟩

theorem prim : ∀ i : Fin 12, Ac i = gc i * Ap i ∧ Bc i = gc i * Bp i ∧ 0 < gc i ∧ al i * Ap i + be i * Bp i = 1 := primK.down

/-- Potential j changes by Dm i j along the line of facet i, per lattice step. -/
def Dm (i j : Fin 12) : ℤ := Ac j * Bp i - Bc j * Ap i

def ka (i j : Fin 12) : ℤ := Ac j * al i + Bc j * be i

def orientK : PLift (∀ i : Fin 12, 0 < Dm i (i - 1) ∧ Dm i (i + 1) < 0) :=
  ⟨by decide +kernel⟩

theorem orient : ∀ i : Fin 12, 0 < Dm i (i - 1) ∧ Dm i (i + 1) < 0 := orientK.down

/-- The point with parameter u on the line Ap i x + Bp i y = c, in class s. -/
def par (s : Fin 15) (i : Fin 12) (c u : ℤ) : V :=
  (al i * c + Bp i * u, be i * c - Ap i * u, s)

theorem pot_par (s : Fin 15) (i j : Fin 12) (c u : ℤ) :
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

theorem par_inj (s : Fin 15) (i : Fin 12) (c : ℤ) : Function.Injective (par s i c) := by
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

/-- The previous and the next facet around the growth polygon, and [i - 1 < i], [i + 1 < i]. -/
def prevF (i : ℕ) : ℕ := Nat.mod (Nat.add i 11) 12

def nextF (i : ℕ) : ℕ := Nat.mod (Nat.add i 1) 12

def ehV (k : ℕ) : ℕ := ctabN 4094 1 k

def ekV (k : ℕ) : ℕ := ctabN 2048 1 k

def fin_prevK : PLift (∀ i : Fin 12, (i - 1).val = prevF i.val ∧ (if i - 1 < i then (1 : ℤ) else 0) = (ehV i.val : ℤ)) :=
  ⟨by decide +kernel⟩

theorem fin_prev : ∀ i : Fin 12, (i - 1).val = prevF i.val ∧ (if i - 1 < i then (1 : ℤ) else 0) = (ehV i.val : ℤ) := fin_prevK.down

def fin_nextK : PLift (∀ i : Fin 12, (i + 1).val = nextF i.val ∧ (if i + 1 < i then (1 : ℤ) else 0) = (ekV i.val : ℤ)) :=
  ⟨by decide +kernel⟩

theorem fin_next : ∀ i : Fin 12, (i + 1).val = nextF i.val ∧ (if i + 1 < i then (1 : ℤ) else 0) = (ekV i.val : ℤ) := fin_nextK.down

/-! The Farkas multipliers (cf1, cf2, cf3, cf0) of the facet pair (i, j): cf1 times
(pot_(i-1) ≤ pot_i - [i-1 < i]) plus cf2 times (pot_(i+1) ≤ pot_i - [i+1 < i]) plus cf3 times
(pot_i ≤ pot_j) plus cf0 times (12 ≤ pot_i) is a contradiction, for every class. -/

def cf1V (k : ℕ) : ℕ := ctabN 575796530922548774199158836810357162814714685318830331829062279926930908083885082131303460165631014664743092750427547139064325947012450213958109278523693233626615981875200 4 k

def cf2V (k : ℕ) : ℕ := ctabN 168494197495312399720005175415848204523814553811233205512522202911903833574148691625481149519542238273878026253796870089905989288438958046259281868426182429292151762914076144729935719801098324821429477046644879360 5 k

def cf3V (k : ℕ) : ℕ := ctabN 321981909562630595165436152638511681790758554175463641538445418151742795256951426022860904800012693717582434611503437086814003376396963733423127997205580085994238114027264 4 k

def cf0V (k : ℕ) : ℕ := ctabN 12516989982131579410312216400130169050126164488127081207625885036169499517978838264236929280905304302086486462331960958322838725032586057250714035785945064474684029223680 4 k

def cf1 (i j : Fin 12) : ℤ := (cf1V (j.val + 12 * i.val) : ℤ)

def cf2 (i j : Fin 12) : ℤ := (cf2V (j.val + 12 * i.val) : ℤ)

def cf3 (i j : Fin 12) : ℤ := (cf3V (j.val + 12 * i.val) : ℤ)

def cf0 (i j : Fin 12) : ℤ := (cf0V (j.val + 12 * i.val) : ℤ)

/-- The class-independent part of the certificate of (i, j): nonnegative multipliers whose
combination of the gradients vanishes. -/
def certG (i j : Fin 12) : Prop :=
  let h := i - 1
  let k := i + 1
  0 ≤ cf1 i j ∧ 0 ≤ cf2 i j ∧ 0 ≤ cf3 i j ∧ 0 ≤ cf0 i j ∧
    cf1 i j * (Ac h - Ac i) + cf2 i j * (Ac k - Ac i) + cf3 i j * (Ac i - Ac j) - cf0 i j * Ac i = 0 ∧
    cf1 i j * (Bc h - Bc i) + cf2 i j * (Bc k - Bc i) + cf3 i j * (Bc i - Bc j) - cf0 i j * Bc i = 0

/-- The part of the certificate of (i, j) for class s: the combination of the constants is positive. -/
def certC (s : Fin 15) (i j : Fin 12) : Prop :=
  let h := i - 1
  let k := i + 1
  0 < cf1 i j * (Cc s h - Cc s i + (if h < i then 1 else 0)) +
    cf2 i j * (Cc s k - Cc s i + (if k < i then 1 else 0)) + cf3 i j * (Cc s i - Cc s j) +
    cf0 i j * (12 - Cc s i)

/-- j is i or a neighbour of i around the growth polygon. -/
def nearB (i j : ℕ) : Bool := Nat.beq j i || Nat.beq j (nextF i) || Nat.beq j (prevF i)

/-- certG in natural numbers: Ac = AW - 8, Bc = BW - 8, the negative terms moved across. -/
def certGN (i j : ℕ) : Bool :=
  Nat.beq (Nat.add (Nat.add (Nat.add (Nat.mul (cf1V (Nat.add j (Nat.mul 12 i))) (AW (prevF i))) (Nat.mul (cf2V (Nat.add j (Nat.mul 12 i))) (AW (nextF i)))) (Nat.mul (cf3V (Nat.add j (Nat.mul 12 i))) (AW i))) (Nat.mul (cf0V (Nat.add j (Nat.mul 12 i))) 8))
      (Nat.add (Nat.mul (Nat.add (Nat.add (cf1V (Nat.add j (Nat.mul 12 i))) (cf2V (Nat.add j (Nat.mul 12 i)))) (cf0V (Nat.add j (Nat.mul 12 i)))) (AW i)) (Nat.mul (cf3V (Nat.add j (Nat.mul 12 i))) (AW j))) &&
    Nat.beq (Nat.add (Nat.add (Nat.add (Nat.mul (cf1V (Nat.add j (Nat.mul 12 i))) (BW (prevF i))) (Nat.mul (cf2V (Nat.add j (Nat.mul 12 i))) (BW (nextF i)))) (Nat.mul (cf3V (Nat.add j (Nat.mul 12 i))) (BW i))) (Nat.mul (cf0V (Nat.add j (Nat.mul 12 i))) 8))
      (Nat.add (Nat.mul (Nat.add (Nat.add (cf1V (Nat.add j (Nat.mul 12 i))) (cf2V (Nat.add j (Nat.mul 12 i)))) (cf0V (Nat.add j (Nat.mul 12 i)))) (BW i)) (Nat.mul (cf3V (Nat.add j (Nat.mul 12 i))) (BW j)))

/-- certC in natural numbers: Cc = CW - 8, the negative terms moved across. -/
def certCN (s i j : ℕ) : Bool :=
  Nat.blt (Nat.add (Nat.mul (Nat.add (Nat.add (cf1V (Nat.add j (Nat.mul 12 i))) (cf2V (Nat.add j (Nat.mul 12 i)))) (cf0V (Nat.add j (Nat.mul 12 i)))) (CW s i)) (Nat.mul (cf3V (Nat.add j (Nat.mul 12 i))) (CW s j)))
    (Nat.add (Nat.add (Nat.add (Nat.mul (cf1V (Nat.add j (Nat.mul 12 i))) (Nat.add (CW s (prevF i)) (ehV i))) (Nat.mul (cf2V (Nat.add j (Nat.mul 12 i))) (Nat.add (CW s (nextF i)) (ekV i)))) (Nat.mul (cf3V (Nat.add j (Nat.mul 12 i))) (CW s i))) (Nat.mul (cf0V (Nat.add j (Nat.mul 12 i))) 20))

def certGK : PLift ((allR 12 fun i => allR 12 fun j => nearB i j || certGN i j) = true) :=
  ⟨by decide +kernel⟩

/-- The constant parts of the certificates for class s. -/
noncomputable def certS (s : ℕ) : Bool := allR 12 fun i => allR 12 fun j => nearB i j || certCN s i j

/-! The constant parts, checked by the kernel in pieces of consecutive classes. -/

def certCK0 : PLift (allI 0 10 certS = true) :=
  ⟨by decide +kernel⟩

def certCK1 : PLift (allI 10 5 certS = true) :=
  ⟨by decide +kernel⟩

theorem cert_ok (s : ℕ) (hs : s < 15) : certS s = true := by
  rcases (show s < 10 ∨ 10 ≤ s by omega) with h | h
  · exact allI_get _ _ _ certCK0.down s (by omega) (by omega)
  · exact allI_get _ _ _ certCK1.down s (by omega) (by omega)

theorem beq_ff (x y : ℕ) (h : x ≠ y) : Nat.beq x y = false := by
  cases hb : Nat.beq x y
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true hb) h

theorem near_false (i j : Fin 12) (e1 : j ≠ i - 1) (e2 : j ≠ i) (e3 : j ≠ i + 1) :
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
theorem certG_ok (i j : Fin 12) (e1 : j ≠ i - 1) (e2 : j ≠ i) (e3 : j ≠ i + 1) : certG i j := by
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
theorem certC_ok (s : Fin 15) (i j : Fin 12) (e1 : j ≠ i - 1) (e2 : j ≠ i) (e3 : j ≠ i + 1) :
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
def lev (s : Fin 15) (i : Fin 12) (n : ℤ) : ℤ := (n - Cc s i) / gc i

theorem lev_mul (s : Fin 15) (i : Fin 12) (n : ℤ) (hd : (n - Cc s i) % gc i = 0) :
    gc i * lev s i n = n - Cc s i :=
  Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hd)

/-- The bound R in Dm i j * u ≤ R that says pot_j ≤ n - [j < i] on the piece (s, i). -/
def Rb (s : Fin 15) (i j : Fin 12) (n : ℤ) : ℤ :=
  n - (if j < i then 1 else 0) - ka i j * lev s i n - Cc s j

def hi (s : Fin 15) (i : Fin 12) (n : ℤ) : ℤ := Rb s i (i - 1) n / Dm i (i - 1)

def lo (s : Fin 15) (i : Fin 12) (n : ℤ) : ℤ := -(Rb s i (i + 1) n / (-Dm i (i + 1)))

theorem pot_le_iff (s : Fin 15) (i j : Fin 12) (n u : ℤ) :
    pot (par s i (lev s i n) u) j ≤ n - (if j < i then 1 else 0) ↔ Dm i j * u ≤ Rb s i j n := by
  rw [pot_par, Rb]
  constructor <;> intro h <;> linarith

theorem le_hi_iff (s : Fin 15) (i : Fin 12) (n u : ℤ) :
    u ≤ hi s i n ↔ Dm i (i - 1) * u ≤ Rb s i (i - 1) n := by
  rw [hi, Int.le_ediv_iff_mul_le (orient i).1, mul_comm]

theorem lo_le_iff (s : Fin 15) (i : Fin 12) (n u : ℤ) :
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

theorem pot_par_self (s : Fin 15) (i : Fin 12) (n u : ℤ) (hd : (n - Cc s i) % gc i = 0) :
    pot (par s i (lev s i n) u) i = n := by
  rw [pot_par, ka_self, Dm_self, lev_mul s i n hd]
  ring

/-- From n = 12 on, the points of the interval [lo, hi] are the piece. -/
theorem par_piece (s : Fin 15) (i : Fin 12) (n u : ℤ) (hn : 12 ≤ n)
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
  exact farkas4 (par s i (lev s i n) u) (i - 1) i (i + 1) j _ _ 12 _ _ _ _ ⟨c1, c2, c3, c0⟩ cx cy cc
    (by rw [hi']; exact hh) (by rw [hi']; exact hk) f3 (by rw [hi']; exact hn)

/-- The class constants lie in [-4, 4]: a natural-number check. -/
def cbK : PLift ((allR 15 fun s => allR 12 fun i => Nat.ble (CW s i) 12 && Nat.ble 8 (Nat.add (CW s i) 4)) = true) :=
  ⟨by decide +kernel⟩

theorem Cbound (s : Fin 15) (j : Fin 12) : -4 ≤ Cc s j ∧ Cc s j ≤ 4 := by
  have h := (allR_iff _ _).1 ((allR_iff _ _).1 cbK.down s.val s.isLt) j.val j.isLt
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.add_eq] at h
  rw [C_W]
  omega

/-- The box that holds the sphere F = n. -/
noncomputable def Bx (n : ℤ) : Finset V :=
  Finset.Icc (-(1 * n + 4)) (1 * n + 4) ×ˢ
    (Finset.Icc (-(1 * n + 4)) (1 * n + 4) ×ˢ Finset.univ)

/-! Weighted pairs of facets whose gradients add up to a multiple of an axis direction. -/

def box_pairsK : PLift (1 * Ac 5 + 2 * Ac 6 = 10 ∧ 1 * Bc 5 + 2 * Bc 6 = 0 ∧
    2 * Ac 0 + 1 * Ac 11 = (-10) ∧ 2 * Bc 0 + 1 * Bc 11 = 0 ∧
    1 * Ac 7 + 1 * Ac 9 = 0 ∧ 1 * Bc 7 + 1 * Bc 9 = 8 ∧
    1 * Ac 1 + 1 * Ac 3 = 0 ∧ 1 * Bc 1 + 1 * Bc 3 = (-8)) :=
  ⟨by decide +kernel⟩

theorem box_pairs : 1 * Ac 5 + 2 * Ac 6 = 10 ∧ 1 * Bc 5 + 2 * Bc 6 = 0 ∧
    2 * Ac 0 + 1 * Ac 11 = (-10) ∧ 2 * Bc 0 + 1 * Bc 11 = 0 ∧
    1 * Ac 7 + 1 * Ac 9 = 0 ∧ 1 * Bc 7 + 1 * Bc 9 = 8 ∧
    1 * Ac 1 + 1 * Ac 3 = 0 ∧ 1 * Bc 1 + 1 * Bc 3 = (-8) := box_pairsK.down

/-- Each weighted pair of facets bounds one coordinate by F. -/
theorem coord_le (x y : ℤ) (s : Fin 15) :
    10 * x ≤ 3 * F (x, y, s) + 12 ∧
    10 * (-x) ≤ 3 * F (x, y, s) + 12 ∧
    8 * y ≤ 2 * F (x, y, s) + 8 ∧
    8 * (-y) ≤ 2 * F (x, y, s) + 8 := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩ := box_pairs
  have e0 : 1 * pot (x, y, s) 5 + 2 * pot (x, y, s) 6 =
      10 * x + 1 * Cc s 5 + 2 * Cc s 6 := by
    simp only [pot]; linear_combination x * p1 + y * p2
  have q0 := le_F (x, y, s) 5
  have r0 := le_F (x, y, s) 6
  have k0 := Cbound s 5
  have l0 := Cbound s 6
  have e1 : 2 * pot (x, y, s) 0 + 1 * pot (x, y, s) 11 =
      10 * (-x) + 2 * Cc s 0 + 1 * Cc s 11 := by
    simp only [pot]; linear_combination x * p3 + y * p4
  have q1 := le_F (x, y, s) 0
  have r1 := le_F (x, y, s) 11
  have k1 := Cbound s 0
  have l1 := Cbound s 11
  have e2 : 1 * pot (x, y, s) 7 + 1 * pot (x, y, s) 9 =
      8 * y + 1 * Cc s 7 + 1 * Cc s 9 := by
    simp only [pot]; linear_combination x * p5 + y * p6
  have q2 := le_F (x, y, s) 7
  have r2 := le_F (x, y, s) 9
  have k2 := Cbound s 7
  have l2 := Cbound s 9
  have e3 : 1 * pot (x, y, s) 1 + 1 * pot (x, y, s) 3 =
      8 * (-y) + 1 * Cc s 1 + 1 * Cc s 3 := by
    simp only [pot]; linear_combination x * p7 + y * p8
  have q3 := le_F (x, y, s) 1
  have r3 := le_F (x, y, s) 3
  have k3 := Cbound s 1
  have l3 := Cbound s 3
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem mem_Bx (v : V) (n : ℤ) (h : F v ≤ n) : v ∈ Bx n := by
  obtain ⟨x, y, s⟩ := v
  obtain ⟨b1, b2, b3, b4⟩ := coord_le x y s
  have h0 := F_nonneg (x, y, s)
  simp only [Bx, Finset.mem_product, Finset.mem_Icc, Finset.mem_univ, and_true]
  omega

/-- The piece of the sphere F = n with class s and first maximal facet i. -/
noncomputable def PF (s : Fin 15) (i : Fin 12) (n : ℤ) : Finset V :=
  (Bx n).filter (fun v => v.2.2 = s ∧ F v = n ∧ fi v = i)

theorem piece_eq (s : Fin 15) (i : Fin 12) (n : ℤ) (hn : 12 ≤ n) :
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
def inner (s : Fin 15) (i : Fin 12) (n : ℤ) : ℤ :=
  if (n - Cc s i) % gc i = 0 then hi s i n + 1 - lo s i n else 0

theorem card_piece (s : Fin 15) (i : Fin 12) (n : ℤ) (hn : 12 ≤ n) :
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

theorem cnt_eq_sum (n : ℤ) : cnt n = ∑ p : Fin 15 × Fin 12, (PF p.1 p.2 n).card := by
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
def S (n : ℤ) : ℤ := ∑ p : Fin 15 × Fin 12, inner p.1 p.2 n

/-! Shifting n by 280 = gc i * Lq i moves each quotient of a piece length by an integer. -/

def LqV (k : ℕ) : ℕ := ctabN 89082842558588195721947117138200 9 k

def LqN (k : ℕ) : ℤ := (LqV k : ℤ)

def Lq (i : Fin 12) : ℤ := LqN i.val

def mhV (k : ℕ) : ℕ := ctabN 15194991225546655828804428221 8 k

def mhN (k : ℕ) : ℤ := (mhV k : ℤ) - 105

def mh (i : Fin 12) : ℤ := mhN i.val

def mkV (k : ℕ) : ℕ := ctabN 58722217659879359230488477721 8 k

def mkN (k : ℕ) : ℤ := (mkV k : ℤ) - 105

def mk (i : Fin 12) : ℤ := mkN i.val

def shift_okK : PLift (∀ i : Fin 12, (280 : ℤ) = gc i * Lq i ∧ 280 - ka i (i - 1) * Lq i = Dm i (i - 1) * mh i ∧ 280 - ka i (i + 1) * Lq i = (-Dm i (i + 1)) * mk i) :=
  ⟨by decide +kernel⟩

theorem shift_ok : ∀ i : Fin 12, (280 : ℤ) = gc i * Lq i ∧ 280 - ka i (i - 1) * Lq i = Dm i (i - 1) * mh i ∧ 280 - ka i (i + 1) * Lq i = (-Dm i (i + 1)) * mk i := shift_okK.down

theorem inner_shift (s : Fin 15) (i : Fin 12) (n : ℤ) :
    inner s i (n + 280) = inner s i n + (if (n - Cc s i) % gc i = 0 then mh i + mk i else 0) := by
  obtain ⟨e0, e1, e2⟩ := shift_ok i
  have hg := (prim i).2.2.1
  have hx : n + 280 - Cc s i = (n - Cc s i) + gc i * Lq i := by linear_combination e0
  have hm : (n + 280 - Cc s i) % gc i = (n - Cc s i) % gc i := by
    rw [hx, Int.add_mul_emod_self_left]
  have hl : lev s i (n + 280) = lev s i n + Lq i := by
    rw [lev, lev, hx, Int.add_mul_ediv_left _ _ (ne_of_gt hg)]
  have r1 : Rb s i (i - 1) (n + 280) = Rb s i (i - 1) n + Dm i (i - 1) * mh i := by
    rw [← e1]; simp only [Rb, hl]; ring
  have r2 : Rb s i (i + 1) (n + 280) = Rb s i (i + 1) n + (-Dm i (i + 1)) * mk i := by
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
  ∑ q : Fin 15 × Fin 12, (if (n - Cc q.1 q.2) % gc q.2 = 0 then mh q.2 + mk q.2 else 0)

theorem S_shift (n : ℤ) : S (n + 280) = S n + Gs n := by
  simp only [S, Gs, inner_shift, Finset.sum_add_distrib]

theorem Gs_periodic (x q : ℤ) : Gs (x + 280 * q) = Gs x := by
  simp only [Gs]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  have e : x + 280 * q - Cc r.1 r.2 = (x - Cc r.1 r.2) + gc r.2 * (Lq r.2 * q) := by
    linear_combination q * (shift_ok r.2).1
  rw [e, Int.add_mul_emod_self_left]

/-! ## The period in natural numbers

On the line of facet i a piece length is (uh i c + vh)/dh i + (uk i c + vk)/dk i + 1 at level c. From
the window start, n = 12 + r with r < 280: the level is QQ - 0 + tauN with tauN = (PP + r) / gc i, on
the levels with gc i ∣ PP + r, and the two numerators plus dh i WH, dk i WK are the natural numbers
numH, numK (`piece_facts`, `inner_nat`). -/

def uhPV (k : ℕ) : ℕ := ctabN 127007 2 k

def uhMV (k : ℕ) : ℕ := ctabN 11274944 2 k

def ukPV (k : ℕ) : ℕ := ctabN 16519104 2 k

def ukMV (k : ℕ) : ℕ := ctabN 122910 2 k

def dhV (k : ℕ) : ℕ := ctabN 96217909920378 4 k

def dkV (k : ℕ) : ℕ := ctabN 99447943623303 4 k

def mhkV (k : ℕ) : ℕ := ctabN 1013838202374947300 5 k

def uh (i : Fin 12) : ℤ := (uhPV i.val : ℤ) - uhMV i.val

def uk (i : Fin 12) : ℤ := (ukPV i.val : ℤ) - ukMV i.val

def dh (i : Fin 12) : ℤ := dhV i.val

def dk (i : Fin 12) : ℤ := dkV i.val

def tab_facetK : PLift (∀ i : Fin 12, uh i = gc i - ka i (i - 1) ∧ dh i = Dm i (i - 1) ∧ uk i = gc i - ka i (i + 1) ∧ dk i = -Dm i (i + 1) ∧ (mhkV i.val : ℤ) = mh i + mk i) :=
  ⟨by decide +kernel⟩

theorem tab_facet : ∀ i : Fin 12, uh i = gc i - ka i (i - 1) ∧ dh i = Dm i (i - 1) ∧ uk i = gc i - ka i (i + 1) ∧ dk i = -Dm i (i + 1) ∧ (mhkV i.val : ℤ) = mh i + mk i := tab_facetK.down

def PP (s i : ℕ) : ℕ := ctabN 27528702626374455116608708971263344874346875989351151701166584021932863226674872832544779644118747450573840 2 (Nat.add i (Nat.mul 12 s))

def QQ (s i : ℕ) : ℕ := ctabN 1959713091018160269288857732450791229231080891399320577170274998030048825350502786553360975258769087925875637317066248660298813955111459513573818429767100916372012432608282185749998328705771295826487037263098718056338153762580367323928766884157279791529987802542494746955 5 (Nat.add i (Nat.mul 12 s))

def AH (s i : ℕ) : ℕ := ctabN 813069187670567596033639454951408533013395767532895469236233174805878978562968020110458531799416991943672176899058626029472119572616290631276292835993302605256312030683909351483081505689488491381646276062753962099352775537593295276681144463943436320244991586709472846450931831458226417324137733547194481959629018981978875811 6 (Nat.add i (Nat.mul 12 s))

def AK (s i : ℕ) : ℕ := ctabN 4176473729227092807302740871057001196272321644586502236952024224084723618763792272117268982794924476310298285510951941385066739106383143697123502885642015156139708433223816945189470239450677689317889090137276343938718933376867134022548909624336059719549416722181311116056938871175730608892138094831497296670709386247951876165 6 (Nat.add i (Nat.mul 12 s))

def WH (s i : ℕ) : ℕ := ctabN 9408245234295286313251529021814646765625404764172959507267386118195869562061847140448667096525303599613273025634284400414424288908399677467533866555189426750829079526964860780013770939509937001818947290160226009911624316107586643957684373560771439957520076880142558219234428209230846436720118709145369949867077065981972690233002194088310664666016217157904827087081241050894827520 7 (Nat.add i (Nat.mul 12 s))

def WK (s i : ℕ) : ℕ := ctabN 2652276046957904227461548637433433252058777832961019911563880770861262195352583140700432006722319455838893628076452803566857954009661141004075757573410338327348643931618506412596295265600432269523423837721813309533865014363785169023409727154372570048856939867167023100713335162356325163081970155366437188590714993507557363836094956682571887240562300236552522304400910792404 7 (Nat.add i (Nat.mul 12 s))

/-- The constants of every piece at the window start, a natural-number check. -/
noncomputable def pieceOK : Bool :=
  allR 15 fun s => allR 12 fun i =>
    Nat.blt (PP s i) (gcV i) &&
    Nat.beq 20 (Nat.add (Nat.add (Nat.mul (gcV i) (QQ s i)) (PP s i)) (CW s i)) &&
    Nat.beq (Nat.add (Nat.add (Nat.add (Nat.add (AH s i) (Nat.mul (uhMV i) (QQ s i))) (CW s (prevF i))) (ehV i)) (Nat.mul (uhMV i) (LqV i)))
      (Nat.add (Nat.add (Nat.mul (uhPV i) (QQ s i)) (CW s i)) (Nat.mul (dhV i) (WH s i))) &&
    Nat.beq (Nat.add (Nat.add (Nat.add (Nat.add (AK s i) (Nat.mul (ukMV i) (QQ s i))) (CW s (nextF i))) (ekV i)) (Nat.mul (ukMV i) (LqV i)))
      (Nat.add (Nat.add (Nat.mul (ukPV i) (QQ s i)) (CW s i)) (Nat.mul (dkV i) (WK s i)))

def pieceOK_eqK : PLift (pieceOK = true) :=
  ⟨by decide +kernel⟩

theorem pieceOK_eq : pieceOK = true := pieceOK_eqK.down

theorem piece_facts (s : Fin 15) (i : Fin 12) :
    PP s.val i.val < gcV i.val ∧
    (12 : ℤ) - Cc s i = gc i * ((QQ s.val i.val : ℤ) - 0) + PP s.val i.val ∧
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

/-- Piece (s, i) at n = 12 + r: the level step, whether the level has points, the two numerators
shifted by WH and WK, and the length plus WH + WK. -/
def tauN (s i r : ℕ) : ℕ := Nat.div (Nat.add (PP s i) r) (gcV i)

def divN (s i r : ℕ) : Bool := Nat.beq (Nat.mod (Nat.add (PP s i) r) (gcV i)) 0

def numH (s i r : ℕ) : ℕ :=
  Nat.add (Nat.add (AH s i) (Nat.mul (uhPV i) (tauN s i r))) (Nat.mul (uhMV i) (Nat.sub (LqV i) (tauN s i r)))

def numK (s i r : ℕ) : ℕ :=
  Nat.add (Nat.add (AK s i) (Nat.mul (ukPV i) (tauN s i r))) (Nat.mul (ukMV i) (Nat.sub (LqV i) (tauN s i r)))

def lenN (s i r : ℕ) : ℕ := Nat.add (Nat.add (Nat.div (numH s i r) (dhV i)) (Nat.div (numK s i r) (dkV i))) 1

def wN (s i : ℕ) : ℕ := Nat.add (WH s i) (WK s i)

/-- The length of piece (s, i) at 12 + r from its natural-number form. -/
def innerZ (s i r : ℕ) : ℤ := if divN s i r = true then (lenN s i r : ℤ) - (wN s i : ℤ) else 0

theorem ediv_shift (X : ℤ) (N W d : ℕ) (hd : 0 < d) (h : X + d * W = N) :
    X / d = ((N / d : ℕ) : ℤ) - W := by
  rw [Int.natCast_ediv, show X = (N : ℤ) + (-(W : ℤ)) * d by linear_combination h,
    Int.add_mul_ediv_right _ _ (by exact_mod_cast hd.ne')]
  ring

theorem div_nat (s : Fin 15) (i : Fin 12) (r : ℕ) :
    ((12 : ℤ) + r - Cc s i) % gc i = 0 ↔ divN s.val i.val r = true := by
  obtain ⟨-, hQ, -, -⟩ := piece_facts s i
  rw [show (12 : ℤ) + r - Cc s i = ((PP s.val i.val + r : ℕ) : ℤ) + gc i * ((QQ s.val i.val : ℤ) - 0) by
    push_cast; linear_combination hQ, Int.add_mul_emod_self_left]
  simp only [divN, Nat.beq_eq, Nat.add_eq, nmod]
  rw [show gc i = ((gcV i.val : ℕ) : ℤ) from rfl, ← Int.natCast_emod, Nat.cast_eq_zero]

theorem inner_nat (s : Fin 15) (i : Fin 12) (r : ℕ) (hr : r < 280) :
    inner s i ((12 : ℤ) + r) = innerZ s.val i.val r := by
  obtain ⟨hP, hQ, hAh, hAk⟩ := piece_facts s i
  obtain ⟨f1, f2, f3, f4, -⟩ := tab_facet i
  obtain ⟨o1, o2⟩ := orient i
  have hL : (280 : ℤ) = gc i * Lq i := (shift_ok i).1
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
      have h2 : 280 = gcV i.val * LqV i.val := by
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
    have hl : lev s i ((12 : ℤ) + r) = ((QQ s.val i.val : ℤ) - 0) + tauN s.val i.val r := by
      rw [lev, show (12 : ℤ) + r - Cc s i = gc i * (((QQ s.val i.val : ℤ) - 0) + tauN s.val i.val r) by
        linear_combination hQ + hτg, Int.mul_ediv_cancel_left _ (ne_of_gt (prim i).2.2.1)]
    have hka : ka i (i - 1) = gc i - uh i := by linarith
    have hkb : ka i (i + 1) = gc i - uk i := by linarith
    have kh : Rb s i (i - 1) ((12 : ℤ) + r) + (dhV i.val : ℤ) * (WH s.val i.val : ℤ) =
        (numH s.val i.val r : ℤ) := by
      simp only [numH, Nat.add_eq, Nat.mul_eq, Nat.sub_eq]
      push_cast [Nat.cast_sub hτ]
      rw [Rb, hl, hka]
      simp only [uh, dh] at hAh ⊢
      linear_combination hQ + hτg - hAh
    have kk : Rb s i (i + 1) ((12 : ℤ) + r) + (dkV i.val : ℤ) * (WK s.val i.val : ℤ) =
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

def dtabV (k : ℕ) : ℕ := ctabN 20718702433256767766141907047570319501507649595132414582864448311545212832243429160031492563335285804942334020466857395570749480718941989698539614364840521631378090185737445946311145763229361297451550241951590608127966010014053992199325390905742195364366425887452784503796205149330416231572121492553872718529697959955699340728882412106081280808739630076840704355619965737967996869504290838554128583208385127937403133885210 10 k

def tblV (k : ℕ) : ℕ := ctabN 21638140095200996872932439928210701603828370517879434598475823966025237054894995383977101216582123060473102016470621851012192923069961282574877765428237289043298456158872494038156233355844921666217659820813625852667489197775875263596685014159793911939869878359899539576344301098974925791766994032915173759783281461550957412729463256075617297052784656038669262828798509894959673817596856791169722115537009025811161091715111 10 k

def initV (k : ℕ) : ℕ := ctabN 2298180579713 6 k

/-- The step of the closed form at residue t mod 140. -/
def dv (t : ℕ) : ℕ := dtabV (t % 140)

/-- The sequence in closed form: b(n + 140) = b(n) + dv (n - 7) for n ≥ 7. -/
def b (n : ℕ) : ℕ :=
  if n < 7 then initV n else dv (n - 7) * ((n - 7) / 140) + tblV ((n - 7) % 140)

theorem b_step (n : ℕ) (hn : 7 ≤ n) : b (n + 140) = b n + dv (n - 7) := by
  rw [b, b, if_neg (show ¬ (n + 140 < 7) by omega), if_neg (show ¬ (n < 7) by omega),
    show n + 140 - 7 = n - 7 + 140 by omega, dv, dv, Nat.add_mod_right,
    Nat.add_div_right _ (by norm_num : 0 < 140)]
  ring

theorem b_shift (n : ℕ) (hn : 7 ≤ n) : b (n + 280) = b n + 2 * dv (n - 7) := by
  rw [b, b, if_neg (show ¬ (n + 280 < 7) by omega), if_neg (show ¬ (n < 7) by omega),
    show n + 280 - 7 = n - 7 + 140 * 2 by omega, dv, dv, Nat.add_mul_mod_self_left,
    Nat.add_mul_div_left _ _ (by norm_num : 0 < 140)]
  ring

/-- b on the residue class of 7 + j mod 140. -/
theorem b_res (k j : ℕ) (hj : j < 140) : b (140 * k + (7 + j)) = dv j * k + tblV j := by
  rw [b, if_neg (show ¬ (140 * k + (7 + j) < 7) by omega),
    show 140 * k + (7 + j) - 7 = j + 140 * k by omega, dv, dv, Nat.add_mul_mod_self_left,
    Nat.add_mul_div_left _ _ (by norm_num : 0 < 140), Nat.mod_eq_of_lt hj, Nat.div_eq_of_lt hj]
  ring

/-- The window at n = 12 + r: every piece length is nonnegative, the closed form agrees with b, and
the growth over 280 terms agrees with the steps. -/
noncomputable def periodR (r : ℕ) : Bool :=
  (allR 15 fun s => allR 12 fun i => !divN s i r || Nat.ble (wN s i) (lenN s i r)) &&
    Nat.beq (sumR 15 fun s => sumR 12 fun i => cond (divN s i r) (Nat.sub (lenN s i r) (wN s i)) 0)
      (b (Nat.add 12 r)) &&
    Nat.beq (sumR 15 fun s => sumR 12 fun i => cond (divN s i r) (mhkV i) 0)
      (Nat.mul 2 (dv (Nat.add 5 r)))

/-! The window n = 12, ..., 291, checked by the kernel in pieces of consecutive levels. -/

def periodK0 : PLift (allI 0 8 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK1 : PLift (allI 8 8 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK2 : PLift (allI 16 8 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK3 : PLift (allI 24 8 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK4 : PLift (allI 32 8 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK5 : PLift (allI 40 8 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK6 : PLift (allI 48 8 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK7 : PLift (allI 56 8 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK8 : PLift (allI 64 8 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK9 : PLift (allI 72 8 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK10 : PLift (allI 80 8 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK11 : PLift (allI 88 8 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK12 : PLift (allI 96 8 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK13 : PLift (allI 104 8 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK14 : PLift (allI 112 8 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK15 : PLift (allI 120 8 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK16 : PLift (allI 128 8 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK17 : PLift (allI 136 8 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK18 : PLift (allI 144 8 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK19 : PLift (allI 152 8 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK20 : PLift (allI 160 8 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK21 : PLift (allI 168 8 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK22 : PLift (allI 176 8 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK23 : PLift (allI 184 8 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK24 : PLift (allI 192 8 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK25 : PLift (allI 200 8 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK26 : PLift (allI 208 8 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK27 : PLift (allI 216 8 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK28 : PLift (allI 224 8 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK29 : PLift (allI 232 8 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK30 : PLift (allI 240 8 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK31 : PLift (allI 248 8 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK32 : PLift (allI 256 8 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK33 : PLift (allI 264 8 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK34 : PLift (allI 272 8 periodR = true) :=
  ⟨by decide +kernel⟩

theorem period_facts (r : ℕ) (hr : r < 280) :
    (∀ s, s < 15 → ∀ i, i < 12 → divN s i r = true → wN s i ≤ lenN s i r) ∧
    (sumR 15 fun s => sumR 12 fun i => cond (divN s i r) (lenN s i r - wN s i) 0) = b (12 + r) ∧
    (sumR 15 fun s => sumR 12 fun i => cond (divN s i r) (mhkV i) 0) = 2 * dv (5 + r) := by
  have h : periodR r = true := by
    rcases (show r < 8 ∨ (8 ≤ r ∧ r < 16) ∨ (16 ≤ r ∧ r < 24) ∨ (24 ≤ r ∧ r < 32) ∨ (32 ≤ r ∧ r < 40) ∨ (40 ≤ r ∧ r < 48) ∨ (48 ≤ r ∧ r < 56) ∨ (56 ≤ r ∧ r < 64) ∨ (64 ≤ r ∧ r < 72) ∨ (72 ≤ r ∧ r < 80) ∨ (80 ≤ r ∧ r < 88) ∨ (88 ≤ r ∧ r < 96) ∨ (96 ≤ r ∧ r < 104) ∨ (104 ≤ r ∧ r < 112) ∨ (112 ≤ r ∧ r < 120) ∨ (120 ≤ r ∧ r < 128) ∨ (128 ≤ r ∧ r < 136) ∨ (136 ≤ r ∧ r < 144) ∨ (144 ≤ r ∧ r < 152) ∨ (152 ≤ r ∧ r < 160) ∨ (160 ≤ r ∧ r < 168) ∨ (168 ≤ r ∧ r < 176) ∨ (176 ≤ r ∧ r < 184) ∨ (184 ≤ r ∧ r < 192) ∨ (192 ≤ r ∧ r < 200) ∨ (200 ≤ r ∧ r < 208) ∨ (208 ≤ r ∧ r < 216) ∨ (216 ≤ r ∧ r < 224) ∨ (224 ≤ r ∧ r < 232) ∨ (232 ≤ r ∧ r < 240) ∨ (240 ≤ r ∧ r < 248) ∨ (248 ≤ r ∧ r < 256) ∨ (256 ≤ r ∧ r < 264) ∨ (264 ≤ r ∧ r < 272) ∨ 272 ≤ r by omega) with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · exact allI_get _ _ _ periodK0.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK1.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK2.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK3.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK4.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK5.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK6.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK7.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK8.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK9.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK10.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK11.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK12.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK13.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK14.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK15.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK16.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK17.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK18.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK19.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK20.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK21.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK22.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK23.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK24.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK25.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK26.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK27.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK28.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK29.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK30.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK31.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK32.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK33.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK34.down r (by omega) (by omega)
  simp only [periodR, Bool.and_eq_true, Nat.beq_eq, Nat.add_eq, Nat.mul_eq, Nat.sub_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨fun s hs i hi hd => ?_, h2, h3⟩
  have h4 := (allR_iff _ _).1 ((allR_iff _ _).1 h1 s hs) i hi
  rw [hd] at h4
  simpa using h4

theorem innerZ_eq (s i r : ℕ) (hs : s < 15) (hi : i < 12) (hr : r < 280) :
    innerZ s i r = ((cond (divN s i r) (lenN s i r - wN s i) 0 : ℕ) : ℤ) := by
  rw [innerZ]
  cases hd : divN s i r
  · simp
  · rw [if_pos rfl, cond_true, Nat.cast_sub ((period_facts r hr).1 s hs i hi hd)]

theorem sumR2 (f : ℕ → ℕ → ℕ) :
    ((sumR 15 fun s => sumR 12 fun i => f s i : ℕ) : ℤ) = ∑ q : Fin 15 × Fin 12, (f q.1.val q.2.val : ℤ) := by
  rw [Fintype.sum_prod_type, sumR_eq, Nat.cast_sum,
    ← Fin.sum_univ_eq_sum_range (fun s => ((sumR 12 fun i => f s i : ℕ) : ℤ)) 15]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [sumR_eq, Nat.cast_sum, ← Fin.sum_univ_eq_sum_range (fun i => (f s.val i : ℤ)) 12]

theorem S_window (r : ℕ) (hr : r < 280) : S ((12 : ℤ) + r) = b (12 + r) := by
  have h := congrArg (Nat.cast : ℕ → ℤ) (period_facts r hr).2.1
  rw [sumR2] at h
  rw [← h, S]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  rw [inner_nat q.1 q.2 r hr, innerZ_eq _ _ _ q.1.isLt q.2.isLt hr]

theorem Gs_window (r : ℕ) (hr : r < 280) : Gs ((12 : ℤ) + r) = ((2 * dv (5 + r) : ℕ) : ℤ) := by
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

/-- Every piece length is nonnegative from n = 12 on: checked on one period, then shifted. -/
theorem inner_nonneg (s : Fin 15) (i : Fin 12) (n : ℤ) (hn : 12 ≤ n) : 0 ≤ inner s i n := by
  obtain ⟨t, rfl⟩ : ∃ t : ℕ, n = 12 + t := ⟨(n - 12).toNat, by omega⟩
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    by_cases ht : t < 280
    · rw [inner_nat s i t ht, innerZ_eq _ _ _ s.isLt i.isLt ht]
      exact Nat.cast_nonneg _
    · have := ih (t - 280) (by omega) (by omega)
      have e : (12 : ℤ) + t = (12 + (t - 280 : ℕ)) + 280 := by
        push_cast [Nat.cast_sub (by omega : 280 ≤ t)]; ring
      rw [e, inner_shift]
      have hpos : 0 ≤ mh i + mk i := by
        rw [← (tab_facet i).2.2.2.2]
        exact Nat.cast_nonneg _
      split_ifs <;> linarith

theorem cnt_eq_S (n : ℤ) (hn : 12 ≤ n) : (cnt n : ℤ) = S n := by
  rw [cnt_eq_sum, S, Nat.cast_sum]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [card_piece p.1 p.2 n hn]
  exact Int.toNat_of_nonneg (inner_nonneg p.1 p.2 n hn)

/-- The growth of b over 280 terms is that of S, from the window by periodicity. -/
theorem grow (n : ℕ) (hn : 12 ≤ n) : (2 : ℤ) * (dv (n - 7) : ℤ) = Gs n := by
  have hr : (n - 12) % 280 < 280 := Nat.mod_lt _ (by norm_num)
  have e1 : (n : ℤ) = ((12 : ℤ) + (((n - 12) % 280 : ℕ) : ℤ)) + 280 * (((n - 12) / 280 : ℕ) : ℤ) := by
    omega
  have e2 : dv (n - 7) = dv (5 + (n - 12) % 280) := by
    simp only [dv]
    congr 1
    omega
  rw [e1, Gs_periodic, Gs_window _ hr, e2]
  push_cast
  ring

theorem S_eq_b (n : ℕ) (hn : 12 ≤ n) : S n = b n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n < 292
    · obtain ⟨r, rfl⟩ : ∃ r, n = 12 + r := ⟨n - 12, by omega⟩
      push_cast
      exact S_window r (by omega)
    · have h1 := ih (n - 280) (by omega) (by omega)
      have h2 := S_shift ((n - 280 : ℕ) : ℤ)
      have h3 := b_shift (n - 280) (by omega)
      have h4 := grow (n - 280) (by omega)
      rw [show n - 280 + 280 = n by omega] at h3
      rw [show ((n - 280 : ℕ) : ℤ) + 280 = n by omega] at h2
      rw [h2, h1, h3]
      push_cast
      linarith

/-! ## The small spheres

The points with F ≤ 11 lie in the box -4 ≤ x ≤ 4, -3 ≤ y ≤ 3 (`small_box`). In natural-number
coordinates a = x + 4, b = y + 3 every potential is PtN - NtN (`pot_box`), so F is their largest
difference FN (`F_FN`), and the kernel counts the box points on each level (`smallOK`). -/

theorem small_box (x y : ℤ) (s : Fin 15) (h : F (x, y, s) ≤ 11) :
    -4 ≤ x ∧ x ≤ 4 ∧ -3 ≤ y ∧ y ≤ 3 := by
  obtain ⟨b1, b2, b3, b4⟩ := coord_le x y s
  omega

/-- Potential i at the box point ((a : ℤ) - 4, (b : ℤ) - 3, s) is PtN i a b s - NtN i a b. -/
def PtN (i a b s : ℕ) : ℕ := Nat.add (Nat.add (Nat.add (Nat.mul (AW i) a) 56) (Nat.mul (BW i) b)) (CW s i)

def NtN (i a b : ℕ) : ℕ := Nat.add (Nat.add (Nat.add (Nat.mul (AW i) 4) (Nat.mul (BW i) 3)) 8) (Nat.add (Nat.mul 8 a) (Nat.mul 8 b))

theorem pot_box (a b : ℕ) (s : Fin 15) (i : Fin 12) :
    pot ((a : ℤ) - 4, (b : ℤ) - 3, s) i = (PtN i.val a b s.val : ℤ) - NtN i.val a b := by
  simp only [pot, PtN, NtN, A_W, B_W, C_W, Nat.add_eq, Nat.mul_eq]
  push_cast
  ring

/-- F at the box point (a, b, s), in natural numbers. -/
noncomputable def FN (a b s : ℕ) : ℕ := maxR 12 fun i => Nat.sub (PtN i a b s) (NtN i a b)

theorem F_FN (a b : ℕ) (s : Fin 15) : F ((a : ℤ) - 4, (b : ℤ) - 3, s) = (FN a b s.val : ℤ) := by
  have h0 := F_nonneg ((a : ℤ) - 4, (b : ℤ) - 3, s)
  simp only [FN, Nat.sub_eq]
  apply le_antisymm
  · obtain ⟨k, hk⟩ := F_attained ((a : ℤ) - 4, (b : ℤ) - 3, s)
    have h1 := pot_box a b s k
    have h2 := le_maxR 12 (fun i => PtN i a b s.val - NtN i a b) k.val k.isLt
    omega
  · have h3 : (maxR 12 fun i => PtN i a b s.val - NtN i a b) ≤
        (F ((a : ℤ) - 4, (b : ℤ) - 3, s)).toNat := by
      apply maxR_le
      intro k hk
      have h1 : pot ((a : ℤ) - 4, (b : ℤ) - 3, s) ⟨k, hk⟩ = (PtN k a b s.val : ℤ) - NtN k a b :=
        pot_box a b s ⟨k, hk⟩
      have h2 := le_F ((a : ℤ) - 4, (b : ℤ) - 3, s) ⟨k, hk⟩
      omega
    omega

/-- The number of box points with FN = f. -/
noncomputable def cntB (f : ℕ) : ℕ :=
  sumR 9 fun a => sumR 7 fun b => sumR 15 fun s => cond (Nat.beq (FN a b s) f) 1 0

/-- The small sphere f agrees with b. -/
noncomputable def smallR (f : ℕ) : Bool := Nat.beq (cntB f) (b f)

/-! The small spheres 7 .. 11, checked by the kernel in pieces of consecutive levels. -/

def smallK0 : PLift (allI 7 5 smallR = true) :=
  ⟨by decide +kernel⟩

theorem small_eq (n : ℕ) (h1 : 7 ≤ n) (h2 : n < 12) : cntB n = b n := by
  have h : smallR n = true := by
    exact allI_get _ _ _ smallK0.down n (by omega) (by omega)
  simpa only [smallR, Nat.beq_eq] using h

/-- The box points by natural-number coordinates. -/
def ib (q : ℕ × ℕ × Fin 15) : V := ((q.1 : ℤ) - 4, (q.2.1 : ℤ) - 3, q.2.2)

theorem ib_inj : Function.Injective ib := by
  rintro ⟨a, b, s⟩ ⟨a', b', s'⟩ h
  simp only [ib, Prod.mk.injEq] at h
  obtain ⟨h1, h2, rfl⟩ := h
  have e1 : a = a' := by omega
  have e2 : b = b' := by omega
  rw [e1, e2]

theorem cnt_small (f : ℕ) (hf : f ≤ 11) : cnt f = cntB f := by
  have hs : {v : V | F v = (f : ℤ)} = ↑(((Finset.range 9 ×ˢ (Finset.range 7 ×ˢ Finset.univ)).filter
      (fun q : ℕ × ℕ × Fin 15 => FN q.1 q.2.1 q.2.2.val = f)).image ib) := by
    ext ⟨x, y, s⟩
    simp only [Set.mem_ofPred_eq, Finset.coe_image, Finset.coe_filter, Set.mem_image, Finset.mem_product,
      Finset.mem_range, Finset.mem_univ, and_true, Prod.exists]
    constructor
    · intro h
      obtain ⟨hx1, hx2, hy1, hy2⟩ := small_box x y s (by omega)
      refine ⟨(x + 4).toNat, (y + 3).toNat, s, ⟨⟨by omega, by omega⟩, ?_⟩, ?_⟩
      · have e := F_FN (x + 4).toNat (y + 3).toNat s
        rw [show (((x + 4).toNat : ℕ) : ℤ) - 4 = x by omega,
          show (((y + 3).toNat : ℕ) : ℤ) - 3 = y by omega, h] at e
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
  rw [sumR_eq, ← Fin.sum_univ_eq_sum_range (fun s => cond (Nat.beq (FN a b s) f) 1 0) 15]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  dsimp only
  cases h : Nat.beq (FN a b s.val) f
  · rw [if_neg (Nat.ne_of_beq_eq_false h)]
    rfl
  · rw [if_pos (Nat.eq_of_beq_eq_true h)]
    rfl

/-! ## The coordination sequence

`a n` counts the level set F = n from n = 7 on (`a_eq_cnt`, from `a_eq_F`), and `small_vals`
lists the terms below 7. The terms from 7 to 11 are counted in the box, those from 12 on
are S(n), and all agree with the closed form b (`a_eq_b`). The step from n to n + 140, the closed form
per residue (`a_closed`), the controls, the recurrence and the g.f. follow, their base cases checked by
the kernel on b. -/

theorem a_eq_cnt (n : ℕ) (hn : 7 ≤ n) : a n = cnt n := by
  rw [a_eq_F n hn, cnt]
  congr 1
  ext v
  simp only [Set.mem_ofPred_eq]
  have := F_nonneg v
  omega

theorem a_eq_S (n : ℕ) (hn : 12 ≤ n) : (a n : ℤ) = S n := by
  rw [a_eq_cnt n (by omega)]
  exact cnt_eq_S n (by exact_mod_cast hn)

def smallR0K : PLift ((List.range 7).map b = [1, 6, 11, 15, 22, 28, 33]) :=
  ⟨by decide +kernel⟩

theorem a_lt_R0 (n : ℕ) (hn : n < 7) : a n = b n := by
  have h : (List.range 7).map a = (List.range 7).map b := by
    rw [small_vals]
    exact smallR0K.down.symm
  exact List.map_inj_left.1 h n (List.mem_range.2 hn)

/-- The coordination sequence in closed form. -/
theorem a_eq_b (n : ℕ) : a n = b n := by
  rcases (show n < 7 ∨ (7 ≤ n ∧ n < 12) ∨ 12 ≤ n by omega) with h | ⟨h1, h2⟩ | h
  · exact a_lt_R0 n h
  · rw [a_eq_cnt n h1, cnt_small _ (by omega)]
    exact small_eq n h1 h2
  · have h1 := a_eq_S n h
    rw [S_eq_b n h] at h1
    exact_mod_cast h1

/-- The step a(n + 140) = a(n) + dv (n - 7) for n ≥ 7. -/
theorem a_step (n : ℕ) (hn : 7 ≤ n) : a (n + 140) = a n + dv (n - 7) := by
  rw [a_eq_b, a_eq_b]
  exact b_step n hn

/-! The steps and the values on one period, by the kernel in pieces of 8 residues, and the closed form
per residue on each piece. -/

def closedK0 : PLift (dv 0 = 794 ∧ tblV 0 = 39 ∧ dv 1 = 766 ∧ tblV 1 = 44 ∧ dv 2 = 794 ∧ tblV 2 = 52 ∧ dv 3 = 766 ∧ tblV 3 = 56 ∧ dv 4 = 794 ∧ tblV 4 = 61 ∧ dv 5 = 766 ∧ tblV 5 = 64 ∧ dv 6 = 794 ∧ tblV 6 = 74 ∧ dv 7 = 766 ∧ tblV 7 = 78) :=
  ⟨by decide +kernel⟩

def closedK1 : PLift (dv 8 = 794 ∧ tblV 8 = 83 ∧ dv 9 = 766 ∧ tblV 9 = 88 ∧ dv 10 = 794 ∧ tblV 10 = 98 ∧ dv 11 = 766 ∧ tblV 11 = 100 ∧ dv 12 = 794 ∧ tblV 12 = 105 ∧ dv 13 = 766 ∧ tblV 13 = 110 ∧ dv 14 = 794 ∧ tblV 14 = 120 ∧ dv 15 = 766 ∧ tblV 15 = 120) :=
  ⟨by decide +kernel⟩

def closedK2 : PLift (dv 16 = 794 ∧ tblV 16 = 129 ∧ dv 17 = 766 ∧ tblV 17 = 132 ∧ dv 18 = 794 ∧ tblV 18 = 142 ∧ dv 19 = 766 ∧ tblV 19 = 142 ∧ dv 20 = 794 ∧ tblV 20 = 153 ∧ dv 21 = 766 ∧ tblV 21 = 154 ∧ dv 22 = 794 ∧ tblV 22 = 164 ∧ dv 23 = 766 ∧ tblV 23 = 166) :=
  ⟨by decide +kernel⟩

def closedK3 : PLift (dv 24 = 794 ∧ tblV 24 = 175 ∧ dv 25 = 766 ∧ tblV 25 = 174 ∧ dv 26 = 794 ∧ tblV 26 = 186 ∧ dv 27 = 766 ∧ tblV 27 = 188 ∧ dv 28 = 794 ∧ tblV 28 = 197 ∧ dv 29 = 766 ∧ tblV 29 = 196 ∧ dv 30 = 794 ∧ tblV 30 = 212 ∧ dv 31 = 766 ∧ tblV 31 = 210) :=
  ⟨by decide +kernel⟩

def closedK4 : PLift (dv 32 = 794 ∧ tblV 32 = 219 ∧ dv 33 = 766 ∧ tblV 33 = 218 ∧ dv 34 = 794 ∧ tblV 34 = 234 ∧ dv 35 = 766 ∧ tblV 35 = 230 ∧ dv 36 = 794 ∧ tblV 36 = 241 ∧ dv 37 = 766 ∧ tblV 37 = 242 ∧ dv 38 = 794 ∧ tblV 38 = 256 ∧ dv 39 = 766 ∧ tblV 39 = 252) :=
  ⟨by decide +kernel⟩

def closedK5 : PLift (dv 40 = 794 ∧ tblV 40 = 265 ∧ dv 41 = 766 ∧ tblV 41 = 264 ∧ dv 42 = 794 ∧ tblV 42 = 278 ∧ dv 43 = 766 ∧ tblV 43 = 274 ∧ dv 44 = 794 ∧ tblV 44 = 289 ∧ dv 45 = 766 ∧ tblV 45 = 284 ∧ dv 46 = 794 ∧ tblV 46 = 300 ∧ dv 47 = 766 ∧ tblV 47 = 296) :=
  ⟨by decide +kernel⟩

def closedK6 : PLift (dv 48 = 794 ∧ tblV 48 = 311 ∧ dv 49 = 766 ∧ tblV 49 = 306 ∧ dv 50 = 794 ∧ tblV 50 = 324 ∧ dv 51 = 766 ∧ tblV 51 = 320 ∧ dv 52 = 794 ∧ tblV 52 = 333 ∧ dv 53 = 766 ∧ tblV 53 = 328 ∧ dv 54 = 794 ∧ tblV 54 = 346 ∧ dv 55 = 766 ∧ tblV 55 = 340) :=
  ⟨by decide +kernel⟩

def closedK7 : PLift (dv 56 = 794 ∧ tblV 56 = 355 ∧ dv 57 = 766 ∧ tblV 57 = 350 ∧ dv 58 = 794 ∧ tblV 58 = 370 ∧ dv 59 = 766 ∧ tblV 59 = 362 ∧ dv 60 = 794 ∧ tblV 60 = 379 ∧ dv 61 = 766 ∧ tblV 61 = 372 ∧ dv 62 = 794 ∧ tblV 62 = 392 ∧ dv 63 = 766 ∧ tblV 63 = 384) :=
  ⟨by decide +kernel⟩

def closedK8 : PLift (dv 64 = 794 ∧ tblV 64 = 401 ∧ dv 65 = 766 ∧ tblV 65 = 394 ∧ dv 66 = 794 ∧ tblV 66 = 414 ∧ dv 67 = 766 ∧ tblV 67 = 406 ∧ dv 68 = 794 ∧ tblV 68 = 423 ∧ dv 69 = 766 ∧ tblV 69 = 416 ∧ dv 70 = 794 ∧ tblV 70 = 438 ∧ dv 71 = 766 ∧ tblV 71 = 428) :=
  ⟨by decide +kernel⟩

def closedK9 : PLift (dv 72 = 794 ∧ tblV 72 = 447 ∧ dv 73 = 766 ∧ tblV 73 = 438 ∧ dv 74 = 794 ∧ tblV 74 = 460 ∧ dv 75 = 766 ∧ tblV 75 = 448 ∧ dv 76 = 794 ∧ tblV 76 = 469 ∧ dv 77 = 766 ∧ tblV 77 = 460 ∧ dv 78 = 794 ∧ tblV 78 = 482 ∧ dv 79 = 766 ∧ tblV 79 = 472) :=
  ⟨by decide +kernel⟩

def closedK10 : PLift (dv 80 = 794 ∧ tblV 80 = 493 ∧ dv 81 = 766 ∧ tblV 81 = 482 ∧ dv 82 = 794 ∧ tblV 82 = 504 ∧ dv 83 = 766 ∧ tblV 83 = 494 ∧ dv 84 = 794 ∧ tblV 84 = 515 ∧ dv 85 = 766 ∧ tblV 85 = 502 ∧ dv 86 = 794 ∧ tblV 86 = 528 ∧ dv 87 = 766 ∧ tblV 87 = 516) :=
  ⟨by decide +kernel⟩

def closedK11 : PLift (dv 88 = 794 ∧ tblV 88 = 537 ∧ dv 89 = 766 ∧ tblV 89 = 524 ∧ dv 90 = 794 ∧ tblV 90 = 552 ∧ dv 91 = 766 ∧ tblV 91 = 538 ∧ dv 92 = 794 ∧ tblV 92 = 559 ∧ dv 93 = 766 ∧ tblV 93 = 548 ∧ dv 94 = 794 ∧ tblV 94 = 574 ∧ dv 95 = 766 ∧ tblV 95 = 558) :=
  ⟨by decide +kernel⟩

def closedK12 : PLift (dv 96 = 794 ∧ tblV 96 = 581 ∧ dv 97 = 766 ∧ tblV 97 = 570 ∧ dv 98 = 794 ∧ tblV 98 = 596 ∧ dv 99 = 766 ∧ tblV 99 = 580 ∧ dv 100 = 794 ∧ tblV 100 = 607 ∧ dv 101 = 766 ∧ tblV 101 = 592 ∧ dv 102 = 794 ∧ tblV 102 = 618 ∧ dv 103 = 766 ∧ tblV 103 = 602) :=
  ⟨by decide +kernel⟩

def closedK13 : PLift (dv 104 = 794 ∧ tblV 104 = 629 ∧ dv 105 = 766 ∧ tblV 105 = 612 ∧ dv 106 = 794 ∧ tblV 106 = 640 ∧ dv 107 = 766 ∧ tblV 107 = 626 ∧ dv 108 = 794 ∧ tblV 108 = 651 ∧ dv 109 = 766 ∧ tblV 109 = 634 ∧ dv 110 = 794 ∧ tblV 110 = 664 ∧ dv 111 = 766 ∧ tblV 111 = 648) :=
  ⟨by decide +kernel⟩

def closedK14 : PLift (dv 112 = 794 ∧ tblV 112 = 673 ∧ dv 113 = 766 ∧ tblV 113 = 656 ∧ dv 114 = 794 ∧ tblV 114 = 688 ∧ dv 115 = 766 ∧ tblV 115 = 668 ∧ dv 116 = 794 ∧ tblV 116 = 695 ∧ dv 117 = 766 ∧ tblV 117 = 678 ∧ dv 118 = 794 ∧ tblV 118 = 710 ∧ dv 119 = 766 ∧ tblV 119 = 690) :=
  ⟨by decide +kernel⟩

def closedK15 : PLift (dv 120 = 794 ∧ tblV 120 = 719 ∧ dv 121 = 766 ∧ tblV 121 = 702 ∧ dv 122 = 794 ∧ tblV 122 = 732 ∧ dv 123 = 766 ∧ tblV 123 = 712 ∧ dv 124 = 794 ∧ tblV 124 = 741 ∧ dv 125 = 766 ∧ tblV 125 = 722 ∧ dv 126 = 794 ∧ tblV 126 = 754 ∧ dv 127 = 766 ∧ tblV 127 = 734) :=
  ⟨by decide +kernel⟩

def closedK16 : PLift (dv 128 = 794 ∧ tblV 128 = 765 ∧ dv 129 = 766 ∧ tblV 129 = 744 ∧ dv 130 = 794 ∧ tblV 130 = 778 ∧ dv 131 = 766 ∧ tblV 131 = 756 ∧ dv 132 = 794 ∧ tblV 132 = 787 ∧ dv 133 = 766 ∧ tblV 133 = 766 ∧ dv 134 = 794 ∧ tblV 134 = 800 ∧ dv 135 = 766 ∧ tblV 135 = 778) :=
  ⟨by decide +kernel⟩

def closedK17 : PLift (dv 136 = 794 ∧ tblV 136 = 809 ∧ dv 137 = 766 ∧ tblV 137 = 788 ∧ dv 138 = 794 ∧ tblV 138 = 822 ∧ dv 139 = 766 ∧ tblV 139 = 800) :=
  ⟨by decide +kernel⟩

theorem a_closed0 (k : ℕ) :
    a (140 * k + 7) = 794 * k + 39 ∧
    a (140 * k + 8) = 766 * k + 44 ∧
    a (140 * k + 9) = 794 * k + 52 ∧
    a (140 * k + 10) = 766 * k + 56 ∧
    a (140 * k + 11) = 794 * k + 61 ∧
    a (140 * k + 12) = 766 * k + 64 ∧
    a (140 * k + 13) = 794 * k + 74 ∧
    a (140 * k + 14) = 766 * k + 78 := by
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15⟩ := closedK0.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 140 * k + 7 = 140 * k + (7 + 0) from rfl, b_res k 0 (by decide), c0, c1]
  · rw [show 140 * k + 8 = 140 * k + (7 + 1) from rfl, b_res k 1 (by decide), c2, c3]
  · rw [show 140 * k + 9 = 140 * k + (7 + 2) from rfl, b_res k 2 (by decide), c4, c5]
  · rw [show 140 * k + 10 = 140 * k + (7 + 3) from rfl, b_res k 3 (by decide), c6, c7]
  · rw [show 140 * k + 11 = 140 * k + (7 + 4) from rfl, b_res k 4 (by decide), c8, c9]
  · rw [show 140 * k + 12 = 140 * k + (7 + 5) from rfl, b_res k 5 (by decide), c10, c11]
  · rw [show 140 * k + 13 = 140 * k + (7 + 6) from rfl, b_res k 6 (by decide), c12, c13]
  · rw [show 140 * k + 14 = 140 * k + (7 + 7) from rfl, b_res k 7 (by decide), c14, c15]

theorem a_closed1 (k : ℕ) :
    a (140 * k + 15) = 794 * k + 83 ∧
    a (140 * k + 16) = 766 * k + 88 ∧
    a (140 * k + 17) = 794 * k + 98 ∧
    a (140 * k + 18) = 766 * k + 100 ∧
    a (140 * k + 19) = 794 * k + 105 ∧
    a (140 * k + 20) = 766 * k + 110 ∧
    a (140 * k + 21) = 794 * k + 120 ∧
    a (140 * k + 22) = 766 * k + 120 := by
  obtain ⟨c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30, c31⟩ := closedK1.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 140 * k + 15 = 140 * k + (7 + 8) from rfl, b_res k 8 (by decide), c16, c17]
  · rw [show 140 * k + 16 = 140 * k + (7 + 9) from rfl, b_res k 9 (by decide), c18, c19]
  · rw [show 140 * k + 17 = 140 * k + (7 + 10) from rfl, b_res k 10 (by decide), c20, c21]
  · rw [show 140 * k + 18 = 140 * k + (7 + 11) from rfl, b_res k 11 (by decide), c22, c23]
  · rw [show 140 * k + 19 = 140 * k + (7 + 12) from rfl, b_res k 12 (by decide), c24, c25]
  · rw [show 140 * k + 20 = 140 * k + (7 + 13) from rfl, b_res k 13 (by decide), c26, c27]
  · rw [show 140 * k + 21 = 140 * k + (7 + 14) from rfl, b_res k 14 (by decide), c28, c29]
  · rw [show 140 * k + 22 = 140 * k + (7 + 15) from rfl, b_res k 15 (by decide), c30, c31]

theorem a_closed2 (k : ℕ) :
    a (140 * k + 23) = 794 * k + 129 ∧
    a (140 * k + 24) = 766 * k + 132 ∧
    a (140 * k + 25) = 794 * k + 142 ∧
    a (140 * k + 26) = 766 * k + 142 ∧
    a (140 * k + 27) = 794 * k + 153 ∧
    a (140 * k + 28) = 766 * k + 154 ∧
    a (140 * k + 29) = 794 * k + 164 ∧
    a (140 * k + 30) = 766 * k + 166 := by
  obtain ⟨c32, c33, c34, c35, c36, c37, c38, c39, c40, c41, c42, c43, c44, c45, c46, c47⟩ := closedK2.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 140 * k + 23 = 140 * k + (7 + 16) from rfl, b_res k 16 (by decide), c32, c33]
  · rw [show 140 * k + 24 = 140 * k + (7 + 17) from rfl, b_res k 17 (by decide), c34, c35]
  · rw [show 140 * k + 25 = 140 * k + (7 + 18) from rfl, b_res k 18 (by decide), c36, c37]
  · rw [show 140 * k + 26 = 140 * k + (7 + 19) from rfl, b_res k 19 (by decide), c38, c39]
  · rw [show 140 * k + 27 = 140 * k + (7 + 20) from rfl, b_res k 20 (by decide), c40, c41]
  · rw [show 140 * k + 28 = 140 * k + (7 + 21) from rfl, b_res k 21 (by decide), c42, c43]
  · rw [show 140 * k + 29 = 140 * k + (7 + 22) from rfl, b_res k 22 (by decide), c44, c45]
  · rw [show 140 * k + 30 = 140 * k + (7 + 23) from rfl, b_res k 23 (by decide), c46, c47]

theorem a_closed3 (k : ℕ) :
    a (140 * k + 31) = 794 * k + 175 ∧
    a (140 * k + 32) = 766 * k + 174 ∧
    a (140 * k + 33) = 794 * k + 186 ∧
    a (140 * k + 34) = 766 * k + 188 ∧
    a (140 * k + 35) = 794 * k + 197 ∧
    a (140 * k + 36) = 766 * k + 196 ∧
    a (140 * k + 37) = 794 * k + 212 ∧
    a (140 * k + 38) = 766 * k + 210 := by
  obtain ⟨c48, c49, c50, c51, c52, c53, c54, c55, c56, c57, c58, c59, c60, c61, c62, c63⟩ := closedK3.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 140 * k + 31 = 140 * k + (7 + 24) from rfl, b_res k 24 (by decide), c48, c49]
  · rw [show 140 * k + 32 = 140 * k + (7 + 25) from rfl, b_res k 25 (by decide), c50, c51]
  · rw [show 140 * k + 33 = 140 * k + (7 + 26) from rfl, b_res k 26 (by decide), c52, c53]
  · rw [show 140 * k + 34 = 140 * k + (7 + 27) from rfl, b_res k 27 (by decide), c54, c55]
  · rw [show 140 * k + 35 = 140 * k + (7 + 28) from rfl, b_res k 28 (by decide), c56, c57]
  · rw [show 140 * k + 36 = 140 * k + (7 + 29) from rfl, b_res k 29 (by decide), c58, c59]
  · rw [show 140 * k + 37 = 140 * k + (7 + 30) from rfl, b_res k 30 (by decide), c60, c61]
  · rw [show 140 * k + 38 = 140 * k + (7 + 31) from rfl, b_res k 31 (by decide), c62, c63]

theorem a_closed4 (k : ℕ) :
    a (140 * k + 39) = 794 * k + 219 ∧
    a (140 * k + 40) = 766 * k + 218 ∧
    a (140 * k + 41) = 794 * k + 234 ∧
    a (140 * k + 42) = 766 * k + 230 ∧
    a (140 * k + 43) = 794 * k + 241 ∧
    a (140 * k + 44) = 766 * k + 242 ∧
    a (140 * k + 45) = 794 * k + 256 ∧
    a (140 * k + 46) = 766 * k + 252 := by
  obtain ⟨c64, c65, c66, c67, c68, c69, c70, c71, c72, c73, c74, c75, c76, c77, c78, c79⟩ := closedK4.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 140 * k + 39 = 140 * k + (7 + 32) from rfl, b_res k 32 (by decide), c64, c65]
  · rw [show 140 * k + 40 = 140 * k + (7 + 33) from rfl, b_res k 33 (by decide), c66, c67]
  · rw [show 140 * k + 41 = 140 * k + (7 + 34) from rfl, b_res k 34 (by decide), c68, c69]
  · rw [show 140 * k + 42 = 140 * k + (7 + 35) from rfl, b_res k 35 (by decide), c70, c71]
  · rw [show 140 * k + 43 = 140 * k + (7 + 36) from rfl, b_res k 36 (by decide), c72, c73]
  · rw [show 140 * k + 44 = 140 * k + (7 + 37) from rfl, b_res k 37 (by decide), c74, c75]
  · rw [show 140 * k + 45 = 140 * k + (7 + 38) from rfl, b_res k 38 (by decide), c76, c77]
  · rw [show 140 * k + 46 = 140 * k + (7 + 39) from rfl, b_res k 39 (by decide), c78, c79]

theorem a_closed5 (k : ℕ) :
    a (140 * k + 47) = 794 * k + 265 ∧
    a (140 * k + 48) = 766 * k + 264 ∧
    a (140 * k + 49) = 794 * k + 278 ∧
    a (140 * k + 50) = 766 * k + 274 ∧
    a (140 * k + 51) = 794 * k + 289 ∧
    a (140 * k + 52) = 766 * k + 284 ∧
    a (140 * k + 53) = 794 * k + 300 ∧
    a (140 * k + 54) = 766 * k + 296 := by
  obtain ⟨c80, c81, c82, c83, c84, c85, c86, c87, c88, c89, c90, c91, c92, c93, c94, c95⟩ := closedK5.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 140 * k + 47 = 140 * k + (7 + 40) from rfl, b_res k 40 (by decide), c80, c81]
  · rw [show 140 * k + 48 = 140 * k + (7 + 41) from rfl, b_res k 41 (by decide), c82, c83]
  · rw [show 140 * k + 49 = 140 * k + (7 + 42) from rfl, b_res k 42 (by decide), c84, c85]
  · rw [show 140 * k + 50 = 140 * k + (7 + 43) from rfl, b_res k 43 (by decide), c86, c87]
  · rw [show 140 * k + 51 = 140 * k + (7 + 44) from rfl, b_res k 44 (by decide), c88, c89]
  · rw [show 140 * k + 52 = 140 * k + (7 + 45) from rfl, b_res k 45 (by decide), c90, c91]
  · rw [show 140 * k + 53 = 140 * k + (7 + 46) from rfl, b_res k 46 (by decide), c92, c93]
  · rw [show 140 * k + 54 = 140 * k + (7 + 47) from rfl, b_res k 47 (by decide), c94, c95]

theorem a_closed6 (k : ℕ) :
    a (140 * k + 55) = 794 * k + 311 ∧
    a (140 * k + 56) = 766 * k + 306 ∧
    a (140 * k + 57) = 794 * k + 324 ∧
    a (140 * k + 58) = 766 * k + 320 ∧
    a (140 * k + 59) = 794 * k + 333 ∧
    a (140 * k + 60) = 766 * k + 328 ∧
    a (140 * k + 61) = 794 * k + 346 ∧
    a (140 * k + 62) = 766 * k + 340 := by
  obtain ⟨c96, c97, c98, c99, c100, c101, c102, c103, c104, c105, c106, c107, c108, c109, c110, c111⟩ := closedK6.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 140 * k + 55 = 140 * k + (7 + 48) from rfl, b_res k 48 (by decide), c96, c97]
  · rw [show 140 * k + 56 = 140 * k + (7 + 49) from rfl, b_res k 49 (by decide), c98, c99]
  · rw [show 140 * k + 57 = 140 * k + (7 + 50) from rfl, b_res k 50 (by decide), c100, c101]
  · rw [show 140 * k + 58 = 140 * k + (7 + 51) from rfl, b_res k 51 (by decide), c102, c103]
  · rw [show 140 * k + 59 = 140 * k + (7 + 52) from rfl, b_res k 52 (by decide), c104, c105]
  · rw [show 140 * k + 60 = 140 * k + (7 + 53) from rfl, b_res k 53 (by decide), c106, c107]
  · rw [show 140 * k + 61 = 140 * k + (7 + 54) from rfl, b_res k 54 (by decide), c108, c109]
  · rw [show 140 * k + 62 = 140 * k + (7 + 55) from rfl, b_res k 55 (by decide), c110, c111]

theorem a_closed7 (k : ℕ) :
    a (140 * k + 63) = 794 * k + 355 ∧
    a (140 * k + 64) = 766 * k + 350 ∧
    a (140 * k + 65) = 794 * k + 370 ∧
    a (140 * k + 66) = 766 * k + 362 ∧
    a (140 * k + 67) = 794 * k + 379 ∧
    a (140 * k + 68) = 766 * k + 372 ∧
    a (140 * k + 69) = 794 * k + 392 ∧
    a (140 * k + 70) = 766 * k + 384 := by
  obtain ⟨c112, c113, c114, c115, c116, c117, c118, c119, c120, c121, c122, c123, c124, c125, c126, c127⟩ := closedK7.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 140 * k + 63 = 140 * k + (7 + 56) from rfl, b_res k 56 (by decide), c112, c113]
  · rw [show 140 * k + 64 = 140 * k + (7 + 57) from rfl, b_res k 57 (by decide), c114, c115]
  · rw [show 140 * k + 65 = 140 * k + (7 + 58) from rfl, b_res k 58 (by decide), c116, c117]
  · rw [show 140 * k + 66 = 140 * k + (7 + 59) from rfl, b_res k 59 (by decide), c118, c119]
  · rw [show 140 * k + 67 = 140 * k + (7 + 60) from rfl, b_res k 60 (by decide), c120, c121]
  · rw [show 140 * k + 68 = 140 * k + (7 + 61) from rfl, b_res k 61 (by decide), c122, c123]
  · rw [show 140 * k + 69 = 140 * k + (7 + 62) from rfl, b_res k 62 (by decide), c124, c125]
  · rw [show 140 * k + 70 = 140 * k + (7 + 63) from rfl, b_res k 63 (by decide), c126, c127]

theorem a_closed8 (k : ℕ) :
    a (140 * k + 71) = 794 * k + 401 ∧
    a (140 * k + 72) = 766 * k + 394 ∧
    a (140 * k + 73) = 794 * k + 414 ∧
    a (140 * k + 74) = 766 * k + 406 ∧
    a (140 * k + 75) = 794 * k + 423 ∧
    a (140 * k + 76) = 766 * k + 416 ∧
    a (140 * k + 77) = 794 * k + 438 ∧
    a (140 * k + 78) = 766 * k + 428 := by
  obtain ⟨c128, c129, c130, c131, c132, c133, c134, c135, c136, c137, c138, c139, c140, c141, c142, c143⟩ := closedK8.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 140 * k + 71 = 140 * k + (7 + 64) from rfl, b_res k 64 (by decide), c128, c129]
  · rw [show 140 * k + 72 = 140 * k + (7 + 65) from rfl, b_res k 65 (by decide), c130, c131]
  · rw [show 140 * k + 73 = 140 * k + (7 + 66) from rfl, b_res k 66 (by decide), c132, c133]
  · rw [show 140 * k + 74 = 140 * k + (7 + 67) from rfl, b_res k 67 (by decide), c134, c135]
  · rw [show 140 * k + 75 = 140 * k + (7 + 68) from rfl, b_res k 68 (by decide), c136, c137]
  · rw [show 140 * k + 76 = 140 * k + (7 + 69) from rfl, b_res k 69 (by decide), c138, c139]
  · rw [show 140 * k + 77 = 140 * k + (7 + 70) from rfl, b_res k 70 (by decide), c140, c141]
  · rw [show 140 * k + 78 = 140 * k + (7 + 71) from rfl, b_res k 71 (by decide), c142, c143]

theorem a_closed9 (k : ℕ) :
    a (140 * k + 79) = 794 * k + 447 ∧
    a (140 * k + 80) = 766 * k + 438 ∧
    a (140 * k + 81) = 794 * k + 460 ∧
    a (140 * k + 82) = 766 * k + 448 ∧
    a (140 * k + 83) = 794 * k + 469 ∧
    a (140 * k + 84) = 766 * k + 460 ∧
    a (140 * k + 85) = 794 * k + 482 ∧
    a (140 * k + 86) = 766 * k + 472 := by
  obtain ⟨c144, c145, c146, c147, c148, c149, c150, c151, c152, c153, c154, c155, c156, c157, c158, c159⟩ := closedK9.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 140 * k + 79 = 140 * k + (7 + 72) from rfl, b_res k 72 (by decide), c144, c145]
  · rw [show 140 * k + 80 = 140 * k + (7 + 73) from rfl, b_res k 73 (by decide), c146, c147]
  · rw [show 140 * k + 81 = 140 * k + (7 + 74) from rfl, b_res k 74 (by decide), c148, c149]
  · rw [show 140 * k + 82 = 140 * k + (7 + 75) from rfl, b_res k 75 (by decide), c150, c151]
  · rw [show 140 * k + 83 = 140 * k + (7 + 76) from rfl, b_res k 76 (by decide), c152, c153]
  · rw [show 140 * k + 84 = 140 * k + (7 + 77) from rfl, b_res k 77 (by decide), c154, c155]
  · rw [show 140 * k + 85 = 140 * k + (7 + 78) from rfl, b_res k 78 (by decide), c156, c157]
  · rw [show 140 * k + 86 = 140 * k + (7 + 79) from rfl, b_res k 79 (by decide), c158, c159]

theorem a_closed10 (k : ℕ) :
    a (140 * k + 87) = 794 * k + 493 ∧
    a (140 * k + 88) = 766 * k + 482 ∧
    a (140 * k + 89) = 794 * k + 504 ∧
    a (140 * k + 90) = 766 * k + 494 ∧
    a (140 * k + 91) = 794 * k + 515 ∧
    a (140 * k + 92) = 766 * k + 502 ∧
    a (140 * k + 93) = 794 * k + 528 ∧
    a (140 * k + 94) = 766 * k + 516 := by
  obtain ⟨c160, c161, c162, c163, c164, c165, c166, c167, c168, c169, c170, c171, c172, c173, c174, c175⟩ := closedK10.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 140 * k + 87 = 140 * k + (7 + 80) from rfl, b_res k 80 (by decide), c160, c161]
  · rw [show 140 * k + 88 = 140 * k + (7 + 81) from rfl, b_res k 81 (by decide), c162, c163]
  · rw [show 140 * k + 89 = 140 * k + (7 + 82) from rfl, b_res k 82 (by decide), c164, c165]
  · rw [show 140 * k + 90 = 140 * k + (7 + 83) from rfl, b_res k 83 (by decide), c166, c167]
  · rw [show 140 * k + 91 = 140 * k + (7 + 84) from rfl, b_res k 84 (by decide), c168, c169]
  · rw [show 140 * k + 92 = 140 * k + (7 + 85) from rfl, b_res k 85 (by decide), c170, c171]
  · rw [show 140 * k + 93 = 140 * k + (7 + 86) from rfl, b_res k 86 (by decide), c172, c173]
  · rw [show 140 * k + 94 = 140 * k + (7 + 87) from rfl, b_res k 87 (by decide), c174, c175]

theorem a_closed11 (k : ℕ) :
    a (140 * k + 95) = 794 * k + 537 ∧
    a (140 * k + 96) = 766 * k + 524 ∧
    a (140 * k + 97) = 794 * k + 552 ∧
    a (140 * k + 98) = 766 * k + 538 ∧
    a (140 * k + 99) = 794 * k + 559 ∧
    a (140 * k + 100) = 766 * k + 548 ∧
    a (140 * k + 101) = 794 * k + 574 ∧
    a (140 * k + 102) = 766 * k + 558 := by
  obtain ⟨c176, c177, c178, c179, c180, c181, c182, c183, c184, c185, c186, c187, c188, c189, c190, c191⟩ := closedK11.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 140 * k + 95 = 140 * k + (7 + 88) from rfl, b_res k 88 (by decide), c176, c177]
  · rw [show 140 * k + 96 = 140 * k + (7 + 89) from rfl, b_res k 89 (by decide), c178, c179]
  · rw [show 140 * k + 97 = 140 * k + (7 + 90) from rfl, b_res k 90 (by decide), c180, c181]
  · rw [show 140 * k + 98 = 140 * k + (7 + 91) from rfl, b_res k 91 (by decide), c182, c183]
  · rw [show 140 * k + 99 = 140 * k + (7 + 92) from rfl, b_res k 92 (by decide), c184, c185]
  · rw [show 140 * k + 100 = 140 * k + (7 + 93) from rfl, b_res k 93 (by decide), c186, c187]
  · rw [show 140 * k + 101 = 140 * k + (7 + 94) from rfl, b_res k 94 (by decide), c188, c189]
  · rw [show 140 * k + 102 = 140 * k + (7 + 95) from rfl, b_res k 95 (by decide), c190, c191]

theorem a_closed12 (k : ℕ) :
    a (140 * k + 103) = 794 * k + 581 ∧
    a (140 * k + 104) = 766 * k + 570 ∧
    a (140 * k + 105) = 794 * k + 596 ∧
    a (140 * k + 106) = 766 * k + 580 ∧
    a (140 * k + 107) = 794 * k + 607 ∧
    a (140 * k + 108) = 766 * k + 592 ∧
    a (140 * k + 109) = 794 * k + 618 ∧
    a (140 * k + 110) = 766 * k + 602 := by
  obtain ⟨c192, c193, c194, c195, c196, c197, c198, c199, c200, c201, c202, c203, c204, c205, c206, c207⟩ := closedK12.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 140 * k + 103 = 140 * k + (7 + 96) from rfl, b_res k 96 (by decide), c192, c193]
  · rw [show 140 * k + 104 = 140 * k + (7 + 97) from rfl, b_res k 97 (by decide), c194, c195]
  · rw [show 140 * k + 105 = 140 * k + (7 + 98) from rfl, b_res k 98 (by decide), c196, c197]
  · rw [show 140 * k + 106 = 140 * k + (7 + 99) from rfl, b_res k 99 (by decide), c198, c199]
  · rw [show 140 * k + 107 = 140 * k + (7 + 100) from rfl, b_res k 100 (by decide), c200, c201]
  · rw [show 140 * k + 108 = 140 * k + (7 + 101) from rfl, b_res k 101 (by decide), c202, c203]
  · rw [show 140 * k + 109 = 140 * k + (7 + 102) from rfl, b_res k 102 (by decide), c204, c205]
  · rw [show 140 * k + 110 = 140 * k + (7 + 103) from rfl, b_res k 103 (by decide), c206, c207]

theorem a_closed13 (k : ℕ) :
    a (140 * k + 111) = 794 * k + 629 ∧
    a (140 * k + 112) = 766 * k + 612 ∧
    a (140 * k + 113) = 794 * k + 640 ∧
    a (140 * k + 114) = 766 * k + 626 ∧
    a (140 * k + 115) = 794 * k + 651 ∧
    a (140 * k + 116) = 766 * k + 634 ∧
    a (140 * k + 117) = 794 * k + 664 ∧
    a (140 * k + 118) = 766 * k + 648 := by
  obtain ⟨c208, c209, c210, c211, c212, c213, c214, c215, c216, c217, c218, c219, c220, c221, c222, c223⟩ := closedK13.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 140 * k + 111 = 140 * k + (7 + 104) from rfl, b_res k 104 (by decide), c208, c209]
  · rw [show 140 * k + 112 = 140 * k + (7 + 105) from rfl, b_res k 105 (by decide), c210, c211]
  · rw [show 140 * k + 113 = 140 * k + (7 + 106) from rfl, b_res k 106 (by decide), c212, c213]
  · rw [show 140 * k + 114 = 140 * k + (7 + 107) from rfl, b_res k 107 (by decide), c214, c215]
  · rw [show 140 * k + 115 = 140 * k + (7 + 108) from rfl, b_res k 108 (by decide), c216, c217]
  · rw [show 140 * k + 116 = 140 * k + (7 + 109) from rfl, b_res k 109 (by decide), c218, c219]
  · rw [show 140 * k + 117 = 140 * k + (7 + 110) from rfl, b_res k 110 (by decide), c220, c221]
  · rw [show 140 * k + 118 = 140 * k + (7 + 111) from rfl, b_res k 111 (by decide), c222, c223]

theorem a_closed14 (k : ℕ) :
    a (140 * k + 119) = 794 * k + 673 ∧
    a (140 * k + 120) = 766 * k + 656 ∧
    a (140 * k + 121) = 794 * k + 688 ∧
    a (140 * k + 122) = 766 * k + 668 ∧
    a (140 * k + 123) = 794 * k + 695 ∧
    a (140 * k + 124) = 766 * k + 678 ∧
    a (140 * k + 125) = 794 * k + 710 ∧
    a (140 * k + 126) = 766 * k + 690 := by
  obtain ⟨c224, c225, c226, c227, c228, c229, c230, c231, c232, c233, c234, c235, c236, c237, c238, c239⟩ := closedK14.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 140 * k + 119 = 140 * k + (7 + 112) from rfl, b_res k 112 (by decide), c224, c225]
  · rw [show 140 * k + 120 = 140 * k + (7 + 113) from rfl, b_res k 113 (by decide), c226, c227]
  · rw [show 140 * k + 121 = 140 * k + (7 + 114) from rfl, b_res k 114 (by decide), c228, c229]
  · rw [show 140 * k + 122 = 140 * k + (7 + 115) from rfl, b_res k 115 (by decide), c230, c231]
  · rw [show 140 * k + 123 = 140 * k + (7 + 116) from rfl, b_res k 116 (by decide), c232, c233]
  · rw [show 140 * k + 124 = 140 * k + (7 + 117) from rfl, b_res k 117 (by decide), c234, c235]
  · rw [show 140 * k + 125 = 140 * k + (7 + 118) from rfl, b_res k 118 (by decide), c236, c237]
  · rw [show 140 * k + 126 = 140 * k + (7 + 119) from rfl, b_res k 119 (by decide), c238, c239]

theorem a_closed15 (k : ℕ) :
    a (140 * k + 127) = 794 * k + 719 ∧
    a (140 * k + 128) = 766 * k + 702 ∧
    a (140 * k + 129) = 794 * k + 732 ∧
    a (140 * k + 130) = 766 * k + 712 ∧
    a (140 * k + 131) = 794 * k + 741 ∧
    a (140 * k + 132) = 766 * k + 722 ∧
    a (140 * k + 133) = 794 * k + 754 ∧
    a (140 * k + 134) = 766 * k + 734 := by
  obtain ⟨c240, c241, c242, c243, c244, c245, c246, c247, c248, c249, c250, c251, c252, c253, c254, c255⟩ := closedK15.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 140 * k + 127 = 140 * k + (7 + 120) from rfl, b_res k 120 (by decide), c240, c241]
  · rw [show 140 * k + 128 = 140 * k + (7 + 121) from rfl, b_res k 121 (by decide), c242, c243]
  · rw [show 140 * k + 129 = 140 * k + (7 + 122) from rfl, b_res k 122 (by decide), c244, c245]
  · rw [show 140 * k + 130 = 140 * k + (7 + 123) from rfl, b_res k 123 (by decide), c246, c247]
  · rw [show 140 * k + 131 = 140 * k + (7 + 124) from rfl, b_res k 124 (by decide), c248, c249]
  · rw [show 140 * k + 132 = 140 * k + (7 + 125) from rfl, b_res k 125 (by decide), c250, c251]
  · rw [show 140 * k + 133 = 140 * k + (7 + 126) from rfl, b_res k 126 (by decide), c252, c253]
  · rw [show 140 * k + 134 = 140 * k + (7 + 127) from rfl, b_res k 127 (by decide), c254, c255]

theorem a_closed16 (k : ℕ) :
    a (140 * k + 135) = 794 * k + 765 ∧
    a (140 * k + 136) = 766 * k + 744 ∧
    a (140 * k + 137) = 794 * k + 778 ∧
    a (140 * k + 138) = 766 * k + 756 ∧
    a (140 * k + 139) = 794 * k + 787 ∧
    a (140 * k + 140) = 766 * k + 766 ∧
    a (140 * k + 141) = 794 * k + 800 ∧
    a (140 * k + 142) = 766 * k + 778 := by
  obtain ⟨c256, c257, c258, c259, c260, c261, c262, c263, c264, c265, c266, c267, c268, c269, c270, c271⟩ := closedK16.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 140 * k + 135 = 140 * k + (7 + 128) from rfl, b_res k 128 (by decide), c256, c257]
  · rw [show 140 * k + 136 = 140 * k + (7 + 129) from rfl, b_res k 129 (by decide), c258, c259]
  · rw [show 140 * k + 137 = 140 * k + (7 + 130) from rfl, b_res k 130 (by decide), c260, c261]
  · rw [show 140 * k + 138 = 140 * k + (7 + 131) from rfl, b_res k 131 (by decide), c262, c263]
  · rw [show 140 * k + 139 = 140 * k + (7 + 132) from rfl, b_res k 132 (by decide), c264, c265]
  · rw [show 140 * k + 140 = 140 * k + (7 + 133) from rfl, b_res k 133 (by decide), c266, c267]
  · rw [show 140 * k + 141 = 140 * k + (7 + 134) from rfl, b_res k 134 (by decide), c268, c269]
  · rw [show 140 * k + 142 = 140 * k + (7 + 135) from rfl, b_res k 135 (by decide), c270, c271]

theorem a_closed17 (k : ℕ) :
    a (140 * k + 143) = 794 * k + 809 ∧
    a (140 * k + 144) = 766 * k + 788 ∧
    a (140 * k + 145) = 794 * k + 822 ∧
    a (140 * k + 146) = 766 * k + 800 := by
  obtain ⟨c272, c273, c274, c275, c276, c277, c278, c279⟩ := closedK17.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show 140 * k + 143 = 140 * k + (7 + 136) from rfl, b_res k 136 (by decide), c272, c273]
  · rw [show 140 * k + 144 = 140 * k + (7 + 137) from rfl, b_res k 137 (by decide), c274, c275]
  · rw [show 140 * k + 145 = 140 * k + (7 + 138) from rfl, b_res k 138 (by decide), c276, c277]
  · rw [show 140 * k + 146 = 140 * k + (7 + 139) from rfl, b_res k 139 (by decide), c278, c279]


def controlsK : PLift ((List.range 50).map b = [1, 6, 11, 15, 22, 28, 33, 39, 44, 52, 56, 61, 64, 74, 78, 83, 88, 98, 100, 105, 110, 120, 120, 129, 132, 142, 142, 153, 154, 164, 166, 175, 174, 186, 188, 197, 196, 212, 210, 219, 218, 234, 230, 241, 242, 256, 252, 265, 264, 278]) :=
  ⟨by decide +kernel⟩

/-- Controls: the entry's data a(0..49). -/
theorem controls : (List.range 50).map a =
    [1, 6, 11, 15, 22, 28, 33, 39, 44, 52, 56, 61, 64, 74, 78, 83, 88, 98, 100, 105, 110, 120, 120, 129, 132, 142, 142, 153, 154, 164, 166, 175, 174, 186, 188, 197, 196, 212, 210, 219, 218, 234, 230, 241, 242, 256, 252, 265, 264, 278] := by
  rw [show a = b from funext a_eq_b]
  exact controlsK.down

/-! The steps satisfy the recurrence, on one period of the residues (negative terms moved across). -/

def drec_baseK : PLift (∀ t : ℕ, t < 140 → dv (t + 16) + dv (t + 11) + dv (t + 5) + dv (t + 0) = dv (t + 12) + dv (t + 9) + dv (t + 7) + dv (t + 4)) :=
  ⟨by decide +kernel⟩

theorem drec_base : ∀ t : ℕ, t < 140 → dv (t + 16) + dv (t + 11) + dv (t + 5) + dv (t + 0) = dv (t + 12) + dv (t + 9) + dv (t + 7) + dv (t + 4) := drec_baseK.down

theorem drec (t : ℕ) : (dv (t + 16) : ℤ) = (dv (t + 12) : ℤ) - (dv (t + 11) : ℤ) + (dv (t + 9) : ℤ) + (dv (t + 7) : ℤ) - (dv (t + 5) : ℤ) + (dv (t + 4) : ℤ) - (dv (t + 0) : ℤ) := by
  have e : ∀ o : ℕ, dv (t + o) = dv (t % 140 + o) := fun o => by
    rw [dv, dv, Nat.mod_add_mod]
  rw [e 0, e 4, e 5, e 7, e 9, e 11, e 12, e 16]
  have h := congrArg (Nat.cast : ℕ → ℤ) (drec_base (t % 140) (Nat.mod_lt _ (by norm_num)))
  push_cast at h
  linarith

/-! The recurrence on its first 140 terms, by the kernel (negative terms moved across). -/

def recur_baseK : PLift (∀ q : ℕ, q < 140 → b (q + 23) + b (q + 18) + b (q + 12) + b (q + 7) = b (q + 19) + b (q + 16) + b (q + 14) + b (q + 11)) :=
  ⟨by decide +kernel⟩

theorem recur_base : ∀ q : ℕ, q < 140 → b (q + 23) + b (q + 18) + b (q + 12) + b (q + 7) = b (q + 19) + b (q + 16) + b (q + 14) + b (q + 11) := recur_baseK.down

theorem b_recur (q : ℕ) : (b (q + 23) : ℤ) = b (q + 19) - b (q + 18) + b (q + 16) + b (q + 14) - b (q + 12) + b (q + 11) - b (q + 7) := by
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    rcases (show q < 140 ∨ 140 ≤ q by omega) with hq | hq
    · have h := congrArg (Nat.cast : ℕ → ℤ) (recur_base q hq)
      push_cast at h
      linarith
    · obtain ⟨v, rfl⟩ : ∃ v, q = v + 140 := ⟨q - 140, by omega⟩
      have h0 : (b (v + 23) : ℤ) = b (v + 19) - b (v + 18) + b (v + 16) + b (v + 14) - b (v + 12) + b (v + 11) - b (v + 7) := ih (v + 0) (by omega)
      have hd := drec v
      have s7 : (b (v + 147) : ℤ) = b (v + 7) + dv (v + 0) := by
        have h := b_step (v + 7) (le_trans (by decide : 7 ≤ 7) (Nat.le_add_left _ v))
        rw [show v + 7 + 140 = v + 147 from Nat.add_assoc _ _ _,
          show v + 7 - 7 = v + 0 from Nat.add_sub_assoc (by decide : 7 ≤ 7) v] at h
        exact_mod_cast h
      have s11 : (b (v + 151) : ℤ) = b (v + 11) + dv (v + 4) := by
        have h := b_step (v + 11) (le_trans (by decide : 7 ≤ 11) (Nat.le_add_left _ v))
        rw [show v + 11 + 140 = v + 151 from Nat.add_assoc _ _ _,
          show v + 11 - 7 = v + 4 from Nat.add_sub_assoc (by decide : 7 ≤ 11) v] at h
        exact_mod_cast h
      have s12 : (b (v + 152) : ℤ) = b (v + 12) + dv (v + 5) := by
        have h := b_step (v + 12) (le_trans (by decide : 7 ≤ 12) (Nat.le_add_left _ v))
        rw [show v + 12 + 140 = v + 152 from Nat.add_assoc _ _ _,
          show v + 12 - 7 = v + 5 from Nat.add_sub_assoc (by decide : 7 ≤ 12) v] at h
        exact_mod_cast h
      have s14 : (b (v + 154) : ℤ) = b (v + 14) + dv (v + 7) := by
        have h := b_step (v + 14) (le_trans (by decide : 7 ≤ 14) (Nat.le_add_left _ v))
        rw [show v + 14 + 140 = v + 154 from Nat.add_assoc _ _ _,
          show v + 14 - 7 = v + 7 from Nat.add_sub_assoc (by decide : 7 ≤ 14) v] at h
        exact_mod_cast h
      have s16 : (b (v + 156) : ℤ) = b (v + 16) + dv (v + 9) := by
        have h := b_step (v + 16) (le_trans (by decide : 7 ≤ 16) (Nat.le_add_left _ v))
        rw [show v + 16 + 140 = v + 156 from Nat.add_assoc _ _ _,
          show v + 16 - 7 = v + 9 from Nat.add_sub_assoc (by decide : 7 ≤ 16) v] at h
        exact_mod_cast h
      have s18 : (b (v + 158) : ℤ) = b (v + 18) + dv (v + 11) := by
        have h := b_step (v + 18) (le_trans (by decide : 7 ≤ 18) (Nat.le_add_left _ v))
        rw [show v + 18 + 140 = v + 158 from Nat.add_assoc _ _ _,
          show v + 18 - 7 = v + 11 from Nat.add_sub_assoc (by decide : 7 ≤ 18) v] at h
        exact_mod_cast h
      have s19 : (b (v + 159) : ℤ) = b (v + 19) + dv (v + 12) := by
        have h := b_step (v + 19) (le_trans (by decide : 7 ≤ 19) (Nat.le_add_left _ v))
        rw [show v + 19 + 140 = v + 159 from Nat.add_assoc _ _ _,
          show v + 19 - 7 = v + 12 from Nat.add_sub_assoc (by decide : 7 ≤ 19) v] at h
        exact_mod_cast h
      have s23 : (b (v + 163) : ℤ) = b (v + 23) + dv (v + 16) := by
        have h := b_step (v + 23) (le_trans (by decide : 7 ≤ 23) (Nat.le_add_left _ v))
        rw [show v + 23 + 140 = v + 163 from Nat.add_assoc _ _ _,
          show v + 23 - 7 = v + 16 from Nat.add_sub_assoc (by decide : 7 ≤ 23) v] at h
        exact_mod_cast h
      show (b (v + 163) : ℤ) = b (v + 159) - b (v + 158) + b (v + 156) + b (v + 154) - b (v + 152) + b (v + 151) - b (v + 147)
      linear_combination s23 - (1) * s19 - (-1) * s18 - (1) * s16 - (1) * s14 - (-1) * s12 - (1) * s11 - (-1) * s7 + h0 + hd

/-- The recurrence. -/
theorem recur : ∀ n : ℕ, 22 < n → (a n : ℤ) = a (n - 4) - a (n - 5) + a (n - 7) + a (n - 9) - a (n - 11) + a (n - 12) - a (n - 16) := by
  intro n hn
  obtain ⟨q, rfl⟩ : ∃ q, n = q + 23 := ⟨n - 23, by omega⟩
  rw [show q + 23 - 4 = q + 19 from Nat.add_sub_assoc (by decide : 4 ≤ 23) q, show q + 23 - 5 = q + 18 from Nat.add_sub_assoc (by decide : 5 ≤ 23) q, show q + 23 - 7 = q + 16 from Nat.add_sub_assoc (by decide : 7 ≤ 23) q, show q + 23 - 9 = q + 14 from Nat.add_sub_assoc (by decide : 9 ≤ 23) q, show q + 23 - 11 = q + 12 from Nat.add_sub_assoc (by decide : 11 ≤ 23) q, show q + 23 - 12 = q + 11 from Nat.add_sub_assoc (by decide : 12 ≤ 23) q, show q + 23 - 16 = q + 7 from Nat.add_sub_assoc (by decide : 16 ≤ 23) q]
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

/-- The coefficients of A * DEN and NUM agree below 23, in natural numbers (negative terms moved
across). -/
def gfL (n : ℕ) : ℕ := Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (b n) (bk n 5)) (bk n 11)) (bk n 16)) (ind n 17)) (ind n 22)

def gfR (n : ℕ) : ℕ := Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (bk n 4) (bk n 7)) (bk n 9)) (bk n 12)) (ind n 0)) (Nat.mul 6 (ind n 1))) (Nat.mul 11 (ind n 2))) (Nat.mul 15 (ind n 3))) (Nat.mul 21 (ind n 4))) (Nat.mul 23 (ind n 5))) (Nat.mul 28 (ind n 6))) (Nat.mul 34 (ind n 7))) (Nat.mul 31 (ind n 8))) (Nat.mul 34 (ind n 9))) (Nat.mul 30 (ind n 10))) (Nat.mul 23 (ind n 11))) (Nat.mul 21 (ind n 12))) (Nat.mul 16 (ind n 13))) (Nat.mul 11 (ind n 14))) (Nat.mul 8 (ind n 15))) (ind n 16)

def gfK : PLift ((allR 23 fun n => Nat.beq (gfL n) (gfR n)) = true) :=
  ⟨by decide +kernel⟩

/-- The coefficient identity of the g.f. below 23, from the kernel check. -/
theorem gf_low (n : ℕ) (hn : n < 23) :
    1 * (b (n) : ℚ) - 1 * (if 4 ≤ n then (b (n - 4) : ℚ) else 0) + 1 * (if 5 ≤ n then (b (n - 5) : ℚ) else 0) - 1 * (if 7 ≤ n then (b (n - 7) : ℚ) else 0) - 1 * (if 9 ≤ n then (b (n - 9) : ℚ) else 0) + 1 * (if 11 ≤ n then (b (n - 11) : ℚ) else 0) - 1 * (if 12 ≤ n then (b (n - 12) : ℚ) else 0) + 1 * (if 16 ≤ n then (b (n - 16) : ℚ) else 0) =
      (if n = 0 then (1 : ℚ) else 0) * 1 + (if n = 1 then (1 : ℚ) else 0) * 6 + (if n = 2 then (1 : ℚ) else 0) * 11 + (if n = 3 then (1 : ℚ) else 0) * 15 + (if n = 4 then (1 : ℚ) else 0) * 21 + (if n = 5 then (1 : ℚ) else 0) * 23 + (if n = 6 then (1 : ℚ) else 0) * 28 + (if n = 7 then (1 : ℚ) else 0) * 34 + (if n = 8 then (1 : ℚ) else 0) * 31 + (if n = 9 then (1 : ℚ) else 0) * 34 + (if n = 10 then (1 : ℚ) else 0) * 30 + (if n = 11 then (1 : ℚ) else 0) * 23 + (if n = 12 then (1 : ℚ) else 0) * 21 + (if n = 13 then (1 : ℚ) else 0) * 16 + (if n = 14 then (1 : ℚ) else 0) * 11 + (if n = 15 then (1 : ℚ) else 0) * 8 + (if n = 16 then (1 : ℚ) else 0) * 1 - (if n = 17 then (1 : ℚ) else 0) * 1 - (if n = 22 then (1 : ℚ) else 0) * 1 := by
  have h := (allR_iff _ _).1 gfK.down n hn
  rw [Nat.beq_eq] at h
  have hq := congrArg (Nat.cast : ℕ → ℚ) h
  simp only [gfL, gfR, Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
    Nat.cast_zero, cast_bk, cast_ind] at hq
  linarith

/-- The coefficient identity of the g.f. from 23 on, from the recurrence. -/
theorem gf_high (q : ℕ) :
    1 * (b (q + 23) : ℚ) - 1 * (if 4 ≤ q + 23 then (b (q + 23 - 4) : ℚ) else 0) + 1 * (if 5 ≤ q + 23 then (b (q + 23 - 5) : ℚ) else 0) - 1 * (if 7 ≤ q + 23 then (b (q + 23 - 7) : ℚ) else 0) - 1 * (if 9 ≤ q + 23 then (b (q + 23 - 9) : ℚ) else 0) + 1 * (if 11 ≤ q + 23 then (b (q + 23 - 11) : ℚ) else 0) - 1 * (if 12 ≤ q + 23 then (b (q + 23 - 12) : ℚ) else 0) + 1 * (if 16 ≤ q + 23 then (b (q + 23 - 16) : ℚ) else 0) =
      (if q + 23 = 0 then (1 : ℚ) else 0) * 1 + (if q + 23 = 1 then (1 : ℚ) else 0) * 6 + (if q + 23 = 2 then (1 : ℚ) else 0) * 11 + (if q + 23 = 3 then (1 : ℚ) else 0) * 15 + (if q + 23 = 4 then (1 : ℚ) else 0) * 21 + (if q + 23 = 5 then (1 : ℚ) else 0) * 23 + (if q + 23 = 6 then (1 : ℚ) else 0) * 28 + (if q + 23 = 7 then (1 : ℚ) else 0) * 34 + (if q + 23 = 8 then (1 : ℚ) else 0) * 31 + (if q + 23 = 9 then (1 : ℚ) else 0) * 34 + (if q + 23 = 10 then (1 : ℚ) else 0) * 30 + (if q + 23 = 11 then (1 : ℚ) else 0) * 23 + (if q + 23 = 12 then (1 : ℚ) else 0) * 21 + (if q + 23 = 13 then (1 : ℚ) else 0) * 16 + (if q + 23 = 14 then (1 : ℚ) else 0) * 11 + (if q + 23 = 15 then (1 : ℚ) else 0) * 8 + (if q + 23 = 16 then (1 : ℚ) else 0) * 1 - (if q + 23 = 17 then (1 : ℚ) else 0) * 1 - (if q + 23 = 22 then (1 : ℚ) else 0) * 1 := by
  have h : (b (q + 23) : ℤ) = b (q + 19) - b (q + 18) + b (q + 16) + b (q + 14) - b (q + 12) + b (q + 11) - b (q + 7) := b_recur (q + 0)
  have hq := congrArg (fun z : ℤ => (z : ℚ)) h
  push_cast at hq
  simp only [show q + 23 - 4 = q + 19 from Nat.add_sub_assoc (by decide : 4 ≤ 23) q, show q + 23 - 5 = q + 18 from Nat.add_sub_assoc (by decide : 5 ≤ 23) q, show q + 23 - 7 = q + 16 from Nat.add_sub_assoc (by decide : 7 ≤ 23) q, show q + 23 - 9 = q + 14 from Nat.add_sub_assoc (by decide : 9 ≤ 23) q, show q + 23 - 11 = q + 12 from Nat.add_sub_assoc (by decide : 11 ≤ 23) q, show q + 23 - 12 = q + 11 from Nat.add_sub_assoc (by decide : 12 ≤ 23) q, show q + 23 - 16 = q + 7 from Nat.add_sub_assoc (by decide : 16 ≤ 23) q, show 4 ≤ q + 23 from le_trans (by decide : 4 ≤ 23) (Nat.le_add_left 23 q), show 5 ≤ q + 23 from le_trans (by decide : 5 ≤ 23) (Nat.le_add_left 23 q), show 7 ≤ q + 23 from le_trans (by decide : 7 ≤ 23) (Nat.le_add_left 23 q), show 9 ≤ q + 23 from le_trans (by decide : 9 ≤ 23) (Nat.le_add_left 23 q), show 11 ≤ q + 23 from le_trans (by decide : 11 ≤ 23) (Nat.le_add_left 23 q), show 12 ≤ q + 23 from le_trans (by decide : 12 ≤ 23) (Nat.le_add_left 23 q), show 16 ≤ q + 23 from le_trans (by decide : 16 ≤ 23) (Nat.le_add_left 23 q), show ¬ q + 23 = 0 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0 < 23) (Nat.le_add_left 23 q)), show ¬ q + 23 = 1 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 1 < 23) (Nat.le_add_left 23 q)), show ¬ q + 23 = 2 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 2 < 23) (Nat.le_add_left 23 q)), show ¬ q + 23 = 3 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 3 < 23) (Nat.le_add_left 23 q)), show ¬ q + 23 = 4 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 4 < 23) (Nat.le_add_left 23 q)), show ¬ q + 23 = 5 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 5 < 23) (Nat.le_add_left 23 q)), show ¬ q + 23 = 6 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 6 < 23) (Nat.le_add_left 23 q)), show ¬ q + 23 = 7 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 7 < 23) (Nat.le_add_left 23 q)), show ¬ q + 23 = 8 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 8 < 23) (Nat.le_add_left 23 q)), show ¬ q + 23 = 9 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 9 < 23) (Nat.le_add_left 23 q)), show ¬ q + 23 = 10 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 10 < 23) (Nat.le_add_left 23 q)), show ¬ q + 23 = 11 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 11 < 23) (Nat.le_add_left 23 q)), show ¬ q + 23 = 12 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 12 < 23) (Nat.le_add_left 23 q)), show ¬ q + 23 = 13 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 13 < 23) (Nat.le_add_left 23 q)), show ¬ q + 23 = 14 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 14 < 23) (Nat.le_add_left 23 q)), show ¬ q + 23 = 15 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 15 < 23) (Nat.le_add_left 23 q)), show ¬ q + 23 = 16 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 16 < 23) (Nat.le_add_left 23 q)), show ¬ q + 23 = 17 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 17 < 23) (Nat.le_add_left 23 q)), show ¬ q + 23 = 22 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 22 < 23) (Nat.le_add_left 23 q)), if_true, if_false]
  linear_combination (1) * hq

open PowerSeries in
/-- The denominator times A, as a sum of monomials. -/
theorem gf_den (A : ℚ⟦X⟧) : A * (X ^ 16 - X ^ 12 + X ^ 11 - X ^ 9 - X ^ 7 + X ^ 5 - X ^ 4 + 1) = C 1 * A - C 1 * (A * X ^ 4) + C 1 * (A * X ^ 5) - C 1 * (A * X ^ 7) - C 1 * (A * X ^ 9) + C 1 * (A * X ^ 11) - C 1 * (A * X ^ 12) + C 1 * (A * X ^ 16) := by
  simp only [map_one]
  ring

open PowerSeries in
/-- The numerator as a sum of monomials. -/
theorem gf_num : (-X ^ 22 - X ^ 17 + X ^ 16 + 8 * X ^ 15 + 11 * X ^ 14 + 16 * X ^ 13 + 21 * X ^ 12 + 23 * X ^ 11 + 30 * X ^ 10 + 34 * X ^ 9 + 31 * X ^ 8 + 34 * X ^ 7 + 28 * X ^ 6 + 23 * X ^ 5 + 21 * X ^ 4 + 15 * X ^ 3 + 11 * X ^ 2 + 6 * X + 1 : ℚ⟦X⟧) = X ^ 0 * C 1 + X ^ 1 * C 6 + X ^ 2 * C 11 + X ^ 3 * C 15 + X ^ 4 * C 21 + X ^ 5 * C 23 + X ^ 6 * C 28 + X ^ 7 * C 34 + X ^ 8 * C 31 + X ^ 9 * C 34 + X ^ 10 * C 30 + X ^ 11 * C 23 + X ^ 12 * C 21 + X ^ 13 * C 16 + X ^ 14 * C 11 + X ^ 15 * C 8 + X ^ 16 * C 1 - X ^ 17 * C 1 - X ^ 22 * C 1 := by
  simp only [map_ofNat, map_one]
  ring

open PowerSeries in
/-- The generating function. -/
theorem gf : PowerSeries.mk (fun n => (a n : ℚ)) * (X ^ 16 - X ^ 12 + X ^ 11 - X ^ 9 - X ^ 7 + X ^ 5 - X ^ 4 + 1) =
      -X ^ 22 - X ^ 17 + X ^ 16 + 8 * X ^ 15 + 11 * X ^ 14 + 16 * X ^ 13 + 21 * X ^ 12 + 23 * X ^ 11 + 30 * X ^ 10 + 34 * X ^ 9 + 31 * X ^ 8 + 34 * X ^ 7 + 28 * X ^ 6 + 23 * X ^ 5 + 21 * X ^ 4 + 15 * X ^ 3 + 11 * X ^ 2 + 6 * X + 1 := by
  set A : ℚ⟦X⟧ := PowerSeries.mk (fun n => (a n : ℚ)) with hA
  rw [gf_den A, gf_num]
  ext n
  have hc : ∀ k, coeff k A = (b k : ℚ) := fun k => by rw [hA, coeff_mk, a_eq_b]
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_C, coeff_X_pow, coeff_mul_X_pow', hc]
  rcases Nat.lt_or_ge n 23 with hn | hn
  · linarith [gf_low n hn]
  · obtain ⟨q, rfl⟩ : ∃ q, n = q + 23 := ⟨n - 23, by omega⟩
    linarith [gf_high q]

end Count

open PowerSeries in
/-- The generating function. -/
theorem gf : PowerSeries.mk (fun n => (a n : ℚ)) * (X ^ 16 - X ^ 12 + X ^ 11 - X ^ 9 - X ^ 7 + X ^ 5 - X ^ 4 + 1) =
      -X ^ 22 - X ^ 17 + X ^ 16 + 8 * X ^ 15 + 11 * X ^ 14 + 16 * X ^ 13 + 21 * X ^ 12 + 23 * X ^ 11 + 30 * X ^ 10 + 34 * X ^ 9 + 31 * X ^ 8 + 34 * X ^ 7 + 28 * X ^ 6 + 23 * X ^ 5 + 21 * X ^ 4 + 15 * X ^ 3 + 11 * X ^ 2 + 6 * X + 1 := Count.gf

/-- The recurrence. -/
theorem recur : ∀ n : ℕ, 22 < n → (a n : ℤ) = a (n - 4) - a (n - 5) + a (n - 7) + a (n - 9) - a (n - 11) + a (n - 12) - a (n - 16) := Count.recur

/-- Controls: the entry's data a(0..49). -/
theorem controls : (List.range 50).map a =
    [1, 6, 11, 15, 22, 28, 33, 39, 44, 52, 56, 61, 64, 74, 78, 83, 88, 98, 100, 105, 110, 120, 120, 129, 132, 142, 142, 153, 154, 164, 166, 175, 174, 186, 188, 197, 196, 212, 210, 219, 218, 234, 230, 241, 242, 256, 252, 265, 264, 278] := Count.controls

/-- The step a(n + 140) = a(n) + Count.dv (n - 7) for n ≥ 7. -/
theorem a_step (n : ℕ) (hn : 7 ≤ n) : a (n + 140) = a n + Count.dv (n - 7) := Count.a_step n hn

/-- The closed form for n ≥ 7 with n - 7 mod 140 in 0 .. 7. -/
theorem a_closed0 (k : ℕ) :
    a (140 * k + 7) = 794 * k + 39 ∧
    a (140 * k + 8) = 766 * k + 44 ∧
    a (140 * k + 9) = 794 * k + 52 ∧
    a (140 * k + 10) = 766 * k + 56 ∧
    a (140 * k + 11) = 794 * k + 61 ∧
    a (140 * k + 12) = 766 * k + 64 ∧
    a (140 * k + 13) = 794 * k + 74 ∧
    a (140 * k + 14) = 766 * k + 78 := Count.a_closed0 k

/-- The closed form for n ≥ 7 with n - 7 mod 140 in 8 .. 15. -/
theorem a_closed1 (k : ℕ) :
    a (140 * k + 15) = 794 * k + 83 ∧
    a (140 * k + 16) = 766 * k + 88 ∧
    a (140 * k + 17) = 794 * k + 98 ∧
    a (140 * k + 18) = 766 * k + 100 ∧
    a (140 * k + 19) = 794 * k + 105 ∧
    a (140 * k + 20) = 766 * k + 110 ∧
    a (140 * k + 21) = 794 * k + 120 ∧
    a (140 * k + 22) = 766 * k + 120 := Count.a_closed1 k

/-- The closed form for n ≥ 7 with n - 7 mod 140 in 16 .. 23. -/
theorem a_closed2 (k : ℕ) :
    a (140 * k + 23) = 794 * k + 129 ∧
    a (140 * k + 24) = 766 * k + 132 ∧
    a (140 * k + 25) = 794 * k + 142 ∧
    a (140 * k + 26) = 766 * k + 142 ∧
    a (140 * k + 27) = 794 * k + 153 ∧
    a (140 * k + 28) = 766 * k + 154 ∧
    a (140 * k + 29) = 794 * k + 164 ∧
    a (140 * k + 30) = 766 * k + 166 := Count.a_closed2 k

/-- The closed form for n ≥ 7 with n - 7 mod 140 in 24 .. 31. -/
theorem a_closed3 (k : ℕ) :
    a (140 * k + 31) = 794 * k + 175 ∧
    a (140 * k + 32) = 766 * k + 174 ∧
    a (140 * k + 33) = 794 * k + 186 ∧
    a (140 * k + 34) = 766 * k + 188 ∧
    a (140 * k + 35) = 794 * k + 197 ∧
    a (140 * k + 36) = 766 * k + 196 ∧
    a (140 * k + 37) = 794 * k + 212 ∧
    a (140 * k + 38) = 766 * k + 210 := Count.a_closed3 k

/-- The closed form for n ≥ 7 with n - 7 mod 140 in 32 .. 39. -/
theorem a_closed4 (k : ℕ) :
    a (140 * k + 39) = 794 * k + 219 ∧
    a (140 * k + 40) = 766 * k + 218 ∧
    a (140 * k + 41) = 794 * k + 234 ∧
    a (140 * k + 42) = 766 * k + 230 ∧
    a (140 * k + 43) = 794 * k + 241 ∧
    a (140 * k + 44) = 766 * k + 242 ∧
    a (140 * k + 45) = 794 * k + 256 ∧
    a (140 * k + 46) = 766 * k + 252 := Count.a_closed4 k

/-- The closed form for n ≥ 7 with n - 7 mod 140 in 40 .. 47. -/
theorem a_closed5 (k : ℕ) :
    a (140 * k + 47) = 794 * k + 265 ∧
    a (140 * k + 48) = 766 * k + 264 ∧
    a (140 * k + 49) = 794 * k + 278 ∧
    a (140 * k + 50) = 766 * k + 274 ∧
    a (140 * k + 51) = 794 * k + 289 ∧
    a (140 * k + 52) = 766 * k + 284 ∧
    a (140 * k + 53) = 794 * k + 300 ∧
    a (140 * k + 54) = 766 * k + 296 := Count.a_closed5 k

/-- The closed form for n ≥ 7 with n - 7 mod 140 in 48 .. 55. -/
theorem a_closed6 (k : ℕ) :
    a (140 * k + 55) = 794 * k + 311 ∧
    a (140 * k + 56) = 766 * k + 306 ∧
    a (140 * k + 57) = 794 * k + 324 ∧
    a (140 * k + 58) = 766 * k + 320 ∧
    a (140 * k + 59) = 794 * k + 333 ∧
    a (140 * k + 60) = 766 * k + 328 ∧
    a (140 * k + 61) = 794 * k + 346 ∧
    a (140 * k + 62) = 766 * k + 340 := Count.a_closed6 k

/-- The closed form for n ≥ 7 with n - 7 mod 140 in 56 .. 63. -/
theorem a_closed7 (k : ℕ) :
    a (140 * k + 63) = 794 * k + 355 ∧
    a (140 * k + 64) = 766 * k + 350 ∧
    a (140 * k + 65) = 794 * k + 370 ∧
    a (140 * k + 66) = 766 * k + 362 ∧
    a (140 * k + 67) = 794 * k + 379 ∧
    a (140 * k + 68) = 766 * k + 372 ∧
    a (140 * k + 69) = 794 * k + 392 ∧
    a (140 * k + 70) = 766 * k + 384 := Count.a_closed7 k

/-- The closed form for n ≥ 7 with n - 7 mod 140 in 64 .. 71. -/
theorem a_closed8 (k : ℕ) :
    a (140 * k + 71) = 794 * k + 401 ∧
    a (140 * k + 72) = 766 * k + 394 ∧
    a (140 * k + 73) = 794 * k + 414 ∧
    a (140 * k + 74) = 766 * k + 406 ∧
    a (140 * k + 75) = 794 * k + 423 ∧
    a (140 * k + 76) = 766 * k + 416 ∧
    a (140 * k + 77) = 794 * k + 438 ∧
    a (140 * k + 78) = 766 * k + 428 := Count.a_closed8 k

/-- The closed form for n ≥ 7 with n - 7 mod 140 in 72 .. 79. -/
theorem a_closed9 (k : ℕ) :
    a (140 * k + 79) = 794 * k + 447 ∧
    a (140 * k + 80) = 766 * k + 438 ∧
    a (140 * k + 81) = 794 * k + 460 ∧
    a (140 * k + 82) = 766 * k + 448 ∧
    a (140 * k + 83) = 794 * k + 469 ∧
    a (140 * k + 84) = 766 * k + 460 ∧
    a (140 * k + 85) = 794 * k + 482 ∧
    a (140 * k + 86) = 766 * k + 472 := Count.a_closed9 k

/-- The closed form for n ≥ 7 with n - 7 mod 140 in 80 .. 87. -/
theorem a_closed10 (k : ℕ) :
    a (140 * k + 87) = 794 * k + 493 ∧
    a (140 * k + 88) = 766 * k + 482 ∧
    a (140 * k + 89) = 794 * k + 504 ∧
    a (140 * k + 90) = 766 * k + 494 ∧
    a (140 * k + 91) = 794 * k + 515 ∧
    a (140 * k + 92) = 766 * k + 502 ∧
    a (140 * k + 93) = 794 * k + 528 ∧
    a (140 * k + 94) = 766 * k + 516 := Count.a_closed10 k

/-- The closed form for n ≥ 7 with n - 7 mod 140 in 88 .. 95. -/
theorem a_closed11 (k : ℕ) :
    a (140 * k + 95) = 794 * k + 537 ∧
    a (140 * k + 96) = 766 * k + 524 ∧
    a (140 * k + 97) = 794 * k + 552 ∧
    a (140 * k + 98) = 766 * k + 538 ∧
    a (140 * k + 99) = 794 * k + 559 ∧
    a (140 * k + 100) = 766 * k + 548 ∧
    a (140 * k + 101) = 794 * k + 574 ∧
    a (140 * k + 102) = 766 * k + 558 := Count.a_closed11 k

/-- The closed form for n ≥ 7 with n - 7 mod 140 in 96 .. 103. -/
theorem a_closed12 (k : ℕ) :
    a (140 * k + 103) = 794 * k + 581 ∧
    a (140 * k + 104) = 766 * k + 570 ∧
    a (140 * k + 105) = 794 * k + 596 ∧
    a (140 * k + 106) = 766 * k + 580 ∧
    a (140 * k + 107) = 794 * k + 607 ∧
    a (140 * k + 108) = 766 * k + 592 ∧
    a (140 * k + 109) = 794 * k + 618 ∧
    a (140 * k + 110) = 766 * k + 602 := Count.a_closed12 k

/-- The closed form for n ≥ 7 with n - 7 mod 140 in 104 .. 111. -/
theorem a_closed13 (k : ℕ) :
    a (140 * k + 111) = 794 * k + 629 ∧
    a (140 * k + 112) = 766 * k + 612 ∧
    a (140 * k + 113) = 794 * k + 640 ∧
    a (140 * k + 114) = 766 * k + 626 ∧
    a (140 * k + 115) = 794 * k + 651 ∧
    a (140 * k + 116) = 766 * k + 634 ∧
    a (140 * k + 117) = 794 * k + 664 ∧
    a (140 * k + 118) = 766 * k + 648 := Count.a_closed13 k

/-- The closed form for n ≥ 7 with n - 7 mod 140 in 112 .. 119. -/
theorem a_closed14 (k : ℕ) :
    a (140 * k + 119) = 794 * k + 673 ∧
    a (140 * k + 120) = 766 * k + 656 ∧
    a (140 * k + 121) = 794 * k + 688 ∧
    a (140 * k + 122) = 766 * k + 668 ∧
    a (140 * k + 123) = 794 * k + 695 ∧
    a (140 * k + 124) = 766 * k + 678 ∧
    a (140 * k + 125) = 794 * k + 710 ∧
    a (140 * k + 126) = 766 * k + 690 := Count.a_closed14 k

/-- The closed form for n ≥ 7 with n - 7 mod 140 in 120 .. 127. -/
theorem a_closed15 (k : ℕ) :
    a (140 * k + 127) = 794 * k + 719 ∧
    a (140 * k + 128) = 766 * k + 702 ∧
    a (140 * k + 129) = 794 * k + 732 ∧
    a (140 * k + 130) = 766 * k + 712 ∧
    a (140 * k + 131) = 794 * k + 741 ∧
    a (140 * k + 132) = 766 * k + 722 ∧
    a (140 * k + 133) = 794 * k + 754 ∧
    a (140 * k + 134) = 766 * k + 734 := Count.a_closed15 k

/-- The closed form for n ≥ 7 with n - 7 mod 140 in 128 .. 135. -/
theorem a_closed16 (k : ℕ) :
    a (140 * k + 135) = 794 * k + 765 ∧
    a (140 * k + 136) = 766 * k + 744 ∧
    a (140 * k + 137) = 794 * k + 778 ∧
    a (140 * k + 138) = 766 * k + 756 ∧
    a (140 * k + 139) = 794 * k + 787 ∧
    a (140 * k + 140) = 766 * k + 766 ∧
    a (140 * k + 141) = 794 * k + 800 ∧
    a (140 * k + 142) = 766 * k + 778 := Count.a_closed16 k

/-- The closed form for n ≥ 7 with n - 7 mod 140 in 136 .. 139. -/
theorem a_closed17 (k : ℕ) :
    a (140 * k + 143) = 794 * k + 809 ∧
    a (140 * k + 144) = 766 * k + 788 ∧
    a (140 * k + 145) = 794 * k + 822 ∧
    a (140 * k + 146) = 766 * k + 800 := Count.a_closed17 k

open PowerSeries in
/-- main of the statement, word for word. -/
theorem conjecture :
    PowerSeries.mk (fun n => (a n : ℚ)) * (X ^ 16 - X ^ 12 + X ^ 11 - X ^ 9 - X ^ 7 + X ^ 5 - X ^ 4 + 1) =
      -X ^ 22 - X ^ 17 + X ^ 16 + 8 * X ^ 15 + 11 * X ^ 14 + 16 * X ^ 13 + 21 * X ^ 12 + 23 * X ^ 11 + 30 * X ^ 10 + 34 * X ^ 9 + 31 * X ^ 8 + 34 * X ^ 7 + 28 * X ^ 6 + 23 * X ^ 5 + 21 * X ^ 4 + 15 * X ^ 3 + 11 * X ^ 2 + 6 * X + 1 ∧
    ∀ n : ℕ, 22 < n → (a n : ℤ) = a (n - 4) - a (n - 5) + a (n - 7) + a (n - 9) - a (n - 11) + a (n - 12) - a (n - 16) :=
  ⟨gf, recur⟩

end OMA.S_oeis_a315431

theorem OMA.solution : type_of% @OMA.S_oeis_a315431.main :=
  OMA.S_oeis_a315431.conjecture
