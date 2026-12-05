import OMAStatements.S_oeis_a312508

namespace OMA.S_oeis_a312508






/-- The vertex of class s in the cell (x, y) of the translation lattice is (x, y, s). -/
abbrev V := ℤ × ℤ × Fin 8

/-- Field k of the B-bit fields packed in the natural number T, as stored. The table accessors call
the kernel's natural number primitives directly: through the operators' type-class instances the
kernel decisions take more memory. -/
def tgetN (T B k : ℕ) : ℕ := Nat.mod (Nat.shiftRight T (Nat.mul B k)) (Nat.pow 2 B)

/-- Field k of the B-bit fields packed in T, each stored as value + off. -/
def tget (T B off k : ℕ) : ℤ := Int.subNatNat (tgetN T B k) off

def CcT (s : ℕ) : ℕ :=
  match s with
  | 0 => 167634561178298
  | 1 => 131359856760967
  | 2 => 168880386832537
  | 3 => 150120256014488
  | 4 => 131355276581272
  | 5 => 151366081672823
  | 6 => 132605950850678
  | 7 => 168884967012232
  | _ => 0

/-- The potential t is Ac t * x + Bc t * y + Cc s t at (x, y, s) (packed tables). -/
def Ac (i : Fin 12) : ℤ := tget 95080572163941 4 8 i.val

def Bc (i : Fin 12) : ℤ := tget 152543187850326 4 8 i.val

def Cc (s : Fin 8) (i : Fin 12) : ℤ := tget (CcT s.val) 4 8 i.val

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
def R0N (s : Fin 8) : ℕ := tgetN 2594802618 4 s.val

def R0c (s : Fin 8) : ℤ := (R0N s : ℤ)

/-- The pairs (class s, potential t) and the classes whose rule, far, side and near checks are made;
the others follow by the symmetry sig. -/
def repB (s : Fin 8) (t : Fin 12) : Bool := decide (tgetN 73786699149205307391 1 (s.val * 12 + t.val) = 1)

def repC (s : Fin 8) : Bool := decide (tgetN 59 1 s.val = 1)

/-- A symmetry of order 2 of the graph that fixes v0 and permutes the potentials:
(x, y, s) ↦ ((-1) x + 0 y + tauX s, 0 x + (-1) y + tauY s, piS s), and potential t goes to rhoP t. -/
def piS (s : Fin 8) : Fin 8 := ⟨tgetN 8582742 3 s.val % 8, Nat.mod_lt _ (by norm_num)⟩

def tauX (s : Fin 8) : ℤ := tget 2290649224 4 8 s.val

def tauY (s : Fin 8) : ℤ := tget 2289600648 4 8 s.val

def rhoP (t : Fin 12) : Fin 12 := ⟨tgetN 92574005762166 4 t.val % 12, Nat.mod_lt _ (by norm_num)⟩

def sig (v : V) : V :=
  ((-1) * v.1 + 0 * v.2.1 + tauX v.2.2, 0 * v.1 + (-1) * v.2.1 + tauY v.2.2, piS v.2.2)

/-- The change of the potential j along the edge e. -/
def dl (e : Fin 8 × Fin 8 × ℤ × ℤ) (j : Fin 12) : ℤ := Ac j * e.2.2.1 + Bc j * e.2.2.2 + Cc e.2.1 j - Cc e.1 j

/-- Along an edge e the potential j changes by dl e j. -/
theorem shift (x y : ℤ) (e : Fin 8 × Fin 8 × ℤ × ℤ) (j : Fin 12) :
    pot (x + e.2.2.1, y + e.2.2.2, e.2.1) j = pot (x, y, e.1) j + dl e j := by
  simp only [pot, dl]
  ring

theorem pair_of {a f b : ℤ} (hl : a ≤ f) (hf : f = b) : a ≤ b + 0 := by omega

theorem bound_of {r f b : ℤ} (hr : r < f) (hf : f = b) : r + 1 ≤ b := by omega

theorem not_pair2 {a b : ℤ} (h : ¬ a ≤ b + (-2)) : b ≤ a + 1 := by omega

/-- Three facts pot a_k ≤ pot b_k + t_k and a bound r ≤ pot i0 at (x, y, s), with multipliers
whose x and y parts cancel and whose constants add up to a positive number, cannot hold together. -/
theorem farkas (x y : ℤ) (s : Fin 8) (a1 b1 a2 b2 a3 b3 i0 : Fin 12) (t1 t2 t3 r l1 l2 l3 l0 : ℤ)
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
  ⟨(tget 4333386930312947751213688655713292141968676316186258972939 4 0 (t.val * 4 + k.val)).toNat % 12, Nat.mod_lt _ (by norm_num)⟩

/-- The slot k of t holds another potential. -/
def real (t : Fin 12) (k : Fin 4) : Bool := decide (nb t k ≠ t)

/-- The potential t is a facet: a slot on each side cannot both come within 1 of t beyond R0c. -/
def facetB (t : Fin 12) : Bool := decide (tget 2405 1 0 t.val = 1)

/-- The potential j is neither t nor in a slot of t. -/
def nonadj (t j : Fin 12) : Bool :=
  decide (j ≠ t) && decide (j ≠ nb t 0) && decide (j ≠ nb t 1) && decide (j ≠ nb t 2) && decide (j ≠ nb t 3)

/-- Certificates of the far facts, the same for every class: for maximal potential t and a potential
j that is not a neighbor of t, the fields k1, k2, m1, m2, m0, mj of entry t * 12 + j give the facts
pot k1 ≤ pot t, pot k2 ≤ pot t, R0c s + 1 ≤ pot t and pot t ≤ pot j + 1 with multipliers m1, m2, m0, mj. -/
def fd (t j : Fin 12) (f : ℕ) : ℤ := tget 1759166519567235271548285661072018973026217452852151803911582317980033148099527808962245817899937925144034417333518169688297209662437954926594429605886193941792255653092196400966247705274320410405748148382521005400453114053677030788895665379481639599103081853667382175658025082827556400115291784002558087911875159999747154802018585433569029270403778027406125066542718604856550414701530696618053184046675499558114466273206795192036882307237483260484501891529213831439757358895111919282875569969375027029387383289549284786851601083520704605278975875628313177254618545462930122722982616817238763563165804613369944032948159677062457540371904648553978054842352085163074724193575550862855848531439373210249096946202346849983323364449554847005080262329430173241957411936876423134267117018746456172996899452255708292417880022520774510295927169805941925732045665244929281437158691003520711907493775743818072483823638732575279102358558585808673223094753344368029577699063567476008375253955234995698138492310695178792756532200692081778822696414445724642532356086179117809343318165794175855437189910277923110941449997455212402650833885105307509080372516148814645229602761708262816710263859693696214717310636048242027932203114210116150672796893822098821705324538872357327158755869300359515499664446563076731111266172252365964524202835776684134967837481217280519145138256601004237143254958487792347880582223664385057516826469909598725064493575536426423869198302509299385958103738497705864664973116150974413770554283724265876787675592397413229032682840254149458422271209244704 6 32 ((t.val * 12 + j.val) * 6 + f)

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
def farC (s : Fin 8) (t j : Fin 12) : Bool :=
  decide (0 < fd t j 2 * (Cc s (fk1 t j) - Cc s t - 0) + fd t j 3 * (Cc s (fk2 t j) - Cc s t - 0) +
    fd t j 5 * (Cc s t - Cc s j - 1) + fd t j 4 * (R0c s + 1 - Cc s t))

/-- The far certificates of the maximal potential t are valid. -/
def farsOK (t : Fin 12) : Bool :=
  (List.finRange 12).all fun j => !nonadj t j || (farXY t j && (List.finRange 8).all fun s => !repB s t || farC s t j)

/-- Beyond F = R0c s, a potential that is not a neighbor of a maximal potential t has slack at least 2. -/
theorem far (s : Fin 8) (t j : Fin 12) (hxy : farXY t j = true) (hc0 : farC s t j = true) (x y : ℤ)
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
def sd (t : Fin 12) (i f : ℕ) : ℤ := tget 8886957138779742254486419727996845603514129469364169315086395281849117758938078442548734684812387067584110134690575808436073980742669649665264476385735582172554599753806814774032851965516876659520456199884677187085044029626427902939817416842558800657028840430432421978447684736315371529798812019926942852218568517627265903904015038786769540383088393582277252624 5 16 ((t.val * 4 + i) * 5 + f)

def sk (t : Fin 12) (i : ℕ) : Fin 12 := ⟨(sd t i 0).toNat % 12, Nat.mod_lt _ (by norm_num)⟩

def sideXY (t : Fin 12) (kl kr : Fin 4) (i : ℕ) : Bool :=
  decide (0 ≤ sd t i 1 ∧ 0 ≤ sd t i 2 ∧ 0 ≤ sd t i 3 ∧ 0 ≤ sd t i 4 ∧
    sd t i 1 * (Ac (sk t i) - Ac t) + sd t i 2 * (Ac t - Ac (nb t kl)) + sd t i 3 * (Ac t - Ac (nb t kr)) -
      sd t i 4 * Ac t = 0 ∧
    sd t i 1 * (Bc (sk t i) - Bc t) + sd t i 2 * (Bc t - Bc (nb t kl)) + sd t i 3 * (Bc t - Bc (nb t kr)) -
      sd t i 4 * Bc t = 0)

def sideC (s : Fin 8) (t : Fin 12) (kl kr : Fin 4) (i : ℕ) : Bool :=
  decide (0 < sd t i 1 * (Cc s (sk t i) - Cc s t - 0) + sd t i 2 * (Cc s t - Cc s (nb t kl) - 1) +
    sd t i 3 * (Cc s t - Cc s (nb t kr) - 1) + sd t i 4 * (R0c s + 1 - Cc s t))

def sideOK (t : Fin 12) (kl kr : Fin 4) (i : ℕ) : Bool :=
  !(real t kl && real t kr) || (sideXY t kl kr i && (List.finRange 8).all fun s => !repB s t || sideC s t kl kr i)

/-- All side certificates are valid. -/
def sidesOK : Bool :=
  (List.finRange 12).all fun t =>
    !facetB t || (sideOK t 0 2 0 && sideOK t 0 3 1 && sideOK t 1 2 2 && sideOK t 1 3 3)

/-- Beyond F = R0c s, a facet t has no slot on each side within 1 of it. -/
theorem side (s : Fin 8) (t : Fin 12) (kl kr : Fin 4) (i : ℕ) (hxy : sideXY t kl kr i = true)
    (hc0 : sideC s t kl kr i = true) (x y : ℤ) (hL : pot (x, y, s) t ≤ pot (x, y, s) (nb t kl) + 1)
    (hR : pot (x, y, s) t ≤ pot (x, y, s) (nb t kr) + 1) (h : F (x, y, s) = pot (x, y, s) t)
    (hF : R0c s < F (x, y, s)) : False := by
  have q := of_decide_eq_true hxy
  exact farkas x y s (sk t i) t t (nb t kl) t (nb t kr) t 0 1 1 (R0c s + 1) (sd t i 1) (sd t i 2) (sd t i 3)
    (sd t i 4) ⟨q.1, q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2.1, q.2.2.2.2.2, of_decide_eq_true hc0⟩
    (pair_of (le_F _ _) h) hL hR (bound_of hF h)

/-- The edges of E by position p: source and target class, cell offset, and the potential changes dl
(entry p * 12 + j). -/
def srcv (p : ℕ) : ℕ := tgetN 324517138826623937186798730772480 3 p

def tgtv (p : ℕ) : ℕ := tgetN 270811381268720253214117113396577 3 p

def tgtF (p : ℕ) : Fin 8 := ⟨tgtv p % 8, Nat.mod_lt _ (by norm_num)⟩

def dxv (p : ℕ) : ℤ := tget 10499935527214298477317980468940285559732343 4 8 p

def dyv (p : ℕ) : ℤ := tget 11893752045410182742971590201364006553745288 4 8 p

/-- dlv p j + 8, as a natural number (the rule checks compare naturals). -/
def dlvN (p : ℕ) (j : Fin 12) : ℕ := tgetN 9077618575930616579623352776842988643362890024655876844187420834669429412107578858001023761013255382226980864979287498532383922784541198441026694351974219849366282715145298367180708906627213550399206432284025153853821744856051784302119428213663399153743790582515764645954033612506976478752507529768890774639969493567807155196016451709861181105730153042599850465043220093227800145783366454928996757737202458025696310327542620662630990140289681640154799538743043045271834869951791874624162612658841648242292150558392809336 4 (p * 12 + j.val)

def dlv (p : ℕ) (j : Fin 12) : ℤ := (dlvN p j : ℤ) - 8

/-- The edge tables agree with the edges of a list l from position p on, every edge moves, and every
potential changes by at most one along every edge. -/
def dlOKl : List (Fin 8 × Fin 8 × ℤ × ℤ) → ℕ → Bool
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

/-- Descent rules beyond F = R0c s, one word of 27 bits per class s, potential t and admissible
pattern (c0, c1, c2, c3), at position POFF t + (the rank of the pattern among the admissible patterns
of t): kind 0 names an edge by its position in E; kind 1 is a Farkas certificate: multipliers m1, m2,
m3 of the slot facts of slots k1, k2, k3 (slack ≥ c for a multiplier ≥ 0, slack ≤ c for a negative
multiplier, where c ≤ 1) and l0 ≥ 0 of the bound R0c s + 1 ≤ pot t, whose x and y parts cancel and
whose constants add up to a positive number; kind 2 is a line of slot k1 without lattice points
(modulus l0). Fields from bit 0: kind (2 bits), edge position (6), k1, k2, k3 (2 each), m1, m2, m3
(4 each, stored as value + 8), l0 (1). -/
def ruleT (s : ℕ) : ℕ :=
  match s with
  | 0 => 16956263110568436327802992574879516227716348651763880000928025452035029902311078252530402730433521528218610628250807236060498850618272942243488699419060781894392152817513655754442132806750581250376439083474017698295765627200754730788381849657765878711640876590330584966673876905197799805611359182299939632540466972121261412394290331055606167300306128304808083251795143498301135322048993558427077421664164453259084812109171238167157769167207846618839553106765153178910194492889777381178071882409769836483537459968876754790042716383814521130141005564516035826899997740222458567044543424032195924849691021367004442096428907483034411273500820203148226218903647387818795032476117655392100093694911467490870704569411617346995906856668494609820110191700449665355732064716081753348999049342784062111492623148028640538557474697395730090360152714099747764738396826328480510062121671626241
  | 1 => 16956268796985672529703329945957055299553027292398120362074557864861001869164946611086987098241657493484904013279306431015928287957451352619179795690899640115919835184726417933234576344298949968603173881955453833878345301033262505037660955485957256241011724902545181157113680553709228382420309625876241687879059364817671010410654361829614072778950278297279778617847508807994432516372980580763230967954498484574614897100982241247236901891671255086840929463868105722617412953464625611950558233204679066119181459726082993311219330043348470505633676216696989288936741829600411829840068390039965514366806755197724164854759714253119525649565679644565986372785998827949740962954680386538353188427068816960478055422958758281267949928096307298109318646062471437368113621079831032486211825381184828678062314647606381198015230856472759360911496789186684444638945172250806405803096926191640
  | 2 => 16956259319623612193202767660827823513162456808194345488041002630115285631477380354125477830890792370926580246386520631513942390894022073064889814908866163739440143977251492915430827556841908575531799929395567197042184729146155327557442137800247421948990031301243923062092189216483366672001235203598020782268234000436534579392435567727567084494833605961366082017684781929554574315378546134718378435282951247559764182165935378084466195423667838836716564293450339183704952074351013865195975212283707965570694145118187627445919536411313706842943507740762967504382718868591129171020004200501485330162970442281847208819920092693676442697739108140860162169013684734014564585967844783810526342774805336858874211657199955300741893637011377761248581094636599936021551698700895121242853115481494405201070097772443814650148797585386789235866002252388970140468225277584269458242194697748480
  | 3 => 16956259319623612193202767660827823513162456808194345488041002630115285631477380354125477830890792370926580246386520631513942390894022073064889814908866163739440143977251492915430827556841908575531799929395567197042184729146155327557442137800247421948990031301243923062092189216483366672001235203598020782268234000436534579392435567727567084494833605961366082017684781929554574315378546134718378435282951247559764182165935378084466195423667838840044016493432954338860335396588516340064231858836217119946147040637102240182427662747074303779996468062915432818418265540027456988057634013916398726153945351947519404192051221520013305268992218495995170284377661115782323072572371957490244945434099145611567244321371665984823236010324951967404462536783243231972063381714364072200931747241375965138466506955279311735478736560233252796361675567880174868398849929665497156505990925815297
  | 4 => 16956291542654617337304679430267211586870537478535388847580696575365712202367560794109141439665180179754444310123342020161083143891300442170944017927132639185307872343038296723534447780748083048548626267714291123570611063626371161451603011704811931501508877134615597432578184309189052512376917605704055881235047743784418193929311086961211667553818081224986263563145967666579412930651600407917289998270592061320487505096850668858844278070993702336189971884805303383677653447603916039483722192790159443517748951954802864991733683485234394881854735044284287265102328488609537662085872105081663011728279434124743244932928288619781934754884277662146433662887788944194857022484032634459089975703474935669241895418333943506929318296642771477707611617900992637161368066935801156895636722594688507886018993588093674722580714998912305635541679861008790593974119612337729959739245579075656
  | 5 => 16956259319623612193202767660827823513162456808194345488041002630115285631477380354125477830890792370926580246386520631513942390894022073064889814908866163739440143977251492915430827556841908575531799929395567197042184729146155327557442137800247421948990031301243923062092189216483366672001235203598020782268234000436534579392435567727567084494833605961366082017684781929554574315378546134718378435282951247559764182165935378084466195423667838841945417750565877284663411580724232039988949942580508065303548695219339161746146592081794644886883873961288270140724292209419644312033214966988366352965284207803950308633963559224123920600087774018085780043417833088202486957503028351078936287199282269376048792788372264806814158190222114940430433656623539514981066194416581424250286618487039111625723450179420782849346156372052056646253569420456789346053578230358486262686419213484124
  | 6 => 16956259319623612193202767660827823513162456808194345488041002630115285631477380354125477830890792370926580246386520631513942390894022073064889814908866163739440143977251492915430827556841908575531799929395567197042184729146155327557442137800247421948990031301243923062092189216483366672001235203598020782268234000436534579392435567727567084494833605961366082017684781929554574315378546134718378435282951247559764182165935378084466195423667838836716564293450339183704952074351013865195975212283707965570694145118187627445919536411313706842943507740762967504382718868591129171020004200501485330162970442281847208819920092693676442697739108140860162169013684734014564585967844783810526342774805336858874211657199955300741893637011377761248581094636599936021551698700895121242853115481494405201070097772443814650148797585386789235866002252388970140468225277584269458242194697748480
  | 7 => 16956259319623612193202767660827823513162456808194345488041002630115285631477380354125477830890792370926580246386520631513942390894022073064889814908866163739440143977251492915430827556841908575531799929395567197042184729146155327557442137800247421948990031301243923062092189216483366672001235203598020782268234000436534579392435567727567084494833605961366082017684781929554574315378546134718378435282951247559764182165935378084466195423667838836716564293450339183704952074351013865195975212283707965570694145118187627445919536411313706842943507740762967504382718868591129171020004200501485330162970442281847208819920092693676442697739108140860162169013684734014564585967844783810526342774805336858874211657199955300741893637011377761248581094636599936021551698700895121242853115481494405201070097772443814650148797585386789235866002252388970140468225277584269458242194697748480
  | _ => 0

def rword (s : Fin 8) (t : Fin 12) (c0 c1 c2 c3 : ℕ) : ℕ :=
  tgetN (ruleT s.val) 27 (Nat.add (tgetN 15676684895601814663398784 7 t.val) (tgetN 376763233593793884984870600536632908688687466686298726288889338670189472317024944112398644250472713116249522126173475252636537733322144649432829268697711681261961802302662425776535577879291800078361535699798287588975915000943044610111597398818218715743749995798631610933171985056458559642093728347794425252056086790156090550362116149390660881340412920127411156528543771010531614011416403637362688920427652129086364673294312572421195129146361097800127006101734506828250158728325201215335045068855294912996365513094749004773578612752048087889617359279791664360178819029672280042675964935709217909497703201356253216895808920347059756980154704151100662249078365455014226516269429291728344655786489295478504709518883919562581854906802211124802088508511276188125841962205994129629254903074956297931358038531029488155635145797111258744917662803002012420615779621727778800435267950094167531713253886692221910122695773370663470426609917952827808415160390977453043305780617620255802938418505115602556753140902030969000041575407086221576161754276708588929935501500132280021030016347799171338053785125205835776 4
    (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul t.val 81) c0) (Nat.mul 3 c1)) (Nat.mul 9 c2)) (Nat.mul 27 c3))))

/-- The field of B bits from bit o of the word w. -/
def fld (w o B : ℕ) : ℕ := Nat.mod (Nat.shiftRight w o) (Nat.pow 2 B)

def rk (s : Fin 8) (t : Fin 12) (c0 c1 c2 c3 : ℕ) : ℕ := fld (rword s t c0 c1 c2 c3) 0 2

def re (s : Fin 8) (t : Fin 12) (c0 c1 c2 c3 : ℕ) : ℕ := fld (rword s t c0 c1 c2 c3) 2 6

def rsl (s : Fin 8) (t : Fin 12) (c0 c1 c2 c3 : ℕ) (i : ℕ) : Fin 4 :=
  ⟨fld (rword s t c0 c1 c2 c3) (Nat.add 8 (Nat.mul 2 i)) 2 % 4, Nat.mod_lt _ (by norm_num)⟩

def rm (s : Fin 8) (t : Fin 12) (c0 c1 c2 c3 : ℕ) (i : ℕ) : ℤ := Int.subNatNat (fld (rword s t c0 c1 c2 c3) (Nat.add 14 (Nat.mul 4 i)) 4) 8

def rl0 (s : Fin 8) (t : Fin 12) (c0 c1 c2 c3 : ℕ) : ℤ := Int.ofNat (fld (rword s t c0 c1 c2 c3) 26 1)

/-- The class of slot k in the pattern (c0, c1, c2, c3). -/
def cv (c0 c1 c2 c3 : ℕ) (k : Fin 4) : ℕ := if k.val = 0 then c0 else if k.val = 1 then c1 else if k.val = 2 then c2 else c3

/-- The slack of the slot k below t in x and y, and its constant: pot t - pot (nb t k) at (x, y, s)
is dA t k * x + dB t k * y + dC s t k. -/
def dA (t : Fin 12) (k : Fin 4) : ℤ := Ac t - Ac (nb t k)

def dB (t : Fin 12) (k : Fin 4) : ℤ := Bc t - Bc (nb t k)

def dC (s : Fin 8) (t : Fin 12) (k : Fin 4) : ℤ := Cc s t - Cc s (nb t k)

/-- Kind 0: the edge at position re descends from class s for this pattern. -/
def ok0 (s : Fin 8) (t : Fin 12) (c0 c1 c2 c3 : ℕ) : Bool :=
  Nat.blt (re s t c0 c1 c2 c3) 36 && Nat.beq (srcv (re s t c0 c1 c2 c3)) s.val && Nat.ble (Nat.add (dlvN (re s t c0 c1 c2 c3) t) 1) 8 &&
    Nat.ble (Nat.add (dlvN (re s t c0 c1 c2 c3) (nb t 0)) 1) (Nat.add c0 8) &&
    Nat.ble (Nat.add (dlvN (re s t c0 c1 c2 c3) (nb t 1)) 1) (Nat.add c1 8) &&
    Nat.ble (Nat.add (dlvN (re s t c0 c1 c2 c3) (nb t 2)) 1) (Nat.add c2 8) &&
    Nat.ble (Nat.add (dlvN (re s t c0 c1 c2 c3) (nb t 3)) 1) (Nat.add c3 8)

/-- Kind 1: the Farkas certificate over the slot facts and the bound is valid. -/
def ok1 (s : Fin 8) (t : Fin 12) (c0 c1 c2 c3 : ℕ) : Bool :=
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
def ok2 (s : Fin 8) (t : Fin 12) (c0 c1 c2 c3 : ℕ) : Bool :=
  decide (cv c0 c1 c2 c3 (rsl s t c0 c1 c2 c3 0) ≤ 1 ∧ rl0 s t c0 c1 c2 c3 ∣ dA t (rsl s t c0 c1 c2 c3 0) ∧ rl0 s t c0 c1 c2 c3 ∣ dB t (rsl s t c0 c1 c2 c3 0) ∧
    ¬ rl0 s t c0 c1 c2 c3 ∣ (cv c0 c1 c2 c3 (rsl s t c0 c1 c2 c3 0) : ℤ) - dC s t (rsl s t c0 c1 c2 c3 0))

def ruleOK (s : Fin 8) (t : Fin 12) (c0 c1 c2 c3 : ℕ) : Bool :=
  if rk s t c0 c1 c2 c3 = 0 then ok0 s t c0 c1 c2 c3 else if rk s t c0 c1 c2 c3 = 1 then ok1 s t c0 c1 c2 c3 else if rk s t c0 c1 c2 c3 = 2 then ok2 s t c0 c1 c2 c3 else false

/-- Every pattern of slack classes that can occur at the maximal potential t has a valid rule. -/
def rulesOK (t : Fin 12) : Bool :=
  (List.range 3).all fun c0 => (List.range 3).all fun c1 => (List.range 3).all fun c2 => (List.range 3).all fun c3 =>
    !adm t c0 c1 c2 c3 || (List.finRange 8).all fun s => !repB s t || ruleOK s t c0 c1 c2 c3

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

theorem far_ok (s : Fin 8) (t j : Fin 12) (hrep : repB s t = true) (hjt : j ≠ t) (hjn : ∀ k, j ≠ nb t k) :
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

theorem side_ok (s : Fin 8) (t : Fin 12) (kl kr : Fin 4) (i : ℕ) (hrep : repB s t = true) (hsp : facetB t = true)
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

theorem rule_ok (s : Fin 8) (t : Fin 12) (c0 c1 c2 c3 : ℕ) (hrep : repB s t = true) (h0 : c0 < 3) (h1 : c1 < 3) (h2 : c2 < 3) (h3 : c3 < 3)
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

theorem dlOKl_spec : ∀ (l : List (Fin 8 × Fin 8 × ℤ × ℤ)) (p : ℕ), dlOKl l p = true →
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

theorem E_len : E.length = 36 := by
  decide +kernel

/-- The edge at position p of E, read from the tables. -/
theorem edge_of (p : ℕ) (hp : p < 36) : ∃ e ∈ E, e.1.val = srcv p ∧ e.2.1.val = tgtv p ∧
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

theorem adj_of_mem (e : Fin 8 × Fin 8 × ℤ × ℤ) (he : e ∈ E) (x y : ℤ) :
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
theorem farkas_slot (x y : ℤ) (s : Fin 8) (t : Fin 12) (k1 k2 k3 : Fin 4) (c1 c2 c3 m1 m2 m3 l0 : ℤ)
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
theorem far_step (s : Fin 8) (t : Fin 12) (x y : ℤ) (h : F (x, y, s) = pot (x, y, s) t)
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
def sym_ok_dec : PLift ((∀ e ∈ E, (piS e.1, piS e.2.1, (-1) * e.2.2.1 + 0 * e.2.2.2 + tauX e.2.1 - tauX e.1,
      0 * e.2.2.1 + (-1) * e.2.2.2 + tauY e.2.1 - tauY e.1) ∈ E) ∧
    (∀ s, piS (piS s) = s ∧ (-1) * tauX s + 0 * tauY s + tauX (piS s) = 0 ∧
      0 * tauX s + (-1) * tauY s + tauY (piS s) = 0 ∧ R0c (piS s) = R0c s ∧
      (repC s = true ∨ repC (piS s) = true)) ∧
    (∀ t, rhoP (rhoP t) = t ∧ Ac (rhoP t) * (-1) + Bc (rhoP t) * 0 = Ac t ∧
      Ac (rhoP t) * 0 + Bc (rhoP t) * (-1) = Bc t) ∧
    (∀ s t, Ac (rhoP t) * tauX s + Bc (rhoP t) * tauY s + Cc (piS s) (rhoP t) = Cc s t ∧
      (repB s t = true ∨ repB (piS s) (rhoP t) = true)) ∧
    sig v0 = v0) := ⟨by
  decide +kernel⟩

theorem sym_ok : (∀ e ∈ E, (piS e.1, piS e.2.1, (-1) * e.2.2.1 + 0 * e.2.2.2 + tauX e.2.1 - tauX e.1,
      0 * e.2.2.1 + (-1) * e.2.2.2 + tauY e.2.1 - tauY e.1) ∈ E) ∧
    (∀ s, piS (piS s) = s ∧ (-1) * tauX s + 0 * tauY s + tauX (piS s) = 0 ∧
      0 * tauX s + (-1) * tauY s + tauY (piS s) = 0 ∧ R0c (piS s) = R0c s ∧
      (repC s = true ∨ repC (piS s) = true)) ∧
    (∀ t, rhoP (rhoP t) = t ∧ Ac (rhoP t) * (-1) + Bc (rhoP t) * 0 = Ac t ∧
      Ac (rhoP t) * 0 + Bc (rhoP t) * (-1) = Bc t) ∧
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
theorem farkas_ub (x y : ℤ) (s : Fin 8) (a1 a2 a3 : Fin 12) (t l1 l2 l3 px py q lq : ℤ)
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
def BXn (s : Fin 8) : ℕ := tgetN 7189795 3 s.val

def BYn (s : Fin 8) : ℕ := tgetN 5088475 3 s.val

theorem nb_c0 : ∀ s : Fin 8, 0 < 1 * (Cc s 11 - (R0c s)) + 0 * (Cc s 0 - (R0c s)) + 0 * (Cc s 0 - (R0c s)) + 3 * ((BXn s : ℤ) + 1) := by
  decide +kernel

theorem sb_c0 : ∀ s : Fin 8, 0 < 1 * (Cc s 11 - (2)) + 0 * (Cc s 0 - (2)) + 0 * (Cc s 0 - (2)) + 3 * (2) := by
  decide +kernel

theorem nb_c1 : ∀ s : Fin 8, 0 < 1 * (Cc s 5 - (R0c s)) + 0 * (Cc s 0 - (R0c s)) + 0 * (Cc s 0 - (R0c s)) + 3 * ((BXn s : ℤ) + 1) := by
  decide +kernel

theorem sb_c1 : ∀ s : Fin 8, 0 < 1 * (Cc s 5 - (2)) + 0 * (Cc s 0 - (2)) + 0 * (Cc s 0 - (2)) + 3 * (2) := by
  decide +kernel

theorem nb_c2 : ∀ s : Fin 8, 0 < 1 * (Cc s 2 - (R0c s)) + 1 * (Cc s 3 - (R0c s)) + 0 * (Cc s 0 - (R0c s)) + 7 * ((BYn s : ℤ) + 1) := by
  decide +kernel

theorem sb_c2 : ∀ s : Fin 8, 0 < 3 * (Cc s 3 - (2)) + 1 * (Cc s 11 - (2)) + 0 * (Cc s 0 - (2)) + 9 * (2) := by
  decide +kernel

theorem nb_c3 : ∀ s : Fin 8, 0 < 1 * (Cc s 8 - (R0c s)) + 1 * (Cc s 9 - (R0c s)) + 0 * (Cc s 0 - (R0c s)) + 7 * ((BYn s : ℤ) + 1) := by
  decide +kernel

theorem sb_c3 : ∀ s : Fin 8, 0 < 3 * (Cc s 8 - (2)) + 1 * (Cc s 11 - (2)) + 0 * (Cc s 0 - (2)) + 12 * (2) := by
  decide +kernel

theorem nn_c : ∀ s : Fin 8, 0 < 3 * (Cc s 5 - (-1)) + 3 * (Cc s 11 - (-1)) + 0 * (Cc s 0 - (-1)) + 0 * (0) := by
  decide +kernel

/-- Every vertex of class s with F at most R0c s lies in the near box of class s. -/
theorem near_box (x y : ℤ) (s : Fin 8) (hF : F (x, y, s) ≤ R0c s) :
    -(BXn s : ℤ) ≤ x ∧ x ≤ BXn s ∧ -(BYn s : ℤ) ≤ y ∧ y ≤ BYn s := by
  have u := fun k => (le_F (x, y, s) k).trans hF
  refine ⟨?_, ?_, ?_, ?_⟩ <;> by_contra hc
  · exact farkas_ub x y s 11 0 0 (R0c s) 1 0 0 (1) (0) ((BXn s : ℤ) + 1) 3 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, nb_c0 s⟩ (u _) (u _) (u _) (by omega)
  · exact farkas_ub x y s 5 0 0 (R0c s) 1 0 0 (-1) (0) ((BXn s : ℤ) + 1) 3 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, nb_c1 s⟩ (u _) (u _) (u _) (by omega)
  · exact farkas_ub x y s 2 3 0 (R0c s) 1 1 0 (0) (1) ((BYn s : ℤ) + 1) 7 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, nb_c2 s⟩ (u _) (u _) (u _) (by omega)
  · exact farkas_ub x y s 8 9 0 (R0c s) 1 1 0 (0) (-1) ((BYn s : ℤ) + 1) 7 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, nb_c3 s⟩ (u _) (u _) (u _) (by omega)

/-- Every vertex with F at most 2 lies in the cells |x| ≤ 1, |y| ≤ 1. -/
theorem small_box (x y : ℤ) (s : Fin 8) (hF : F (x, y, s) ≤ 2) :
    -1 ≤ x ∧ x ≤ 1 ∧ -1 ≤ y ∧ y ≤ 1 := by
  have u := fun k => (le_F (x, y, s) k).trans hF
  refine ⟨?_, ?_, ?_, ?_⟩ <;> by_contra hc
  · exact farkas_ub x y s 11 0 0 (2) 1 0 0 (1) (0) (2) 3 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, sb_c0 s⟩ (u _) (u _) (u _) (by omega)
  · exact farkas_ub x y s 5 0 0 (2) 1 0 0 (-1) (0) (2) 3 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, sb_c1 s⟩ (u _) (u _) (u _) (by omega)
  · exact farkas_ub x y s 3 11 0 (2) 3 1 0 (0) (1) (2) 9 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, sb_c2 s⟩ (u _) (u _) (u _) (by omega)
  · exact farkas_ub x y s 8 11 0 (2) 3 1 0 (0) (-1) (2) 12 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, sb_c3 s⟩ (u _) (u _) (u _) (by omega)

theorem F_nonneg (v : V) : 0 ≤ F v := by
  obtain ⟨x, y, s⟩ := v
  by_contra hc
  have u := fun k => (le_F (x, y, s) k).trans (show F (x, y, s) ≤ -1 by omega)
  exact farkas_ub x y s 5 11 0 (-1) 3 3 0 (0) (0) (0) 0 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, nn_c s⟩ (u _) (u _) (u _) (by norm_num)

/-- The vertices near v0 where the graph distance is not the largest potential, with the distance. -/
def O : List (V × ℤ) :=
  [((0, 0, 3), 0)]

/-- The cells (x, y) of the vertices of O. -/
def obox (x y : ℤ) : Bool := decide (0 ≤ x ∧ x ≤ 0 ∧ 0 ≤ y ∧ y ≤ 0)

/-- The distance formula: the value listed in O, and the largest potential off O. -/
def fv (v : V) : ℤ :=
  if obox v.1 v.2.1 then ((O.find? fun o => decide (o.1 = v)).map Prod.snd).getD (F v) else F v

theorem fv_out (x y : ℤ) (s : Fin 8) (h : ¬ obox x y = true) : fv (x, y, s) = F (x, y, s) := by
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

/-- The vertex o of O has F and fv below 2 and fv nonnegative, and fv changes by at most one
along the edges at o. -/
def OokB (o : V × ℤ) : Bool :=
  decide (F o.1 < 2 ∧ 0 ≤ fv o.1 ∧ fv o.1 < 2) && E.all fun e =>
    (!decide (e.1 = o.1.2.2) || decide (fv (o.1.1 + e.2.2.1, o.1.2.1 + e.2.2.2, e.2.1) ≤ fv o.1 + 1 ∧
      fv o.1 ≤ fv (o.1.1 + e.2.2.1, o.1.2.1 + e.2.2.2, e.2.1) + 1)) &&
    (!decide (e.2.1 = o.1.2.2) || decide (fv (o.1.1 - e.2.2.1, o.1.2.1 - e.2.2.2, e.1) ≤ fv o.1 + 1 ∧
      fv o.1 ≤ fv (o.1.1 - e.2.2.1, o.1.2.1 - e.2.2.2, e.1) + 1))

/-- The check of entry k of O, one definition per entry. -/
def Ook (k : ℕ) : Bool := OokB (O.getD k ((0, 0, 0), 0))

def Ook0_dec : PLift (Ook 0 = true) := ⟨by
  decide +kernel⟩

theorem Ook_all (k : Fin 1) : Ook k = true := by
  fin_cases k
  exacts [Ook0_dec.down]

theorem O_len : O.length = 1 := by
  decide +kernel

/-- The vertices of O have F and fv below 2 and fv nonnegative, and fv changes by at most one
along the edges at the vertices of O. -/
theorem O_ok : ∀ o ∈ O, F o.1 < 2 ∧ 0 ≤ fv o.1 ∧ fv o.1 < 2 ∧ ∀ e ∈ E,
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

def R0c_ge_dec : PLift (∀ s, 2 ≤ R0c s) := ⟨by
  decide +kernel⟩

theorem R0c_ge : ∀ s, 2 ≤ R0c s := R0c_ge_dec.down

/-- The near check computes the potentials as differences of natural numbers: at the cell (a, b) of
the near box of class s, pot = potP - potQ. -/
def apN (i : Fin 12) : ℕ := tgetN 21864960 3 i.val

def amN (i : Fin 12) : ℕ := tgetN 28051505235 3 i.val

def bpN (i : Fin 12) : ℕ := tgetN 2624061440 3 i.val

def bmN (i : Fin 12) : ℕ := tgetN 10010 3 i.val

def kpN (s : Fin 8) (i : Fin 12) : ℕ := tgetN 984692169679957708982454681234494376687678313971482833678593010184317370429399791395099639800019738632851655642117795042496078313872290960623185 5 (Nat.add (Nat.mul s.val 12) i.val)

def kmN (s : Fin 8) (i : Fin 12) : ℕ := tgetN 221369826292413887308751677019822766260815649215815468141895735611395253089431621706063609834078471967782079627065745976173417532437886402560 5 (Nat.add (Nat.mul s.val 12) i.val)

def pqOK : Bool :=
  (List.finRange 12).all fun i => decide ((apN i : ℤ) - amN i = Ac i ∧ (bpN i : ℤ) - bmN i = Bc i) &&
    (List.finRange 8).all fun s => decide ((kpN s i : ℤ) - kmN s i = Cc s i - Ac i * BXn s - Bc i * BYn s)

def pq_ok_dec : PLift (pqOK = true) := ⟨by
  decide +kernel⟩

theorem pq_ok : pqOK = true := pq_ok_dec.down

def potP (s : Fin 8) (a b : ℕ) (i : Fin 12) : ℕ :=
  Nat.add (Nat.add (Nat.mul (apN i) a) (Nat.mul (bpN i) b)) (kpN s i)

def potQ (s : Fin 8) (a b : ℕ) (i : Fin 12) : ℕ :=
  Nat.add (Nat.add (Nat.mul (amN i) a) (Nat.mul (bmN i) b)) (kmN s i)

theorem potPQ_val (s : Fin 8) (a b : ℕ) (i : Fin 12) :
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
def FP (s : Fin 8) (a b : ℕ) : ℕ × ℕ :=
  pmax (pmax (pmax (pmax (pmax (pmax (pmax (pmax (pmax (pmax (pmax ((potP s a b 0, potQ s a b 0)) (potP s a b 1, potQ s a b 1)) (potP s a b 2, potQ s a b 2)) (potP s a b 3, potQ s a b 3)) (potP s a b 4, potQ s a b 4)) (potP s a b 5, potQ s a b 5)) (potP s a b 6, potQ s a b 6)) (potP s a b 7, potQ s a b 7)) (potP s a b 8, potQ s a b 8)) (potP s a b 9, potQ s a b 9)) (potP s a b 10, potQ s a b 10)) (potP s a b 11, potQ s a b 11)

def FPn (s : Fin 8) (a b p : ℕ) : ℕ × ℕ :=
  pmax (pmax (pmax (pmax (pmax (pmax (pmax (pmax (pmax (pmax (pmax ((Nat.add (potP s a b 0) (dlvN p 0), Nat.add (potQ s a b 0) 8)) (Nat.add (potP s a b 1) (dlvN p 1), Nat.add (potQ s a b 1) 8)) (Nat.add (potP s a b 2) (dlvN p 2), Nat.add (potQ s a b 2) 8)) (Nat.add (potP s a b 3) (dlvN p 3), Nat.add (potQ s a b 3) 8)) (Nat.add (potP s a b 4) (dlvN p 4), Nat.add (potQ s a b 4) 8)) (Nat.add (potP s a b 5) (dlvN p 5), Nat.add (potQ s a b 5) 8)) (Nat.add (potP s a b 6) (dlvN p 6), Nat.add (potQ s a b 6) 8)) (Nat.add (potP s a b 7) (dlvN p 7), Nat.add (potQ s a b 7) 8)) (Nat.add (potP s a b 8) (dlvN p 8), Nat.add (potQ s a b 8) 8)) (Nat.add (potP s a b 9) (dlvN p 9), Nat.add (potQ s a b 9) 8)) (Nat.add (potP s a b 10) (dlvN p 10), Nat.add (potQ s a b 10) 8)) (Nat.add (potP s a b 11) (dlvN p 11), Nat.add (potQ s a b 11) 8)

theorem FP_val (s : Fin 8) (a b : ℕ) :
    ((FP s a b).1 : ℤ) - (FP s a b).2 = F ((a : ℤ) - BXn s, (b : ℤ) - BYn s, s) := by
  simp only [FP, F, pmax_val, potPQ_val]

theorem FPn_val (s : Fin 8) (a b p : ℕ) (hp : p < 36) (hs : srcv p = s.val) :
    ((FPn s a b p).1 : ℤ) - (FPn s a b p).2 = F ((a : ℤ) - BXn s + dxv p, (b : ℤ) - BYn s + dyv p, tgtF p) := by
  obtain ⟨e, -, h1, h2, h3, h4, h5⟩ := edge_of p hp
  have hs' : e.1 = s := Fin.ext (h1.trans hs)
  have ht' : e.2.1 = tgtF p := Fin.ext (by
    show e.2.1.val = tgtv p % 8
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
def fvN (s : Fin 8) (a b : ℕ) : ℤ :=
  if obox ((a : ℤ) - BXn s) ((b : ℤ) - BYn s) then fv ((a : ℤ) - BXn s, (b : ℤ) - BYn s, s)
  else Int.subNatNat (FP s a b).1 (FP s a b).2

def fvNn (s : Fin 8) (a b p : ℕ) : ℤ :=
  if obox ((a : ℤ) - BXn s + dxv p) ((b : ℤ) - BYn s + dyv p) then
    fv ((a : ℤ) - BXn s + dxv p, (b : ℤ) - BYn s + dyv p, tgtF p)
  else Int.subNatNat (FPn s a b p).1 (FPn s a b p).2

theorem fvN_eq (s : Fin 8) (a b : ℕ) : fvN s a b = fv ((a : ℤ) - BXn s, (b : ℤ) - BYn s, s) := by
  unfold fvN
  split_ifs with h
  · rfl
  · rw [fv_out _ _ _ h, ← FP_val, Int.subNatNat_eq_coe]

theorem fvNn_eq (s : Fin 8) (a b p : ℕ) (hp : p < 36) (hs : srcv p = s.val) :
    fvNn s a b p = fv ((a : ℤ) - BXn s + dxv p, (b : ℤ) - BYn s + dyv p, tgtF p) := by
  unfold fvNn
  split_ifs with h
  · rfl
  · rw [fv_out _ _ _ h, ← FPn_val s a b p hp hs, Int.subNatNat_eq_coe]

/-- For each class s and each cell of its near box with F at most R0c s, other than v0, the position
in E of an edge along which fv decreases. -/
def nearT (s : ℕ) : ℕ :=
  match s with
  | 0 => 121416805765902520982633127241837915636490070112358490533452484408550737518994128896
  | 1 => 59332746945723389131060324239283419305859083822831290567529016362318794875511948970868742815744
  | 2 => 0
  | 3 => 4955720864460405782294527880253980915585856
  | 4 => 7595725611560838126683405603247651536960803897151488
  | 5 => 42399357732549411814542379554242498103690645457203528289215022959819115859443281920
  | 6 => 0
  | 7 => 0
  | _ => 0

def nearE (s : Fin 8) (a b : ℕ) : ℕ := tgetN (nearT s.val) 6 (a * (2 * BYn s + 1) + b)

/-- The near check of class s. -/
def nearOK (s : Fin 8) : Bool :=
  !repC s || (List.range (2 * BXn s + 1)).all fun a => (List.range (2 * BYn s + 1)).all fun b =>
    Nat.blt (Nat.add (R0N s) (FP s a b).2) (FP s a b).1 ||
      (Nat.beq a (BXn s) && Nat.beq b (BYn s) && Nat.beq s.val 3) ||
      (Nat.blt (nearE s a b) 36 && Nat.beq (srcv (nearE s a b)) s.val &&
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

theorem nearOK_all (k : Fin 8) : nearOK k = true := by
  fin_cases k
  exacts [nearOK0_dec.down, nearOK1_dec.down, nearOK2_dec.down, nearOK3_dec.down, nearOK4_dec.down, nearOK5_dec.down, nearOK6_dec.down, nearOK7_dec.down]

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
      show e.2.1.val = tgtv (nearE s (x + BXn s).toNat (y + BYn s).toNat) % 8
      rw [← h2, Nat.mod_eq_of_lt e.2.1.isLt])
    rw [hs', ht', h3, h4] at ha
    exact ⟨_, ha, hfe⟩

/-- The image of entry k of O under sig is in O, with the same fv; one definition per entry. -/
def symOk (k : ℕ) : Bool :=
  O.any (fun o' => decide (o'.1 = sig (O.getD k ((0, 0, 0), 0)).1)) &&
    decide (fv (sig (O.getD k ((0, 0, 0), 0)).1) = fv (O.getD k ((0, 0, 0), 0)).1)

def symOk0_dec : PLift (symOk 0 = true) := ⟨by
  decide +kernel⟩

theorem symOk_all (k : Fin 1) : symOk k = true := by
  fin_cases k
  exacts [symOk0_dec.down]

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

/-- From n = 2 on, the coordination sequence counts the level set F = n. -/
theorem a_eq_F (n : ℕ) (hn : 2 ≤ n) : a n = Set.ncard {v : V | (F v).toNat = n} := by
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
def boxS (s : Fin 8) : Finset V :=
  (Finset.range 3 ×ˢ Finset.range 3).map
    ⟨fun p => ((p.1 : ℤ) - 1, (p.2 : ℤ) - 1, s), fun a b h => by
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (by omega) (by omega)⟩

theorem boxS_cls (s : Fin 8) (v : V) (h : v ∈ boxS s) : v.2.2 = s := by
  rw [boxS, Finset.mem_map] at h
  obtain ⟨p, -, rfl⟩ := h
  rfl

theorem mem_boxS (v : V) (h : (fv v).toNat ≤ 2) : v ∈ boxS v.2.2 := by
  obtain ⟨x, y, s⟩ := v
  have hb : F (x, y, s) ≤ 2 := by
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

/-- Up to n = 2, a n counts the cells of the boxes where fv = n. -/
theorem a_small (n : ℕ) (hn : n ≤ 2) : a n = ∑ s : Fin 8, ((boxS s).filter fun v => (fv v).toNat = n).card := by
  have hd : ((Finset.univ : Finset (Fin 8)) : Set (Fin 8)).PairwiseDisjoint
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

/-- The number of vertices of class s at distance n, for n < 2. -/
def smallT (s : Fin 8) (n : ℕ) : ℕ := tgetN 33384 1 (Nat.add (Nat.mul s.val 2) n)

/-- The kernel's count of the cells of the box of class s by fv. -/
def smallOK (s : Fin 8) : Bool :=
  (List.range 2).all fun n => decide (((boxS s).filter fun v => (fv v).toNat = n).card = smallT s n)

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

theorem smallOK_all (k : Fin 8) : smallOK k = true := by
  fin_cases k
  exacts [smallOK0_dec.down, smallOK1_dec.down, smallOK2_dec.down, smallOK3_dec.down, smallOK4_dec.down, smallOK5_dec.down, smallOK6_dec.down, smallOK7_dec.down]

/-- The coordination sequence below n = 2. -/
theorem small_vals : (List.range 2).map a = [1, 4] := by
  have hc : ∀ n ∈ List.range 2, a n = ∑ s : Fin 8, smallT s n := by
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
from below, and for n ≥ 4 the other facets lie below by Farkas certificates (`certG_ok`,
`certC_ok`). So each piece is an interval of integers (`piece_eq`), the sphere size is a sum of floor
quotients (`cnt_eq_S`), and shifting n by 420 moves every quotient by an integer (`inner_shift`,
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
def AW (i : ℕ) : ℕ := tgetN 95080572163941 4 i

def BW (i : ℕ) : ℕ := tgetN 152543187850326 4 i

def CW (s i : ℕ) : ℕ := tgetN (CcT s) 4 i

theorem A_W (i : Fin 12) : Ac i = (AW i.val : ℤ) - 8 := by rw [Ac, tget, Int.subNatNat_eq_coe]; rfl

theorem B_W (i : Fin 12) : Bc i = (BW i.val : ℤ) - 8 := by rw [Bc, tget, Int.subNatNat_eq_coe]; rfl

theorem C_W (s : Fin 8) (i : Fin 12) : Cc s i = (CW s.val i.val : ℤ) - 8 := by rw [Cc, tget, Int.subNatNat_eq_coe]; rfl

def gcV (k : ℕ) : ℕ := ctabN 15031893 2 k

def gcN (k : ℕ) : ℤ := (gcV k : ℤ)

def gc (i : Fin 12) : ℤ := gcN i.val

def ApV (k : ℕ) : ℕ := ctabN 19675105416 3 k

def ApN (k : ℕ) : ℤ := (ApV k : ℤ) - 3

def Ap (i : Fin 12) : ℤ := ApN i.val

def BpV (k : ℕ) : ℕ := ctabN 76383682498578 4 k

def BpN (k : ℕ) : ℤ := (BpV k : ℤ) - 4

def Bp (i : Fin 12) : ℤ := BpN i.val

def alV (k : ℕ) : ℕ := ctabN 1190280 2 k

def alN (k : ℕ) : ℤ := (alV k : ℤ) - 1

def al (i : Fin 12) : ℤ := alN i.val

def beV (k : ℕ) : ℕ := ctabN 6653010 2 k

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
def par (s : Fin 8) (i : Fin 12) (c u : ℤ) : V :=
  (al i * c + Bp i * u, be i * c - Ap i * u, s)

theorem pot_par (s : Fin 8) (i j : Fin 12) (c u : ℤ) :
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

theorem par_inj (s : Fin 8) (i : Fin 12) (c : ℤ) : Function.Injective (par s i c) := by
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
(pot_i ≤ pot_j) plus cf0 times (4 ≤ pot_i) is a contradiction, for every class. -/

def cf1V (k : ℕ) : ℕ := ctabN 257620048597336304040799848665252591669588738849751993259031970632500237565095363865410961100617583027340997578676568837742347195950107103149333910931829734093603970494464 4 k

def cf2V (k : ℕ) : ℕ := ctabN 68199636236441567871276907870568745517362858013275945180714481849043719147210449683336402326529648055592778393296797344008194162046433126381742361428332647351864432689664 4 k

def cf3V (k : ℕ) : ℕ := ctabN 46756005791852112017026156720136737828340495437363958304797533510779469087170160478239569736431226924943495465650642364154549312 3 k

def cf0V (k : ℕ) : ℕ := ctabN 487473505728415739450313257277796060277901307406042260481476409794440462621864519508704021304524582767046435793237120467312837646143109355428800876955370631519031853056 4 k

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
def certC (s : Fin 8) (i j : Fin 12) : Prop :=
  let h := i - 1
  let k := i + 1
  0 < cf1 i j * (Cc s h - Cc s i + (if h < i then 1 else 0)) +
    cf2 i j * (Cc s k - Cc s i + (if k < i then 1 else 0)) + cf3 i j * (Cc s i - Cc s j) +
    cf0 i j * (4 - Cc s i)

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
    (Nat.add (Nat.add (Nat.add (Nat.mul (cf1V (Nat.add j (Nat.mul 12 i))) (Nat.add (CW s (prevF i)) (ehV i))) (Nat.mul (cf2V (Nat.add j (Nat.mul 12 i))) (Nat.add (CW s (nextF i)) (ekV i)))) (Nat.mul (cf3V (Nat.add j (Nat.mul 12 i))) (CW s i))) (Nat.mul (cf0V (Nat.add j (Nat.mul 12 i))) 12))

def certGK : PLift ((allR 12 fun i => allR 12 fun j => nearB i j || certGN i j) = true) :=
  ⟨by decide +kernel⟩

/-- The constant parts of the certificates for class s. -/
noncomputable def certS (s : ℕ) : Bool := allR 12 fun i => allR 12 fun j => nearB i j || certCN s i j

/-! The constant parts, checked by the kernel in pieces of consecutive classes. -/

def certCK0 : PLift (allI 0 8 certS = true) :=
  ⟨by decide +kernel⟩

theorem cert_ok (s : ℕ) (hs : s < 8) : certS s = true := by
  exact allI_get _ _ _ certCK0.down s (by omega) (by omega)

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
theorem certC_ok (s : Fin 8) (i j : Fin 12) (e1 : j ≠ i - 1) (e2 : j ≠ i) (e3 : j ≠ i + 1) :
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
def lev (s : Fin 8) (i : Fin 12) (n : ℤ) : ℤ := (n - Cc s i) / gc i

theorem lev_mul (s : Fin 8) (i : Fin 12) (n : ℤ) (hd : (n - Cc s i) % gc i = 0) :
    gc i * lev s i n = n - Cc s i :=
  Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hd)

/-- The bound R in Dm i j * u ≤ R that says pot_j ≤ n - [j < i] on the piece (s, i). -/
def Rb (s : Fin 8) (i j : Fin 12) (n : ℤ) : ℤ :=
  n - (if j < i then 1 else 0) - ka i j * lev s i n - Cc s j

def hi (s : Fin 8) (i : Fin 12) (n : ℤ) : ℤ := Rb s i (i - 1) n / Dm i (i - 1)

def lo (s : Fin 8) (i : Fin 12) (n : ℤ) : ℤ := -(Rb s i (i + 1) n / (-Dm i (i + 1)))

theorem pot_le_iff (s : Fin 8) (i j : Fin 12) (n u : ℤ) :
    pot (par s i (lev s i n) u) j ≤ n - (if j < i then 1 else 0) ↔ Dm i j * u ≤ Rb s i j n := by
  rw [pot_par, Rb]
  constructor <;> intro h <;> linarith

theorem le_hi_iff (s : Fin 8) (i : Fin 12) (n u : ℤ) :
    u ≤ hi s i n ↔ Dm i (i - 1) * u ≤ Rb s i (i - 1) n := by
  rw [hi, Int.le_ediv_iff_mul_le (orient i).1, mul_comm]

theorem lo_le_iff (s : Fin 8) (i : Fin 12) (n u : ℤ) :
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

theorem pot_par_self (s : Fin 8) (i : Fin 12) (n u : ℤ) (hd : (n - Cc s i) % gc i = 0) :
    pot (par s i (lev s i n) u) i = n := by
  rw [pot_par, ka_self, Dm_self, lev_mul s i n hd]
  ring

/-- From n = 4 on, the points of the interval [lo, hi] are the piece. -/
theorem par_piece (s : Fin 8) (i : Fin 12) (n u : ℤ) (hn : 4 ≤ n)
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
  exact farkas4 (par s i (lev s i n) u) (i - 1) i (i + 1) j _ _ 4 _ _ _ _ ⟨c1, c2, c3, c0⟩ cx cy cc
    (by rw [hi']; exact hh) (by rw [hi']; exact hk) f3 (by rw [hi']; exact hn)

/-- The class constants lie in [-3, 3]: a natural-number check. -/
def cbK : PLift ((allR 8 fun s => allR 12 fun i => Nat.ble (CW s i) 11 && Nat.ble 8 (Nat.add (CW s i) 3)) = true) :=
  ⟨by decide +kernel⟩

theorem Cbound (s : Fin 8) (j : Fin 12) : -3 ≤ Cc s j ∧ Cc s j ≤ 3 := by
  have h := (allR_iff _ _).1 ((allR_iff _ _).1 cbK.down s.val s.isLt) j.val j.isLt
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.add_eq] at h
  rw [C_W]
  omega

/-- The box that holds the sphere F = n. -/
noncomputable def Bx (n : ℤ) : Finset V :=
  Finset.Icc (-(1 * n + 3)) (1 * n + 3) ×ˢ
    (Finset.Icc (-(1 * n + 3)) (1 * n + 3) ×ˢ Finset.univ)

/-! Weighted pairs of facets whose gradients add up to a multiple of an axis direction. -/

def box_pairsK : PLift (1 * Ac 5 + 0 * Ac 5 = 3 ∧ 1 * Bc 5 + 0 * Bc 5 = 0 ∧
    1 * Ac 11 + 0 * Ac 11 = (-3) ∧ 1 * Bc 11 + 0 * Bc 11 = 0 ∧
    1 * Ac 8 + 1 * Ac 9 = 0 ∧ 1 * Bc 8 + 1 * Bc 9 = 7 ∧
    1 * Ac 2 + 1 * Ac 3 = 0 ∧ 1 * Bc 2 + 1 * Bc 3 = (-7)) :=
  ⟨by decide +kernel⟩

theorem box_pairs : 1 * Ac 5 + 0 * Ac 5 = 3 ∧ 1 * Bc 5 + 0 * Bc 5 = 0 ∧
    1 * Ac 11 + 0 * Ac 11 = (-3) ∧ 1 * Bc 11 + 0 * Bc 11 = 0 ∧
    1 * Ac 8 + 1 * Ac 9 = 0 ∧ 1 * Bc 8 + 1 * Bc 9 = 7 ∧
    1 * Ac 2 + 1 * Ac 3 = 0 ∧ 1 * Bc 2 + 1 * Bc 3 = (-7) := box_pairsK.down

/-- Each weighted pair of facets bounds one coordinate by F. -/
theorem coord_le (x y : ℤ) (s : Fin 8) :
    3 * x ≤ 1 * F (x, y, s) + 3 ∧
    3 * (-x) ≤ 1 * F (x, y, s) + 3 ∧
    7 * y ≤ 2 * F (x, y, s) + 6 ∧
    7 * (-y) ≤ 2 * F (x, y, s) + 6 := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩ := box_pairs
  have e0 : 1 * pot (x, y, s) 5 + 0 * pot (x, y, s) 5 =
      3 * x + 1 * Cc s 5 + 0 * Cc s 5 := by
    simp only [pot]; linear_combination x * p1 + y * p2
  have q0 := le_F (x, y, s) 5
  have r0 := le_F (x, y, s) 5
  have k0 := Cbound s 5
  have l0 := Cbound s 5
  have e1 : 1 * pot (x, y, s) 11 + 0 * pot (x, y, s) 11 =
      3 * (-x) + 1 * Cc s 11 + 0 * Cc s 11 := by
    simp only [pot]; linear_combination x * p3 + y * p4
  have q1 := le_F (x, y, s) 11
  have r1 := le_F (x, y, s) 11
  have k1 := Cbound s 11
  have l1 := Cbound s 11
  have e2 : 1 * pot (x, y, s) 8 + 1 * pot (x, y, s) 9 =
      7 * y + 1 * Cc s 8 + 1 * Cc s 9 := by
    simp only [pot]; linear_combination x * p5 + y * p6
  have q2 := le_F (x, y, s) 8
  have r2 := le_F (x, y, s) 9
  have k2 := Cbound s 8
  have l2 := Cbound s 9
  have e3 : 1 * pot (x, y, s) 2 + 1 * pot (x, y, s) 3 =
      7 * (-y) + 1 * Cc s 2 + 1 * Cc s 3 := by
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
noncomputable def PF (s : Fin 8) (i : Fin 12) (n : ℤ) : Finset V :=
  (Bx n).filter (fun v => v.2.2 = s ∧ F v = n ∧ fi v = i)

theorem piece_eq (s : Fin 8) (i : Fin 12) (n : ℤ) (hn : 4 ≤ n) :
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
def inner (s : Fin 8) (i : Fin 12) (n : ℤ) : ℤ :=
  if (n - Cc s i) % gc i = 0 then hi s i n + 1 - lo s i n else 0

theorem card_piece (s : Fin 8) (i : Fin 12) (n : ℤ) (hn : 4 ≤ n) :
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

theorem cnt_eq_sum (n : ℤ) : cnt n = ∑ p : Fin 8 × Fin 12, (PF p.1 p.2 n).card := by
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
def S (n : ℤ) : ℤ := ∑ p : Fin 8 × Fin 12, inner p.1 p.2 n

/-! Shifting n by 420 = gc i * Lq i moves each quotient of a piece length by an integer. -/

def LqV (k : ℕ) : ℕ := ctabN 88996526909189774299408435988900 9 k

def LqN (k : ℕ) : ℤ := (LqV k : ℤ)

def Lq (i : Fin 12) : ℤ := LqN i.val

def mhV (k : ℕ) : ℕ := ctabN 133147269834058604093155787827200 9 k

def mhN (k : ℕ) : ℤ := (mhV k : ℤ) - 140

def mh (i : Fin 12) : ℤ := mhN i.val

def mkV (k : ℕ) : ℕ := ctabN 106864089635972044130173660954960 9 k

def mkN (k : ℕ) : ℤ := (mkV k : ℤ) - 168

def mk (i : Fin 12) : ℤ := mkN i.val

def shift_okK : PLift (∀ i : Fin 12, (420 : ℤ) = gc i * Lq i ∧ 420 - ka i (i - 1) * Lq i = Dm i (i - 1) * mh i ∧ 420 - ka i (i + 1) * Lq i = (-Dm i (i + 1)) * mk i) :=
  ⟨by decide +kernel⟩

theorem shift_ok : ∀ i : Fin 12, (420 : ℤ) = gc i * Lq i ∧ 420 - ka i (i - 1) * Lq i = Dm i (i - 1) * mh i ∧ 420 - ka i (i + 1) * Lq i = (-Dm i (i + 1)) * mk i := shift_okK.down

theorem inner_shift (s : Fin 8) (i : Fin 12) (n : ℤ) :
    inner s i (n + 420) = inner s i n + (if (n - Cc s i) % gc i = 0 then mh i + mk i else 0) := by
  obtain ⟨e0, e1, e2⟩ := shift_ok i
  have hg := (prim i).2.2.1
  have hx : n + 420 - Cc s i = (n - Cc s i) + gc i * Lq i := by linear_combination e0
  have hm : (n + 420 - Cc s i) % gc i = (n - Cc s i) % gc i := by
    rw [hx, Int.add_mul_emod_self_left]
  have hl : lev s i (n + 420) = lev s i n + Lq i := by
    rw [lev, lev, hx, Int.add_mul_ediv_left _ _ (ne_of_gt hg)]
  have r1 : Rb s i (i - 1) (n + 420) = Rb s i (i - 1) n + Dm i (i - 1) * mh i := by
    rw [← e1]; simp only [Rb, hl]; ring
  have r2 : Rb s i (i + 1) (n + 420) = Rb s i (i + 1) n + (-Dm i (i + 1)) * mk i := by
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
  ∑ q : Fin 8 × Fin 12, (if (n - Cc q.1 q.2) % gc q.2 = 0 then mh q.2 + mk q.2 else 0)

theorem S_shift (n : ℤ) : S (n + 420) = S n + Gs n := by
  simp only [S, Gs, inner_shift, Finset.sum_add_distrib]

theorem Gs_periodic (x q : ℤ) : Gs (x + 420 * q) = Gs x := by
  simp only [Gs]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  have e : x + 420 * q - Cc r.1 r.2 = (x - Cc r.1 r.2) + gc r.2 * (Lq r.2 * q) := by
    linear_combination q * (shift_ok r.2).1
  rw [e, Int.add_mul_emod_self_left]

/-! ## The period in natural numbers

On the line of facet i a piece length is (uh i c + vh)/dh i + (uk i c + vk)/dk i + 1 at level c. From
the window start, n = 4 + r with r < 420: the level is QQ - 0 + tauN with tauN = (PP + r) / gc i, on
the levels with gc i ∣ PP + r, and the two numerators plus dh i WH, dk i WK are the natural numbers
numH, numK (`piece_facts`, `inner_nat`). -/

def uhPV (k : ℕ) : ℕ := ctabN 4752520 2 k

def uhMV (k : ℕ) : ℕ := ctabN 1122578 2 k

def ukPV (k : ℕ) : ℕ := ctabN 2236962 2 k

def ukMV (k : ℕ) : ℕ := ctabN 294984 2 k

def dhV (k : ℕ) : ℕ := ctabN 20362899310 3 k

def dkV (k : ℕ) : ℕ := ctabN 21067282925 3 k

def mhkV (k : ℕ) : ℕ := ctabN 10619562573132612772626460 7 k

def uh (i : Fin 12) : ℤ := (uhPV i.val : ℤ) - uhMV i.val

def uk (i : Fin 12) : ℤ := (ukPV i.val : ℤ) - ukMV i.val

def dh (i : Fin 12) : ℤ := dhV i.val

def dk (i : Fin 12) : ℤ := dkV i.val

def tab_facetK : PLift (∀ i : Fin 12, uh i = gc i - ka i (i - 1) ∧ dh i = Dm i (i - 1) ∧ uk i = gc i - ka i (i + 1) ∧ dk i = -Dm i (i + 1) ∧ (mhkV i.val : ℤ) = mh i + mk i) :=
  ⟨by decide +kernel⟩

theorem tab_facet : ∀ i : Fin 12, uh i = gc i - ka i (i - 1) ∧ dh i = Dm i (i - 1) ∧ uk i = gc i - ka i (i + 1) ∧ dk i = -Dm i (i + 1) ∧ (mhkV i.val : ℤ) = mh i + mk i := tab_facetK.down

def PP (s i : ℕ) : ℕ := ctabN 393181074275621159263171025699184330293062451959814948864 2 (Nat.add i (Nat.mul 12 s))

def QQ (s i : ℕ) : ℕ := ctabN 73267771260312673513383849396082294062373238851552650136962591791316622295959042827914 3 (Nat.add i (Nat.mul 12 s))

def AH (s i : ℕ) : ℕ := ctabN 48934247712656740159474168558513504392663156079776849428786412137821093500299494227238597463637114483635722928419 4 (Nat.add i (Nat.mul 12 s))

def AK (s i : ℕ) : ℕ := ctabN 321222097325105359943508171426737582092465393034356904089113603368607918449704066656499474390135023165543302899011 4 (Nat.add i (Nat.mul 12 s))

def WH (s i : ℕ) : ℕ := ctabN 2511122611185033206058568165558415507948128559214252233598771506896501866550956126867373074535157203740770074967202333367091814024276214453991749980336029026506838320453224564608843224895537266319999071757144022069893094647857293 8 (Nat.add i (Nat.mul 12 s))

def WK (s i : ℕ) : ℕ := ctabN 9809192717496863212794632269112407791583642172356225065902822796479865378550304453411733333540087601749519489162495595219681903667713226670458562273261031694482126239662738823753005408156135852529611023753117405372772956285184 8 (Nat.add i (Nat.mul 12 s))

/-- The constants of every piece at the window start, a natural-number check. -/
noncomputable def pieceOK : Bool :=
  allR 8 fun s => allR 12 fun i =>
    Nat.blt (PP s i) (gcV i) &&
    Nat.beq 12 (Nat.add (Nat.add (Nat.mul (gcV i) (QQ s i)) (PP s i)) (CW s i)) &&
    Nat.beq (Nat.add (Nat.add (Nat.add (Nat.add (AH s i) (Nat.mul (uhMV i) (QQ s i))) (CW s (prevF i))) (ehV i)) (Nat.mul (uhMV i) (LqV i)))
      (Nat.add (Nat.add (Nat.mul (uhPV i) (QQ s i)) (CW s i)) (Nat.mul (dhV i) (WH s i))) &&
    Nat.beq (Nat.add (Nat.add (Nat.add (Nat.add (AK s i) (Nat.mul (ukMV i) (QQ s i))) (CW s (nextF i))) (ekV i)) (Nat.mul (ukMV i) (LqV i)))
      (Nat.add (Nat.add (Nat.mul (ukPV i) (QQ s i)) (CW s i)) (Nat.mul (dkV i) (WK s i)))

def pieceOK_eqK : PLift (pieceOK = true) :=
  ⟨by decide +kernel⟩

theorem pieceOK_eq : pieceOK = true := pieceOK_eqK.down

theorem piece_facts (s : Fin 8) (i : Fin 12) :
    PP s.val i.val < gcV i.val ∧
    (4 : ℤ) - Cc s i = gc i * ((QQ s.val i.val : ℤ) - 0) + PP s.val i.val ∧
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

/-- Piece (s, i) at n = 4 + r: the level step, whether the level has points, the two numerators
shifted by WH and WK, and the length plus WH + WK. -/
def tauN (s i r : ℕ) : ℕ := Nat.div (Nat.add (PP s i) r) (gcV i)

def divN (s i r : ℕ) : Bool := Nat.beq (Nat.mod (Nat.add (PP s i) r) (gcV i)) 0

def numH (s i r : ℕ) : ℕ :=
  Nat.add (Nat.add (AH s i) (Nat.mul (uhPV i) (tauN s i r))) (Nat.mul (uhMV i) (Nat.sub (LqV i) (tauN s i r)))

def numK (s i r : ℕ) : ℕ :=
  Nat.add (Nat.add (AK s i) (Nat.mul (ukPV i) (tauN s i r))) (Nat.mul (ukMV i) (Nat.sub (LqV i) (tauN s i r)))

def lenN (s i r : ℕ) : ℕ := Nat.add (Nat.add (Nat.div (numH s i r) (dhV i)) (Nat.div (numK s i r) (dkV i))) 1

def wN (s i : ℕ) : ℕ := Nat.add (WH s i) (WK s i)

/-- The length of piece (s, i) at 4 + r from its natural-number form. -/
def innerZ (s i r : ℕ) : ℤ := if divN s i r = true then (lenN s i r : ℤ) - (wN s i : ℤ) else 0

theorem ediv_shift (X : ℤ) (N W d : ℕ) (hd : 0 < d) (h : X + d * W = N) :
    X / d = ((N / d : ℕ) : ℤ) - W := by
  rw [Int.natCast_ediv, show X = (N : ℤ) + (-(W : ℤ)) * d by linear_combination h,
    Int.add_mul_ediv_right _ _ (by exact_mod_cast hd.ne')]
  ring

theorem div_nat (s : Fin 8) (i : Fin 12) (r : ℕ) :
    ((4 : ℤ) + r - Cc s i) % gc i = 0 ↔ divN s.val i.val r = true := by
  obtain ⟨-, hQ, -, -⟩ := piece_facts s i
  rw [show (4 : ℤ) + r - Cc s i = ((PP s.val i.val + r : ℕ) : ℤ) + gc i * ((QQ s.val i.val : ℤ) - 0) by
    push_cast; linear_combination hQ, Int.add_mul_emod_self_left]
  simp only [divN, Nat.beq_eq, Nat.add_eq, nmod]
  rw [show gc i = ((gcV i.val : ℕ) : ℤ) from rfl, ← Int.natCast_emod, Nat.cast_eq_zero]

theorem inner_nat (s : Fin 8) (i : Fin 12) (r : ℕ) (hr : r < 420) :
    inner s i ((4 : ℤ) + r) = innerZ s.val i.val r := by
  obtain ⟨hP, hQ, hAh, hAk⟩ := piece_facts s i
  obtain ⟨f1, f2, f3, f4, -⟩ := tab_facet i
  obtain ⟨o1, o2⟩ := orient i
  have hL : (420 : ℤ) = gc i * Lq i := (shift_ok i).1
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
      have h2 : 420 = gcV i.val * LqV i.val := by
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
    have hl : lev s i ((4 : ℤ) + r) = ((QQ s.val i.val : ℤ) - 0) + tauN s.val i.val r := by
      rw [lev, show (4 : ℤ) + r - Cc s i = gc i * (((QQ s.val i.val : ℤ) - 0) + tauN s.val i.val r) by
        linear_combination hQ + hτg, Int.mul_ediv_cancel_left _ (ne_of_gt (prim i).2.2.1)]
    have hka : ka i (i - 1) = gc i - uh i := by linarith
    have hkb : ka i (i + 1) = gc i - uk i := by linarith
    have kh : Rb s i (i - 1) ((4 : ℤ) + r) + (dhV i.val : ℤ) * (WH s.val i.val : ℤ) =
        (numH s.val i.val r : ℤ) := by
      simp only [numH, Nat.add_eq, Nat.mul_eq, Nat.sub_eq]
      push_cast [Nat.cast_sub hτ]
      rw [Rb, hl, hka]
      simp only [uh, dh] at hAh ⊢
      linear_combination hQ + hτg - hAh
    have kk : Rb s i (i + 1) ((4 : ℤ) + r) + (dkV i.val : ℤ) * (WK s.val i.val : ℤ) =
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

def dtabV (k : ℕ) : ℕ := ctabN 56988062896240281852300056303378263584500293608246684472939691427711357324726085830994077518064361324798177347406992994919700434009596130629061009683959191403489310084310675835466645872619565027365537876043930522531563585886068883513991709013030886376153098405346563552477284493495159391026023438580850306308440428869393315943831094683081909558888473864307367297700499711749274181327707745821439245255998508636728687732140469323725897406901100716374473059302147291738707476544802058166139124347574765050212396095457918895460482603335309755428136666978242319049633120765273164775086966891624976270750647590430074266035323457169869589782628480408302925708385597988015095081128418094427152669530104811613924993408231252232096550724926418970013515686213757573192541894023412915140725307274662420480211618388946888025368788020437920010516259461161759559901186398511635439738765028467625032419743741495348097412892239484095036962745443858897457311227411077017859809220247326628033669668852085483457159180115744331454354793093455560132275173828739524798760266893986670338171333443203711627970350937410949746646530426832784055706362194903583554682915542890681116158669866664315317839877642375927330733927617858781863863978883003253972602900173337028568172605321396548742314147723288776654806082773391340113107474650283620491392300430227005770471551330656961967820674042805367360240232541787308898150 11 k

def tblV (k : ℕ) : ℕ := ctabN 57156071119625203065826963382416232528833145513340121437348919859413999064066593713268963099440442694035927047240669239483685682463387075457629712457087688411725117979061147446827075152996366716522533417761345572076890558459246411217296164112154219754506849807687096159173963906700907342788849723558439485320607972988034975274115687320449682559046985162073831447718987255324065298764845602238918423764569519797454252680080599098783765293778330450972233677599051035026187077741722727335331756233761555163453682523313918085584556644975932906857759412227081236990944954721521126624182100276174403353879450653798686644130768962522421377214848540165539239521324514180600241937760166379549377065495525486565259721100947889342399686265047434742656355905871806863829879281903951236790017706534731093971936080630116162543316776364160896106225861605737629484008005241025756480792644163856618179334670465429237802613512324486051326693468114227788095575441847790461148367865906154054698481071442438501356341904460306835212222127359099618456930618335231289963993854372294692522876565033132618744328501887297392724042304147673493415116323927316436214808867289250302104684390479715483203559793654250081387273673077551416952241446147999132143712223117732078896632804900465569256477858346757551259344981084372999672857453111412432371144840399893602261797627575562701114009138148950800771839534563277072789512 11 k

def initV (k : ℕ) : ℕ := ctabN 33 3 k

/-- The step of the closed form at residue t mod 420. -/
def dv (t : ℕ) : ℕ := dtabV (t % 420)

/-- The sequence in closed form: b(n + 420) = b(n) + dv (n - 2) for n ≥ 2. -/
def b (n : ℕ) : ℕ :=
  if n < 2 then initV n else dv (n - 2) * ((n - 2) / 420) + tblV ((n - 2) % 420)

theorem b_step (n : ℕ) (hn : 2 ≤ n) : b (n + 420) = b n + dv (n - 2) := by
  rw [b, b, if_neg (show ¬ (n + 420 < 2) by omega), if_neg (show ¬ (n < 2) by omega),
    show n + 420 - 2 = n - 2 + 420 by omega, dv, dv, Nat.add_mod_right,
    Nat.add_div_right _ (by norm_num : 0 < 420)]
  ring

theorem b_shift (n : ℕ) (hn : 2 ≤ n) : b (n + 420) = b n + 1 * dv (n - 2) := by
  rw [b, b, if_neg (show ¬ (n + 420 < 2) by omega), if_neg (show ¬ (n < 2) by omega),
    show n + 420 - 2 = n - 2 + 420 * 1 by omega, dv, dv, Nat.add_mul_mod_self_left,
    Nat.add_mul_div_left _ _ (by norm_num : 0 < 420)]
  ring

/-- b on the residue class of 2 + j mod 420. -/
theorem b_res (k j : ℕ) (hj : j < 420) : b (420 * k + (2 + j)) = dv j * k + tblV j := by
  rw [b, if_neg (show ¬ (420 * k + (2 + j) < 2) by omega),
    show 420 * k + (2 + j) - 2 = j + 420 * k by omega, dv, dv, Nat.add_mul_mod_self_left,
    Nat.add_mul_div_left _ _ (by norm_num : 0 < 420), Nat.mod_eq_of_lt hj, Nat.div_eq_of_lt hj]
  ring

/-- The window at n = 4 + r: every piece length is nonnegative, the closed form agrees with b, and
the growth over 420 terms agrees with the steps. -/
noncomputable def periodR (r : ℕ) : Bool :=
  (allR 8 fun s => allR 12 fun i => !divN s i r || Nat.ble (wN s i) (lenN s i r)) &&
    Nat.beq (sumR 8 fun s => sumR 12 fun i => cond (divN s i r) (Nat.sub (lenN s i r) (wN s i)) 0)
      (b (Nat.add 4 r)) &&
    Nat.beq (sumR 8 fun s => sumR 12 fun i => cond (divN s i r) (mhkV i) 0)
      (Nat.mul 1 (dv (Nat.add 2 r)))

/-! The window n = 4, ..., 423, checked by the kernel in pieces of consecutive levels. -/

def periodK0 : PLift (allI 0 15 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK1 : PLift (allI 15 15 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK2 : PLift (allI 30 15 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK3 : PLift (allI 45 15 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK4 : PLift (allI 60 15 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK5 : PLift (allI 75 15 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK6 : PLift (allI 90 15 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK7 : PLift (allI 105 15 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK8 : PLift (allI 120 15 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK9 : PLift (allI 135 15 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK10 : PLift (allI 150 15 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK11 : PLift (allI 165 15 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK12 : PLift (allI 180 15 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK13 : PLift (allI 195 15 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK14 : PLift (allI 210 15 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK15 : PLift (allI 225 15 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK16 : PLift (allI 240 15 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK17 : PLift (allI 255 15 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK18 : PLift (allI 270 15 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK19 : PLift (allI 285 15 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK20 : PLift (allI 300 15 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK21 : PLift (allI 315 15 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK22 : PLift (allI 330 15 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK23 : PLift (allI 345 15 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK24 : PLift (allI 360 15 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK25 : PLift (allI 375 15 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK26 : PLift (allI 390 15 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK27 : PLift (allI 405 15 periodR = true) :=
  ⟨by decide +kernel⟩

theorem period_facts (r : ℕ) (hr : r < 420) :
    (∀ s, s < 8 → ∀ i, i < 12 → divN s i r = true → wN s i ≤ lenN s i r) ∧
    (sumR 8 fun s => sumR 12 fun i => cond (divN s i r) (lenN s i r - wN s i) 0) = b (4 + r) ∧
    (sumR 8 fun s => sumR 12 fun i => cond (divN s i r) (mhkV i) 0) = 1 * dv (2 + r) := by
  have h : periodR r = true := by
    rcases (show r < 15 ∨ (15 ≤ r ∧ r < 30) ∨ (30 ≤ r ∧ r < 45) ∨ (45 ≤ r ∧ r < 60) ∨ (60 ≤ r ∧ r < 75) ∨ (75 ≤ r ∧ r < 90) ∨ (90 ≤ r ∧ r < 105) ∨ (105 ≤ r ∧ r < 120) ∨ (120 ≤ r ∧ r < 135) ∨ (135 ≤ r ∧ r < 150) ∨ (150 ≤ r ∧ r < 165) ∨ (165 ≤ r ∧ r < 180) ∨ (180 ≤ r ∧ r < 195) ∨ (195 ≤ r ∧ r < 210) ∨ (210 ≤ r ∧ r < 225) ∨ (225 ≤ r ∧ r < 240) ∨ (240 ≤ r ∧ r < 255) ∨ (255 ≤ r ∧ r < 270) ∨ (270 ≤ r ∧ r < 285) ∨ (285 ≤ r ∧ r < 300) ∨ (300 ≤ r ∧ r < 315) ∨ (315 ≤ r ∧ r < 330) ∨ (330 ≤ r ∧ r < 345) ∨ (345 ≤ r ∧ r < 360) ∨ (360 ≤ r ∧ r < 375) ∨ (375 ≤ r ∧ r < 390) ∨ (390 ≤ r ∧ r < 405) ∨ 405 ≤ r by omega) with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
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
  simp only [periodR, Bool.and_eq_true, Nat.beq_eq, Nat.add_eq, Nat.mul_eq, Nat.sub_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨fun s hs i hi hd => ?_, h2, h3⟩
  have h4 := (allR_iff _ _).1 ((allR_iff _ _).1 h1 s hs) i hi
  rw [hd] at h4
  simpa using h4

theorem innerZ_eq (s i r : ℕ) (hs : s < 8) (hi : i < 12) (hr : r < 420) :
    innerZ s i r = ((cond (divN s i r) (lenN s i r - wN s i) 0 : ℕ) : ℤ) := by
  rw [innerZ]
  cases hd : divN s i r
  · simp
  · rw [if_pos rfl, cond_true, Nat.cast_sub ((period_facts r hr).1 s hs i hi hd)]

theorem sumR2 (f : ℕ → ℕ → ℕ) :
    ((sumR 8 fun s => sumR 12 fun i => f s i : ℕ) : ℤ) = ∑ q : Fin 8 × Fin 12, (f q.1.val q.2.val : ℤ) := by
  rw [Fintype.sum_prod_type, sumR_eq, Nat.cast_sum,
    ← Fin.sum_univ_eq_sum_range (fun s => ((sumR 12 fun i => f s i : ℕ) : ℤ)) 8]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [sumR_eq, Nat.cast_sum, ← Fin.sum_univ_eq_sum_range (fun i => (f s.val i : ℤ)) 12]

theorem S_window (r : ℕ) (hr : r < 420) : S ((4 : ℤ) + r) = b (4 + r) := by
  have h := congrArg (Nat.cast : ℕ → ℤ) (period_facts r hr).2.1
  rw [sumR2] at h
  rw [← h, S]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  rw [inner_nat q.1 q.2 r hr, innerZ_eq _ _ _ q.1.isLt q.2.isLt hr]

theorem Gs_window (r : ℕ) (hr : r < 420) : Gs ((4 : ℤ) + r) = ((1 * dv (2 + r) : ℕ) : ℤ) := by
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

/-- Every piece length is nonnegative from n = 4 on: checked on one period, then shifted. -/
theorem inner_nonneg (s : Fin 8) (i : Fin 12) (n : ℤ) (hn : 4 ≤ n) : 0 ≤ inner s i n := by
  obtain ⟨t, rfl⟩ : ∃ t : ℕ, n = 4 + t := ⟨(n - 4).toNat, by omega⟩
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    by_cases ht : t < 420
    · rw [inner_nat s i t ht, innerZ_eq _ _ _ s.isLt i.isLt ht]
      exact Nat.cast_nonneg _
    · have := ih (t - 420) (by omega) (by omega)
      have e : (4 : ℤ) + t = (4 + (t - 420 : ℕ)) + 420 := by
        push_cast [Nat.cast_sub (by omega : 420 ≤ t)]; ring
      rw [e, inner_shift]
      have hpos : 0 ≤ mh i + mk i := by
        rw [← (tab_facet i).2.2.2.2]
        exact Nat.cast_nonneg _
      split_ifs <;> linarith

theorem cnt_eq_S (n : ℤ) (hn : 4 ≤ n) : (cnt n : ℤ) = S n := by
  rw [cnt_eq_sum, S, Nat.cast_sum]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [card_piece p.1 p.2 n hn]
  exact Int.toNat_of_nonneg (inner_nonneg p.1 p.2 n hn)

/-- The growth of b over 420 terms is that of S, from the window by periodicity. -/
theorem grow (n : ℕ) (hn : 4 ≤ n) : (1 : ℤ) * (dv (n - 2) : ℤ) = Gs n := by
  have hr : (n - 4) % 420 < 420 := Nat.mod_lt _ (by norm_num)
  have e1 : (n : ℤ) = ((4 : ℤ) + (((n - 4) % 420 : ℕ) : ℤ)) + 420 * (((n - 4) / 420 : ℕ) : ℤ) := by
    omega
  have e2 : dv (n - 2) = dv (2 + (n - 4) % 420) := by
    simp only [dv]
    congr 1
    omega
  rw [e1, Gs_periodic, Gs_window _ hr, e2]
  push_cast
  ring

theorem S_eq_b (n : ℕ) (hn : 4 ≤ n) : S n = b n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n < 424
    · obtain ⟨r, rfl⟩ : ∃ r, n = 4 + r := ⟨n - 4, by omega⟩
      push_cast
      exact S_window r (by omega)
    · have h1 := ih (n - 420) (by omega) (by omega)
      have h2 := S_shift ((n - 420 : ℕ) : ℤ)
      have h3 := b_shift (n - 420) (by omega)
      have h4 := grow (n - 420) (by omega)
      rw [show n - 420 + 420 = n by omega] at h3
      rw [show ((n - 420 : ℕ) : ℤ) + 420 = n by omega] at h2
      rw [h2, h1, h3]
      push_cast
      linarith

/-! ## The small spheres

The points with F ≤ 3 lie in the box -2 ≤ x ≤ 2, -1 ≤ y ≤ 1 (`small_box`). In natural-number
coordinates a = x + 2, b = y + 1 every potential is PtN - NtN (`pot_box`), so F is their largest
difference FN (`F_FN`), and the kernel counts the box points on each level (`smallOK`). -/

theorem small_box (x y : ℤ) (s : Fin 8) (h : F (x, y, s) ≤ 3) :
    -2 ≤ x ∧ x ≤ 2 ∧ -1 ≤ y ∧ y ≤ 1 := by
  obtain ⟨b1, b2, b3, b4⟩ := coord_le x y s
  omega

/-- Potential i at the box point ((a : ℤ) - 2, (b : ℤ) - 1, s) is PtN i a b s - NtN i a b. -/
def PtN (i a b s : ℕ) : ℕ := Nat.add (Nat.add (Nat.add (Nat.mul (AW i) a) 24) (Nat.mul (BW i) b)) (CW s i)

def NtN (i a b : ℕ) : ℕ := Nat.add (Nat.add (Nat.add (Nat.mul (AW i) 2) (BW i)) 8) (Nat.add (Nat.mul 8 a) (Nat.mul 8 b))

theorem pot_box (a b : ℕ) (s : Fin 8) (i : Fin 12) :
    pot ((a : ℤ) - 2, (b : ℤ) - 1, s) i = (PtN i.val a b s.val : ℤ) - NtN i.val a b := by
  simp only [pot, PtN, NtN, A_W, B_W, C_W, Nat.add_eq, Nat.mul_eq]
  push_cast
  ring

/-- F at the box point (a, b, s), in natural numbers. -/
noncomputable def FN (a b s : ℕ) : ℕ := maxR 12 fun i => Nat.sub (PtN i a b s) (NtN i a b)

theorem F_FN (a b : ℕ) (s : Fin 8) : F ((a : ℤ) - 2, (b : ℤ) - 1, s) = (FN a b s.val : ℤ) := by
  have h0 := F_nonneg ((a : ℤ) - 2, (b : ℤ) - 1, s)
  simp only [FN, Nat.sub_eq]
  apply le_antisymm
  · obtain ⟨k, hk⟩ := F_attained ((a : ℤ) - 2, (b : ℤ) - 1, s)
    have h1 := pot_box a b s k
    have h2 := le_maxR 12 (fun i => PtN i a b s.val - NtN i a b) k.val k.isLt
    omega
  · have h3 : (maxR 12 fun i => PtN i a b s.val - NtN i a b) ≤
        (F ((a : ℤ) - 2, (b : ℤ) - 1, s)).toNat := by
      apply maxR_le
      intro k hk
      have h1 : pot ((a : ℤ) - 2, (b : ℤ) - 1, s) ⟨k, hk⟩ = (PtN k a b s.val : ℤ) - NtN k a b :=
        pot_box a b s ⟨k, hk⟩
      have h2 := le_F ((a : ℤ) - 2, (b : ℤ) - 1, s) ⟨k, hk⟩
      omega
    omega

/-- The number of box points with FN = f. -/
noncomputable def cntB (f : ℕ) : ℕ :=
  sumR 5 fun a => sumR 3 fun b => sumR 8 fun s => cond (Nat.beq (FN a b s) f) 1 0

/-- The small sphere f agrees with b. -/
noncomputable def smallR (f : ℕ) : Bool := Nat.beq (cntB f) (b f)

/-! The small spheres 2 .. 3, checked by the kernel in pieces of consecutive levels. -/

def smallK0 : PLift (allI 2 2 smallR = true) :=
  ⟨by decide +kernel⟩

theorem small_eq (n : ℕ) (h1 : 2 ≤ n) (h2 : n < 4) : cntB n = b n := by
  have h : smallR n = true := by
    exact allI_get _ _ _ smallK0.down n (by omega) (by omega)
  simpa only [smallR, Nat.beq_eq] using h

/-- The box points by natural-number coordinates. -/
def ib (q : ℕ × ℕ × Fin 8) : V := ((q.1 : ℤ) - 2, (q.2.1 : ℤ) - 1, q.2.2)

theorem ib_inj : Function.Injective ib := by
  rintro ⟨a, b, s⟩ ⟨a', b', s'⟩ h
  simp only [ib, Prod.mk.injEq] at h
  obtain ⟨h1, h2, rfl⟩ := h
  have e1 : a = a' := by omega
  have e2 : b = b' := by omega
  rw [e1, e2]

theorem cnt_small (f : ℕ) (hf : f ≤ 3) : cnt f = cntB f := by
  have hs : {v : V | F v = (f : ℤ)} = ↑(((Finset.range 5 ×ˢ (Finset.range 3 ×ˢ Finset.univ)).filter
      (fun q : ℕ × ℕ × Fin 8 => FN q.1 q.2.1 q.2.2.val = f)).image ib) := by
    ext ⟨x, y, s⟩
    simp only [Set.mem_ofPred_eq, Finset.coe_image, Finset.coe_filter, Set.mem_image, Finset.mem_product,
      Finset.mem_range, Finset.mem_univ, and_true, Prod.exists]
    constructor
    · intro h
      obtain ⟨hx1, hx2, hy1, hy2⟩ := small_box x y s (by omega)
      refine ⟨(x + 2).toNat, (y + 1).toNat, s, ⟨⟨by omega, by omega⟩, ?_⟩, ?_⟩
      · have e := F_FN (x + 2).toNat (y + 1).toNat s
        rw [show (((x + 2).toNat : ℕ) : ℤ) - 2 = x by omega,
          show (((y + 1).toNat : ℕ) : ℤ) - 1 = y by omega, h] at e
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
  rw [sumR_eq, ← Fin.sum_univ_eq_sum_range (fun s => cond (Nat.beq (FN a b s) f) 1 0) 8]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  dsimp only
  cases h : Nat.beq (FN a b s.val) f
  · rw [if_neg (Nat.ne_of_beq_eq_false h)]
    rfl
  · rw [if_pos (Nat.eq_of_beq_eq_true h)]
    rfl

/-! ## The coordination sequence

`a n` counts the level set F = n from n = 2 on (`a_eq_cnt`, from `a_eq_F`), and `small_vals`
lists the terms below 2. The terms from 2 to 3 are counted in the box, those from 4 on
are S(n), and all agree with the closed form b (`a_eq_b`). The step from n to n + 420, the closed form
per residue (`a_closed`), the controls, the recurrence and the g.f. follow, their base cases checked by
the kernel on b. -/

theorem a_eq_cnt (n : ℕ) (hn : 2 ≤ n) : a n = cnt n := by
  rw [a_eq_F n hn, cnt]
  congr 1
  ext v
  simp only [Set.mem_ofPred_eq]
  have := F_nonneg v
  omega

theorem a_eq_S (n : ℕ) (hn : 4 ≤ n) : (a n : ℤ) = S n := by
  rw [a_eq_cnt n (by omega)]
  exact cnt_eq_S n (by exact_mod_cast hn)

def smallR0K : PLift ((List.range 2).map b = [1, 4]) :=
  ⟨by decide +kernel⟩

theorem a_lt_R0 (n : ℕ) (hn : n < 2) : a n = b n := by
  have h : (List.range 2).map a = (List.range 2).map b := by
    rw [small_vals]
    exact smallR0K.down.symm
  exact List.map_inj_left.1 h n (List.mem_range.2 hn)

/-- The coordination sequence in closed form. -/
theorem a_eq_b (n : ℕ) : a n = b n := by
  rcases (show n < 2 ∨ (2 ≤ n ∧ n < 4) ∨ 4 ≤ n by omega) with h | ⟨h1, h2⟩ | h
  · exact a_lt_R0 n h
  · rw [a_eq_cnt n h1, cnt_small _ (by omega)]
    exact small_eq n h1 h2
  · have h1 := a_eq_S n h
    rw [S_eq_b n h] at h1
    exact_mod_cast h1

/-- The step a(n + 420) = a(n) + dv (n - 2) for n ≥ 2. -/
theorem a_step (n : ℕ) (hn : 2 ≤ n) : a (n + 420) = a n + dv (n - 2) := by
  rw [a_eq_b, a_eq_b]
  exact b_step n hn

/-! The steps and the values on one period, by the kernel in pieces of 8 residues, and the closed form
per residue on each piece. -/

def closedK0 : PLift (dv 0 = 1894 ∧ tblV 0 = 8 ∧ dv 1 = 1894 ∧ tblV 1 = 14 ∧ dv 2 = 1894 ∧ tblV 2 = 18 ∧ dv 3 = 2034 ∧ tblV 3 = 22 ∧ dv 4 = 1754 ∧ tblV 4 = 30 ∧ dv 5 = 2034 ∧ tblV 5 = 30 ∧ dv 6 = 1894 ∧ tblV 6 = 36 ∧ dv 7 = 1894 ∧ tblV 7 = 42) :=
  ⟨by decide +kernel⟩

def closedK1 : PLift (dv 8 = 1894 ∧ tblV 8 = 44 ∧ dv 9 = 2034 ∧ tblV 9 = 56 ∧ dv 10 = 1754 ∧ tblV 10 = 46 ∧ dv 11 = 2034 ∧ tblV 11 = 64 ∧ dv 12 = 1894 ∧ tblV 12 = 66 ∧ dv 13 = 1894 ∧ tblV 13 = 64 ∧ dv 14 = 1894 ∧ tblV 14 = 74 ∧ dv 15 = 2034 ∧ tblV 15 = 82) :=
  ⟨by decide +kernel⟩

def closedK2 : PLift (dv 16 = 1754 ∧ tblV 16 = 76 ∧ dv 17 = 2034 ∧ tblV 17 = 90 ∧ dv 18 = 1894 ∧ tblV 18 = 90 ∧ dv 19 = 1894 ∧ tblV 19 = 98 ∧ dv 20 = 1894 ∧ tblV 20 = 96 ∧ dv 21 = 2034 ∧ tblV 21 = 112 ∧ dv 22 = 1754 ∧ tblV 22 = 102 ∧ dv 23 = 2034 ∧ tblV 23 = 118) :=
  ⟨by decide +kernel⟩

def closedK3 : PLift (dv 24 = 1894 ∧ tblV 24 = 120 ∧ dv 25 = 1894 ∧ tblV 25 = 120 ∧ dv 26 = 1894 ∧ tblV 26 = 126 ∧ dv 27 = 2034 ∧ tblV 27 = 142 ∧ dv 28 = 1754 ∧ tblV 28 = 124 ∧ dv 29 = 2034 ∧ tblV 29 = 152 ∧ dv 30 = 1894 ∧ tblV 30 = 142 ∧ dv 31 = 1894 ∧ tblV 31 = 148) :=
  ⟨by decide +kernel⟩

def closedK4 : PLift (dv 32 = 1894 ∧ tblV 32 = 156 ∧ dv 33 = 2034 ∧ tblV 33 = 168 ∧ dv 34 = 1754 ∧ tblV 34 = 152 ∧ dv 35 = 2034 ∧ tblV 35 = 176 ∧ dv 36 = 1894 ∧ tblV 36 = 174 ∧ dv 37 = 1894 ∧ tblV 37 = 176 ∧ dv 38 = 1894 ∧ tblV 38 = 176 ∧ dv 39 = 2034 ∧ tblV 39 = 204) :=
  ⟨by decide +kernel⟩

def closedK5 : PLift (dv 40 = 1754 ∧ tblV 40 = 174 ∧ dv 41 = 2034 ∧ tblV 41 = 206 ∧ dv 42 = 1894 ∧ tblV 42 = 200 ∧ dv 43 = 1894 ∧ tblV 43 = 202 ∧ dv 44 = 1894 ∧ tblV 44 = 210 ∧ dv 45 = 2034 ∧ tblV 45 = 224 ∧ dv 46 = 1754 ∧ tblV 46 = 202 ∧ dv 47 = 2034 ∧ tblV 47 = 238) :=
  ⟨by decide +kernel⟩

def closedK6 : PLift (dv 48 = 1894 ∧ tblV 48 = 224 ∧ dv 49 = 1894 ∧ tblV 49 = 232 ∧ dv 50 = 1894 ∧ tblV 50 = 232 ∧ dv 51 = 2034 ∧ tblV 51 = 258 ∧ dv 52 = 1754 ∧ tblV 52 = 226 ∧ dv 53 = 2034 ∧ tblV 53 = 264 ∧ dv 54 = 1894 ∧ tblV 54 = 256 ∧ dv 55 = 1894 ∧ tblV 55 = 254) :=
  ⟨by decide +kernel⟩

def closedK7 : PLift (dv 56 = 1894 ∧ tblV 56 = 262 ∧ dv 57 = 2034 ∧ tblV 57 = 288 ∧ dv 58 = 1754 ∧ tblV 58 = 248 ∧ dv 59 = 2034 ∧ tblV 59 = 296 ∧ dv 60 = 1894 ∧ tblV 60 = 280 ∧ dv 61 = 1894 ∧ tblV 61 = 284 ∧ dv 62 = 1894 ∧ tblV 62 = 288 ∧ dv 63 = 2034 ∧ tblV 63 = 314) :=
  ⟨by decide +kernel⟩

def closedK8 : PLift (dv 64 = 1754 ∧ tblV 64 = 280 ∧ dv 65 = 2034 ∧ tblV 65 = 320 ∧ dv 66 = 1894 ∧ tblV 66 = 306 ∧ dv 67 = 1894 ∧ tblV 67 = 314 ∧ dv 68 = 1894 ∧ tblV 68 = 314 ∧ dv 69 = 2034 ∧ tblV 69 = 346 ∧ dv 70 = 1754 ∧ tblV 70 = 298 ∧ dv 71 = 2034 ∧ tblV 71 = 354) :=
  ⟨by decide +kernel⟩

def closedK9 : PLift (dv 72 = 1894 ∧ tblV 72 = 336 ∧ dv 73 = 1894 ∧ tblV 73 = 334 ∧ dv 74 = 1894 ∧ tblV 74 = 346 ∧ dv 75 = 2034 ∧ tblV 75 = 372 ∧ dv 76 = 1754 ∧ tblV 76 = 326 ∧ dv 77 = 2034 ∧ tblV 77 = 382 ∧ dv 78 = 1894 ∧ tblV 78 = 360 ∧ dv 79 = 1894 ∧ tblV 79 = 368) :=
  ⟨by decide +kernel⟩

def closedK10 : PLift (dv 80 = 1894 ∧ tblV 80 = 366 ∧ dv 81 = 2034 ∧ tblV 81 = 404 ∧ dv 82 = 1754 ∧ tblV 82 = 352 ∧ dv 83 = 2034 ∧ tblV 83 = 408 ∧ dv 84 = 1894 ∧ tblV 84 = 392 ∧ dv 85 = 1894 ∧ tblV 85 = 390 ∧ dv 86 = 1894 ∧ tblV 86 = 396 ∧ dv 87 = 2034 ∧ tblV 87 = 432) :=
  ⟨by decide +kernel⟩

def closedK11 : PLift (dv 88 = 1754 ∧ tblV 88 = 376 ∧ dv 89 = 2034 ∧ tblV 89 = 442 ∧ dv 90 = 1894 ∧ tblV 90 = 412 ∧ dv 91 = 1894 ∧ tblV 91 = 420 ∧ dv 92 = 1894 ∧ tblV 92 = 426 ∧ dv 93 = 2034 ∧ tblV 93 = 458 ∧ dv 94 = 1754 ∧ tblV 94 = 402 ∧ dv 95 = 2034 ∧ tblV 95 = 468) :=
  ⟨by decide +kernel⟩

def closedK12 : PLift (dv 96 = 1894 ∧ tblV 96 = 444 ∧ dv 97 = 1894 ∧ tblV 97 = 446 ∧ dv 98 = 1894 ∧ tblV 98 = 448 ∧ dv 99 = 2034 ∧ tblV 99 = 494 ∧ dv 100 = 1754 ∧ tblV 100 = 424 ∧ dv 101 = 2034 ∧ tblV 101 = 496 ∧ dv 102 = 1894 ∧ tblV 102 = 472 ∧ dv 103 = 1894 ∧ tblV 103 = 472) :=
  ⟨by decide +kernel⟩

def closedK13 : PLift (dv 104 = 1894 ∧ tblV 104 = 480 ∧ dv 105 = 2034 ∧ tblV 105 = 516 ∧ dv 106 = 1754 ∧ tblV 106 = 452 ∧ dv 107 = 2034 ∧ tblV 107 = 528 ∧ dv 108 = 1894 ∧ tblV 108 = 494 ∧ dv 109 = 1894 ∧ tblV 109 = 504 ∧ dv 110 = 1894 ∧ tblV 110 = 502 ∧ dv 111 = 2034 ∧ tblV 111 = 548) :=
  ⟨by decide +kernel⟩

def closedK14 : PLift (dv 112 = 1754 ∧ tblV 112 = 478 ∧ dv 113 = 2034 ∧ tblV 113 = 554 ∧ dv 114 = 1894 ∧ tblV 114 = 526 ∧ dv 115 = 1894 ∧ tblV 115 = 524 ∧ dv 116 = 1894 ∧ tblV 116 = 534 ∧ dv 117 = 2034 ∧ tblV 117 = 578 ∧ dv 118 = 1754 ∧ tblV 118 = 498 ∧ dv 119 = 2034 ∧ tblV 119 = 588) :=
  ⟨by decide +kernel⟩

def closedK15 : PLift (dv 120 = 1894 ∧ tblV 120 = 550 ∧ dv 121 = 1894 ∧ tblV 121 = 554 ∧ dv 122 = 1894 ∧ tblV 122 = 558 ∧ dv 123 = 2034 ∧ tblV 123 = 606 ∧ dv 124 = 1754 ∧ tblV 124 = 530 ∧ dv 125 = 2034 ∧ tblV 125 = 610 ∧ dv 126 = 1894 ∧ tblV 126 = 578 ∧ dv 127 = 1894 ∧ tblV 127 = 584) :=
  ⟨by decide +kernel⟩

def closedK16 : PLift (dv 128 = 1894 ∧ tblV 128 = 584 ∧ dv 129 = 2034 ∧ tblV 129 = 636 ∧ dv 130 = 1754 ∧ tblV 130 = 550 ∧ dv 131 = 2034 ∧ tblV 131 = 644 ∧ dv 132 = 1894 ∧ tblV 132 = 606 ∧ dv 133 = 1894 ∧ tblV 133 = 606 ∧ dv 134 = 1894 ∧ tblV 134 = 616 ∧ dv 135 = 2034 ∧ tblV 135 = 662) :=
  ⟨by decide +kernel⟩

def closedK17 : PLift (dv 136 = 1754 ∧ tblV 136 = 576 ∧ dv 137 = 2034 ∧ tblV 137 = 674 ∧ dv 138 = 1894 ∧ tblV 138 = 630 ∧ dv 139 = 1894 ∧ tblV 139 = 638 ∧ dv 140 = 1894 ∧ tblV 140 = 638 ∧ dv 141 = 2034 ∧ tblV 141 = 694 ∧ dv 142 = 1754 ∧ tblV 142 = 602 ∧ dv 143 = 2034 ∧ tblV 143 = 698) :=
  ⟨by decide +kernel⟩

def closedK18 : PLift (dv 144 = 1894 ∧ tblV 144 = 664 ∧ dv 145 = 1894 ∧ tblV 145 = 660 ∧ dv 146 = 1894 ∧ tblV 146 = 666 ∧ dv 147 = 2034 ∧ tblV 147 = 724 ∧ dv 148 = 1754 ∧ tblV 148 = 626 ∧ dv 149 = 2034 ∧ tblV 149 = 732 ∧ dv 150 = 1894 ∧ tblV 150 = 682 ∧ dv 151 = 1894 ∧ tblV 151 = 692) :=
  ⟨by decide +kernel⟩

def closedK19 : PLift (dv 152 = 1894 ∧ tblV 152 = 696 ∧ dv 153 = 2034 ∧ tblV 153 = 748 ∧ dv 154 = 1754 ∧ tblV 154 = 654 ∧ dv 155 = 2034 ∧ tblV 155 = 758 ∧ dv 156 = 1894 ∧ tblV 156 = 714 ∧ dv 157 = 1894 ∧ tblV 157 = 716 ∧ dv 158 = 1894 ∧ tblV 158 = 720 ∧ dv 159 = 2034 ∧ tblV 159 = 784) :=
  ⟨by decide +kernel⟩

def closedK20 : PLift (dv 160 = 1754 ∧ tblV 160 = 674 ∧ dv 161 = 2034 ∧ tblV 161 = 788 ∧ dv 162 = 1894 ∧ tblV 162 = 742 ∧ dv 163 = 1894 ∧ tblV 163 = 742 ∧ dv 164 = 1894 ∧ tblV 164 = 750 ∧ dv 165 = 2034 ∧ tblV 165 = 808 ∧ dv 166 = 1754 ∧ tblV 166 = 702 ∧ dv 167 = 2034 ∧ tblV 167 = 818) :=
  ⟨by decide +kernel⟩

def closedK21 : PLift (dv 168 = 1894 ∧ tblV 168 = 766 ∧ dv 169 = 1894 ∧ tblV 169 = 774 ∧ dv 170 = 1894 ∧ tblV 170 = 772 ∧ dv 171 = 2034 ∧ tblV 171 = 838 ∧ dv 172 = 1754 ∧ tblV 172 = 730 ∧ dv 173 = 2034 ∧ tblV 173 = 844 ∧ dv 174 = 1894 ∧ tblV 174 = 796 ∧ dv 175 = 1894 ∧ tblV 175 = 796) :=
  ⟨by decide +kernel⟩

def closedK22 : PLift (dv 176 = 1894 ∧ tblV 176 = 804 ∧ dv 177 = 2034 ∧ tblV 177 = 868 ∧ dv 178 = 1754 ∧ tblV 178 = 748 ∧ dv 179 = 2034 ∧ tblV 179 = 880 ∧ dv 180 = 1894 ∧ tblV 180 = 820 ∧ dv 181 = 1894 ∧ tblV 181 = 824 ∧ dv 182 = 1894 ∧ tblV 182 = 830 ∧ dv 183 = 2034 ∧ tblV 183 = 896) :=
  ⟨by decide +kernel⟩

def closedK23 : PLift (dv 184 = 1754 ∧ tblV 184 = 780 ∧ dv 185 = 2034 ∧ tblV 185 = 900 ∧ dv 186 = 1894 ∧ tblV 186 = 850 ∧ dv 187 = 1894 ∧ tblV 187 = 854 ∧ dv 188 = 1894 ∧ tblV 188 = 854 ∧ dv 189 = 2034 ∧ tblV 189 = 928 ∧ dv 190 = 1754 ∧ tblV 190 = 800 ∧ dv 191 = 2034 ∧ tblV 191 = 934) :=
  ⟨by decide +kernel⟩

def closedK24 : PLift (dv 192 = 1894 ∧ tblV 192 = 876 ∧ dv 193 = 1894 ∧ tblV 193 = 878 ∧ dv 194 = 1894 ∧ tblV 194 = 886 ∧ dv 195 = 2034 ∧ tblV 195 = 952 ∧ dv 196 = 1754 ∧ tblV 196 = 828 ∧ dv 197 = 2034 ∧ tblV 197 = 964 ∧ dv 198 = 1894 ∧ tblV 198 = 900 ∧ dv 199 = 1894 ∧ tblV 199 = 908) :=
  ⟨by decide +kernel⟩

def closedK25 : PLift (dv 200 = 1894 ∧ tblV 200 = 910 ∧ dv 201 = 2034 ∧ tblV 201 = 984 ∧ dv 202 = 1754 ∧ tblV 202 = 852 ∧ dv 203 = 2034 ∧ tblV 203 = 990 ∧ dv 204 = 1894 ∧ tblV 204 = 934 ∧ dv 205 = 1894 ∧ tblV 205 = 930 ∧ dv 206 = 1894 ∧ tblV 206 = 936 ∧ dv 207 = 2034 ∧ tblV 207 = 1016) :=
  ⟨by decide +kernel⟩

def closedK26 : PLift (dv 208 = 1754 ∧ tblV 208 = 876 ∧ dv 209 = 2034 ∧ tblV 209 = 1022 ∧ dv 210 = 1894 ∧ tblV 210 = 954 ∧ dv 211 = 1894 ∧ tblV 211 = 962 ∧ dv 212 = 1894 ∧ tblV 212 = 966 ∧ dv 213 = 2034 ∧ tblV 213 = 1038 ∧ dv 214 = 1754 ∧ tblV 214 = 906 ∧ dv 215 = 2034 ∧ tblV 215 = 1048) :=
  ⟨by decide +kernel⟩

def closedK27 : PLift (dv 216 = 1894 ∧ tblV 216 = 984 ∧ dv 217 = 1894 ∧ tblV 217 = 988 ∧ dv 218 = 1894 ∧ tblV 218 = 990 ∧ dv 219 = 2034 ∧ tblV 219 = 1074 ∧ dv 220 = 1754 ∧ tblV 220 = 924 ∧ dv 221 = 2034 ∧ tblV 221 = 1080 ∧ dv 222 = 1894 ∧ tblV 222 = 1012 ∧ dv 223 = 1894 ∧ tblV 223 = 1012) :=
  ⟨by decide +kernel⟩

def closedK28 : PLift (dv 224 = 1894 ∧ tblV 224 = 1022 ∧ dv 225 = 2034 ∧ tblV 225 = 1098 ∧ dv 226 = 1754 ∧ tblV 226 = 952 ∧ dv 227 = 2034 ∧ tblV 227 = 1108 ∧ dv 228 = 1894 ∧ tblV 228 = 1038 ∧ dv 229 = 1894 ∧ tblV 229 = 1044 ∧ dv 230 = 1894 ∧ tblV 230 = 1042 ∧ dv 231 = 2034 ∧ tblV 231 = 1130) :=
  ⟨by decide +kernel⟩

def closedK29 : PLift (dv 232 = 1754 ∧ tblV 232 = 980 ∧ dv 233 = 2034 ∧ tblV 233 = 1134 ∧ dv 234 = 1894 ∧ tblV 234 = 1066 ∧ dv 235 = 1894 ∧ tblV 235 = 1068 ∧ dv 236 = 1894 ∧ tblV 236 = 1074 ∧ dv 237 = 2034 ∧ tblV 237 = 1158 ∧ dv 238 = 1754 ∧ tblV 238 = 1000 ∧ dv 239 = 2034 ∧ tblV 239 = 1170) :=
  ⟨by decide +kernel⟩

def closedK30 : PLift (dv 240 = 1894 ∧ tblV 240 = 1090 ∧ dv 241 = 1894 ∧ tblV 241 = 1094 ∧ dv 242 = 1894 ∧ tblV 242 = 1102 ∧ dv 243 = 2034 ∧ tblV 243 = 1186 ∧ dv 244 = 1754 ∧ tblV 244 = 1030 ∧ dv 245 = 2034 ∧ tblV 245 = 1192 ∧ dv 246 = 1894 ∧ tblV 246 = 1120 ∧ dv 247 = 1894 ∧ tblV 247 = 1124) :=
  ⟨by decide +kernel⟩

def closedK31 : PLift (dv 248 = 1894 ∧ tblV 248 = 1124 ∧ dv 249 = 2034 ∧ tblV 249 = 1220 ∧ dv 250 = 1754 ∧ tblV 250 = 1050 ∧ dv 251 = 2034 ∧ tblV 251 = 1224 ∧ dv 252 = 1894 ∧ tblV 252 = 1148 ∧ dv 253 = 1894 ∧ tblV 253 = 1148 ∧ dv 254 = 1894 ∧ tblV 254 = 1156 ∧ dv 255 = 2034 ∧ tblV 255 = 1242) :=
  ⟨by decide +kernel⟩

def closedK32 : PLift (dv 256 = 1754 ∧ tblV 256 = 1080 ∧ dv 257 = 2034 ∧ tblV 257 = 1254 ∧ dv 258 = 1894 ∧ tblV 258 = 1170 ∧ dv 259 = 1894 ∧ tblV 259 = 1180 ∧ dv 260 = 1894 ∧ tblV 260 = 1180 ∧ dv 261 = 2034 ∧ tblV 261 = 1274 ∧ dv 262 = 1754 ∧ tblV 262 = 1102 ∧ dv 263 = 2034 ∧ tblV 263 = 1282) :=
  ⟨by decide +kernel⟩

def closedK33 : PLift (dv 264 = 1894 ∧ tblV 264 = 1204 ∧ dv 265 = 1894 ∧ tblV 265 = 1200 ∧ dv 266 = 1894 ∧ tblV 266 = 1208 ∧ dv 267 = 2034 ∧ tblV 267 = 1306 ∧ dv 268 = 1754 ∧ tblV 268 = 1126 ∧ dv 269 = 2034 ∧ tblV 269 = 1312 ∧ dv 270 = 1894 ∧ tblV 270 = 1226 ∧ dv 271 = 1894 ∧ tblV 271 = 1232) :=
  ⟨by decide +kernel⟩

def closedK34 : PLift (dv 272 = 1894 ∧ tblV 272 = 1236 ∧ dv 273 = 2034 ∧ tblV 273 = 1330 ∧ dv 274 = 1754 ∧ tblV 274 = 1156 ∧ dv 275 = 2034 ∧ tblV 275 = 1338 ∧ dv 276 = 1894 ∧ tblV 276 = 1254 ∧ dv 277 = 1894 ∧ tblV 277 = 1260 ∧ dv 278 = 1894 ∧ tblV 278 = 1260 ∧ dv 279 = 2034 ∧ tblV 279 = 1364) :=
  ⟨by decide +kernel⟩

def closedK35 : PLift (dv 280 = 1754 ∧ tblV 280 = 1176 ∧ dv 281 = 2034 ∧ tblV 281 = 1370 ∧ dv 282 = 1894 ∧ tblV 282 = 1282 ∧ dv 283 = 1894 ∧ tblV 283 = 1282 ∧ dv 284 = 1894 ∧ tblV 284 = 1294 ∧ dv 285 = 2034 ∧ tblV 285 = 1388 ∧ dv 286 = 1754 ∧ tblV 286 = 1202 ∧ dv 287 = 2034 ∧ tblV 287 = 1400) :=
  ⟨by decide +kernel⟩

def closedK36 : PLift (dv 288 = 1894 ∧ tblV 288 = 1308 ∧ dv 289 = 1894 ∧ tblV 289 = 1314 ∧ dv 290 = 1894 ∧ tblV 290 = 1312 ∧ dv 291 = 2034 ∧ tblV 291 = 1422 ∧ dv 292 = 1754 ∧ tblV 292 = 1230 ∧ dv 293 = 2034 ∧ tblV 293 = 1424 ∧ dv 294 = 1894 ∧ tblV 294 = 1338 ∧ dv 295 = 1894 ∧ tblV 295 = 1338) :=
  ⟨by decide +kernel⟩

def closedK37 : PLift (dv 296 = 1894 ∧ tblV 296 = 1344 ∧ dv 297 = 2034 ∧ tblV 297 = 1448 ∧ dv 298 = 1754 ∧ tblV 298 = 1252 ∧ dv 299 = 2034 ∧ tblV 299 = 1460 ∧ dv 300 = 1894 ∧ tblV 300 = 1360 ∧ dv 301 = 1894 ∧ tblV 301 = 1366 ∧ dv 302 = 1894 ∧ tblV 302 = 1372 ∧ dv 303 = 2034 ∧ tblV 303 = 1476) :=
  ⟨by decide +kernel⟩

def closedK38 : PLift (dv 304 = 1754 ∧ tblV 304 = 1280 ∧ dv 305 = 2034 ∧ tblV 305 = 1484 ∧ dv 306 = 1894 ∧ tblV 306 = 1390 ∧ dv 307 = 1894 ∧ tblV 307 = 1394 ∧ dv 308 = 1894 ∧ tblV 308 = 1396 ∧ dv 309 = 2034 ∧ tblV 309 = 1510 ∧ dv 310 = 1754 ∧ tblV 310 = 1300 ∧ dv 311 = 2034 ∧ tblV 311 = 1514) :=
  ⟨by decide +kernel⟩

def closedK39 : PLift (dv 312 = 1894 ∧ tblV 312 = 1420 ∧ dv 313 = 1894 ∧ tblV 313 = 1418 ∧ dv 314 = 1894 ∧ tblV 314 = 1426 ∧ dv 315 = 2034 ∧ tblV 315 = 1534 ∧ dv 316 = 1754 ∧ tblV 316 = 1330 ∧ dv 317 = 2034 ∧ tblV 317 = 1544 ∧ dv 318 = 1894 ∧ tblV 318 = 1440 ∧ dv 319 = 1894 ∧ tblV 319 = 1452) :=
  ⟨by decide +kernel⟩

def closedK40 : PLift (dv 320 = 1894 ∧ tblV 320 = 1450 ∧ dv 321 = 2034 ∧ tblV 321 = 1564 ∧ dv 322 = 1754 ∧ tblV 322 = 1354 ∧ dv 323 = 2034 ∧ tblV 323 = 1572 ∧ dv 324 = 1894 ∧ tblV 324 = 1474 ∧ dv 325 = 1894 ∧ tblV 325 = 1470 ∧ dv 326 = 1894 ∧ tblV 326 = 1480 ∧ dv 327 = 2034 ∧ tblV 327 = 1596) :=
  ⟨by decide +kernel⟩

def closedK41 : PLift (dv 328 = 1754 ∧ tblV 328 = 1376 ∧ dv 329 = 2034 ∧ tblV 329 = 1604 ∧ dv 330 = 1894 ∧ tblV 330 = 1496 ∧ dv 331 = 1894 ∧ tblV 331 = 1502 ∧ dv 332 = 1894 ∧ tblV 332 = 1506 ∧ dv 333 = 2034 ∧ tblV 333 = 1622 ∧ dv 334 = 1754 ∧ tblV 334 = 1406 ∧ dv 335 = 2034 ∧ tblV 335 = 1628) :=
  ⟨by decide +kernel⟩

def closedK42 : PLift (dv 336 = 1894 ∧ tblV 336 = 1526 ∧ dv 337 = 1894 ∧ tblV 337 = 1530 ∧ dv 338 = 1894 ∧ tblV 338 = 1530 ∧ dv 339 = 2034 ∧ tblV 339 = 1654 ∧ dv 340 = 1754 ∧ tblV 340 = 1428 ∧ dv 341 = 2034 ∧ tblV 341 = 1660 ∧ dv 342 = 1894 ∧ tblV 342 = 1552 ∧ dv 343 = 1894 ∧ tblV 343 = 1554) :=
  ⟨by decide +kernel⟩

def closedK43 : PLift (dv 344 = 1894 ∧ tblV 344 = 1564 ∧ dv 345 = 2034 ∧ tblV 345 = 1678 ∧ dv 346 = 1754 ∧ tblV 346 = 1452 ∧ dv 347 = 2034 ∧ tblV 347 = 1692 ∧ dv 348 = 1894 ∧ tblV 348 = 1578 ∧ dv 349 = 1894 ∧ tblV 349 = 1584 ∧ dv 350 = 1894 ∧ tblV 350 = 1584 ∧ dv 351 = 2034 ∧ tblV 351 = 1712) :=
  ⟨by decide +kernel⟩

def closedK44 : PLift (dv 352 = 1754 ∧ tblV 352 = 1480 ∧ dv 353 = 2034 ∧ tblV 353 = 1714 ∧ dv 354 = 1894 ∧ tblV 354 = 1610 ∧ dv 355 = 1894 ∧ tblV 355 = 1608 ∧ dv 356 = 1894 ∧ tblV 356 = 1614 ∧ dv 357 = 2034 ∧ tblV 357 = 1740 ∧ dv 358 = 1754 ∧ tblV 358 = 1502 ∧ dv 359 = 2034 ∧ tblV 359 = 1750) :=
  ⟨by decide +kernel⟩

def closedK45 : PLift (dv 360 = 1894 ∧ tblV 360 = 1630 ∧ dv 361 = 1894 ∧ tblV 361 = 1638 ∧ dv 362 = 1894 ∧ tblV 362 = 1642 ∧ dv 363 = 2034 ∧ tblV 363 = 1766 ∧ dv 364 = 1754 ∧ tblV 364 = 1532 ∧ dv 365 = 2034 ∧ tblV 365 = 1774 ∧ dv 366 = 1894 ∧ tblV 366 = 1660 ∧ dv 367 = 1894 ∧ tblV 367 = 1664) :=
  ⟨by decide +kernel⟩

def closedK46 : PLift (dv 368 = 1894 ∧ tblV 368 = 1668 ∧ dv 369 = 2034 ∧ tblV 369 = 1800 ∧ dv 370 = 1754 ∧ tblV 370 = 1550 ∧ dv 371 = 2034 ∧ tblV 371 = 1806 ∧ dv 372 = 1894 ∧ tblV 372 = 1690 ∧ dv 373 = 1894 ∧ tblV 373 = 1688 ∧ dv 374 = 1894 ∧ tblV 374 = 1696 ∧ dv 375 = 2034 ∧ tblV 375 = 1826) :=
  ⟨by decide +kernel⟩

def closedK47 : PLift (dv 376 = 1754 ∧ tblV 376 = 1580 ∧ dv 377 = 2034 ∧ tblV 377 = 1834 ∧ dv 378 = 1894 ∧ tblV 378 = 1712 ∧ dv 379 = 1894 ∧ tblV 379 = 1722 ∧ dv 380 = 1894 ∧ tblV 380 = 1720 ∧ dv 381 = 2034 ∧ tblV 381 = 1854 ∧ dv 382 = 1754 ∧ tblV 382 = 1606 ∧ dv 383 = 2034 ∧ tblV 383 = 1862) :=
  ⟨by decide +kernel⟩

def closedK48 : PLift (dv 384 = 1894 ∧ tblV 384 = 1744 ∧ dv 385 = 1894 ∧ tblV 385 = 1742 ∧ dv 386 = 1894 ∧ tblV 386 = 1750 ∧ dv 387 = 2034 ∧ tblV 387 = 1886 ∧ dv 388 = 1754 ∧ tblV 388 = 1626 ∧ dv 389 = 2034 ∧ tblV 389 = 1896 ∧ dv 390 = 1894 ∧ tblV 390 = 1766 ∧ dv 391 = 1894 ∧ tblV 391 = 1772) :=
  ⟨by decide +kernel⟩

def closedK49 : PLift (dv 392 = 1894 ∧ tblV 392 = 1778 ∧ dv 393 = 2034 ∧ tblV 393 = 1912 ∧ dv 394 = 1754 ∧ tblV 394 = 1656 ∧ dv 395 = 2034 ∧ tblV 395 = 1918 ∧ dv 396 = 1894 ∧ tblV 396 = 1798 ∧ dv 397 = 1894 ∧ tblV 397 = 1800 ∧ dv 398 = 1894 ∧ tblV 398 = 1800 ∧ dv 399 = 2034 ∧ tblV 399 = 1946) :=
  ⟨by decide +kernel⟩

def closedK50 : PLift (dv 400 = 1754 ∧ tblV 400 = 1678 ∧ dv 401 = 2034 ∧ tblV 401 = 1950 ∧ dv 402 = 1894 ∧ tblV 402 = 1822 ∧ dv 403 = 1894 ∧ tblV 403 = 1826 ∧ dv 404 = 1894 ∧ tblV 404 = 1834 ∧ dv 405 = 2034 ∧ tblV 405 = 1968 ∧ dv 406 = 1754 ∧ tblV 406 = 1704 ∧ dv 407 = 2034 ∧ tblV 407 = 1982) :=
  ⟨by decide +kernel⟩

def closedK51 : PLift (dv 408 = 1894 ∧ tblV 408 = 1848 ∧ dv 409 = 1894 ∧ tblV 409 = 1854 ∧ dv 410 = 1894 ∧ tblV 410 = 1856 ∧ dv 411 = 2034 ∧ tblV 411 = 2002 ∧ dv 412 = 1754 ∧ tblV 412 = 1730 ∧ dv 413 = 2034 ∧ tblV 413 = 2006 ∧ dv 414 = 1894 ∧ tblV 414 = 1880 ∧ dv 415 = 1894 ∧ tblV 415 = 1878) :=
  ⟨by decide +kernel⟩

def closedK52 : PLift (dv 416 = 1894 ∧ tblV 416 = 1884 ∧ dv 417 = 2034 ∧ tblV 417 = 2032 ∧ dv 418 = 1754 ∧ tblV 418 = 1752 ∧ dv 419 = 2034 ∧ tblV 419 = 2040) :=
  ⟨by decide +kernel⟩

theorem a_closed0 (k : ℕ) :
    a (420 * k + 2) = 1894 * k + 8 ∧
    a (420 * k + 3) = 1894 * k + 14 ∧
    a (420 * k + 4) = 1894 * k + 18 ∧
    a (420 * k + 5) = 2034 * k + 22 ∧
    a (420 * k + 6) = 1754 * k + 30 ∧
    a (420 * k + 7) = 2034 * k + 30 ∧
    a (420 * k + 8) = 1894 * k + 36 ∧
    a (420 * k + 9) = 1894 * k + 42 := by
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15⟩ := closedK0.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 420 * k + 2 = 420 * k + (2 + 0) from rfl, b_res k 0 (by decide), c0, c1]
  · rw [show 420 * k + 3 = 420 * k + (2 + 1) from rfl, b_res k 1 (by decide), c2, c3]
  · rw [show 420 * k + 4 = 420 * k + (2 + 2) from rfl, b_res k 2 (by decide), c4, c5]
  · rw [show 420 * k + 5 = 420 * k + (2 + 3) from rfl, b_res k 3 (by decide), c6, c7]
  · rw [show 420 * k + 6 = 420 * k + (2 + 4) from rfl, b_res k 4 (by decide), c8, c9]
  · rw [show 420 * k + 7 = 420 * k + (2 + 5) from rfl, b_res k 5 (by decide), c10, c11]
  · rw [show 420 * k + 8 = 420 * k + (2 + 6) from rfl, b_res k 6 (by decide), c12, c13]
  · rw [show 420 * k + 9 = 420 * k + (2 + 7) from rfl, b_res k 7 (by decide), c14, c15]

theorem a_closed1 (k : ℕ) :
    a (420 * k + 10) = 1894 * k + 44 ∧
    a (420 * k + 11) = 2034 * k + 56 ∧
    a (420 * k + 12) = 1754 * k + 46 ∧
    a (420 * k + 13) = 2034 * k + 64 ∧
    a (420 * k + 14) = 1894 * k + 66 ∧
    a (420 * k + 15) = 1894 * k + 64 ∧
    a (420 * k + 16) = 1894 * k + 74 ∧
    a (420 * k + 17) = 2034 * k + 82 := by
  obtain ⟨c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30, c31⟩ := closedK1.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 420 * k + 10 = 420 * k + (2 + 8) from rfl, b_res k 8 (by decide), c16, c17]
  · rw [show 420 * k + 11 = 420 * k + (2 + 9) from rfl, b_res k 9 (by decide), c18, c19]
  · rw [show 420 * k + 12 = 420 * k + (2 + 10) from rfl, b_res k 10 (by decide), c20, c21]
  · rw [show 420 * k + 13 = 420 * k + (2 + 11) from rfl, b_res k 11 (by decide), c22, c23]
  · rw [show 420 * k + 14 = 420 * k + (2 + 12) from rfl, b_res k 12 (by decide), c24, c25]
  · rw [show 420 * k + 15 = 420 * k + (2 + 13) from rfl, b_res k 13 (by decide), c26, c27]
  · rw [show 420 * k + 16 = 420 * k + (2 + 14) from rfl, b_res k 14 (by decide), c28, c29]
  · rw [show 420 * k + 17 = 420 * k + (2 + 15) from rfl, b_res k 15 (by decide), c30, c31]

theorem a_closed2 (k : ℕ) :
    a (420 * k + 18) = 1754 * k + 76 ∧
    a (420 * k + 19) = 2034 * k + 90 ∧
    a (420 * k + 20) = 1894 * k + 90 ∧
    a (420 * k + 21) = 1894 * k + 98 ∧
    a (420 * k + 22) = 1894 * k + 96 ∧
    a (420 * k + 23) = 2034 * k + 112 ∧
    a (420 * k + 24) = 1754 * k + 102 ∧
    a (420 * k + 25) = 2034 * k + 118 := by
  obtain ⟨c32, c33, c34, c35, c36, c37, c38, c39, c40, c41, c42, c43, c44, c45, c46, c47⟩ := closedK2.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 420 * k + 18 = 420 * k + (2 + 16) from rfl, b_res k 16 (by decide), c32, c33]
  · rw [show 420 * k + 19 = 420 * k + (2 + 17) from rfl, b_res k 17 (by decide), c34, c35]
  · rw [show 420 * k + 20 = 420 * k + (2 + 18) from rfl, b_res k 18 (by decide), c36, c37]
  · rw [show 420 * k + 21 = 420 * k + (2 + 19) from rfl, b_res k 19 (by decide), c38, c39]
  · rw [show 420 * k + 22 = 420 * k + (2 + 20) from rfl, b_res k 20 (by decide), c40, c41]
  · rw [show 420 * k + 23 = 420 * k + (2 + 21) from rfl, b_res k 21 (by decide), c42, c43]
  · rw [show 420 * k + 24 = 420 * k + (2 + 22) from rfl, b_res k 22 (by decide), c44, c45]
  · rw [show 420 * k + 25 = 420 * k + (2 + 23) from rfl, b_res k 23 (by decide), c46, c47]

theorem a_closed3 (k : ℕ) :
    a (420 * k + 26) = 1894 * k + 120 ∧
    a (420 * k + 27) = 1894 * k + 120 ∧
    a (420 * k + 28) = 1894 * k + 126 ∧
    a (420 * k + 29) = 2034 * k + 142 ∧
    a (420 * k + 30) = 1754 * k + 124 ∧
    a (420 * k + 31) = 2034 * k + 152 ∧
    a (420 * k + 32) = 1894 * k + 142 ∧
    a (420 * k + 33) = 1894 * k + 148 := by
  obtain ⟨c48, c49, c50, c51, c52, c53, c54, c55, c56, c57, c58, c59, c60, c61, c62, c63⟩ := closedK3.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 420 * k + 26 = 420 * k + (2 + 24) from rfl, b_res k 24 (by decide), c48, c49]
  · rw [show 420 * k + 27 = 420 * k + (2 + 25) from rfl, b_res k 25 (by decide), c50, c51]
  · rw [show 420 * k + 28 = 420 * k + (2 + 26) from rfl, b_res k 26 (by decide), c52, c53]
  · rw [show 420 * k + 29 = 420 * k + (2 + 27) from rfl, b_res k 27 (by decide), c54, c55]
  · rw [show 420 * k + 30 = 420 * k + (2 + 28) from rfl, b_res k 28 (by decide), c56, c57]
  · rw [show 420 * k + 31 = 420 * k + (2 + 29) from rfl, b_res k 29 (by decide), c58, c59]
  · rw [show 420 * k + 32 = 420 * k + (2 + 30) from rfl, b_res k 30 (by decide), c60, c61]
  · rw [show 420 * k + 33 = 420 * k + (2 + 31) from rfl, b_res k 31 (by decide), c62, c63]

theorem a_closed4 (k : ℕ) :
    a (420 * k + 34) = 1894 * k + 156 ∧
    a (420 * k + 35) = 2034 * k + 168 ∧
    a (420 * k + 36) = 1754 * k + 152 ∧
    a (420 * k + 37) = 2034 * k + 176 ∧
    a (420 * k + 38) = 1894 * k + 174 ∧
    a (420 * k + 39) = 1894 * k + 176 ∧
    a (420 * k + 40) = 1894 * k + 176 ∧
    a (420 * k + 41) = 2034 * k + 204 := by
  obtain ⟨c64, c65, c66, c67, c68, c69, c70, c71, c72, c73, c74, c75, c76, c77, c78, c79⟩ := closedK4.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 420 * k + 34 = 420 * k + (2 + 32) from rfl, b_res k 32 (by decide), c64, c65]
  · rw [show 420 * k + 35 = 420 * k + (2 + 33) from rfl, b_res k 33 (by decide), c66, c67]
  · rw [show 420 * k + 36 = 420 * k + (2 + 34) from rfl, b_res k 34 (by decide), c68, c69]
  · rw [show 420 * k + 37 = 420 * k + (2 + 35) from rfl, b_res k 35 (by decide), c70, c71]
  · rw [show 420 * k + 38 = 420 * k + (2 + 36) from rfl, b_res k 36 (by decide), c72, c73]
  · rw [show 420 * k + 39 = 420 * k + (2 + 37) from rfl, b_res k 37 (by decide), c74, c75]
  · rw [show 420 * k + 40 = 420 * k + (2 + 38) from rfl, b_res k 38 (by decide), c76, c77]
  · rw [show 420 * k + 41 = 420 * k + (2 + 39) from rfl, b_res k 39 (by decide), c78, c79]

theorem a_closed5 (k : ℕ) :
    a (420 * k + 42) = 1754 * k + 174 ∧
    a (420 * k + 43) = 2034 * k + 206 ∧
    a (420 * k + 44) = 1894 * k + 200 ∧
    a (420 * k + 45) = 1894 * k + 202 ∧
    a (420 * k + 46) = 1894 * k + 210 ∧
    a (420 * k + 47) = 2034 * k + 224 ∧
    a (420 * k + 48) = 1754 * k + 202 ∧
    a (420 * k + 49) = 2034 * k + 238 := by
  obtain ⟨c80, c81, c82, c83, c84, c85, c86, c87, c88, c89, c90, c91, c92, c93, c94, c95⟩ := closedK5.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 420 * k + 42 = 420 * k + (2 + 40) from rfl, b_res k 40 (by decide), c80, c81]
  · rw [show 420 * k + 43 = 420 * k + (2 + 41) from rfl, b_res k 41 (by decide), c82, c83]
  · rw [show 420 * k + 44 = 420 * k + (2 + 42) from rfl, b_res k 42 (by decide), c84, c85]
  · rw [show 420 * k + 45 = 420 * k + (2 + 43) from rfl, b_res k 43 (by decide), c86, c87]
  · rw [show 420 * k + 46 = 420 * k + (2 + 44) from rfl, b_res k 44 (by decide), c88, c89]
  · rw [show 420 * k + 47 = 420 * k + (2 + 45) from rfl, b_res k 45 (by decide), c90, c91]
  · rw [show 420 * k + 48 = 420 * k + (2 + 46) from rfl, b_res k 46 (by decide), c92, c93]
  · rw [show 420 * k + 49 = 420 * k + (2 + 47) from rfl, b_res k 47 (by decide), c94, c95]

theorem a_closed6 (k : ℕ) :
    a (420 * k + 50) = 1894 * k + 224 ∧
    a (420 * k + 51) = 1894 * k + 232 ∧
    a (420 * k + 52) = 1894 * k + 232 ∧
    a (420 * k + 53) = 2034 * k + 258 ∧
    a (420 * k + 54) = 1754 * k + 226 ∧
    a (420 * k + 55) = 2034 * k + 264 ∧
    a (420 * k + 56) = 1894 * k + 256 ∧
    a (420 * k + 57) = 1894 * k + 254 := by
  obtain ⟨c96, c97, c98, c99, c100, c101, c102, c103, c104, c105, c106, c107, c108, c109, c110, c111⟩ := closedK6.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 420 * k + 50 = 420 * k + (2 + 48) from rfl, b_res k 48 (by decide), c96, c97]
  · rw [show 420 * k + 51 = 420 * k + (2 + 49) from rfl, b_res k 49 (by decide), c98, c99]
  · rw [show 420 * k + 52 = 420 * k + (2 + 50) from rfl, b_res k 50 (by decide), c100, c101]
  · rw [show 420 * k + 53 = 420 * k + (2 + 51) from rfl, b_res k 51 (by decide), c102, c103]
  · rw [show 420 * k + 54 = 420 * k + (2 + 52) from rfl, b_res k 52 (by decide), c104, c105]
  · rw [show 420 * k + 55 = 420 * k + (2 + 53) from rfl, b_res k 53 (by decide), c106, c107]
  · rw [show 420 * k + 56 = 420 * k + (2 + 54) from rfl, b_res k 54 (by decide), c108, c109]
  · rw [show 420 * k + 57 = 420 * k + (2 + 55) from rfl, b_res k 55 (by decide), c110, c111]

theorem a_closed7 (k : ℕ) :
    a (420 * k + 58) = 1894 * k + 262 ∧
    a (420 * k + 59) = 2034 * k + 288 ∧
    a (420 * k + 60) = 1754 * k + 248 ∧
    a (420 * k + 61) = 2034 * k + 296 ∧
    a (420 * k + 62) = 1894 * k + 280 ∧
    a (420 * k + 63) = 1894 * k + 284 ∧
    a (420 * k + 64) = 1894 * k + 288 ∧
    a (420 * k + 65) = 2034 * k + 314 := by
  obtain ⟨c112, c113, c114, c115, c116, c117, c118, c119, c120, c121, c122, c123, c124, c125, c126, c127⟩ := closedK7.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 420 * k + 58 = 420 * k + (2 + 56) from rfl, b_res k 56 (by decide), c112, c113]
  · rw [show 420 * k + 59 = 420 * k + (2 + 57) from rfl, b_res k 57 (by decide), c114, c115]
  · rw [show 420 * k + 60 = 420 * k + (2 + 58) from rfl, b_res k 58 (by decide), c116, c117]
  · rw [show 420 * k + 61 = 420 * k + (2 + 59) from rfl, b_res k 59 (by decide), c118, c119]
  · rw [show 420 * k + 62 = 420 * k + (2 + 60) from rfl, b_res k 60 (by decide), c120, c121]
  · rw [show 420 * k + 63 = 420 * k + (2 + 61) from rfl, b_res k 61 (by decide), c122, c123]
  · rw [show 420 * k + 64 = 420 * k + (2 + 62) from rfl, b_res k 62 (by decide), c124, c125]
  · rw [show 420 * k + 65 = 420 * k + (2 + 63) from rfl, b_res k 63 (by decide), c126, c127]

theorem a_closed8 (k : ℕ) :
    a (420 * k + 66) = 1754 * k + 280 ∧
    a (420 * k + 67) = 2034 * k + 320 ∧
    a (420 * k + 68) = 1894 * k + 306 ∧
    a (420 * k + 69) = 1894 * k + 314 ∧
    a (420 * k + 70) = 1894 * k + 314 ∧
    a (420 * k + 71) = 2034 * k + 346 ∧
    a (420 * k + 72) = 1754 * k + 298 ∧
    a (420 * k + 73) = 2034 * k + 354 := by
  obtain ⟨c128, c129, c130, c131, c132, c133, c134, c135, c136, c137, c138, c139, c140, c141, c142, c143⟩ := closedK8.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 420 * k + 66 = 420 * k + (2 + 64) from rfl, b_res k 64 (by decide), c128, c129]
  · rw [show 420 * k + 67 = 420 * k + (2 + 65) from rfl, b_res k 65 (by decide), c130, c131]
  · rw [show 420 * k + 68 = 420 * k + (2 + 66) from rfl, b_res k 66 (by decide), c132, c133]
  · rw [show 420 * k + 69 = 420 * k + (2 + 67) from rfl, b_res k 67 (by decide), c134, c135]
  · rw [show 420 * k + 70 = 420 * k + (2 + 68) from rfl, b_res k 68 (by decide), c136, c137]
  · rw [show 420 * k + 71 = 420 * k + (2 + 69) from rfl, b_res k 69 (by decide), c138, c139]
  · rw [show 420 * k + 72 = 420 * k + (2 + 70) from rfl, b_res k 70 (by decide), c140, c141]
  · rw [show 420 * k + 73 = 420 * k + (2 + 71) from rfl, b_res k 71 (by decide), c142, c143]

theorem a_closed9 (k : ℕ) :
    a (420 * k + 74) = 1894 * k + 336 ∧
    a (420 * k + 75) = 1894 * k + 334 ∧
    a (420 * k + 76) = 1894 * k + 346 ∧
    a (420 * k + 77) = 2034 * k + 372 ∧
    a (420 * k + 78) = 1754 * k + 326 ∧
    a (420 * k + 79) = 2034 * k + 382 ∧
    a (420 * k + 80) = 1894 * k + 360 ∧
    a (420 * k + 81) = 1894 * k + 368 := by
  obtain ⟨c144, c145, c146, c147, c148, c149, c150, c151, c152, c153, c154, c155, c156, c157, c158, c159⟩ := closedK9.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 420 * k + 74 = 420 * k + (2 + 72) from rfl, b_res k 72 (by decide), c144, c145]
  · rw [show 420 * k + 75 = 420 * k + (2 + 73) from rfl, b_res k 73 (by decide), c146, c147]
  · rw [show 420 * k + 76 = 420 * k + (2 + 74) from rfl, b_res k 74 (by decide), c148, c149]
  · rw [show 420 * k + 77 = 420 * k + (2 + 75) from rfl, b_res k 75 (by decide), c150, c151]
  · rw [show 420 * k + 78 = 420 * k + (2 + 76) from rfl, b_res k 76 (by decide), c152, c153]
  · rw [show 420 * k + 79 = 420 * k + (2 + 77) from rfl, b_res k 77 (by decide), c154, c155]
  · rw [show 420 * k + 80 = 420 * k + (2 + 78) from rfl, b_res k 78 (by decide), c156, c157]
  · rw [show 420 * k + 81 = 420 * k + (2 + 79) from rfl, b_res k 79 (by decide), c158, c159]

theorem a_closed10 (k : ℕ) :
    a (420 * k + 82) = 1894 * k + 366 ∧
    a (420 * k + 83) = 2034 * k + 404 ∧
    a (420 * k + 84) = 1754 * k + 352 ∧
    a (420 * k + 85) = 2034 * k + 408 ∧
    a (420 * k + 86) = 1894 * k + 392 ∧
    a (420 * k + 87) = 1894 * k + 390 ∧
    a (420 * k + 88) = 1894 * k + 396 ∧
    a (420 * k + 89) = 2034 * k + 432 := by
  obtain ⟨c160, c161, c162, c163, c164, c165, c166, c167, c168, c169, c170, c171, c172, c173, c174, c175⟩ := closedK10.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 420 * k + 82 = 420 * k + (2 + 80) from rfl, b_res k 80 (by decide), c160, c161]
  · rw [show 420 * k + 83 = 420 * k + (2 + 81) from rfl, b_res k 81 (by decide), c162, c163]
  · rw [show 420 * k + 84 = 420 * k + (2 + 82) from rfl, b_res k 82 (by decide), c164, c165]
  · rw [show 420 * k + 85 = 420 * k + (2 + 83) from rfl, b_res k 83 (by decide), c166, c167]
  · rw [show 420 * k + 86 = 420 * k + (2 + 84) from rfl, b_res k 84 (by decide), c168, c169]
  · rw [show 420 * k + 87 = 420 * k + (2 + 85) from rfl, b_res k 85 (by decide), c170, c171]
  · rw [show 420 * k + 88 = 420 * k + (2 + 86) from rfl, b_res k 86 (by decide), c172, c173]
  · rw [show 420 * k + 89 = 420 * k + (2 + 87) from rfl, b_res k 87 (by decide), c174, c175]

theorem a_closed11 (k : ℕ) :
    a (420 * k + 90) = 1754 * k + 376 ∧
    a (420 * k + 91) = 2034 * k + 442 ∧
    a (420 * k + 92) = 1894 * k + 412 ∧
    a (420 * k + 93) = 1894 * k + 420 ∧
    a (420 * k + 94) = 1894 * k + 426 ∧
    a (420 * k + 95) = 2034 * k + 458 ∧
    a (420 * k + 96) = 1754 * k + 402 ∧
    a (420 * k + 97) = 2034 * k + 468 := by
  obtain ⟨c176, c177, c178, c179, c180, c181, c182, c183, c184, c185, c186, c187, c188, c189, c190, c191⟩ := closedK11.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 420 * k + 90 = 420 * k + (2 + 88) from rfl, b_res k 88 (by decide), c176, c177]
  · rw [show 420 * k + 91 = 420 * k + (2 + 89) from rfl, b_res k 89 (by decide), c178, c179]
  · rw [show 420 * k + 92 = 420 * k + (2 + 90) from rfl, b_res k 90 (by decide), c180, c181]
  · rw [show 420 * k + 93 = 420 * k + (2 + 91) from rfl, b_res k 91 (by decide), c182, c183]
  · rw [show 420 * k + 94 = 420 * k + (2 + 92) from rfl, b_res k 92 (by decide), c184, c185]
  · rw [show 420 * k + 95 = 420 * k + (2 + 93) from rfl, b_res k 93 (by decide), c186, c187]
  · rw [show 420 * k + 96 = 420 * k + (2 + 94) from rfl, b_res k 94 (by decide), c188, c189]
  · rw [show 420 * k + 97 = 420 * k + (2 + 95) from rfl, b_res k 95 (by decide), c190, c191]

theorem a_closed12 (k : ℕ) :
    a (420 * k + 98) = 1894 * k + 444 ∧
    a (420 * k + 99) = 1894 * k + 446 ∧
    a (420 * k + 100) = 1894 * k + 448 ∧
    a (420 * k + 101) = 2034 * k + 494 ∧
    a (420 * k + 102) = 1754 * k + 424 ∧
    a (420 * k + 103) = 2034 * k + 496 ∧
    a (420 * k + 104) = 1894 * k + 472 ∧
    a (420 * k + 105) = 1894 * k + 472 := by
  obtain ⟨c192, c193, c194, c195, c196, c197, c198, c199, c200, c201, c202, c203, c204, c205, c206, c207⟩ := closedK12.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 420 * k + 98 = 420 * k + (2 + 96) from rfl, b_res k 96 (by decide), c192, c193]
  · rw [show 420 * k + 99 = 420 * k + (2 + 97) from rfl, b_res k 97 (by decide), c194, c195]
  · rw [show 420 * k + 100 = 420 * k + (2 + 98) from rfl, b_res k 98 (by decide), c196, c197]
  · rw [show 420 * k + 101 = 420 * k + (2 + 99) from rfl, b_res k 99 (by decide), c198, c199]
  · rw [show 420 * k + 102 = 420 * k + (2 + 100) from rfl, b_res k 100 (by decide), c200, c201]
  · rw [show 420 * k + 103 = 420 * k + (2 + 101) from rfl, b_res k 101 (by decide), c202, c203]
  · rw [show 420 * k + 104 = 420 * k + (2 + 102) from rfl, b_res k 102 (by decide), c204, c205]
  · rw [show 420 * k + 105 = 420 * k + (2 + 103) from rfl, b_res k 103 (by decide), c206, c207]

theorem a_closed13 (k : ℕ) :
    a (420 * k + 106) = 1894 * k + 480 ∧
    a (420 * k + 107) = 2034 * k + 516 ∧
    a (420 * k + 108) = 1754 * k + 452 ∧
    a (420 * k + 109) = 2034 * k + 528 ∧
    a (420 * k + 110) = 1894 * k + 494 ∧
    a (420 * k + 111) = 1894 * k + 504 ∧
    a (420 * k + 112) = 1894 * k + 502 ∧
    a (420 * k + 113) = 2034 * k + 548 := by
  obtain ⟨c208, c209, c210, c211, c212, c213, c214, c215, c216, c217, c218, c219, c220, c221, c222, c223⟩ := closedK13.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 420 * k + 106 = 420 * k + (2 + 104) from rfl, b_res k 104 (by decide), c208, c209]
  · rw [show 420 * k + 107 = 420 * k + (2 + 105) from rfl, b_res k 105 (by decide), c210, c211]
  · rw [show 420 * k + 108 = 420 * k + (2 + 106) from rfl, b_res k 106 (by decide), c212, c213]
  · rw [show 420 * k + 109 = 420 * k + (2 + 107) from rfl, b_res k 107 (by decide), c214, c215]
  · rw [show 420 * k + 110 = 420 * k + (2 + 108) from rfl, b_res k 108 (by decide), c216, c217]
  · rw [show 420 * k + 111 = 420 * k + (2 + 109) from rfl, b_res k 109 (by decide), c218, c219]
  · rw [show 420 * k + 112 = 420 * k + (2 + 110) from rfl, b_res k 110 (by decide), c220, c221]
  · rw [show 420 * k + 113 = 420 * k + (2 + 111) from rfl, b_res k 111 (by decide), c222, c223]

theorem a_closed14 (k : ℕ) :
    a (420 * k + 114) = 1754 * k + 478 ∧
    a (420 * k + 115) = 2034 * k + 554 ∧
    a (420 * k + 116) = 1894 * k + 526 ∧
    a (420 * k + 117) = 1894 * k + 524 ∧
    a (420 * k + 118) = 1894 * k + 534 ∧
    a (420 * k + 119) = 2034 * k + 578 ∧
    a (420 * k + 120) = 1754 * k + 498 ∧
    a (420 * k + 121) = 2034 * k + 588 := by
  obtain ⟨c224, c225, c226, c227, c228, c229, c230, c231, c232, c233, c234, c235, c236, c237, c238, c239⟩ := closedK14.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 420 * k + 114 = 420 * k + (2 + 112) from rfl, b_res k 112 (by decide), c224, c225]
  · rw [show 420 * k + 115 = 420 * k + (2 + 113) from rfl, b_res k 113 (by decide), c226, c227]
  · rw [show 420 * k + 116 = 420 * k + (2 + 114) from rfl, b_res k 114 (by decide), c228, c229]
  · rw [show 420 * k + 117 = 420 * k + (2 + 115) from rfl, b_res k 115 (by decide), c230, c231]
  · rw [show 420 * k + 118 = 420 * k + (2 + 116) from rfl, b_res k 116 (by decide), c232, c233]
  · rw [show 420 * k + 119 = 420 * k + (2 + 117) from rfl, b_res k 117 (by decide), c234, c235]
  · rw [show 420 * k + 120 = 420 * k + (2 + 118) from rfl, b_res k 118 (by decide), c236, c237]
  · rw [show 420 * k + 121 = 420 * k + (2 + 119) from rfl, b_res k 119 (by decide), c238, c239]

theorem a_closed15 (k : ℕ) :
    a (420 * k + 122) = 1894 * k + 550 ∧
    a (420 * k + 123) = 1894 * k + 554 ∧
    a (420 * k + 124) = 1894 * k + 558 ∧
    a (420 * k + 125) = 2034 * k + 606 ∧
    a (420 * k + 126) = 1754 * k + 530 ∧
    a (420 * k + 127) = 2034 * k + 610 ∧
    a (420 * k + 128) = 1894 * k + 578 ∧
    a (420 * k + 129) = 1894 * k + 584 := by
  obtain ⟨c240, c241, c242, c243, c244, c245, c246, c247, c248, c249, c250, c251, c252, c253, c254, c255⟩ := closedK15.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 420 * k + 122 = 420 * k + (2 + 120) from rfl, b_res k 120 (by decide), c240, c241]
  · rw [show 420 * k + 123 = 420 * k + (2 + 121) from rfl, b_res k 121 (by decide), c242, c243]
  · rw [show 420 * k + 124 = 420 * k + (2 + 122) from rfl, b_res k 122 (by decide), c244, c245]
  · rw [show 420 * k + 125 = 420 * k + (2 + 123) from rfl, b_res k 123 (by decide), c246, c247]
  · rw [show 420 * k + 126 = 420 * k + (2 + 124) from rfl, b_res k 124 (by decide), c248, c249]
  · rw [show 420 * k + 127 = 420 * k + (2 + 125) from rfl, b_res k 125 (by decide), c250, c251]
  · rw [show 420 * k + 128 = 420 * k + (2 + 126) from rfl, b_res k 126 (by decide), c252, c253]
  · rw [show 420 * k + 129 = 420 * k + (2 + 127) from rfl, b_res k 127 (by decide), c254, c255]

theorem a_closed16 (k : ℕ) :
    a (420 * k + 130) = 1894 * k + 584 ∧
    a (420 * k + 131) = 2034 * k + 636 ∧
    a (420 * k + 132) = 1754 * k + 550 ∧
    a (420 * k + 133) = 2034 * k + 644 ∧
    a (420 * k + 134) = 1894 * k + 606 ∧
    a (420 * k + 135) = 1894 * k + 606 ∧
    a (420 * k + 136) = 1894 * k + 616 ∧
    a (420 * k + 137) = 2034 * k + 662 := by
  obtain ⟨c256, c257, c258, c259, c260, c261, c262, c263, c264, c265, c266, c267, c268, c269, c270, c271⟩ := closedK16.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 420 * k + 130 = 420 * k + (2 + 128) from rfl, b_res k 128 (by decide), c256, c257]
  · rw [show 420 * k + 131 = 420 * k + (2 + 129) from rfl, b_res k 129 (by decide), c258, c259]
  · rw [show 420 * k + 132 = 420 * k + (2 + 130) from rfl, b_res k 130 (by decide), c260, c261]
  · rw [show 420 * k + 133 = 420 * k + (2 + 131) from rfl, b_res k 131 (by decide), c262, c263]
  · rw [show 420 * k + 134 = 420 * k + (2 + 132) from rfl, b_res k 132 (by decide), c264, c265]
  · rw [show 420 * k + 135 = 420 * k + (2 + 133) from rfl, b_res k 133 (by decide), c266, c267]
  · rw [show 420 * k + 136 = 420 * k + (2 + 134) from rfl, b_res k 134 (by decide), c268, c269]
  · rw [show 420 * k + 137 = 420 * k + (2 + 135) from rfl, b_res k 135 (by decide), c270, c271]

theorem a_closed17 (k : ℕ) :
    a (420 * k + 138) = 1754 * k + 576 ∧
    a (420 * k + 139) = 2034 * k + 674 ∧
    a (420 * k + 140) = 1894 * k + 630 ∧
    a (420 * k + 141) = 1894 * k + 638 ∧
    a (420 * k + 142) = 1894 * k + 638 ∧
    a (420 * k + 143) = 2034 * k + 694 ∧
    a (420 * k + 144) = 1754 * k + 602 ∧
    a (420 * k + 145) = 2034 * k + 698 := by
  obtain ⟨c272, c273, c274, c275, c276, c277, c278, c279, c280, c281, c282, c283, c284, c285, c286, c287⟩ := closedK17.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 420 * k + 138 = 420 * k + (2 + 136) from rfl, b_res k 136 (by decide), c272, c273]
  · rw [show 420 * k + 139 = 420 * k + (2 + 137) from rfl, b_res k 137 (by decide), c274, c275]
  · rw [show 420 * k + 140 = 420 * k + (2 + 138) from rfl, b_res k 138 (by decide), c276, c277]
  · rw [show 420 * k + 141 = 420 * k + (2 + 139) from rfl, b_res k 139 (by decide), c278, c279]
  · rw [show 420 * k + 142 = 420 * k + (2 + 140) from rfl, b_res k 140 (by decide), c280, c281]
  · rw [show 420 * k + 143 = 420 * k + (2 + 141) from rfl, b_res k 141 (by decide), c282, c283]
  · rw [show 420 * k + 144 = 420 * k + (2 + 142) from rfl, b_res k 142 (by decide), c284, c285]
  · rw [show 420 * k + 145 = 420 * k + (2 + 143) from rfl, b_res k 143 (by decide), c286, c287]

theorem a_closed18 (k : ℕ) :
    a (420 * k + 146) = 1894 * k + 664 ∧
    a (420 * k + 147) = 1894 * k + 660 ∧
    a (420 * k + 148) = 1894 * k + 666 ∧
    a (420 * k + 149) = 2034 * k + 724 ∧
    a (420 * k + 150) = 1754 * k + 626 ∧
    a (420 * k + 151) = 2034 * k + 732 ∧
    a (420 * k + 152) = 1894 * k + 682 ∧
    a (420 * k + 153) = 1894 * k + 692 := by
  obtain ⟨c288, c289, c290, c291, c292, c293, c294, c295, c296, c297, c298, c299, c300, c301, c302, c303⟩ := closedK18.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 420 * k + 146 = 420 * k + (2 + 144) from rfl, b_res k 144 (by decide), c288, c289]
  · rw [show 420 * k + 147 = 420 * k + (2 + 145) from rfl, b_res k 145 (by decide), c290, c291]
  · rw [show 420 * k + 148 = 420 * k + (2 + 146) from rfl, b_res k 146 (by decide), c292, c293]
  · rw [show 420 * k + 149 = 420 * k + (2 + 147) from rfl, b_res k 147 (by decide), c294, c295]
  · rw [show 420 * k + 150 = 420 * k + (2 + 148) from rfl, b_res k 148 (by decide), c296, c297]
  · rw [show 420 * k + 151 = 420 * k + (2 + 149) from rfl, b_res k 149 (by decide), c298, c299]
  · rw [show 420 * k + 152 = 420 * k + (2 + 150) from rfl, b_res k 150 (by decide), c300, c301]
  · rw [show 420 * k + 153 = 420 * k + (2 + 151) from rfl, b_res k 151 (by decide), c302, c303]

theorem a_closed19 (k : ℕ) :
    a (420 * k + 154) = 1894 * k + 696 ∧
    a (420 * k + 155) = 2034 * k + 748 ∧
    a (420 * k + 156) = 1754 * k + 654 ∧
    a (420 * k + 157) = 2034 * k + 758 ∧
    a (420 * k + 158) = 1894 * k + 714 ∧
    a (420 * k + 159) = 1894 * k + 716 ∧
    a (420 * k + 160) = 1894 * k + 720 ∧
    a (420 * k + 161) = 2034 * k + 784 := by
  obtain ⟨c304, c305, c306, c307, c308, c309, c310, c311, c312, c313, c314, c315, c316, c317, c318, c319⟩ := closedK19.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 420 * k + 154 = 420 * k + (2 + 152) from rfl, b_res k 152 (by decide), c304, c305]
  · rw [show 420 * k + 155 = 420 * k + (2 + 153) from rfl, b_res k 153 (by decide), c306, c307]
  · rw [show 420 * k + 156 = 420 * k + (2 + 154) from rfl, b_res k 154 (by decide), c308, c309]
  · rw [show 420 * k + 157 = 420 * k + (2 + 155) from rfl, b_res k 155 (by decide), c310, c311]
  · rw [show 420 * k + 158 = 420 * k + (2 + 156) from rfl, b_res k 156 (by decide), c312, c313]
  · rw [show 420 * k + 159 = 420 * k + (2 + 157) from rfl, b_res k 157 (by decide), c314, c315]
  · rw [show 420 * k + 160 = 420 * k + (2 + 158) from rfl, b_res k 158 (by decide), c316, c317]
  · rw [show 420 * k + 161 = 420 * k + (2 + 159) from rfl, b_res k 159 (by decide), c318, c319]

theorem a_closed20 (k : ℕ) :
    a (420 * k + 162) = 1754 * k + 674 ∧
    a (420 * k + 163) = 2034 * k + 788 ∧
    a (420 * k + 164) = 1894 * k + 742 ∧
    a (420 * k + 165) = 1894 * k + 742 ∧
    a (420 * k + 166) = 1894 * k + 750 ∧
    a (420 * k + 167) = 2034 * k + 808 ∧
    a (420 * k + 168) = 1754 * k + 702 ∧
    a (420 * k + 169) = 2034 * k + 818 := by
  obtain ⟨c320, c321, c322, c323, c324, c325, c326, c327, c328, c329, c330, c331, c332, c333, c334, c335⟩ := closedK20.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 420 * k + 162 = 420 * k + (2 + 160) from rfl, b_res k 160 (by decide), c320, c321]
  · rw [show 420 * k + 163 = 420 * k + (2 + 161) from rfl, b_res k 161 (by decide), c322, c323]
  · rw [show 420 * k + 164 = 420 * k + (2 + 162) from rfl, b_res k 162 (by decide), c324, c325]
  · rw [show 420 * k + 165 = 420 * k + (2 + 163) from rfl, b_res k 163 (by decide), c326, c327]
  · rw [show 420 * k + 166 = 420 * k + (2 + 164) from rfl, b_res k 164 (by decide), c328, c329]
  · rw [show 420 * k + 167 = 420 * k + (2 + 165) from rfl, b_res k 165 (by decide), c330, c331]
  · rw [show 420 * k + 168 = 420 * k + (2 + 166) from rfl, b_res k 166 (by decide), c332, c333]
  · rw [show 420 * k + 169 = 420 * k + (2 + 167) from rfl, b_res k 167 (by decide), c334, c335]

theorem a_closed21 (k : ℕ) :
    a (420 * k + 170) = 1894 * k + 766 ∧
    a (420 * k + 171) = 1894 * k + 774 ∧
    a (420 * k + 172) = 1894 * k + 772 ∧
    a (420 * k + 173) = 2034 * k + 838 ∧
    a (420 * k + 174) = 1754 * k + 730 ∧
    a (420 * k + 175) = 2034 * k + 844 ∧
    a (420 * k + 176) = 1894 * k + 796 ∧
    a (420 * k + 177) = 1894 * k + 796 := by
  obtain ⟨c336, c337, c338, c339, c340, c341, c342, c343, c344, c345, c346, c347, c348, c349, c350, c351⟩ := closedK21.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 420 * k + 170 = 420 * k + (2 + 168) from rfl, b_res k 168 (by decide), c336, c337]
  · rw [show 420 * k + 171 = 420 * k + (2 + 169) from rfl, b_res k 169 (by decide), c338, c339]
  · rw [show 420 * k + 172 = 420 * k + (2 + 170) from rfl, b_res k 170 (by decide), c340, c341]
  · rw [show 420 * k + 173 = 420 * k + (2 + 171) from rfl, b_res k 171 (by decide), c342, c343]
  · rw [show 420 * k + 174 = 420 * k + (2 + 172) from rfl, b_res k 172 (by decide), c344, c345]
  · rw [show 420 * k + 175 = 420 * k + (2 + 173) from rfl, b_res k 173 (by decide), c346, c347]
  · rw [show 420 * k + 176 = 420 * k + (2 + 174) from rfl, b_res k 174 (by decide), c348, c349]
  · rw [show 420 * k + 177 = 420 * k + (2 + 175) from rfl, b_res k 175 (by decide), c350, c351]

theorem a_closed22 (k : ℕ) :
    a (420 * k + 178) = 1894 * k + 804 ∧
    a (420 * k + 179) = 2034 * k + 868 ∧
    a (420 * k + 180) = 1754 * k + 748 ∧
    a (420 * k + 181) = 2034 * k + 880 ∧
    a (420 * k + 182) = 1894 * k + 820 ∧
    a (420 * k + 183) = 1894 * k + 824 ∧
    a (420 * k + 184) = 1894 * k + 830 ∧
    a (420 * k + 185) = 2034 * k + 896 := by
  obtain ⟨c352, c353, c354, c355, c356, c357, c358, c359, c360, c361, c362, c363, c364, c365, c366, c367⟩ := closedK22.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 420 * k + 178 = 420 * k + (2 + 176) from rfl, b_res k 176 (by decide), c352, c353]
  · rw [show 420 * k + 179 = 420 * k + (2 + 177) from rfl, b_res k 177 (by decide), c354, c355]
  · rw [show 420 * k + 180 = 420 * k + (2 + 178) from rfl, b_res k 178 (by decide), c356, c357]
  · rw [show 420 * k + 181 = 420 * k + (2 + 179) from rfl, b_res k 179 (by decide), c358, c359]
  · rw [show 420 * k + 182 = 420 * k + (2 + 180) from rfl, b_res k 180 (by decide), c360, c361]
  · rw [show 420 * k + 183 = 420 * k + (2 + 181) from rfl, b_res k 181 (by decide), c362, c363]
  · rw [show 420 * k + 184 = 420 * k + (2 + 182) from rfl, b_res k 182 (by decide), c364, c365]
  · rw [show 420 * k + 185 = 420 * k + (2 + 183) from rfl, b_res k 183 (by decide), c366, c367]

theorem a_closed23 (k : ℕ) :
    a (420 * k + 186) = 1754 * k + 780 ∧
    a (420 * k + 187) = 2034 * k + 900 ∧
    a (420 * k + 188) = 1894 * k + 850 ∧
    a (420 * k + 189) = 1894 * k + 854 ∧
    a (420 * k + 190) = 1894 * k + 854 ∧
    a (420 * k + 191) = 2034 * k + 928 ∧
    a (420 * k + 192) = 1754 * k + 800 ∧
    a (420 * k + 193) = 2034 * k + 934 := by
  obtain ⟨c368, c369, c370, c371, c372, c373, c374, c375, c376, c377, c378, c379, c380, c381, c382, c383⟩ := closedK23.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 420 * k + 186 = 420 * k + (2 + 184) from rfl, b_res k 184 (by decide), c368, c369]
  · rw [show 420 * k + 187 = 420 * k + (2 + 185) from rfl, b_res k 185 (by decide), c370, c371]
  · rw [show 420 * k + 188 = 420 * k + (2 + 186) from rfl, b_res k 186 (by decide), c372, c373]
  · rw [show 420 * k + 189 = 420 * k + (2 + 187) from rfl, b_res k 187 (by decide), c374, c375]
  · rw [show 420 * k + 190 = 420 * k + (2 + 188) from rfl, b_res k 188 (by decide), c376, c377]
  · rw [show 420 * k + 191 = 420 * k + (2 + 189) from rfl, b_res k 189 (by decide), c378, c379]
  · rw [show 420 * k + 192 = 420 * k + (2 + 190) from rfl, b_res k 190 (by decide), c380, c381]
  · rw [show 420 * k + 193 = 420 * k + (2 + 191) from rfl, b_res k 191 (by decide), c382, c383]

theorem a_closed24 (k : ℕ) :
    a (420 * k + 194) = 1894 * k + 876 ∧
    a (420 * k + 195) = 1894 * k + 878 ∧
    a (420 * k + 196) = 1894 * k + 886 ∧
    a (420 * k + 197) = 2034 * k + 952 ∧
    a (420 * k + 198) = 1754 * k + 828 ∧
    a (420 * k + 199) = 2034 * k + 964 ∧
    a (420 * k + 200) = 1894 * k + 900 ∧
    a (420 * k + 201) = 1894 * k + 908 := by
  obtain ⟨c384, c385, c386, c387, c388, c389, c390, c391, c392, c393, c394, c395, c396, c397, c398, c399⟩ := closedK24.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 420 * k + 194 = 420 * k + (2 + 192) from rfl, b_res k 192 (by decide), c384, c385]
  · rw [show 420 * k + 195 = 420 * k + (2 + 193) from rfl, b_res k 193 (by decide), c386, c387]
  · rw [show 420 * k + 196 = 420 * k + (2 + 194) from rfl, b_res k 194 (by decide), c388, c389]
  · rw [show 420 * k + 197 = 420 * k + (2 + 195) from rfl, b_res k 195 (by decide), c390, c391]
  · rw [show 420 * k + 198 = 420 * k + (2 + 196) from rfl, b_res k 196 (by decide), c392, c393]
  · rw [show 420 * k + 199 = 420 * k + (2 + 197) from rfl, b_res k 197 (by decide), c394, c395]
  · rw [show 420 * k + 200 = 420 * k + (2 + 198) from rfl, b_res k 198 (by decide), c396, c397]
  · rw [show 420 * k + 201 = 420 * k + (2 + 199) from rfl, b_res k 199 (by decide), c398, c399]

theorem a_closed25 (k : ℕ) :
    a (420 * k + 202) = 1894 * k + 910 ∧
    a (420 * k + 203) = 2034 * k + 984 ∧
    a (420 * k + 204) = 1754 * k + 852 ∧
    a (420 * k + 205) = 2034 * k + 990 ∧
    a (420 * k + 206) = 1894 * k + 934 ∧
    a (420 * k + 207) = 1894 * k + 930 ∧
    a (420 * k + 208) = 1894 * k + 936 ∧
    a (420 * k + 209) = 2034 * k + 1016 := by
  obtain ⟨c400, c401, c402, c403, c404, c405, c406, c407, c408, c409, c410, c411, c412, c413, c414, c415⟩ := closedK25.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 420 * k + 202 = 420 * k + (2 + 200) from rfl, b_res k 200 (by decide), c400, c401]
  · rw [show 420 * k + 203 = 420 * k + (2 + 201) from rfl, b_res k 201 (by decide), c402, c403]
  · rw [show 420 * k + 204 = 420 * k + (2 + 202) from rfl, b_res k 202 (by decide), c404, c405]
  · rw [show 420 * k + 205 = 420 * k + (2 + 203) from rfl, b_res k 203 (by decide), c406, c407]
  · rw [show 420 * k + 206 = 420 * k + (2 + 204) from rfl, b_res k 204 (by decide), c408, c409]
  · rw [show 420 * k + 207 = 420 * k + (2 + 205) from rfl, b_res k 205 (by decide), c410, c411]
  · rw [show 420 * k + 208 = 420 * k + (2 + 206) from rfl, b_res k 206 (by decide), c412, c413]
  · rw [show 420 * k + 209 = 420 * k + (2 + 207) from rfl, b_res k 207 (by decide), c414, c415]

theorem a_closed26 (k : ℕ) :
    a (420 * k + 210) = 1754 * k + 876 ∧
    a (420 * k + 211) = 2034 * k + 1022 ∧
    a (420 * k + 212) = 1894 * k + 954 ∧
    a (420 * k + 213) = 1894 * k + 962 ∧
    a (420 * k + 214) = 1894 * k + 966 ∧
    a (420 * k + 215) = 2034 * k + 1038 ∧
    a (420 * k + 216) = 1754 * k + 906 ∧
    a (420 * k + 217) = 2034 * k + 1048 := by
  obtain ⟨c416, c417, c418, c419, c420, c421, c422, c423, c424, c425, c426, c427, c428, c429, c430, c431⟩ := closedK26.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 420 * k + 210 = 420 * k + (2 + 208) from rfl, b_res k 208 (by decide), c416, c417]
  · rw [show 420 * k + 211 = 420 * k + (2 + 209) from rfl, b_res k 209 (by decide), c418, c419]
  · rw [show 420 * k + 212 = 420 * k + (2 + 210) from rfl, b_res k 210 (by decide), c420, c421]
  · rw [show 420 * k + 213 = 420 * k + (2 + 211) from rfl, b_res k 211 (by decide), c422, c423]
  · rw [show 420 * k + 214 = 420 * k + (2 + 212) from rfl, b_res k 212 (by decide), c424, c425]
  · rw [show 420 * k + 215 = 420 * k + (2 + 213) from rfl, b_res k 213 (by decide), c426, c427]
  · rw [show 420 * k + 216 = 420 * k + (2 + 214) from rfl, b_res k 214 (by decide), c428, c429]
  · rw [show 420 * k + 217 = 420 * k + (2 + 215) from rfl, b_res k 215 (by decide), c430, c431]

theorem a_closed27 (k : ℕ) :
    a (420 * k + 218) = 1894 * k + 984 ∧
    a (420 * k + 219) = 1894 * k + 988 ∧
    a (420 * k + 220) = 1894 * k + 990 ∧
    a (420 * k + 221) = 2034 * k + 1074 ∧
    a (420 * k + 222) = 1754 * k + 924 ∧
    a (420 * k + 223) = 2034 * k + 1080 ∧
    a (420 * k + 224) = 1894 * k + 1012 ∧
    a (420 * k + 225) = 1894 * k + 1012 := by
  obtain ⟨c432, c433, c434, c435, c436, c437, c438, c439, c440, c441, c442, c443, c444, c445, c446, c447⟩ := closedK27.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 420 * k + 218 = 420 * k + (2 + 216) from rfl, b_res k 216 (by decide), c432, c433]
  · rw [show 420 * k + 219 = 420 * k + (2 + 217) from rfl, b_res k 217 (by decide), c434, c435]
  · rw [show 420 * k + 220 = 420 * k + (2 + 218) from rfl, b_res k 218 (by decide), c436, c437]
  · rw [show 420 * k + 221 = 420 * k + (2 + 219) from rfl, b_res k 219 (by decide), c438, c439]
  · rw [show 420 * k + 222 = 420 * k + (2 + 220) from rfl, b_res k 220 (by decide), c440, c441]
  · rw [show 420 * k + 223 = 420 * k + (2 + 221) from rfl, b_res k 221 (by decide), c442, c443]
  · rw [show 420 * k + 224 = 420 * k + (2 + 222) from rfl, b_res k 222 (by decide), c444, c445]
  · rw [show 420 * k + 225 = 420 * k + (2 + 223) from rfl, b_res k 223 (by decide), c446, c447]

theorem a_closed28 (k : ℕ) :
    a (420 * k + 226) = 1894 * k + 1022 ∧
    a (420 * k + 227) = 2034 * k + 1098 ∧
    a (420 * k + 228) = 1754 * k + 952 ∧
    a (420 * k + 229) = 2034 * k + 1108 ∧
    a (420 * k + 230) = 1894 * k + 1038 ∧
    a (420 * k + 231) = 1894 * k + 1044 ∧
    a (420 * k + 232) = 1894 * k + 1042 ∧
    a (420 * k + 233) = 2034 * k + 1130 := by
  obtain ⟨c448, c449, c450, c451, c452, c453, c454, c455, c456, c457, c458, c459, c460, c461, c462, c463⟩ := closedK28.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 420 * k + 226 = 420 * k + (2 + 224) from rfl, b_res k 224 (by decide), c448, c449]
  · rw [show 420 * k + 227 = 420 * k + (2 + 225) from rfl, b_res k 225 (by decide), c450, c451]
  · rw [show 420 * k + 228 = 420 * k + (2 + 226) from rfl, b_res k 226 (by decide), c452, c453]
  · rw [show 420 * k + 229 = 420 * k + (2 + 227) from rfl, b_res k 227 (by decide), c454, c455]
  · rw [show 420 * k + 230 = 420 * k + (2 + 228) from rfl, b_res k 228 (by decide), c456, c457]
  · rw [show 420 * k + 231 = 420 * k + (2 + 229) from rfl, b_res k 229 (by decide), c458, c459]
  · rw [show 420 * k + 232 = 420 * k + (2 + 230) from rfl, b_res k 230 (by decide), c460, c461]
  · rw [show 420 * k + 233 = 420 * k + (2 + 231) from rfl, b_res k 231 (by decide), c462, c463]

theorem a_closed29 (k : ℕ) :
    a (420 * k + 234) = 1754 * k + 980 ∧
    a (420 * k + 235) = 2034 * k + 1134 ∧
    a (420 * k + 236) = 1894 * k + 1066 ∧
    a (420 * k + 237) = 1894 * k + 1068 ∧
    a (420 * k + 238) = 1894 * k + 1074 ∧
    a (420 * k + 239) = 2034 * k + 1158 ∧
    a (420 * k + 240) = 1754 * k + 1000 ∧
    a (420 * k + 241) = 2034 * k + 1170 := by
  obtain ⟨c464, c465, c466, c467, c468, c469, c470, c471, c472, c473, c474, c475, c476, c477, c478, c479⟩ := closedK29.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 420 * k + 234 = 420 * k + (2 + 232) from rfl, b_res k 232 (by decide), c464, c465]
  · rw [show 420 * k + 235 = 420 * k + (2 + 233) from rfl, b_res k 233 (by decide), c466, c467]
  · rw [show 420 * k + 236 = 420 * k + (2 + 234) from rfl, b_res k 234 (by decide), c468, c469]
  · rw [show 420 * k + 237 = 420 * k + (2 + 235) from rfl, b_res k 235 (by decide), c470, c471]
  · rw [show 420 * k + 238 = 420 * k + (2 + 236) from rfl, b_res k 236 (by decide), c472, c473]
  · rw [show 420 * k + 239 = 420 * k + (2 + 237) from rfl, b_res k 237 (by decide), c474, c475]
  · rw [show 420 * k + 240 = 420 * k + (2 + 238) from rfl, b_res k 238 (by decide), c476, c477]
  · rw [show 420 * k + 241 = 420 * k + (2 + 239) from rfl, b_res k 239 (by decide), c478, c479]

theorem a_closed30 (k : ℕ) :
    a (420 * k + 242) = 1894 * k + 1090 ∧
    a (420 * k + 243) = 1894 * k + 1094 ∧
    a (420 * k + 244) = 1894 * k + 1102 ∧
    a (420 * k + 245) = 2034 * k + 1186 ∧
    a (420 * k + 246) = 1754 * k + 1030 ∧
    a (420 * k + 247) = 2034 * k + 1192 ∧
    a (420 * k + 248) = 1894 * k + 1120 ∧
    a (420 * k + 249) = 1894 * k + 1124 := by
  obtain ⟨c480, c481, c482, c483, c484, c485, c486, c487, c488, c489, c490, c491, c492, c493, c494, c495⟩ := closedK30.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 420 * k + 242 = 420 * k + (2 + 240) from rfl, b_res k 240 (by decide), c480, c481]
  · rw [show 420 * k + 243 = 420 * k + (2 + 241) from rfl, b_res k 241 (by decide), c482, c483]
  · rw [show 420 * k + 244 = 420 * k + (2 + 242) from rfl, b_res k 242 (by decide), c484, c485]
  · rw [show 420 * k + 245 = 420 * k + (2 + 243) from rfl, b_res k 243 (by decide), c486, c487]
  · rw [show 420 * k + 246 = 420 * k + (2 + 244) from rfl, b_res k 244 (by decide), c488, c489]
  · rw [show 420 * k + 247 = 420 * k + (2 + 245) from rfl, b_res k 245 (by decide), c490, c491]
  · rw [show 420 * k + 248 = 420 * k + (2 + 246) from rfl, b_res k 246 (by decide), c492, c493]
  · rw [show 420 * k + 249 = 420 * k + (2 + 247) from rfl, b_res k 247 (by decide), c494, c495]

theorem a_closed31 (k : ℕ) :
    a (420 * k + 250) = 1894 * k + 1124 ∧
    a (420 * k + 251) = 2034 * k + 1220 ∧
    a (420 * k + 252) = 1754 * k + 1050 ∧
    a (420 * k + 253) = 2034 * k + 1224 ∧
    a (420 * k + 254) = 1894 * k + 1148 ∧
    a (420 * k + 255) = 1894 * k + 1148 ∧
    a (420 * k + 256) = 1894 * k + 1156 ∧
    a (420 * k + 257) = 2034 * k + 1242 := by
  obtain ⟨c496, c497, c498, c499, c500, c501, c502, c503, c504, c505, c506, c507, c508, c509, c510, c511⟩ := closedK31.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 420 * k + 250 = 420 * k + (2 + 248) from rfl, b_res k 248 (by decide), c496, c497]
  · rw [show 420 * k + 251 = 420 * k + (2 + 249) from rfl, b_res k 249 (by decide), c498, c499]
  · rw [show 420 * k + 252 = 420 * k + (2 + 250) from rfl, b_res k 250 (by decide), c500, c501]
  · rw [show 420 * k + 253 = 420 * k + (2 + 251) from rfl, b_res k 251 (by decide), c502, c503]
  · rw [show 420 * k + 254 = 420 * k + (2 + 252) from rfl, b_res k 252 (by decide), c504, c505]
  · rw [show 420 * k + 255 = 420 * k + (2 + 253) from rfl, b_res k 253 (by decide), c506, c507]
  · rw [show 420 * k + 256 = 420 * k + (2 + 254) from rfl, b_res k 254 (by decide), c508, c509]
  · rw [show 420 * k + 257 = 420 * k + (2 + 255) from rfl, b_res k 255 (by decide), c510, c511]

theorem a_closed32 (k : ℕ) :
    a (420 * k + 258) = 1754 * k + 1080 ∧
    a (420 * k + 259) = 2034 * k + 1254 ∧
    a (420 * k + 260) = 1894 * k + 1170 ∧
    a (420 * k + 261) = 1894 * k + 1180 ∧
    a (420 * k + 262) = 1894 * k + 1180 ∧
    a (420 * k + 263) = 2034 * k + 1274 ∧
    a (420 * k + 264) = 1754 * k + 1102 ∧
    a (420 * k + 265) = 2034 * k + 1282 := by
  obtain ⟨c512, c513, c514, c515, c516, c517, c518, c519, c520, c521, c522, c523, c524, c525, c526, c527⟩ := closedK32.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 420 * k + 258 = 420 * k + (2 + 256) from rfl, b_res k 256 (by decide), c512, c513]
  · rw [show 420 * k + 259 = 420 * k + (2 + 257) from rfl, b_res k 257 (by decide), c514, c515]
  · rw [show 420 * k + 260 = 420 * k + (2 + 258) from rfl, b_res k 258 (by decide), c516, c517]
  · rw [show 420 * k + 261 = 420 * k + (2 + 259) from rfl, b_res k 259 (by decide), c518, c519]
  · rw [show 420 * k + 262 = 420 * k + (2 + 260) from rfl, b_res k 260 (by decide), c520, c521]
  · rw [show 420 * k + 263 = 420 * k + (2 + 261) from rfl, b_res k 261 (by decide), c522, c523]
  · rw [show 420 * k + 264 = 420 * k + (2 + 262) from rfl, b_res k 262 (by decide), c524, c525]
  · rw [show 420 * k + 265 = 420 * k + (2 + 263) from rfl, b_res k 263 (by decide), c526, c527]

theorem a_closed33 (k : ℕ) :
    a (420 * k + 266) = 1894 * k + 1204 ∧
    a (420 * k + 267) = 1894 * k + 1200 ∧
    a (420 * k + 268) = 1894 * k + 1208 ∧
    a (420 * k + 269) = 2034 * k + 1306 ∧
    a (420 * k + 270) = 1754 * k + 1126 ∧
    a (420 * k + 271) = 2034 * k + 1312 ∧
    a (420 * k + 272) = 1894 * k + 1226 ∧
    a (420 * k + 273) = 1894 * k + 1232 := by
  obtain ⟨c528, c529, c530, c531, c532, c533, c534, c535, c536, c537, c538, c539, c540, c541, c542, c543⟩ := closedK33.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 420 * k + 266 = 420 * k + (2 + 264) from rfl, b_res k 264 (by decide), c528, c529]
  · rw [show 420 * k + 267 = 420 * k + (2 + 265) from rfl, b_res k 265 (by decide), c530, c531]
  · rw [show 420 * k + 268 = 420 * k + (2 + 266) from rfl, b_res k 266 (by decide), c532, c533]
  · rw [show 420 * k + 269 = 420 * k + (2 + 267) from rfl, b_res k 267 (by decide), c534, c535]
  · rw [show 420 * k + 270 = 420 * k + (2 + 268) from rfl, b_res k 268 (by decide), c536, c537]
  · rw [show 420 * k + 271 = 420 * k + (2 + 269) from rfl, b_res k 269 (by decide), c538, c539]
  · rw [show 420 * k + 272 = 420 * k + (2 + 270) from rfl, b_res k 270 (by decide), c540, c541]
  · rw [show 420 * k + 273 = 420 * k + (2 + 271) from rfl, b_res k 271 (by decide), c542, c543]

theorem a_closed34 (k : ℕ) :
    a (420 * k + 274) = 1894 * k + 1236 ∧
    a (420 * k + 275) = 2034 * k + 1330 ∧
    a (420 * k + 276) = 1754 * k + 1156 ∧
    a (420 * k + 277) = 2034 * k + 1338 ∧
    a (420 * k + 278) = 1894 * k + 1254 ∧
    a (420 * k + 279) = 1894 * k + 1260 ∧
    a (420 * k + 280) = 1894 * k + 1260 ∧
    a (420 * k + 281) = 2034 * k + 1364 := by
  obtain ⟨c544, c545, c546, c547, c548, c549, c550, c551, c552, c553, c554, c555, c556, c557, c558, c559⟩ := closedK34.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 420 * k + 274 = 420 * k + (2 + 272) from rfl, b_res k 272 (by decide), c544, c545]
  · rw [show 420 * k + 275 = 420 * k + (2 + 273) from rfl, b_res k 273 (by decide), c546, c547]
  · rw [show 420 * k + 276 = 420 * k + (2 + 274) from rfl, b_res k 274 (by decide), c548, c549]
  · rw [show 420 * k + 277 = 420 * k + (2 + 275) from rfl, b_res k 275 (by decide), c550, c551]
  · rw [show 420 * k + 278 = 420 * k + (2 + 276) from rfl, b_res k 276 (by decide), c552, c553]
  · rw [show 420 * k + 279 = 420 * k + (2 + 277) from rfl, b_res k 277 (by decide), c554, c555]
  · rw [show 420 * k + 280 = 420 * k + (2 + 278) from rfl, b_res k 278 (by decide), c556, c557]
  · rw [show 420 * k + 281 = 420 * k + (2 + 279) from rfl, b_res k 279 (by decide), c558, c559]

theorem a_closed35 (k : ℕ) :
    a (420 * k + 282) = 1754 * k + 1176 ∧
    a (420 * k + 283) = 2034 * k + 1370 ∧
    a (420 * k + 284) = 1894 * k + 1282 ∧
    a (420 * k + 285) = 1894 * k + 1282 ∧
    a (420 * k + 286) = 1894 * k + 1294 ∧
    a (420 * k + 287) = 2034 * k + 1388 ∧
    a (420 * k + 288) = 1754 * k + 1202 ∧
    a (420 * k + 289) = 2034 * k + 1400 := by
  obtain ⟨c560, c561, c562, c563, c564, c565, c566, c567, c568, c569, c570, c571, c572, c573, c574, c575⟩ := closedK35.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 420 * k + 282 = 420 * k + (2 + 280) from rfl, b_res k 280 (by decide), c560, c561]
  · rw [show 420 * k + 283 = 420 * k + (2 + 281) from rfl, b_res k 281 (by decide), c562, c563]
  · rw [show 420 * k + 284 = 420 * k + (2 + 282) from rfl, b_res k 282 (by decide), c564, c565]
  · rw [show 420 * k + 285 = 420 * k + (2 + 283) from rfl, b_res k 283 (by decide), c566, c567]
  · rw [show 420 * k + 286 = 420 * k + (2 + 284) from rfl, b_res k 284 (by decide), c568, c569]
  · rw [show 420 * k + 287 = 420 * k + (2 + 285) from rfl, b_res k 285 (by decide), c570, c571]
  · rw [show 420 * k + 288 = 420 * k + (2 + 286) from rfl, b_res k 286 (by decide), c572, c573]
  · rw [show 420 * k + 289 = 420 * k + (2 + 287) from rfl, b_res k 287 (by decide), c574, c575]

theorem a_closed36 (k : ℕ) :
    a (420 * k + 290) = 1894 * k + 1308 ∧
    a (420 * k + 291) = 1894 * k + 1314 ∧
    a (420 * k + 292) = 1894 * k + 1312 ∧
    a (420 * k + 293) = 2034 * k + 1422 ∧
    a (420 * k + 294) = 1754 * k + 1230 ∧
    a (420 * k + 295) = 2034 * k + 1424 ∧
    a (420 * k + 296) = 1894 * k + 1338 ∧
    a (420 * k + 297) = 1894 * k + 1338 := by
  obtain ⟨c576, c577, c578, c579, c580, c581, c582, c583, c584, c585, c586, c587, c588, c589, c590, c591⟩ := closedK36.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 420 * k + 290 = 420 * k + (2 + 288) from rfl, b_res k 288 (by decide), c576, c577]
  · rw [show 420 * k + 291 = 420 * k + (2 + 289) from rfl, b_res k 289 (by decide), c578, c579]
  · rw [show 420 * k + 292 = 420 * k + (2 + 290) from rfl, b_res k 290 (by decide), c580, c581]
  · rw [show 420 * k + 293 = 420 * k + (2 + 291) from rfl, b_res k 291 (by decide), c582, c583]
  · rw [show 420 * k + 294 = 420 * k + (2 + 292) from rfl, b_res k 292 (by decide), c584, c585]
  · rw [show 420 * k + 295 = 420 * k + (2 + 293) from rfl, b_res k 293 (by decide), c586, c587]
  · rw [show 420 * k + 296 = 420 * k + (2 + 294) from rfl, b_res k 294 (by decide), c588, c589]
  · rw [show 420 * k + 297 = 420 * k + (2 + 295) from rfl, b_res k 295 (by decide), c590, c591]

theorem a_closed37 (k : ℕ) :
    a (420 * k + 298) = 1894 * k + 1344 ∧
    a (420 * k + 299) = 2034 * k + 1448 ∧
    a (420 * k + 300) = 1754 * k + 1252 ∧
    a (420 * k + 301) = 2034 * k + 1460 ∧
    a (420 * k + 302) = 1894 * k + 1360 ∧
    a (420 * k + 303) = 1894 * k + 1366 ∧
    a (420 * k + 304) = 1894 * k + 1372 ∧
    a (420 * k + 305) = 2034 * k + 1476 := by
  obtain ⟨c592, c593, c594, c595, c596, c597, c598, c599, c600, c601, c602, c603, c604, c605, c606, c607⟩ := closedK37.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 420 * k + 298 = 420 * k + (2 + 296) from rfl, b_res k 296 (by decide), c592, c593]
  · rw [show 420 * k + 299 = 420 * k + (2 + 297) from rfl, b_res k 297 (by decide), c594, c595]
  · rw [show 420 * k + 300 = 420 * k + (2 + 298) from rfl, b_res k 298 (by decide), c596, c597]
  · rw [show 420 * k + 301 = 420 * k + (2 + 299) from rfl, b_res k 299 (by decide), c598, c599]
  · rw [show 420 * k + 302 = 420 * k + (2 + 300) from rfl, b_res k 300 (by decide), c600, c601]
  · rw [show 420 * k + 303 = 420 * k + (2 + 301) from rfl, b_res k 301 (by decide), c602, c603]
  · rw [show 420 * k + 304 = 420 * k + (2 + 302) from rfl, b_res k 302 (by decide), c604, c605]
  · rw [show 420 * k + 305 = 420 * k + (2 + 303) from rfl, b_res k 303 (by decide), c606, c607]

theorem a_closed38 (k : ℕ) :
    a (420 * k + 306) = 1754 * k + 1280 ∧
    a (420 * k + 307) = 2034 * k + 1484 ∧
    a (420 * k + 308) = 1894 * k + 1390 ∧
    a (420 * k + 309) = 1894 * k + 1394 ∧
    a (420 * k + 310) = 1894 * k + 1396 ∧
    a (420 * k + 311) = 2034 * k + 1510 ∧
    a (420 * k + 312) = 1754 * k + 1300 ∧
    a (420 * k + 313) = 2034 * k + 1514 := by
  obtain ⟨c608, c609, c610, c611, c612, c613, c614, c615, c616, c617, c618, c619, c620, c621, c622, c623⟩ := closedK38.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 420 * k + 306 = 420 * k + (2 + 304) from rfl, b_res k 304 (by decide), c608, c609]
  · rw [show 420 * k + 307 = 420 * k + (2 + 305) from rfl, b_res k 305 (by decide), c610, c611]
  · rw [show 420 * k + 308 = 420 * k + (2 + 306) from rfl, b_res k 306 (by decide), c612, c613]
  · rw [show 420 * k + 309 = 420 * k + (2 + 307) from rfl, b_res k 307 (by decide), c614, c615]
  · rw [show 420 * k + 310 = 420 * k + (2 + 308) from rfl, b_res k 308 (by decide), c616, c617]
  · rw [show 420 * k + 311 = 420 * k + (2 + 309) from rfl, b_res k 309 (by decide), c618, c619]
  · rw [show 420 * k + 312 = 420 * k + (2 + 310) from rfl, b_res k 310 (by decide), c620, c621]
  · rw [show 420 * k + 313 = 420 * k + (2 + 311) from rfl, b_res k 311 (by decide), c622, c623]

theorem a_closed39 (k : ℕ) :
    a (420 * k + 314) = 1894 * k + 1420 ∧
    a (420 * k + 315) = 1894 * k + 1418 ∧
    a (420 * k + 316) = 1894 * k + 1426 ∧
    a (420 * k + 317) = 2034 * k + 1534 ∧
    a (420 * k + 318) = 1754 * k + 1330 ∧
    a (420 * k + 319) = 2034 * k + 1544 ∧
    a (420 * k + 320) = 1894 * k + 1440 ∧
    a (420 * k + 321) = 1894 * k + 1452 := by
  obtain ⟨c624, c625, c626, c627, c628, c629, c630, c631, c632, c633, c634, c635, c636, c637, c638, c639⟩ := closedK39.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 420 * k + 314 = 420 * k + (2 + 312) from rfl, b_res k 312 (by decide), c624, c625]
  · rw [show 420 * k + 315 = 420 * k + (2 + 313) from rfl, b_res k 313 (by decide), c626, c627]
  · rw [show 420 * k + 316 = 420 * k + (2 + 314) from rfl, b_res k 314 (by decide), c628, c629]
  · rw [show 420 * k + 317 = 420 * k + (2 + 315) from rfl, b_res k 315 (by decide), c630, c631]
  · rw [show 420 * k + 318 = 420 * k + (2 + 316) from rfl, b_res k 316 (by decide), c632, c633]
  · rw [show 420 * k + 319 = 420 * k + (2 + 317) from rfl, b_res k 317 (by decide), c634, c635]
  · rw [show 420 * k + 320 = 420 * k + (2 + 318) from rfl, b_res k 318 (by decide), c636, c637]
  · rw [show 420 * k + 321 = 420 * k + (2 + 319) from rfl, b_res k 319 (by decide), c638, c639]

theorem a_closed40 (k : ℕ) :
    a (420 * k + 322) = 1894 * k + 1450 ∧
    a (420 * k + 323) = 2034 * k + 1564 ∧
    a (420 * k + 324) = 1754 * k + 1354 ∧
    a (420 * k + 325) = 2034 * k + 1572 ∧
    a (420 * k + 326) = 1894 * k + 1474 ∧
    a (420 * k + 327) = 1894 * k + 1470 ∧
    a (420 * k + 328) = 1894 * k + 1480 ∧
    a (420 * k + 329) = 2034 * k + 1596 := by
  obtain ⟨c640, c641, c642, c643, c644, c645, c646, c647, c648, c649, c650, c651, c652, c653, c654, c655⟩ := closedK40.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 420 * k + 322 = 420 * k + (2 + 320) from rfl, b_res k 320 (by decide), c640, c641]
  · rw [show 420 * k + 323 = 420 * k + (2 + 321) from rfl, b_res k 321 (by decide), c642, c643]
  · rw [show 420 * k + 324 = 420 * k + (2 + 322) from rfl, b_res k 322 (by decide), c644, c645]
  · rw [show 420 * k + 325 = 420 * k + (2 + 323) from rfl, b_res k 323 (by decide), c646, c647]
  · rw [show 420 * k + 326 = 420 * k + (2 + 324) from rfl, b_res k 324 (by decide), c648, c649]
  · rw [show 420 * k + 327 = 420 * k + (2 + 325) from rfl, b_res k 325 (by decide), c650, c651]
  · rw [show 420 * k + 328 = 420 * k + (2 + 326) from rfl, b_res k 326 (by decide), c652, c653]
  · rw [show 420 * k + 329 = 420 * k + (2 + 327) from rfl, b_res k 327 (by decide), c654, c655]

theorem a_closed41 (k : ℕ) :
    a (420 * k + 330) = 1754 * k + 1376 ∧
    a (420 * k + 331) = 2034 * k + 1604 ∧
    a (420 * k + 332) = 1894 * k + 1496 ∧
    a (420 * k + 333) = 1894 * k + 1502 ∧
    a (420 * k + 334) = 1894 * k + 1506 ∧
    a (420 * k + 335) = 2034 * k + 1622 ∧
    a (420 * k + 336) = 1754 * k + 1406 ∧
    a (420 * k + 337) = 2034 * k + 1628 := by
  obtain ⟨c656, c657, c658, c659, c660, c661, c662, c663, c664, c665, c666, c667, c668, c669, c670, c671⟩ := closedK41.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 420 * k + 330 = 420 * k + (2 + 328) from rfl, b_res k 328 (by decide), c656, c657]
  · rw [show 420 * k + 331 = 420 * k + (2 + 329) from rfl, b_res k 329 (by decide), c658, c659]
  · rw [show 420 * k + 332 = 420 * k + (2 + 330) from rfl, b_res k 330 (by decide), c660, c661]
  · rw [show 420 * k + 333 = 420 * k + (2 + 331) from rfl, b_res k 331 (by decide), c662, c663]
  · rw [show 420 * k + 334 = 420 * k + (2 + 332) from rfl, b_res k 332 (by decide), c664, c665]
  · rw [show 420 * k + 335 = 420 * k + (2 + 333) from rfl, b_res k 333 (by decide), c666, c667]
  · rw [show 420 * k + 336 = 420 * k + (2 + 334) from rfl, b_res k 334 (by decide), c668, c669]
  · rw [show 420 * k + 337 = 420 * k + (2 + 335) from rfl, b_res k 335 (by decide), c670, c671]

theorem a_closed42 (k : ℕ) :
    a (420 * k + 338) = 1894 * k + 1526 ∧
    a (420 * k + 339) = 1894 * k + 1530 ∧
    a (420 * k + 340) = 1894 * k + 1530 ∧
    a (420 * k + 341) = 2034 * k + 1654 ∧
    a (420 * k + 342) = 1754 * k + 1428 ∧
    a (420 * k + 343) = 2034 * k + 1660 ∧
    a (420 * k + 344) = 1894 * k + 1552 ∧
    a (420 * k + 345) = 1894 * k + 1554 := by
  obtain ⟨c672, c673, c674, c675, c676, c677, c678, c679, c680, c681, c682, c683, c684, c685, c686, c687⟩ := closedK42.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 420 * k + 338 = 420 * k + (2 + 336) from rfl, b_res k 336 (by decide), c672, c673]
  · rw [show 420 * k + 339 = 420 * k + (2 + 337) from rfl, b_res k 337 (by decide), c674, c675]
  · rw [show 420 * k + 340 = 420 * k + (2 + 338) from rfl, b_res k 338 (by decide), c676, c677]
  · rw [show 420 * k + 341 = 420 * k + (2 + 339) from rfl, b_res k 339 (by decide), c678, c679]
  · rw [show 420 * k + 342 = 420 * k + (2 + 340) from rfl, b_res k 340 (by decide), c680, c681]
  · rw [show 420 * k + 343 = 420 * k + (2 + 341) from rfl, b_res k 341 (by decide), c682, c683]
  · rw [show 420 * k + 344 = 420 * k + (2 + 342) from rfl, b_res k 342 (by decide), c684, c685]
  · rw [show 420 * k + 345 = 420 * k + (2 + 343) from rfl, b_res k 343 (by decide), c686, c687]

theorem a_closed43 (k : ℕ) :
    a (420 * k + 346) = 1894 * k + 1564 ∧
    a (420 * k + 347) = 2034 * k + 1678 ∧
    a (420 * k + 348) = 1754 * k + 1452 ∧
    a (420 * k + 349) = 2034 * k + 1692 ∧
    a (420 * k + 350) = 1894 * k + 1578 ∧
    a (420 * k + 351) = 1894 * k + 1584 ∧
    a (420 * k + 352) = 1894 * k + 1584 ∧
    a (420 * k + 353) = 2034 * k + 1712 := by
  obtain ⟨c688, c689, c690, c691, c692, c693, c694, c695, c696, c697, c698, c699, c700, c701, c702, c703⟩ := closedK43.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 420 * k + 346 = 420 * k + (2 + 344) from rfl, b_res k 344 (by decide), c688, c689]
  · rw [show 420 * k + 347 = 420 * k + (2 + 345) from rfl, b_res k 345 (by decide), c690, c691]
  · rw [show 420 * k + 348 = 420 * k + (2 + 346) from rfl, b_res k 346 (by decide), c692, c693]
  · rw [show 420 * k + 349 = 420 * k + (2 + 347) from rfl, b_res k 347 (by decide), c694, c695]
  · rw [show 420 * k + 350 = 420 * k + (2 + 348) from rfl, b_res k 348 (by decide), c696, c697]
  · rw [show 420 * k + 351 = 420 * k + (2 + 349) from rfl, b_res k 349 (by decide), c698, c699]
  · rw [show 420 * k + 352 = 420 * k + (2 + 350) from rfl, b_res k 350 (by decide), c700, c701]
  · rw [show 420 * k + 353 = 420 * k + (2 + 351) from rfl, b_res k 351 (by decide), c702, c703]

theorem a_closed44 (k : ℕ) :
    a (420 * k + 354) = 1754 * k + 1480 ∧
    a (420 * k + 355) = 2034 * k + 1714 ∧
    a (420 * k + 356) = 1894 * k + 1610 ∧
    a (420 * k + 357) = 1894 * k + 1608 ∧
    a (420 * k + 358) = 1894 * k + 1614 ∧
    a (420 * k + 359) = 2034 * k + 1740 ∧
    a (420 * k + 360) = 1754 * k + 1502 ∧
    a (420 * k + 361) = 2034 * k + 1750 := by
  obtain ⟨c704, c705, c706, c707, c708, c709, c710, c711, c712, c713, c714, c715, c716, c717, c718, c719⟩ := closedK44.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 420 * k + 354 = 420 * k + (2 + 352) from rfl, b_res k 352 (by decide), c704, c705]
  · rw [show 420 * k + 355 = 420 * k + (2 + 353) from rfl, b_res k 353 (by decide), c706, c707]
  · rw [show 420 * k + 356 = 420 * k + (2 + 354) from rfl, b_res k 354 (by decide), c708, c709]
  · rw [show 420 * k + 357 = 420 * k + (2 + 355) from rfl, b_res k 355 (by decide), c710, c711]
  · rw [show 420 * k + 358 = 420 * k + (2 + 356) from rfl, b_res k 356 (by decide), c712, c713]
  · rw [show 420 * k + 359 = 420 * k + (2 + 357) from rfl, b_res k 357 (by decide), c714, c715]
  · rw [show 420 * k + 360 = 420 * k + (2 + 358) from rfl, b_res k 358 (by decide), c716, c717]
  · rw [show 420 * k + 361 = 420 * k + (2 + 359) from rfl, b_res k 359 (by decide), c718, c719]

theorem a_closed45 (k : ℕ) :
    a (420 * k + 362) = 1894 * k + 1630 ∧
    a (420 * k + 363) = 1894 * k + 1638 ∧
    a (420 * k + 364) = 1894 * k + 1642 ∧
    a (420 * k + 365) = 2034 * k + 1766 ∧
    a (420 * k + 366) = 1754 * k + 1532 ∧
    a (420 * k + 367) = 2034 * k + 1774 ∧
    a (420 * k + 368) = 1894 * k + 1660 ∧
    a (420 * k + 369) = 1894 * k + 1664 := by
  obtain ⟨c720, c721, c722, c723, c724, c725, c726, c727, c728, c729, c730, c731, c732, c733, c734, c735⟩ := closedK45.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 420 * k + 362 = 420 * k + (2 + 360) from rfl, b_res k 360 (by decide), c720, c721]
  · rw [show 420 * k + 363 = 420 * k + (2 + 361) from rfl, b_res k 361 (by decide), c722, c723]
  · rw [show 420 * k + 364 = 420 * k + (2 + 362) from rfl, b_res k 362 (by decide), c724, c725]
  · rw [show 420 * k + 365 = 420 * k + (2 + 363) from rfl, b_res k 363 (by decide), c726, c727]
  · rw [show 420 * k + 366 = 420 * k + (2 + 364) from rfl, b_res k 364 (by decide), c728, c729]
  · rw [show 420 * k + 367 = 420 * k + (2 + 365) from rfl, b_res k 365 (by decide), c730, c731]
  · rw [show 420 * k + 368 = 420 * k + (2 + 366) from rfl, b_res k 366 (by decide), c732, c733]
  · rw [show 420 * k + 369 = 420 * k + (2 + 367) from rfl, b_res k 367 (by decide), c734, c735]

theorem a_closed46 (k : ℕ) :
    a (420 * k + 370) = 1894 * k + 1668 ∧
    a (420 * k + 371) = 2034 * k + 1800 ∧
    a (420 * k + 372) = 1754 * k + 1550 ∧
    a (420 * k + 373) = 2034 * k + 1806 ∧
    a (420 * k + 374) = 1894 * k + 1690 ∧
    a (420 * k + 375) = 1894 * k + 1688 ∧
    a (420 * k + 376) = 1894 * k + 1696 ∧
    a (420 * k + 377) = 2034 * k + 1826 := by
  obtain ⟨c736, c737, c738, c739, c740, c741, c742, c743, c744, c745, c746, c747, c748, c749, c750, c751⟩ := closedK46.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 420 * k + 370 = 420 * k + (2 + 368) from rfl, b_res k 368 (by decide), c736, c737]
  · rw [show 420 * k + 371 = 420 * k + (2 + 369) from rfl, b_res k 369 (by decide), c738, c739]
  · rw [show 420 * k + 372 = 420 * k + (2 + 370) from rfl, b_res k 370 (by decide), c740, c741]
  · rw [show 420 * k + 373 = 420 * k + (2 + 371) from rfl, b_res k 371 (by decide), c742, c743]
  · rw [show 420 * k + 374 = 420 * k + (2 + 372) from rfl, b_res k 372 (by decide), c744, c745]
  · rw [show 420 * k + 375 = 420 * k + (2 + 373) from rfl, b_res k 373 (by decide), c746, c747]
  · rw [show 420 * k + 376 = 420 * k + (2 + 374) from rfl, b_res k 374 (by decide), c748, c749]
  · rw [show 420 * k + 377 = 420 * k + (2 + 375) from rfl, b_res k 375 (by decide), c750, c751]

theorem a_closed47 (k : ℕ) :
    a (420 * k + 378) = 1754 * k + 1580 ∧
    a (420 * k + 379) = 2034 * k + 1834 ∧
    a (420 * k + 380) = 1894 * k + 1712 ∧
    a (420 * k + 381) = 1894 * k + 1722 ∧
    a (420 * k + 382) = 1894 * k + 1720 ∧
    a (420 * k + 383) = 2034 * k + 1854 ∧
    a (420 * k + 384) = 1754 * k + 1606 ∧
    a (420 * k + 385) = 2034 * k + 1862 := by
  obtain ⟨c752, c753, c754, c755, c756, c757, c758, c759, c760, c761, c762, c763, c764, c765, c766, c767⟩ := closedK47.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 420 * k + 378 = 420 * k + (2 + 376) from rfl, b_res k 376 (by decide), c752, c753]
  · rw [show 420 * k + 379 = 420 * k + (2 + 377) from rfl, b_res k 377 (by decide), c754, c755]
  · rw [show 420 * k + 380 = 420 * k + (2 + 378) from rfl, b_res k 378 (by decide), c756, c757]
  · rw [show 420 * k + 381 = 420 * k + (2 + 379) from rfl, b_res k 379 (by decide), c758, c759]
  · rw [show 420 * k + 382 = 420 * k + (2 + 380) from rfl, b_res k 380 (by decide), c760, c761]
  · rw [show 420 * k + 383 = 420 * k + (2 + 381) from rfl, b_res k 381 (by decide), c762, c763]
  · rw [show 420 * k + 384 = 420 * k + (2 + 382) from rfl, b_res k 382 (by decide), c764, c765]
  · rw [show 420 * k + 385 = 420 * k + (2 + 383) from rfl, b_res k 383 (by decide), c766, c767]

theorem a_closed48 (k : ℕ) :
    a (420 * k + 386) = 1894 * k + 1744 ∧
    a (420 * k + 387) = 1894 * k + 1742 ∧
    a (420 * k + 388) = 1894 * k + 1750 ∧
    a (420 * k + 389) = 2034 * k + 1886 ∧
    a (420 * k + 390) = 1754 * k + 1626 ∧
    a (420 * k + 391) = 2034 * k + 1896 ∧
    a (420 * k + 392) = 1894 * k + 1766 ∧
    a (420 * k + 393) = 1894 * k + 1772 := by
  obtain ⟨c768, c769, c770, c771, c772, c773, c774, c775, c776, c777, c778, c779, c780, c781, c782, c783⟩ := closedK48.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 420 * k + 386 = 420 * k + (2 + 384) from rfl, b_res k 384 (by decide), c768, c769]
  · rw [show 420 * k + 387 = 420 * k + (2 + 385) from rfl, b_res k 385 (by decide), c770, c771]
  · rw [show 420 * k + 388 = 420 * k + (2 + 386) from rfl, b_res k 386 (by decide), c772, c773]
  · rw [show 420 * k + 389 = 420 * k + (2 + 387) from rfl, b_res k 387 (by decide), c774, c775]
  · rw [show 420 * k + 390 = 420 * k + (2 + 388) from rfl, b_res k 388 (by decide), c776, c777]
  · rw [show 420 * k + 391 = 420 * k + (2 + 389) from rfl, b_res k 389 (by decide), c778, c779]
  · rw [show 420 * k + 392 = 420 * k + (2 + 390) from rfl, b_res k 390 (by decide), c780, c781]
  · rw [show 420 * k + 393 = 420 * k + (2 + 391) from rfl, b_res k 391 (by decide), c782, c783]

theorem a_closed49 (k : ℕ) :
    a (420 * k + 394) = 1894 * k + 1778 ∧
    a (420 * k + 395) = 2034 * k + 1912 ∧
    a (420 * k + 396) = 1754 * k + 1656 ∧
    a (420 * k + 397) = 2034 * k + 1918 ∧
    a (420 * k + 398) = 1894 * k + 1798 ∧
    a (420 * k + 399) = 1894 * k + 1800 ∧
    a (420 * k + 400) = 1894 * k + 1800 ∧
    a (420 * k + 401) = 2034 * k + 1946 := by
  obtain ⟨c784, c785, c786, c787, c788, c789, c790, c791, c792, c793, c794, c795, c796, c797, c798, c799⟩ := closedK49.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 420 * k + 394 = 420 * k + (2 + 392) from rfl, b_res k 392 (by decide), c784, c785]
  · rw [show 420 * k + 395 = 420 * k + (2 + 393) from rfl, b_res k 393 (by decide), c786, c787]
  · rw [show 420 * k + 396 = 420 * k + (2 + 394) from rfl, b_res k 394 (by decide), c788, c789]
  · rw [show 420 * k + 397 = 420 * k + (2 + 395) from rfl, b_res k 395 (by decide), c790, c791]
  · rw [show 420 * k + 398 = 420 * k + (2 + 396) from rfl, b_res k 396 (by decide), c792, c793]
  · rw [show 420 * k + 399 = 420 * k + (2 + 397) from rfl, b_res k 397 (by decide), c794, c795]
  · rw [show 420 * k + 400 = 420 * k + (2 + 398) from rfl, b_res k 398 (by decide), c796, c797]
  · rw [show 420 * k + 401 = 420 * k + (2 + 399) from rfl, b_res k 399 (by decide), c798, c799]

theorem a_closed50 (k : ℕ) :
    a (420 * k + 402) = 1754 * k + 1678 ∧
    a (420 * k + 403) = 2034 * k + 1950 ∧
    a (420 * k + 404) = 1894 * k + 1822 ∧
    a (420 * k + 405) = 1894 * k + 1826 ∧
    a (420 * k + 406) = 1894 * k + 1834 ∧
    a (420 * k + 407) = 2034 * k + 1968 ∧
    a (420 * k + 408) = 1754 * k + 1704 ∧
    a (420 * k + 409) = 2034 * k + 1982 := by
  obtain ⟨c800, c801, c802, c803, c804, c805, c806, c807, c808, c809, c810, c811, c812, c813, c814, c815⟩ := closedK50.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 420 * k + 402 = 420 * k + (2 + 400) from rfl, b_res k 400 (by decide), c800, c801]
  · rw [show 420 * k + 403 = 420 * k + (2 + 401) from rfl, b_res k 401 (by decide), c802, c803]
  · rw [show 420 * k + 404 = 420 * k + (2 + 402) from rfl, b_res k 402 (by decide), c804, c805]
  · rw [show 420 * k + 405 = 420 * k + (2 + 403) from rfl, b_res k 403 (by decide), c806, c807]
  · rw [show 420 * k + 406 = 420 * k + (2 + 404) from rfl, b_res k 404 (by decide), c808, c809]
  · rw [show 420 * k + 407 = 420 * k + (2 + 405) from rfl, b_res k 405 (by decide), c810, c811]
  · rw [show 420 * k + 408 = 420 * k + (2 + 406) from rfl, b_res k 406 (by decide), c812, c813]
  · rw [show 420 * k + 409 = 420 * k + (2 + 407) from rfl, b_res k 407 (by decide), c814, c815]

theorem a_closed51 (k : ℕ) :
    a (420 * k + 410) = 1894 * k + 1848 ∧
    a (420 * k + 411) = 1894 * k + 1854 ∧
    a (420 * k + 412) = 1894 * k + 1856 ∧
    a (420 * k + 413) = 2034 * k + 2002 ∧
    a (420 * k + 414) = 1754 * k + 1730 ∧
    a (420 * k + 415) = 2034 * k + 2006 ∧
    a (420 * k + 416) = 1894 * k + 1880 ∧
    a (420 * k + 417) = 1894 * k + 1878 := by
  obtain ⟨c816, c817, c818, c819, c820, c821, c822, c823, c824, c825, c826, c827, c828, c829, c830, c831⟩ := closedK51.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 420 * k + 410 = 420 * k + (2 + 408) from rfl, b_res k 408 (by decide), c816, c817]
  · rw [show 420 * k + 411 = 420 * k + (2 + 409) from rfl, b_res k 409 (by decide), c818, c819]
  · rw [show 420 * k + 412 = 420 * k + (2 + 410) from rfl, b_res k 410 (by decide), c820, c821]
  · rw [show 420 * k + 413 = 420 * k + (2 + 411) from rfl, b_res k 411 (by decide), c822, c823]
  · rw [show 420 * k + 414 = 420 * k + (2 + 412) from rfl, b_res k 412 (by decide), c824, c825]
  · rw [show 420 * k + 415 = 420 * k + (2 + 413) from rfl, b_res k 413 (by decide), c826, c827]
  · rw [show 420 * k + 416 = 420 * k + (2 + 414) from rfl, b_res k 414 (by decide), c828, c829]
  · rw [show 420 * k + 417 = 420 * k + (2 + 415) from rfl, b_res k 415 (by decide), c830, c831]

theorem a_closed52 (k : ℕ) :
    a (420 * k + 418) = 1894 * k + 1884 ∧
    a (420 * k + 419) = 2034 * k + 2032 ∧
    a (420 * k + 420) = 1754 * k + 1752 ∧
    a (420 * k + 421) = 2034 * k + 2040 := by
  obtain ⟨c832, c833, c834, c835, c836, c837, c838, c839⟩ := closedK52.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show 420 * k + 418 = 420 * k + (2 + 416) from rfl, b_res k 416 (by decide), c832, c833]
  · rw [show 420 * k + 419 = 420 * k + (2 + 417) from rfl, b_res k 417 (by decide), c834, c835]
  · rw [show 420 * k + 420 = 420 * k + (2 + 418) from rfl, b_res k 418 (by decide), c836, c837]
  · rw [show 420 * k + 421 = 420 * k + (2 + 419) from rfl, b_res k 419 (by decide), c838, c839]


def controlsK : PLift ((List.range 50).map b = [1, 4, 8, 14, 18, 22, 30, 30, 36, 42, 44, 56, 46, 64, 66, 64, 74, 82, 76, 90, 90, 98, 96, 112, 102, 118, 120, 120, 126, 142, 124, 152, 142, 148, 156, 168, 152, 176, 174, 176, 176, 204, 174, 206, 200, 202, 210, 224, 202, 238]) :=
  ⟨by decide +kernel⟩

/-- Controls: the entry's data a(0..49). -/
theorem controls : (List.range 50).map a =
    [1, 4, 8, 14, 18, 22, 30, 30, 36, 42, 44, 56, 46, 64, 66, 64, 74, 82, 76, 90, 90, 98, 96, 112, 102, 118, 120, 120, 126, 142, 124, 152, 142, 148, 156, 168, 152, 176, 174, 176, 176, 204, 174, 206, 200, 202, 210, 224, 202, 238] := by
  rw [show a = b from funext a_eq_b]
  exact controlsK.down

/-! The steps satisfy the recurrence, on one period of the residues (negative terms moved across). -/

def drec_baseK : PLift (∀ t : ℕ, t < 420 → dv (t + 22) + 3 * dv (t + 21) + 6 * dv (t + 20) + 9 * dv (t + 19) + 11 * dv (t + 18) + 11 * dv (t + 17) + 8 * dv (t + 16) + 2 * dv (t + 15) + 2 * dv (t + 7) + 8 * dv (t + 6) + 11 * dv (t + 5) + 11 * dv (t + 4) + 9 * dv (t + 3) + 6 * dv (t + 2) + 3 * dv (t + 1) + dv (t + 0) = 6 * dv (t + 14) + 14 * dv (t + 13) + 20 * dv (t + 12) + 22 * dv (t + 11) + 20 * dv (t + 10) + 14 * dv (t + 9) + 6 * dv (t + 8)) :=
  ⟨by decide +kernel⟩

theorem drec_base : ∀ t : ℕ, t < 420 → dv (t + 22) + 3 * dv (t + 21) + 6 * dv (t + 20) + 9 * dv (t + 19) + 11 * dv (t + 18) + 11 * dv (t + 17) + 8 * dv (t + 16) + 2 * dv (t + 15) + 2 * dv (t + 7) + 8 * dv (t + 6) + 11 * dv (t + 5) + 11 * dv (t + 4) + 9 * dv (t + 3) + 6 * dv (t + 2) + 3 * dv (t + 1) + dv (t + 0) = 6 * dv (t + 14) + 14 * dv (t + 13) + 20 * dv (t + 12) + 22 * dv (t + 11) + 20 * dv (t + 10) + 14 * dv (t + 9) + 6 * dv (t + 8) := drec_baseK.down

theorem drec (t : ℕ) : (dv (t + 22) : ℤ) = -3 * (dv (t + 21) : ℤ) - 6 * (dv (t + 20) : ℤ) - 9 * (dv (t + 19) : ℤ) - 11 * (dv (t + 18) : ℤ) - 11 * (dv (t + 17) : ℤ) - 8 * (dv (t + 16) : ℤ) - 2 * (dv (t + 15) : ℤ) + 6 * (dv (t + 14) : ℤ) + 14 * (dv (t + 13) : ℤ) + 20 * (dv (t + 12) : ℤ) + 22 * (dv (t + 11) : ℤ) + 20 * (dv (t + 10) : ℤ) + 14 * (dv (t + 9) : ℤ) + 6 * (dv (t + 8) : ℤ) - 2 * (dv (t + 7) : ℤ) - 8 * (dv (t + 6) : ℤ) - 11 * (dv (t + 5) : ℤ) - 11 * (dv (t + 4) : ℤ) - 9 * (dv (t + 3) : ℤ) - 6 * (dv (t + 2) : ℤ) - 3 * (dv (t + 1) : ℤ) - (dv (t + 0) : ℤ) := by
  have e : ∀ o : ℕ, dv (t + o) = dv (t % 420 + o) := fun o => by
    rw [dv, dv, Nat.mod_add_mod]
  rw [e 0, e 1, e 2, e 3, e 4, e 5, e 6, e 7, e 8, e 9, e 10, e 11, e 12, e 13, e 14, e 15, e 16, e 17, e 18, e 19, e 20, e 21, e 22]
  have h := congrArg (Nat.cast : ℕ → ℤ) (drec_base (t % 420) (Nat.mod_lt _ (by norm_num)))
  push_cast at h
  linarith

/-! The recurrence on its first 420 terms, by the kernel (negative terms moved across). -/

def recur_baseK : PLift (∀ q : ℕ, q < 420 → b (q + 24) + 3 * b (q + 23) + 6 * b (q + 22) + 9 * b (q + 21) + 11 * b (q + 20) + 11 * b (q + 19) + 8 * b (q + 18) + 2 * b (q + 17) + 2 * b (q + 9) + 8 * b (q + 8) + 11 * b (q + 7) + 11 * b (q + 6) + 9 * b (q + 5) + 6 * b (q + 4) + 3 * b (q + 3) + b (q + 2) = 6 * b (q + 16) + 14 * b (q + 15) + 20 * b (q + 14) + 22 * b (q + 13) + 20 * b (q + 12) + 14 * b (q + 11) + 6 * b (q + 10)) :=
  ⟨by decide +kernel⟩

theorem recur_base : ∀ q : ℕ, q < 420 → b (q + 24) + 3 * b (q + 23) + 6 * b (q + 22) + 9 * b (q + 21) + 11 * b (q + 20) + 11 * b (q + 19) + 8 * b (q + 18) + 2 * b (q + 17) + 2 * b (q + 9) + 8 * b (q + 8) + 11 * b (q + 7) + 11 * b (q + 6) + 9 * b (q + 5) + 6 * b (q + 4) + 3 * b (q + 3) + b (q + 2) = 6 * b (q + 16) + 14 * b (q + 15) + 20 * b (q + 14) + 22 * b (q + 13) + 20 * b (q + 12) + 14 * b (q + 11) + 6 * b (q + 10) := recur_baseK.down

theorem b_recur (q : ℕ) : (b (q + 24) : ℤ) = -3 * b (q + 23) - 6 * b (q + 22) - 9 * b (q + 21) - 11 * b (q + 20) - 11 * b (q + 19) - 8 * b (q + 18) - 2 * b (q + 17) + 6 * b (q + 16) + 14 * b (q + 15) + 20 * b (q + 14) + 22 * b (q + 13) + 20 * b (q + 12) + 14 * b (q + 11) + 6 * b (q + 10) - 2 * b (q + 9) - 8 * b (q + 8) - 11 * b (q + 7) - 11 * b (q + 6) - 9 * b (q + 5) - 6 * b (q + 4) - 3 * b (q + 3) - b (q + 2) := by
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    rcases (show q < 420 ∨ 420 ≤ q by omega) with hq | hq
    · have h := congrArg (Nat.cast : ℕ → ℤ) (recur_base q hq)
      push_cast at h
      linarith
    · obtain ⟨v, rfl⟩ : ∃ v, q = v + 420 := ⟨q - 420, by omega⟩
      have h0 : (b (v + 24) : ℤ) = -3 * b (v + 23) - 6 * b (v + 22) - 9 * b (v + 21) - 11 * b (v + 20) - 11 * b (v + 19) - 8 * b (v + 18) - 2 * b (v + 17) + 6 * b (v + 16) + 14 * b (v + 15) + 20 * b (v + 14) + 22 * b (v + 13) + 20 * b (v + 12) + 14 * b (v + 11) + 6 * b (v + 10) - 2 * b (v + 9) - 8 * b (v + 8) - 11 * b (v + 7) - 11 * b (v + 6) - 9 * b (v + 5) - 6 * b (v + 4) - 3 * b (v + 3) - b (v + 2) := ih (v + 0) (by omega)
      have hd := drec v
      have s2 : (b (v + 422) : ℤ) = b (v + 2) + dv (v + 0) := by
        have h := b_step (v + 2) (le_trans (by decide : 2 ≤ 2) (Nat.le_add_left _ v))
        rw [show v + 2 + 420 = v + 422 from Nat.add_assoc _ _ _,
          show v + 2 - 2 = v + 0 from Nat.add_sub_assoc (by decide : 2 ≤ 2) v] at h
        exact_mod_cast h
      have s3 : (b (v + 423) : ℤ) = b (v + 3) + dv (v + 1) := by
        have h := b_step (v + 3) (le_trans (by decide : 2 ≤ 3) (Nat.le_add_left _ v))
        rw [show v + 3 + 420 = v + 423 from Nat.add_assoc _ _ _,
          show v + 3 - 2 = v + 1 from Nat.add_sub_assoc (by decide : 2 ≤ 3) v] at h
        exact_mod_cast h
      have s4 : (b (v + 424) : ℤ) = b (v + 4) + dv (v + 2) := by
        have h := b_step (v + 4) (le_trans (by decide : 2 ≤ 4) (Nat.le_add_left _ v))
        rw [show v + 4 + 420 = v + 424 from Nat.add_assoc _ _ _,
          show v + 4 - 2 = v + 2 from Nat.add_sub_assoc (by decide : 2 ≤ 4) v] at h
        exact_mod_cast h
      have s5 : (b (v + 425) : ℤ) = b (v + 5) + dv (v + 3) := by
        have h := b_step (v + 5) (le_trans (by decide : 2 ≤ 5) (Nat.le_add_left _ v))
        rw [show v + 5 + 420 = v + 425 from Nat.add_assoc _ _ _,
          show v + 5 - 2 = v + 3 from Nat.add_sub_assoc (by decide : 2 ≤ 5) v] at h
        exact_mod_cast h
      have s6 : (b (v + 426) : ℤ) = b (v + 6) + dv (v + 4) := by
        have h := b_step (v + 6) (le_trans (by decide : 2 ≤ 6) (Nat.le_add_left _ v))
        rw [show v + 6 + 420 = v + 426 from Nat.add_assoc _ _ _,
          show v + 6 - 2 = v + 4 from Nat.add_sub_assoc (by decide : 2 ≤ 6) v] at h
        exact_mod_cast h
      have s7 : (b (v + 427) : ℤ) = b (v + 7) + dv (v + 5) := by
        have h := b_step (v + 7) (le_trans (by decide : 2 ≤ 7) (Nat.le_add_left _ v))
        rw [show v + 7 + 420 = v + 427 from Nat.add_assoc _ _ _,
          show v + 7 - 2 = v + 5 from Nat.add_sub_assoc (by decide : 2 ≤ 7) v] at h
        exact_mod_cast h
      have s8 : (b (v + 428) : ℤ) = b (v + 8) + dv (v + 6) := by
        have h := b_step (v + 8) (le_trans (by decide : 2 ≤ 8) (Nat.le_add_left _ v))
        rw [show v + 8 + 420 = v + 428 from Nat.add_assoc _ _ _,
          show v + 8 - 2 = v + 6 from Nat.add_sub_assoc (by decide : 2 ≤ 8) v] at h
        exact_mod_cast h
      have s9 : (b (v + 429) : ℤ) = b (v + 9) + dv (v + 7) := by
        have h := b_step (v + 9) (le_trans (by decide : 2 ≤ 9) (Nat.le_add_left _ v))
        rw [show v + 9 + 420 = v + 429 from Nat.add_assoc _ _ _,
          show v + 9 - 2 = v + 7 from Nat.add_sub_assoc (by decide : 2 ≤ 9) v] at h
        exact_mod_cast h
      have s10 : (b (v + 430) : ℤ) = b (v + 10) + dv (v + 8) := by
        have h := b_step (v + 10) (le_trans (by decide : 2 ≤ 10) (Nat.le_add_left _ v))
        rw [show v + 10 + 420 = v + 430 from Nat.add_assoc _ _ _,
          show v + 10 - 2 = v + 8 from Nat.add_sub_assoc (by decide : 2 ≤ 10) v] at h
        exact_mod_cast h
      have s11 : (b (v + 431) : ℤ) = b (v + 11) + dv (v + 9) := by
        have h := b_step (v + 11) (le_trans (by decide : 2 ≤ 11) (Nat.le_add_left _ v))
        rw [show v + 11 + 420 = v + 431 from Nat.add_assoc _ _ _,
          show v + 11 - 2 = v + 9 from Nat.add_sub_assoc (by decide : 2 ≤ 11) v] at h
        exact_mod_cast h
      have s12 : (b (v + 432) : ℤ) = b (v + 12) + dv (v + 10) := by
        have h := b_step (v + 12) (le_trans (by decide : 2 ≤ 12) (Nat.le_add_left _ v))
        rw [show v + 12 + 420 = v + 432 from Nat.add_assoc _ _ _,
          show v + 12 - 2 = v + 10 from Nat.add_sub_assoc (by decide : 2 ≤ 12) v] at h
        exact_mod_cast h
      have s13 : (b (v + 433) : ℤ) = b (v + 13) + dv (v + 11) := by
        have h := b_step (v + 13) (le_trans (by decide : 2 ≤ 13) (Nat.le_add_left _ v))
        rw [show v + 13 + 420 = v + 433 from Nat.add_assoc _ _ _,
          show v + 13 - 2 = v + 11 from Nat.add_sub_assoc (by decide : 2 ≤ 13) v] at h
        exact_mod_cast h
      have s14 : (b (v + 434) : ℤ) = b (v + 14) + dv (v + 12) := by
        have h := b_step (v + 14) (le_trans (by decide : 2 ≤ 14) (Nat.le_add_left _ v))
        rw [show v + 14 + 420 = v + 434 from Nat.add_assoc _ _ _,
          show v + 14 - 2 = v + 12 from Nat.add_sub_assoc (by decide : 2 ≤ 14) v] at h
        exact_mod_cast h
      have s15 : (b (v + 435) : ℤ) = b (v + 15) + dv (v + 13) := by
        have h := b_step (v + 15) (le_trans (by decide : 2 ≤ 15) (Nat.le_add_left _ v))
        rw [show v + 15 + 420 = v + 435 from Nat.add_assoc _ _ _,
          show v + 15 - 2 = v + 13 from Nat.add_sub_assoc (by decide : 2 ≤ 15) v] at h
        exact_mod_cast h
      have s16 : (b (v + 436) : ℤ) = b (v + 16) + dv (v + 14) := by
        have h := b_step (v + 16) (le_trans (by decide : 2 ≤ 16) (Nat.le_add_left _ v))
        rw [show v + 16 + 420 = v + 436 from Nat.add_assoc _ _ _,
          show v + 16 - 2 = v + 14 from Nat.add_sub_assoc (by decide : 2 ≤ 16) v] at h
        exact_mod_cast h
      have s17 : (b (v + 437) : ℤ) = b (v + 17) + dv (v + 15) := by
        have h := b_step (v + 17) (le_trans (by decide : 2 ≤ 17) (Nat.le_add_left _ v))
        rw [show v + 17 + 420 = v + 437 from Nat.add_assoc _ _ _,
          show v + 17 - 2 = v + 15 from Nat.add_sub_assoc (by decide : 2 ≤ 17) v] at h
        exact_mod_cast h
      have s18 : (b (v + 438) : ℤ) = b (v + 18) + dv (v + 16) := by
        have h := b_step (v + 18) (le_trans (by decide : 2 ≤ 18) (Nat.le_add_left _ v))
        rw [show v + 18 + 420 = v + 438 from Nat.add_assoc _ _ _,
          show v + 18 - 2 = v + 16 from Nat.add_sub_assoc (by decide : 2 ≤ 18) v] at h
        exact_mod_cast h
      have s19 : (b (v + 439) : ℤ) = b (v + 19) + dv (v + 17) := by
        have h := b_step (v + 19) (le_trans (by decide : 2 ≤ 19) (Nat.le_add_left _ v))
        rw [show v + 19 + 420 = v + 439 from Nat.add_assoc _ _ _,
          show v + 19 - 2 = v + 17 from Nat.add_sub_assoc (by decide : 2 ≤ 19) v] at h
        exact_mod_cast h
      have s20 : (b (v + 440) : ℤ) = b (v + 20) + dv (v + 18) := by
        have h := b_step (v + 20) (le_trans (by decide : 2 ≤ 20) (Nat.le_add_left _ v))
        rw [show v + 20 + 420 = v + 440 from Nat.add_assoc _ _ _,
          show v + 20 - 2 = v + 18 from Nat.add_sub_assoc (by decide : 2 ≤ 20) v] at h
        exact_mod_cast h
      have s21 : (b (v + 441) : ℤ) = b (v + 21) + dv (v + 19) := by
        have h := b_step (v + 21) (le_trans (by decide : 2 ≤ 21) (Nat.le_add_left _ v))
        rw [show v + 21 + 420 = v + 441 from Nat.add_assoc _ _ _,
          show v + 21 - 2 = v + 19 from Nat.add_sub_assoc (by decide : 2 ≤ 21) v] at h
        exact_mod_cast h
      have s22 : (b (v + 442) : ℤ) = b (v + 22) + dv (v + 20) := by
        have h := b_step (v + 22) (le_trans (by decide : 2 ≤ 22) (Nat.le_add_left _ v))
        rw [show v + 22 + 420 = v + 442 from Nat.add_assoc _ _ _,
          show v + 22 - 2 = v + 20 from Nat.add_sub_assoc (by decide : 2 ≤ 22) v] at h
        exact_mod_cast h
      have s23 : (b (v + 443) : ℤ) = b (v + 23) + dv (v + 21) := by
        have h := b_step (v + 23) (le_trans (by decide : 2 ≤ 23) (Nat.le_add_left _ v))
        rw [show v + 23 + 420 = v + 443 from Nat.add_assoc _ _ _,
          show v + 23 - 2 = v + 21 from Nat.add_sub_assoc (by decide : 2 ≤ 23) v] at h
        exact_mod_cast h
      have s24 : (b (v + 444) : ℤ) = b (v + 24) + dv (v + 22) := by
        have h := b_step (v + 24) (le_trans (by decide : 2 ≤ 24) (Nat.le_add_left _ v))
        rw [show v + 24 + 420 = v + 444 from Nat.add_assoc _ _ _,
          show v + 24 - 2 = v + 22 from Nat.add_sub_assoc (by decide : 2 ≤ 24) v] at h
        exact_mod_cast h
      show (b (v + 444) : ℤ) = -3 * b (v + 443) - 6 * b (v + 442) - 9 * b (v + 441) - 11 * b (v + 440) - 11 * b (v + 439) - 8 * b (v + 438) - 2 * b (v + 437) + 6 * b (v + 436) + 14 * b (v + 435) + 20 * b (v + 434) + 22 * b (v + 433) + 20 * b (v + 432) + 14 * b (v + 431) + 6 * b (v + 430) - 2 * b (v + 429) - 8 * b (v + 428) - 11 * b (v + 427) - 11 * b (v + 426) - 9 * b (v + 425) - 6 * b (v + 424) - 3 * b (v + 423) - b (v + 422)
      linear_combination s24 - (-3) * s23 - (-6) * s22 - (-9) * s21 - (-11) * s20 - (-11) * s19 - (-8) * s18 - (-2) * s17 - (6) * s16 - (14) * s15 - (20) * s14 - (22) * s13 - (20) * s12 - (14) * s11 - (6) * s10 - (-2) * s9 - (-8) * s8 - (-11) * s7 - (-11) * s6 - (-9) * s5 - (-6) * s4 - (-3) * s3 - (-1) * s2 + h0 + hd

/-- The recurrence. -/
theorem recur : ∀ n : ℕ, 23 < n → (a n : ℤ) = -3 * a (n - 1) - 6 * a (n - 2) - 9 * a (n - 3) - 11 * a (n - 4) - 11 * a (n - 5) - 8 * a (n - 6) - 2 * a (n - 7) + 6 * a (n - 8) + 14 * a (n - 9) + 20 * a (n - 10) + 22 * a (n - 11) + 20 * a (n - 12) + 14 * a (n - 13) + 6 * a (n - 14) - 2 * a (n - 15) - 8 * a (n - 16) - 11 * a (n - 17) - 11 * a (n - 18) - 9 * a (n - 19) - 6 * a (n - 20) - 3 * a (n - 21) - a (n - 22) := by
  intro n hn
  obtain ⟨q, rfl⟩ : ∃ q, n = q + 24 := ⟨n - 24, by omega⟩
  rw [show q + 24 - 1 = q + 23 from Nat.add_sub_assoc (by decide : 1 ≤ 24) q, show q + 24 - 2 = q + 22 from Nat.add_sub_assoc (by decide : 2 ≤ 24) q, show q + 24 - 3 = q + 21 from Nat.add_sub_assoc (by decide : 3 ≤ 24) q, show q + 24 - 4 = q + 20 from Nat.add_sub_assoc (by decide : 4 ≤ 24) q, show q + 24 - 5 = q + 19 from Nat.add_sub_assoc (by decide : 5 ≤ 24) q, show q + 24 - 6 = q + 18 from Nat.add_sub_assoc (by decide : 6 ≤ 24) q, show q + 24 - 7 = q + 17 from Nat.add_sub_assoc (by decide : 7 ≤ 24) q, show q + 24 - 8 = q + 16 from Nat.add_sub_assoc (by decide : 8 ≤ 24) q, show q + 24 - 9 = q + 15 from Nat.add_sub_assoc (by decide : 9 ≤ 24) q, show q + 24 - 10 = q + 14 from Nat.add_sub_assoc (by decide : 10 ≤ 24) q, show q + 24 - 11 = q + 13 from Nat.add_sub_assoc (by decide : 11 ≤ 24) q, show q + 24 - 12 = q + 12 from Nat.add_sub_assoc (by decide : 12 ≤ 24) q, show q + 24 - 13 = q + 11 from Nat.add_sub_assoc (by decide : 13 ≤ 24) q, show q + 24 - 14 = q + 10 from Nat.add_sub_assoc (by decide : 14 ≤ 24) q, show q + 24 - 15 = q + 9 from Nat.add_sub_assoc (by decide : 15 ≤ 24) q, show q + 24 - 16 = q + 8 from Nat.add_sub_assoc (by decide : 16 ≤ 24) q, show q + 24 - 17 = q + 7 from Nat.add_sub_assoc (by decide : 17 ≤ 24) q, show q + 24 - 18 = q + 6 from Nat.add_sub_assoc (by decide : 18 ≤ 24) q, show q + 24 - 19 = q + 5 from Nat.add_sub_assoc (by decide : 19 ≤ 24) q, show q + 24 - 20 = q + 4 from Nat.add_sub_assoc (by decide : 20 ≤ 24) q, show q + 24 - 21 = q + 3 from Nat.add_sub_assoc (by decide : 21 ≤ 24) q, show q + 24 - 22 = q + 2 from Nat.add_sub_assoc (by decide : 22 ≤ 24) q]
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

/-- The coefficients of A * DEN and NUM agree below 24, in natural numbers (negative terms moved
across). -/
def gfL (n : ℕ) : ℕ := Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (b n) (Nat.mul 3 (bk n 1))) (Nat.mul 6 (bk n 2))) (Nat.mul 9 (bk n 3))) (Nat.mul 11 (bk n 4))) (Nat.mul 11 (bk n 5))) (Nat.mul 8 (bk n 6))) (Nat.mul 2 (bk n 7))) (Nat.mul 2 (bk n 15))) (Nat.mul 8 (bk n 16))) (Nat.mul 11 (bk n 17))) (Nat.mul 11 (bk n 18))) (Nat.mul 9 (bk n 19))) (Nat.mul 6 (bk n 20))) (Nat.mul 3 (bk n 21))) (bk n 22)) (ind n 21)) (Nat.mul 3 (ind n 22))) (Nat.mul 2 (ind n 23))

def gfR (n : ℕ) : ℕ := Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul 6 (bk n 8)) (Nat.mul 14 (bk n 9))) (Nat.mul 20 (bk n 10))) (Nat.mul 22 (bk n 11))) (Nat.mul 20 (bk n 12))) (Nat.mul 14 (bk n 13))) (Nat.mul 6 (bk n 14))) (ind n 0)) (Nat.mul 7 (ind n 1))) (Nat.mul 26 (ind n 2))) (Nat.mul 71 (ind n 3))) (Nat.mul 155 (ind n 4))) (Nat.mul 287 (ind n 5))) (Nat.mul 470 (ind n 6))) (Nat.mul 690 (ind n 7))) (Nat.mul 922 (ind n 8))) (Nat.mul 1130 (ind n 9))) (Nat.mul 1276 (ind n 10))) (Nat.mul 1338 (ind n 11))) (Nat.mul 1294 (ind n 12))) (Nat.mul 1158 (ind n 13))) (Nat.mul 954 (ind n 14))) (Nat.mul 718 (ind n 15))) (Nat.mul 488 (ind n 16))) (Nat.mul 295 (ind n 17))) (Nat.mul 151 (ind n 18))) (Nat.mul 63 (ind n 19))) (Nat.mul 16 (ind n 20))

def gfK : PLift ((allR 24 fun n => Nat.beq (gfL n) (gfR n)) = true) :=
  ⟨by decide +kernel⟩

/-- The coefficient identity of the g.f. below 24, from the kernel check. -/
theorem gf_low (n : ℕ) (hn : n < 24) :
    1 * (b (n) : ℚ) + 3 * (if 1 ≤ n then (b (n - 1) : ℚ) else 0) + 6 * (if 2 ≤ n then (b (n - 2) : ℚ) else 0) + 9 * (if 3 ≤ n then (b (n - 3) : ℚ) else 0) + 11 * (if 4 ≤ n then (b (n - 4) : ℚ) else 0) + 11 * (if 5 ≤ n then (b (n - 5) : ℚ) else 0) + 8 * (if 6 ≤ n then (b (n - 6) : ℚ) else 0) + 2 * (if 7 ≤ n then (b (n - 7) : ℚ) else 0) - 6 * (if 8 ≤ n then (b (n - 8) : ℚ) else 0) - 14 * (if 9 ≤ n then (b (n - 9) : ℚ) else 0) - 20 * (if 10 ≤ n then (b (n - 10) : ℚ) else 0) - 22 * (if 11 ≤ n then (b (n - 11) : ℚ) else 0) - 20 * (if 12 ≤ n then (b (n - 12) : ℚ) else 0) - 14 * (if 13 ≤ n then (b (n - 13) : ℚ) else 0) - 6 * (if 14 ≤ n then (b (n - 14) : ℚ) else 0) + 2 * (if 15 ≤ n then (b (n - 15) : ℚ) else 0) + 8 * (if 16 ≤ n then (b (n - 16) : ℚ) else 0) + 11 * (if 17 ≤ n then (b (n - 17) : ℚ) else 0) + 11 * (if 18 ≤ n then (b (n - 18) : ℚ) else 0) + 9 * (if 19 ≤ n then (b (n - 19) : ℚ) else 0) + 6 * (if 20 ≤ n then (b (n - 20) : ℚ) else 0) + 3 * (if 21 ≤ n then (b (n - 21) : ℚ) else 0) + 1 * (if 22 ≤ n then (b (n - 22) : ℚ) else 0) =
      (if n = 0 then (1 : ℚ) else 0) * 1 + (if n = 1 then (1 : ℚ) else 0) * 7 + (if n = 2 then (1 : ℚ) else 0) * 26 + (if n = 3 then (1 : ℚ) else 0) * 71 + (if n = 4 then (1 : ℚ) else 0) * 155 + (if n = 5 then (1 : ℚ) else 0) * 287 + (if n = 6 then (1 : ℚ) else 0) * 470 + (if n = 7 then (1 : ℚ) else 0) * 690 + (if n = 8 then (1 : ℚ) else 0) * 922 + (if n = 9 then (1 : ℚ) else 0) * 1130 + (if n = 10 then (1 : ℚ) else 0) * 1276 + (if n = 11 then (1 : ℚ) else 0) * 1338 + (if n = 12 then (1 : ℚ) else 0) * 1294 + (if n = 13 then (1 : ℚ) else 0) * 1158 + (if n = 14 then (1 : ℚ) else 0) * 954 + (if n = 15 then (1 : ℚ) else 0) * 718 + (if n = 16 then (1 : ℚ) else 0) * 488 + (if n = 17 then (1 : ℚ) else 0) * 295 + (if n = 18 then (1 : ℚ) else 0) * 151 + (if n = 19 then (1 : ℚ) else 0) * 63 + (if n = 20 then (1 : ℚ) else 0) * 16 - (if n = 21 then (1 : ℚ) else 0) * 1 - (if n = 22 then (1 : ℚ) else 0) * 3 - (if n = 23 then (1 : ℚ) else 0) * 2 := by
  have h := (allR_iff _ _).1 gfK.down n hn
  rw [Nat.beq_eq] at h
  have hq := congrArg (Nat.cast : ℕ → ℚ) h
  simp only [gfL, gfR, Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
    Nat.cast_zero, cast_bk, cast_ind] at hq
  linarith

/-- The coefficient identity of the g.f. from 24 on, from the recurrence. -/
theorem gf_high (q : ℕ) :
    1 * (b (q + 24) : ℚ) + 3 * (if 1 ≤ q + 24 then (b (q + 24 - 1) : ℚ) else 0) + 6 * (if 2 ≤ q + 24 then (b (q + 24 - 2) : ℚ) else 0) + 9 * (if 3 ≤ q + 24 then (b (q + 24 - 3) : ℚ) else 0) + 11 * (if 4 ≤ q + 24 then (b (q + 24 - 4) : ℚ) else 0) + 11 * (if 5 ≤ q + 24 then (b (q + 24 - 5) : ℚ) else 0) + 8 * (if 6 ≤ q + 24 then (b (q + 24 - 6) : ℚ) else 0) + 2 * (if 7 ≤ q + 24 then (b (q + 24 - 7) : ℚ) else 0) - 6 * (if 8 ≤ q + 24 then (b (q + 24 - 8) : ℚ) else 0) - 14 * (if 9 ≤ q + 24 then (b (q + 24 - 9) : ℚ) else 0) - 20 * (if 10 ≤ q + 24 then (b (q + 24 - 10) : ℚ) else 0) - 22 * (if 11 ≤ q + 24 then (b (q + 24 - 11) : ℚ) else 0) - 20 * (if 12 ≤ q + 24 then (b (q + 24 - 12) : ℚ) else 0) - 14 * (if 13 ≤ q + 24 then (b (q + 24 - 13) : ℚ) else 0) - 6 * (if 14 ≤ q + 24 then (b (q + 24 - 14) : ℚ) else 0) + 2 * (if 15 ≤ q + 24 then (b (q + 24 - 15) : ℚ) else 0) + 8 * (if 16 ≤ q + 24 then (b (q + 24 - 16) : ℚ) else 0) + 11 * (if 17 ≤ q + 24 then (b (q + 24 - 17) : ℚ) else 0) + 11 * (if 18 ≤ q + 24 then (b (q + 24 - 18) : ℚ) else 0) + 9 * (if 19 ≤ q + 24 then (b (q + 24 - 19) : ℚ) else 0) + 6 * (if 20 ≤ q + 24 then (b (q + 24 - 20) : ℚ) else 0) + 3 * (if 21 ≤ q + 24 then (b (q + 24 - 21) : ℚ) else 0) + 1 * (if 22 ≤ q + 24 then (b (q + 24 - 22) : ℚ) else 0) =
      (if q + 24 = 0 then (1 : ℚ) else 0) * 1 + (if q + 24 = 1 then (1 : ℚ) else 0) * 7 + (if q + 24 = 2 then (1 : ℚ) else 0) * 26 + (if q + 24 = 3 then (1 : ℚ) else 0) * 71 + (if q + 24 = 4 then (1 : ℚ) else 0) * 155 + (if q + 24 = 5 then (1 : ℚ) else 0) * 287 + (if q + 24 = 6 then (1 : ℚ) else 0) * 470 + (if q + 24 = 7 then (1 : ℚ) else 0) * 690 + (if q + 24 = 8 then (1 : ℚ) else 0) * 922 + (if q + 24 = 9 then (1 : ℚ) else 0) * 1130 + (if q + 24 = 10 then (1 : ℚ) else 0) * 1276 + (if q + 24 = 11 then (1 : ℚ) else 0) * 1338 + (if q + 24 = 12 then (1 : ℚ) else 0) * 1294 + (if q + 24 = 13 then (1 : ℚ) else 0) * 1158 + (if q + 24 = 14 then (1 : ℚ) else 0) * 954 + (if q + 24 = 15 then (1 : ℚ) else 0) * 718 + (if q + 24 = 16 then (1 : ℚ) else 0) * 488 + (if q + 24 = 17 then (1 : ℚ) else 0) * 295 + (if q + 24 = 18 then (1 : ℚ) else 0) * 151 + (if q + 24 = 19 then (1 : ℚ) else 0) * 63 + (if q + 24 = 20 then (1 : ℚ) else 0) * 16 - (if q + 24 = 21 then (1 : ℚ) else 0) * 1 - (if q + 24 = 22 then (1 : ℚ) else 0) * 3 - (if q + 24 = 23 then (1 : ℚ) else 0) * 2 := by
  have h : (b (q + 24) : ℤ) = -3 * b (q + 23) - 6 * b (q + 22) - 9 * b (q + 21) - 11 * b (q + 20) - 11 * b (q + 19) - 8 * b (q + 18) - 2 * b (q + 17) + 6 * b (q + 16) + 14 * b (q + 15) + 20 * b (q + 14) + 22 * b (q + 13) + 20 * b (q + 12) + 14 * b (q + 11) + 6 * b (q + 10) - 2 * b (q + 9) - 8 * b (q + 8) - 11 * b (q + 7) - 11 * b (q + 6) - 9 * b (q + 5) - 6 * b (q + 4) - 3 * b (q + 3) - b (q + 2) := b_recur (q + 0)
  have hq := congrArg (fun z : ℤ => (z : ℚ)) h
  push_cast at hq
  simp only [show q + 24 - 1 = q + 23 from Nat.add_sub_assoc (by decide : 1 ≤ 24) q, show q + 24 - 2 = q + 22 from Nat.add_sub_assoc (by decide : 2 ≤ 24) q, show q + 24 - 3 = q + 21 from Nat.add_sub_assoc (by decide : 3 ≤ 24) q, show q + 24 - 4 = q + 20 from Nat.add_sub_assoc (by decide : 4 ≤ 24) q, show q + 24 - 5 = q + 19 from Nat.add_sub_assoc (by decide : 5 ≤ 24) q, show q + 24 - 6 = q + 18 from Nat.add_sub_assoc (by decide : 6 ≤ 24) q, show q + 24 - 7 = q + 17 from Nat.add_sub_assoc (by decide : 7 ≤ 24) q, show q + 24 - 8 = q + 16 from Nat.add_sub_assoc (by decide : 8 ≤ 24) q, show q + 24 - 9 = q + 15 from Nat.add_sub_assoc (by decide : 9 ≤ 24) q, show q + 24 - 10 = q + 14 from Nat.add_sub_assoc (by decide : 10 ≤ 24) q, show q + 24 - 11 = q + 13 from Nat.add_sub_assoc (by decide : 11 ≤ 24) q, show q + 24 - 12 = q + 12 from Nat.add_sub_assoc (by decide : 12 ≤ 24) q, show q + 24 - 13 = q + 11 from Nat.add_sub_assoc (by decide : 13 ≤ 24) q, show q + 24 - 14 = q + 10 from Nat.add_sub_assoc (by decide : 14 ≤ 24) q, show q + 24 - 15 = q + 9 from Nat.add_sub_assoc (by decide : 15 ≤ 24) q, show q + 24 - 16 = q + 8 from Nat.add_sub_assoc (by decide : 16 ≤ 24) q, show q + 24 - 17 = q + 7 from Nat.add_sub_assoc (by decide : 17 ≤ 24) q, show q + 24 - 18 = q + 6 from Nat.add_sub_assoc (by decide : 18 ≤ 24) q, show q + 24 - 19 = q + 5 from Nat.add_sub_assoc (by decide : 19 ≤ 24) q, show q + 24 - 20 = q + 4 from Nat.add_sub_assoc (by decide : 20 ≤ 24) q, show q + 24 - 21 = q + 3 from Nat.add_sub_assoc (by decide : 21 ≤ 24) q, show q + 24 - 22 = q + 2 from Nat.add_sub_assoc (by decide : 22 ≤ 24) q, show 1 ≤ q + 24 from le_trans (by decide : 1 ≤ 24) (Nat.le_add_left 24 q), show 2 ≤ q + 24 from le_trans (by decide : 2 ≤ 24) (Nat.le_add_left 24 q), show 3 ≤ q + 24 from le_trans (by decide : 3 ≤ 24) (Nat.le_add_left 24 q), show 4 ≤ q + 24 from le_trans (by decide : 4 ≤ 24) (Nat.le_add_left 24 q), show 5 ≤ q + 24 from le_trans (by decide : 5 ≤ 24) (Nat.le_add_left 24 q), show 6 ≤ q + 24 from le_trans (by decide : 6 ≤ 24) (Nat.le_add_left 24 q), show 7 ≤ q + 24 from le_trans (by decide : 7 ≤ 24) (Nat.le_add_left 24 q), show 8 ≤ q + 24 from le_trans (by decide : 8 ≤ 24) (Nat.le_add_left 24 q), show 9 ≤ q + 24 from le_trans (by decide : 9 ≤ 24) (Nat.le_add_left 24 q), show 10 ≤ q + 24 from le_trans (by decide : 10 ≤ 24) (Nat.le_add_left 24 q), show 11 ≤ q + 24 from le_trans (by decide : 11 ≤ 24) (Nat.le_add_left 24 q), show 12 ≤ q + 24 from le_trans (by decide : 12 ≤ 24) (Nat.le_add_left 24 q), show 13 ≤ q + 24 from le_trans (by decide : 13 ≤ 24) (Nat.le_add_left 24 q), show 14 ≤ q + 24 from le_trans (by decide : 14 ≤ 24) (Nat.le_add_left 24 q), show 15 ≤ q + 24 from le_trans (by decide : 15 ≤ 24) (Nat.le_add_left 24 q), show 16 ≤ q + 24 from le_trans (by decide : 16 ≤ 24) (Nat.le_add_left 24 q), show 17 ≤ q + 24 from le_trans (by decide : 17 ≤ 24) (Nat.le_add_left 24 q), show 18 ≤ q + 24 from le_trans (by decide : 18 ≤ 24) (Nat.le_add_left 24 q), show 19 ≤ q + 24 from le_trans (by decide : 19 ≤ 24) (Nat.le_add_left 24 q), show 20 ≤ q + 24 from le_trans (by decide : 20 ≤ 24) (Nat.le_add_left 24 q), show 21 ≤ q + 24 from le_trans (by decide : 21 ≤ 24) (Nat.le_add_left 24 q), show 22 ≤ q + 24 from le_trans (by decide : 22 ≤ 24) (Nat.le_add_left 24 q), show ¬ q + 24 = 0 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0 < 24) (Nat.le_add_left 24 q)), show ¬ q + 24 = 1 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 1 < 24) (Nat.le_add_left 24 q)), show ¬ q + 24 = 2 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 2 < 24) (Nat.le_add_left 24 q)), show ¬ q + 24 = 3 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 3 < 24) (Nat.le_add_left 24 q)), show ¬ q + 24 = 4 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 4 < 24) (Nat.le_add_left 24 q)), show ¬ q + 24 = 5 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 5 < 24) (Nat.le_add_left 24 q)), show ¬ q + 24 = 6 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 6 < 24) (Nat.le_add_left 24 q)), show ¬ q + 24 = 7 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 7 < 24) (Nat.le_add_left 24 q)), show ¬ q + 24 = 8 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 8 < 24) (Nat.le_add_left 24 q)), show ¬ q + 24 = 9 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 9 < 24) (Nat.le_add_left 24 q)), show ¬ q + 24 = 10 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 10 < 24) (Nat.le_add_left 24 q)), show ¬ q + 24 = 11 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 11 < 24) (Nat.le_add_left 24 q)), show ¬ q + 24 = 12 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 12 < 24) (Nat.le_add_left 24 q)), show ¬ q + 24 = 13 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 13 < 24) (Nat.le_add_left 24 q)), show ¬ q + 24 = 14 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 14 < 24) (Nat.le_add_left 24 q)), show ¬ q + 24 = 15 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 15 < 24) (Nat.le_add_left 24 q)), show ¬ q + 24 = 16 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 16 < 24) (Nat.le_add_left 24 q)), show ¬ q + 24 = 17 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 17 < 24) (Nat.le_add_left 24 q)), show ¬ q + 24 = 18 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 18 < 24) (Nat.le_add_left 24 q)), show ¬ q + 24 = 19 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 19 < 24) (Nat.le_add_left 24 q)), show ¬ q + 24 = 20 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 20 < 24) (Nat.le_add_left 24 q)), show ¬ q + 24 = 21 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 21 < 24) (Nat.le_add_left 24 q)), show ¬ q + 24 = 22 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 22 < 24) (Nat.le_add_left 24 q)), show ¬ q + 24 = 23 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 23 < 24) (Nat.le_add_left 24 q)), if_true, if_false]
  linear_combination (1) * hq

open PowerSeries in
/-- The denominator times A, as a sum of monomials. -/
theorem gf_den (A : ℚ⟦X⟧) : A * ((X - 1) ^ 2 * (X + 1) ^ 2 * (X ^ 2 + 1) * (X ^ 2 - X + 1) * (X ^ 2 + X + 1) ^ 2 * (X ^ 4 + X ^ 3 + X ^ 2 + X + 1) * (X ^ 6 + X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + X + 1)) = C 1 * A + C 3 * (A * X ^ 1) + C 6 * (A * X ^ 2) + C 9 * (A * X ^ 3) + C 11 * (A * X ^ 4) + C 11 * (A * X ^ 5) + C 8 * (A * X ^ 6) + C 2 * (A * X ^ 7) - C 6 * (A * X ^ 8) - C 14 * (A * X ^ 9) - C 20 * (A * X ^ 10) - C 22 * (A * X ^ 11) - C 20 * (A * X ^ 12) - C 14 * (A * X ^ 13) - C 6 * (A * X ^ 14) + C 2 * (A * X ^ 15) + C 8 * (A * X ^ 16) + C 11 * (A * X ^ 17) + C 11 * (A * X ^ 18) + C 9 * (A * X ^ 19) + C 6 * (A * X ^ 20) + C 3 * (A * X ^ 21) + C 1 * (A * X ^ 22) := by
  simp only [map_ofNat, map_one]
  ring

open PowerSeries in
/-- The numerator as a sum of monomials. -/
theorem gf_num : (-2 * X ^ 23 - 3 * X ^ 22 - X ^ 21 + 16 * X ^ 20 + 63 * X ^ 19 + 151 * X ^ 18 + 295 * X ^ 17 + 488 * X ^ 16 + 718 * X ^ 15 + 954 * X ^ 14 + 1158 * X ^ 13 + 1294 * X ^ 12 + 1338 * X ^ 11 + 1276 * X ^ 10 + 1130 * X ^ 9 + 922 * X ^ 8 + 690 * X ^ 7 + 470 * X ^ 6 + 287 * X ^ 5 + 155 * X ^ 4 + 71 * X ^ 3 + 26 * X ^ 2 + 7 * X + 1 : ℚ⟦X⟧) = X ^ 0 * C 1 + X ^ 1 * C 7 + X ^ 2 * C 26 + X ^ 3 * C 71 + X ^ 4 * C 155 + X ^ 5 * C 287 + X ^ 6 * C 470 + X ^ 7 * C 690 + X ^ 8 * C 922 + X ^ 9 * C 1130 + X ^ 10 * C 1276 + X ^ 11 * C 1338 + X ^ 12 * C 1294 + X ^ 13 * C 1158 + X ^ 14 * C 954 + X ^ 15 * C 718 + X ^ 16 * C 488 + X ^ 17 * C 295 + X ^ 18 * C 151 + X ^ 19 * C 63 + X ^ 20 * C 16 - X ^ 21 * C 1 - X ^ 22 * C 3 - X ^ 23 * C 2 := by
  simp only [map_ofNat, map_one]
  ring

open PowerSeries in
/-- The generating function. -/
theorem gf : PowerSeries.mk (fun n => (a n : ℚ)) * ((X - 1) ^ 2 * (X + 1) ^ 2 * (X ^ 2 + 1) * (X ^ 2 - X + 1) * (X ^ 2 + X + 1) ^ 2 * (X ^ 4 + X ^ 3 + X ^ 2 + X + 1) * (X ^ 6 + X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + X + 1)) =
      -2 * X ^ 23 - 3 * X ^ 22 - X ^ 21 + 16 * X ^ 20 + 63 * X ^ 19 + 151 * X ^ 18 + 295 * X ^ 17 + 488 * X ^ 16 + 718 * X ^ 15 + 954 * X ^ 14 + 1158 * X ^ 13 + 1294 * X ^ 12 + 1338 * X ^ 11 + 1276 * X ^ 10 + 1130 * X ^ 9 + 922 * X ^ 8 + 690 * X ^ 7 + 470 * X ^ 6 + 287 * X ^ 5 + 155 * X ^ 4 + 71 * X ^ 3 + 26 * X ^ 2 + 7 * X + 1 := by
  set A : ℚ⟦X⟧ := PowerSeries.mk (fun n => (a n : ℚ)) with hA
  rw [gf_den A, gf_num]
  ext n
  have hc : ∀ k, coeff k A = (b k : ℚ) := fun k => by rw [hA, coeff_mk, a_eq_b]
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_C, coeff_X_pow, coeff_mul_X_pow', hc]
  rcases Nat.lt_or_ge n 24 with hn | hn
  · linarith [gf_low n hn]
  · obtain ⟨q, rfl⟩ : ∃ q, n = q + 24 := ⟨n - 24, by omega⟩
    linarith [gf_high q]

end Count

open PowerSeries in
/-- The generating function. -/
theorem gf : PowerSeries.mk (fun n => (a n : ℚ)) * ((X - 1) ^ 2 * (X + 1) ^ 2 * (X ^ 2 + 1) * (X ^ 2 - X + 1) * (X ^ 2 + X + 1) ^ 2 * (X ^ 4 + X ^ 3 + X ^ 2 + X + 1) * (X ^ 6 + X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + X + 1)) =
      -2 * X ^ 23 - 3 * X ^ 22 - X ^ 21 + 16 * X ^ 20 + 63 * X ^ 19 + 151 * X ^ 18 + 295 * X ^ 17 + 488 * X ^ 16 + 718 * X ^ 15 + 954 * X ^ 14 + 1158 * X ^ 13 + 1294 * X ^ 12 + 1338 * X ^ 11 + 1276 * X ^ 10 + 1130 * X ^ 9 + 922 * X ^ 8 + 690 * X ^ 7 + 470 * X ^ 6 + 287 * X ^ 5 + 155 * X ^ 4 + 71 * X ^ 3 + 26 * X ^ 2 + 7 * X + 1 := Count.gf

/-- The recurrence. -/
theorem recur : ∀ n : ℕ, 23 < n → (a n : ℤ) = -3 * a (n - 1) - 6 * a (n - 2) - 9 * a (n - 3) - 11 * a (n - 4) - 11 * a (n - 5) - 8 * a (n - 6) - 2 * a (n - 7) + 6 * a (n - 8) + 14 * a (n - 9) + 20 * a (n - 10) + 22 * a (n - 11) + 20 * a (n - 12) + 14 * a (n - 13) + 6 * a (n - 14) - 2 * a (n - 15) - 8 * a (n - 16) - 11 * a (n - 17) - 11 * a (n - 18) - 9 * a (n - 19) - 6 * a (n - 20) - 3 * a (n - 21) - a (n - 22) := Count.recur

/-- Controls: the entry's data a(0..49). -/
theorem controls : (List.range 50).map a =
    [1, 4, 8, 14, 18, 22, 30, 30, 36, 42, 44, 56, 46, 64, 66, 64, 74, 82, 76, 90, 90, 98, 96, 112, 102, 118, 120, 120, 126, 142, 124, 152, 142, 148, 156, 168, 152, 176, 174, 176, 176, 204, 174, 206, 200, 202, 210, 224, 202, 238] := Count.controls

/-- The step a(n + 420) = a(n) + Count.dv (n - 2) for n ≥ 2. -/
theorem a_step (n : ℕ) (hn : 2 ≤ n) : a (n + 420) = a n + Count.dv (n - 2) := Count.a_step n hn

/-- The closed form for n ≥ 2 with n - 2 mod 420 in 0 .. 7. -/
theorem a_closed0 (k : ℕ) :
    a (420 * k + 2) = 1894 * k + 8 ∧
    a (420 * k + 3) = 1894 * k + 14 ∧
    a (420 * k + 4) = 1894 * k + 18 ∧
    a (420 * k + 5) = 2034 * k + 22 ∧
    a (420 * k + 6) = 1754 * k + 30 ∧
    a (420 * k + 7) = 2034 * k + 30 ∧
    a (420 * k + 8) = 1894 * k + 36 ∧
    a (420 * k + 9) = 1894 * k + 42 := Count.a_closed0 k

/-- The closed form for n ≥ 2 with n - 2 mod 420 in 8 .. 15. -/
theorem a_closed1 (k : ℕ) :
    a (420 * k + 10) = 1894 * k + 44 ∧
    a (420 * k + 11) = 2034 * k + 56 ∧
    a (420 * k + 12) = 1754 * k + 46 ∧
    a (420 * k + 13) = 2034 * k + 64 ∧
    a (420 * k + 14) = 1894 * k + 66 ∧
    a (420 * k + 15) = 1894 * k + 64 ∧
    a (420 * k + 16) = 1894 * k + 74 ∧
    a (420 * k + 17) = 2034 * k + 82 := Count.a_closed1 k

/-- The closed form for n ≥ 2 with n - 2 mod 420 in 16 .. 23. -/
theorem a_closed2 (k : ℕ) :
    a (420 * k + 18) = 1754 * k + 76 ∧
    a (420 * k + 19) = 2034 * k + 90 ∧
    a (420 * k + 20) = 1894 * k + 90 ∧
    a (420 * k + 21) = 1894 * k + 98 ∧
    a (420 * k + 22) = 1894 * k + 96 ∧
    a (420 * k + 23) = 2034 * k + 112 ∧
    a (420 * k + 24) = 1754 * k + 102 ∧
    a (420 * k + 25) = 2034 * k + 118 := Count.a_closed2 k

/-- The closed form for n ≥ 2 with n - 2 mod 420 in 24 .. 31. -/
theorem a_closed3 (k : ℕ) :
    a (420 * k + 26) = 1894 * k + 120 ∧
    a (420 * k + 27) = 1894 * k + 120 ∧
    a (420 * k + 28) = 1894 * k + 126 ∧
    a (420 * k + 29) = 2034 * k + 142 ∧
    a (420 * k + 30) = 1754 * k + 124 ∧
    a (420 * k + 31) = 2034 * k + 152 ∧
    a (420 * k + 32) = 1894 * k + 142 ∧
    a (420 * k + 33) = 1894 * k + 148 := Count.a_closed3 k

/-- The closed form for n ≥ 2 with n - 2 mod 420 in 32 .. 39. -/
theorem a_closed4 (k : ℕ) :
    a (420 * k + 34) = 1894 * k + 156 ∧
    a (420 * k + 35) = 2034 * k + 168 ∧
    a (420 * k + 36) = 1754 * k + 152 ∧
    a (420 * k + 37) = 2034 * k + 176 ∧
    a (420 * k + 38) = 1894 * k + 174 ∧
    a (420 * k + 39) = 1894 * k + 176 ∧
    a (420 * k + 40) = 1894 * k + 176 ∧
    a (420 * k + 41) = 2034 * k + 204 := Count.a_closed4 k

/-- The closed form for n ≥ 2 with n - 2 mod 420 in 40 .. 47. -/
theorem a_closed5 (k : ℕ) :
    a (420 * k + 42) = 1754 * k + 174 ∧
    a (420 * k + 43) = 2034 * k + 206 ∧
    a (420 * k + 44) = 1894 * k + 200 ∧
    a (420 * k + 45) = 1894 * k + 202 ∧
    a (420 * k + 46) = 1894 * k + 210 ∧
    a (420 * k + 47) = 2034 * k + 224 ∧
    a (420 * k + 48) = 1754 * k + 202 ∧
    a (420 * k + 49) = 2034 * k + 238 := Count.a_closed5 k

/-- The closed form for n ≥ 2 with n - 2 mod 420 in 48 .. 55. -/
theorem a_closed6 (k : ℕ) :
    a (420 * k + 50) = 1894 * k + 224 ∧
    a (420 * k + 51) = 1894 * k + 232 ∧
    a (420 * k + 52) = 1894 * k + 232 ∧
    a (420 * k + 53) = 2034 * k + 258 ∧
    a (420 * k + 54) = 1754 * k + 226 ∧
    a (420 * k + 55) = 2034 * k + 264 ∧
    a (420 * k + 56) = 1894 * k + 256 ∧
    a (420 * k + 57) = 1894 * k + 254 := Count.a_closed6 k

/-- The closed form for n ≥ 2 with n - 2 mod 420 in 56 .. 63. -/
theorem a_closed7 (k : ℕ) :
    a (420 * k + 58) = 1894 * k + 262 ∧
    a (420 * k + 59) = 2034 * k + 288 ∧
    a (420 * k + 60) = 1754 * k + 248 ∧
    a (420 * k + 61) = 2034 * k + 296 ∧
    a (420 * k + 62) = 1894 * k + 280 ∧
    a (420 * k + 63) = 1894 * k + 284 ∧
    a (420 * k + 64) = 1894 * k + 288 ∧
    a (420 * k + 65) = 2034 * k + 314 := Count.a_closed7 k

/-- The closed form for n ≥ 2 with n - 2 mod 420 in 64 .. 71. -/
theorem a_closed8 (k : ℕ) :
    a (420 * k + 66) = 1754 * k + 280 ∧
    a (420 * k + 67) = 2034 * k + 320 ∧
    a (420 * k + 68) = 1894 * k + 306 ∧
    a (420 * k + 69) = 1894 * k + 314 ∧
    a (420 * k + 70) = 1894 * k + 314 ∧
    a (420 * k + 71) = 2034 * k + 346 ∧
    a (420 * k + 72) = 1754 * k + 298 ∧
    a (420 * k + 73) = 2034 * k + 354 := Count.a_closed8 k

/-- The closed form for n ≥ 2 with n - 2 mod 420 in 72 .. 79. -/
theorem a_closed9 (k : ℕ) :
    a (420 * k + 74) = 1894 * k + 336 ∧
    a (420 * k + 75) = 1894 * k + 334 ∧
    a (420 * k + 76) = 1894 * k + 346 ∧
    a (420 * k + 77) = 2034 * k + 372 ∧
    a (420 * k + 78) = 1754 * k + 326 ∧
    a (420 * k + 79) = 2034 * k + 382 ∧
    a (420 * k + 80) = 1894 * k + 360 ∧
    a (420 * k + 81) = 1894 * k + 368 := Count.a_closed9 k

/-- The closed form for n ≥ 2 with n - 2 mod 420 in 80 .. 87. -/
theorem a_closed10 (k : ℕ) :
    a (420 * k + 82) = 1894 * k + 366 ∧
    a (420 * k + 83) = 2034 * k + 404 ∧
    a (420 * k + 84) = 1754 * k + 352 ∧
    a (420 * k + 85) = 2034 * k + 408 ∧
    a (420 * k + 86) = 1894 * k + 392 ∧
    a (420 * k + 87) = 1894 * k + 390 ∧
    a (420 * k + 88) = 1894 * k + 396 ∧
    a (420 * k + 89) = 2034 * k + 432 := Count.a_closed10 k

/-- The closed form for n ≥ 2 with n - 2 mod 420 in 88 .. 95. -/
theorem a_closed11 (k : ℕ) :
    a (420 * k + 90) = 1754 * k + 376 ∧
    a (420 * k + 91) = 2034 * k + 442 ∧
    a (420 * k + 92) = 1894 * k + 412 ∧
    a (420 * k + 93) = 1894 * k + 420 ∧
    a (420 * k + 94) = 1894 * k + 426 ∧
    a (420 * k + 95) = 2034 * k + 458 ∧
    a (420 * k + 96) = 1754 * k + 402 ∧
    a (420 * k + 97) = 2034 * k + 468 := Count.a_closed11 k

/-- The closed form for n ≥ 2 with n - 2 mod 420 in 96 .. 103. -/
theorem a_closed12 (k : ℕ) :
    a (420 * k + 98) = 1894 * k + 444 ∧
    a (420 * k + 99) = 1894 * k + 446 ∧
    a (420 * k + 100) = 1894 * k + 448 ∧
    a (420 * k + 101) = 2034 * k + 494 ∧
    a (420 * k + 102) = 1754 * k + 424 ∧
    a (420 * k + 103) = 2034 * k + 496 ∧
    a (420 * k + 104) = 1894 * k + 472 ∧
    a (420 * k + 105) = 1894 * k + 472 := Count.a_closed12 k

/-- The closed form for n ≥ 2 with n - 2 mod 420 in 104 .. 111. -/
theorem a_closed13 (k : ℕ) :
    a (420 * k + 106) = 1894 * k + 480 ∧
    a (420 * k + 107) = 2034 * k + 516 ∧
    a (420 * k + 108) = 1754 * k + 452 ∧
    a (420 * k + 109) = 2034 * k + 528 ∧
    a (420 * k + 110) = 1894 * k + 494 ∧
    a (420 * k + 111) = 1894 * k + 504 ∧
    a (420 * k + 112) = 1894 * k + 502 ∧
    a (420 * k + 113) = 2034 * k + 548 := Count.a_closed13 k

/-- The closed form for n ≥ 2 with n - 2 mod 420 in 112 .. 119. -/
theorem a_closed14 (k : ℕ) :
    a (420 * k + 114) = 1754 * k + 478 ∧
    a (420 * k + 115) = 2034 * k + 554 ∧
    a (420 * k + 116) = 1894 * k + 526 ∧
    a (420 * k + 117) = 1894 * k + 524 ∧
    a (420 * k + 118) = 1894 * k + 534 ∧
    a (420 * k + 119) = 2034 * k + 578 ∧
    a (420 * k + 120) = 1754 * k + 498 ∧
    a (420 * k + 121) = 2034 * k + 588 := Count.a_closed14 k

/-- The closed form for n ≥ 2 with n - 2 mod 420 in 120 .. 127. -/
theorem a_closed15 (k : ℕ) :
    a (420 * k + 122) = 1894 * k + 550 ∧
    a (420 * k + 123) = 1894 * k + 554 ∧
    a (420 * k + 124) = 1894 * k + 558 ∧
    a (420 * k + 125) = 2034 * k + 606 ∧
    a (420 * k + 126) = 1754 * k + 530 ∧
    a (420 * k + 127) = 2034 * k + 610 ∧
    a (420 * k + 128) = 1894 * k + 578 ∧
    a (420 * k + 129) = 1894 * k + 584 := Count.a_closed15 k

/-- The closed form for n ≥ 2 with n - 2 mod 420 in 128 .. 135. -/
theorem a_closed16 (k : ℕ) :
    a (420 * k + 130) = 1894 * k + 584 ∧
    a (420 * k + 131) = 2034 * k + 636 ∧
    a (420 * k + 132) = 1754 * k + 550 ∧
    a (420 * k + 133) = 2034 * k + 644 ∧
    a (420 * k + 134) = 1894 * k + 606 ∧
    a (420 * k + 135) = 1894 * k + 606 ∧
    a (420 * k + 136) = 1894 * k + 616 ∧
    a (420 * k + 137) = 2034 * k + 662 := Count.a_closed16 k

/-- The closed form for n ≥ 2 with n - 2 mod 420 in 136 .. 143. -/
theorem a_closed17 (k : ℕ) :
    a (420 * k + 138) = 1754 * k + 576 ∧
    a (420 * k + 139) = 2034 * k + 674 ∧
    a (420 * k + 140) = 1894 * k + 630 ∧
    a (420 * k + 141) = 1894 * k + 638 ∧
    a (420 * k + 142) = 1894 * k + 638 ∧
    a (420 * k + 143) = 2034 * k + 694 ∧
    a (420 * k + 144) = 1754 * k + 602 ∧
    a (420 * k + 145) = 2034 * k + 698 := Count.a_closed17 k

/-- The closed form for n ≥ 2 with n - 2 mod 420 in 144 .. 151. -/
theorem a_closed18 (k : ℕ) :
    a (420 * k + 146) = 1894 * k + 664 ∧
    a (420 * k + 147) = 1894 * k + 660 ∧
    a (420 * k + 148) = 1894 * k + 666 ∧
    a (420 * k + 149) = 2034 * k + 724 ∧
    a (420 * k + 150) = 1754 * k + 626 ∧
    a (420 * k + 151) = 2034 * k + 732 ∧
    a (420 * k + 152) = 1894 * k + 682 ∧
    a (420 * k + 153) = 1894 * k + 692 := Count.a_closed18 k

/-- The closed form for n ≥ 2 with n - 2 mod 420 in 152 .. 159. -/
theorem a_closed19 (k : ℕ) :
    a (420 * k + 154) = 1894 * k + 696 ∧
    a (420 * k + 155) = 2034 * k + 748 ∧
    a (420 * k + 156) = 1754 * k + 654 ∧
    a (420 * k + 157) = 2034 * k + 758 ∧
    a (420 * k + 158) = 1894 * k + 714 ∧
    a (420 * k + 159) = 1894 * k + 716 ∧
    a (420 * k + 160) = 1894 * k + 720 ∧
    a (420 * k + 161) = 2034 * k + 784 := Count.a_closed19 k

/-- The closed form for n ≥ 2 with n - 2 mod 420 in 160 .. 167. -/
theorem a_closed20 (k : ℕ) :
    a (420 * k + 162) = 1754 * k + 674 ∧
    a (420 * k + 163) = 2034 * k + 788 ∧
    a (420 * k + 164) = 1894 * k + 742 ∧
    a (420 * k + 165) = 1894 * k + 742 ∧
    a (420 * k + 166) = 1894 * k + 750 ∧
    a (420 * k + 167) = 2034 * k + 808 ∧
    a (420 * k + 168) = 1754 * k + 702 ∧
    a (420 * k + 169) = 2034 * k + 818 := Count.a_closed20 k

/-- The closed form for n ≥ 2 with n - 2 mod 420 in 168 .. 175. -/
theorem a_closed21 (k : ℕ) :
    a (420 * k + 170) = 1894 * k + 766 ∧
    a (420 * k + 171) = 1894 * k + 774 ∧
    a (420 * k + 172) = 1894 * k + 772 ∧
    a (420 * k + 173) = 2034 * k + 838 ∧
    a (420 * k + 174) = 1754 * k + 730 ∧
    a (420 * k + 175) = 2034 * k + 844 ∧
    a (420 * k + 176) = 1894 * k + 796 ∧
    a (420 * k + 177) = 1894 * k + 796 := Count.a_closed21 k

/-- The closed form for n ≥ 2 with n - 2 mod 420 in 176 .. 183. -/
theorem a_closed22 (k : ℕ) :
    a (420 * k + 178) = 1894 * k + 804 ∧
    a (420 * k + 179) = 2034 * k + 868 ∧
    a (420 * k + 180) = 1754 * k + 748 ∧
    a (420 * k + 181) = 2034 * k + 880 ∧
    a (420 * k + 182) = 1894 * k + 820 ∧
    a (420 * k + 183) = 1894 * k + 824 ∧
    a (420 * k + 184) = 1894 * k + 830 ∧
    a (420 * k + 185) = 2034 * k + 896 := Count.a_closed22 k

/-- The closed form for n ≥ 2 with n - 2 mod 420 in 184 .. 191. -/
theorem a_closed23 (k : ℕ) :
    a (420 * k + 186) = 1754 * k + 780 ∧
    a (420 * k + 187) = 2034 * k + 900 ∧
    a (420 * k + 188) = 1894 * k + 850 ∧
    a (420 * k + 189) = 1894 * k + 854 ∧
    a (420 * k + 190) = 1894 * k + 854 ∧
    a (420 * k + 191) = 2034 * k + 928 ∧
    a (420 * k + 192) = 1754 * k + 800 ∧
    a (420 * k + 193) = 2034 * k + 934 := Count.a_closed23 k

/-- The closed form for n ≥ 2 with n - 2 mod 420 in 192 .. 199. -/
theorem a_closed24 (k : ℕ) :
    a (420 * k + 194) = 1894 * k + 876 ∧
    a (420 * k + 195) = 1894 * k + 878 ∧
    a (420 * k + 196) = 1894 * k + 886 ∧
    a (420 * k + 197) = 2034 * k + 952 ∧
    a (420 * k + 198) = 1754 * k + 828 ∧
    a (420 * k + 199) = 2034 * k + 964 ∧
    a (420 * k + 200) = 1894 * k + 900 ∧
    a (420 * k + 201) = 1894 * k + 908 := Count.a_closed24 k

/-- The closed form for n ≥ 2 with n - 2 mod 420 in 200 .. 207. -/
theorem a_closed25 (k : ℕ) :
    a (420 * k + 202) = 1894 * k + 910 ∧
    a (420 * k + 203) = 2034 * k + 984 ∧
    a (420 * k + 204) = 1754 * k + 852 ∧
    a (420 * k + 205) = 2034 * k + 990 ∧
    a (420 * k + 206) = 1894 * k + 934 ∧
    a (420 * k + 207) = 1894 * k + 930 ∧
    a (420 * k + 208) = 1894 * k + 936 ∧
    a (420 * k + 209) = 2034 * k + 1016 := Count.a_closed25 k

/-- The closed form for n ≥ 2 with n - 2 mod 420 in 208 .. 215. -/
theorem a_closed26 (k : ℕ) :
    a (420 * k + 210) = 1754 * k + 876 ∧
    a (420 * k + 211) = 2034 * k + 1022 ∧
    a (420 * k + 212) = 1894 * k + 954 ∧
    a (420 * k + 213) = 1894 * k + 962 ∧
    a (420 * k + 214) = 1894 * k + 966 ∧
    a (420 * k + 215) = 2034 * k + 1038 ∧
    a (420 * k + 216) = 1754 * k + 906 ∧
    a (420 * k + 217) = 2034 * k + 1048 := Count.a_closed26 k

/-- The closed form for n ≥ 2 with n - 2 mod 420 in 216 .. 223. -/
theorem a_closed27 (k : ℕ) :
    a (420 * k + 218) = 1894 * k + 984 ∧
    a (420 * k + 219) = 1894 * k + 988 ∧
    a (420 * k + 220) = 1894 * k + 990 ∧
    a (420 * k + 221) = 2034 * k + 1074 ∧
    a (420 * k + 222) = 1754 * k + 924 ∧
    a (420 * k + 223) = 2034 * k + 1080 ∧
    a (420 * k + 224) = 1894 * k + 1012 ∧
    a (420 * k + 225) = 1894 * k + 1012 := Count.a_closed27 k

/-- The closed form for n ≥ 2 with n - 2 mod 420 in 224 .. 231. -/
theorem a_closed28 (k : ℕ) :
    a (420 * k + 226) = 1894 * k + 1022 ∧
    a (420 * k + 227) = 2034 * k + 1098 ∧
    a (420 * k + 228) = 1754 * k + 952 ∧
    a (420 * k + 229) = 2034 * k + 1108 ∧
    a (420 * k + 230) = 1894 * k + 1038 ∧
    a (420 * k + 231) = 1894 * k + 1044 ∧
    a (420 * k + 232) = 1894 * k + 1042 ∧
    a (420 * k + 233) = 2034 * k + 1130 := Count.a_closed28 k

/-- The closed form for n ≥ 2 with n - 2 mod 420 in 232 .. 239. -/
theorem a_closed29 (k : ℕ) :
    a (420 * k + 234) = 1754 * k + 980 ∧
    a (420 * k + 235) = 2034 * k + 1134 ∧
    a (420 * k + 236) = 1894 * k + 1066 ∧
    a (420 * k + 237) = 1894 * k + 1068 ∧
    a (420 * k + 238) = 1894 * k + 1074 ∧
    a (420 * k + 239) = 2034 * k + 1158 ∧
    a (420 * k + 240) = 1754 * k + 1000 ∧
    a (420 * k + 241) = 2034 * k + 1170 := Count.a_closed29 k

/-- The closed form for n ≥ 2 with n - 2 mod 420 in 240 .. 247. -/
theorem a_closed30 (k : ℕ) :
    a (420 * k + 242) = 1894 * k + 1090 ∧
    a (420 * k + 243) = 1894 * k + 1094 ∧
    a (420 * k + 244) = 1894 * k + 1102 ∧
    a (420 * k + 245) = 2034 * k + 1186 ∧
    a (420 * k + 246) = 1754 * k + 1030 ∧
    a (420 * k + 247) = 2034 * k + 1192 ∧
    a (420 * k + 248) = 1894 * k + 1120 ∧
    a (420 * k + 249) = 1894 * k + 1124 := Count.a_closed30 k

/-- The closed form for n ≥ 2 with n - 2 mod 420 in 248 .. 255. -/
theorem a_closed31 (k : ℕ) :
    a (420 * k + 250) = 1894 * k + 1124 ∧
    a (420 * k + 251) = 2034 * k + 1220 ∧
    a (420 * k + 252) = 1754 * k + 1050 ∧
    a (420 * k + 253) = 2034 * k + 1224 ∧
    a (420 * k + 254) = 1894 * k + 1148 ∧
    a (420 * k + 255) = 1894 * k + 1148 ∧
    a (420 * k + 256) = 1894 * k + 1156 ∧
    a (420 * k + 257) = 2034 * k + 1242 := Count.a_closed31 k

/-- The closed form for n ≥ 2 with n - 2 mod 420 in 256 .. 263. -/
theorem a_closed32 (k : ℕ) :
    a (420 * k + 258) = 1754 * k + 1080 ∧
    a (420 * k + 259) = 2034 * k + 1254 ∧
    a (420 * k + 260) = 1894 * k + 1170 ∧
    a (420 * k + 261) = 1894 * k + 1180 ∧
    a (420 * k + 262) = 1894 * k + 1180 ∧
    a (420 * k + 263) = 2034 * k + 1274 ∧
    a (420 * k + 264) = 1754 * k + 1102 ∧
    a (420 * k + 265) = 2034 * k + 1282 := Count.a_closed32 k

/-- The closed form for n ≥ 2 with n - 2 mod 420 in 264 .. 271. -/
theorem a_closed33 (k : ℕ) :
    a (420 * k + 266) = 1894 * k + 1204 ∧
    a (420 * k + 267) = 1894 * k + 1200 ∧
    a (420 * k + 268) = 1894 * k + 1208 ∧
    a (420 * k + 269) = 2034 * k + 1306 ∧
    a (420 * k + 270) = 1754 * k + 1126 ∧
    a (420 * k + 271) = 2034 * k + 1312 ∧
    a (420 * k + 272) = 1894 * k + 1226 ∧
    a (420 * k + 273) = 1894 * k + 1232 := Count.a_closed33 k

/-- The closed form for n ≥ 2 with n - 2 mod 420 in 272 .. 279. -/
theorem a_closed34 (k : ℕ) :
    a (420 * k + 274) = 1894 * k + 1236 ∧
    a (420 * k + 275) = 2034 * k + 1330 ∧
    a (420 * k + 276) = 1754 * k + 1156 ∧
    a (420 * k + 277) = 2034 * k + 1338 ∧
    a (420 * k + 278) = 1894 * k + 1254 ∧
    a (420 * k + 279) = 1894 * k + 1260 ∧
    a (420 * k + 280) = 1894 * k + 1260 ∧
    a (420 * k + 281) = 2034 * k + 1364 := Count.a_closed34 k

/-- The closed form for n ≥ 2 with n - 2 mod 420 in 280 .. 287. -/
theorem a_closed35 (k : ℕ) :
    a (420 * k + 282) = 1754 * k + 1176 ∧
    a (420 * k + 283) = 2034 * k + 1370 ∧
    a (420 * k + 284) = 1894 * k + 1282 ∧
    a (420 * k + 285) = 1894 * k + 1282 ∧
    a (420 * k + 286) = 1894 * k + 1294 ∧
    a (420 * k + 287) = 2034 * k + 1388 ∧
    a (420 * k + 288) = 1754 * k + 1202 ∧
    a (420 * k + 289) = 2034 * k + 1400 := Count.a_closed35 k

/-- The closed form for n ≥ 2 with n - 2 mod 420 in 288 .. 295. -/
theorem a_closed36 (k : ℕ) :
    a (420 * k + 290) = 1894 * k + 1308 ∧
    a (420 * k + 291) = 1894 * k + 1314 ∧
    a (420 * k + 292) = 1894 * k + 1312 ∧
    a (420 * k + 293) = 2034 * k + 1422 ∧
    a (420 * k + 294) = 1754 * k + 1230 ∧
    a (420 * k + 295) = 2034 * k + 1424 ∧
    a (420 * k + 296) = 1894 * k + 1338 ∧
    a (420 * k + 297) = 1894 * k + 1338 := Count.a_closed36 k

/-- The closed form for n ≥ 2 with n - 2 mod 420 in 296 .. 303. -/
theorem a_closed37 (k : ℕ) :
    a (420 * k + 298) = 1894 * k + 1344 ∧
    a (420 * k + 299) = 2034 * k + 1448 ∧
    a (420 * k + 300) = 1754 * k + 1252 ∧
    a (420 * k + 301) = 2034 * k + 1460 ∧
    a (420 * k + 302) = 1894 * k + 1360 ∧
    a (420 * k + 303) = 1894 * k + 1366 ∧
    a (420 * k + 304) = 1894 * k + 1372 ∧
    a (420 * k + 305) = 2034 * k + 1476 := Count.a_closed37 k

/-- The closed form for n ≥ 2 with n - 2 mod 420 in 304 .. 311. -/
theorem a_closed38 (k : ℕ) :
    a (420 * k + 306) = 1754 * k + 1280 ∧
    a (420 * k + 307) = 2034 * k + 1484 ∧
    a (420 * k + 308) = 1894 * k + 1390 ∧
    a (420 * k + 309) = 1894 * k + 1394 ∧
    a (420 * k + 310) = 1894 * k + 1396 ∧
    a (420 * k + 311) = 2034 * k + 1510 ∧
    a (420 * k + 312) = 1754 * k + 1300 ∧
    a (420 * k + 313) = 2034 * k + 1514 := Count.a_closed38 k

/-- The closed form for n ≥ 2 with n - 2 mod 420 in 312 .. 319. -/
theorem a_closed39 (k : ℕ) :
    a (420 * k + 314) = 1894 * k + 1420 ∧
    a (420 * k + 315) = 1894 * k + 1418 ∧
    a (420 * k + 316) = 1894 * k + 1426 ∧
    a (420 * k + 317) = 2034 * k + 1534 ∧
    a (420 * k + 318) = 1754 * k + 1330 ∧
    a (420 * k + 319) = 2034 * k + 1544 ∧
    a (420 * k + 320) = 1894 * k + 1440 ∧
    a (420 * k + 321) = 1894 * k + 1452 := Count.a_closed39 k

/-- The closed form for n ≥ 2 with n - 2 mod 420 in 320 .. 327. -/
theorem a_closed40 (k : ℕ) :
    a (420 * k + 322) = 1894 * k + 1450 ∧
    a (420 * k + 323) = 2034 * k + 1564 ∧
    a (420 * k + 324) = 1754 * k + 1354 ∧
    a (420 * k + 325) = 2034 * k + 1572 ∧
    a (420 * k + 326) = 1894 * k + 1474 ∧
    a (420 * k + 327) = 1894 * k + 1470 ∧
    a (420 * k + 328) = 1894 * k + 1480 ∧
    a (420 * k + 329) = 2034 * k + 1596 := Count.a_closed40 k

/-- The closed form for n ≥ 2 with n - 2 mod 420 in 328 .. 335. -/
theorem a_closed41 (k : ℕ) :
    a (420 * k + 330) = 1754 * k + 1376 ∧
    a (420 * k + 331) = 2034 * k + 1604 ∧
    a (420 * k + 332) = 1894 * k + 1496 ∧
    a (420 * k + 333) = 1894 * k + 1502 ∧
    a (420 * k + 334) = 1894 * k + 1506 ∧
    a (420 * k + 335) = 2034 * k + 1622 ∧
    a (420 * k + 336) = 1754 * k + 1406 ∧
    a (420 * k + 337) = 2034 * k + 1628 := Count.a_closed41 k

/-- The closed form for n ≥ 2 with n - 2 mod 420 in 336 .. 343. -/
theorem a_closed42 (k : ℕ) :
    a (420 * k + 338) = 1894 * k + 1526 ∧
    a (420 * k + 339) = 1894 * k + 1530 ∧
    a (420 * k + 340) = 1894 * k + 1530 ∧
    a (420 * k + 341) = 2034 * k + 1654 ∧
    a (420 * k + 342) = 1754 * k + 1428 ∧
    a (420 * k + 343) = 2034 * k + 1660 ∧
    a (420 * k + 344) = 1894 * k + 1552 ∧
    a (420 * k + 345) = 1894 * k + 1554 := Count.a_closed42 k

/-- The closed form for n ≥ 2 with n - 2 mod 420 in 344 .. 351. -/
theorem a_closed43 (k : ℕ) :
    a (420 * k + 346) = 1894 * k + 1564 ∧
    a (420 * k + 347) = 2034 * k + 1678 ∧
    a (420 * k + 348) = 1754 * k + 1452 ∧
    a (420 * k + 349) = 2034 * k + 1692 ∧
    a (420 * k + 350) = 1894 * k + 1578 ∧
    a (420 * k + 351) = 1894 * k + 1584 ∧
    a (420 * k + 352) = 1894 * k + 1584 ∧
    a (420 * k + 353) = 2034 * k + 1712 := Count.a_closed43 k

/-- The closed form for n ≥ 2 with n - 2 mod 420 in 352 .. 359. -/
theorem a_closed44 (k : ℕ) :
    a (420 * k + 354) = 1754 * k + 1480 ∧
    a (420 * k + 355) = 2034 * k + 1714 ∧
    a (420 * k + 356) = 1894 * k + 1610 ∧
    a (420 * k + 357) = 1894 * k + 1608 ∧
    a (420 * k + 358) = 1894 * k + 1614 ∧
    a (420 * k + 359) = 2034 * k + 1740 ∧
    a (420 * k + 360) = 1754 * k + 1502 ∧
    a (420 * k + 361) = 2034 * k + 1750 := Count.a_closed44 k

/-- The closed form for n ≥ 2 with n - 2 mod 420 in 360 .. 367. -/
theorem a_closed45 (k : ℕ) :
    a (420 * k + 362) = 1894 * k + 1630 ∧
    a (420 * k + 363) = 1894 * k + 1638 ∧
    a (420 * k + 364) = 1894 * k + 1642 ∧
    a (420 * k + 365) = 2034 * k + 1766 ∧
    a (420 * k + 366) = 1754 * k + 1532 ∧
    a (420 * k + 367) = 2034 * k + 1774 ∧
    a (420 * k + 368) = 1894 * k + 1660 ∧
    a (420 * k + 369) = 1894 * k + 1664 := Count.a_closed45 k

/-- The closed form for n ≥ 2 with n - 2 mod 420 in 368 .. 375. -/
theorem a_closed46 (k : ℕ) :
    a (420 * k + 370) = 1894 * k + 1668 ∧
    a (420 * k + 371) = 2034 * k + 1800 ∧
    a (420 * k + 372) = 1754 * k + 1550 ∧
    a (420 * k + 373) = 2034 * k + 1806 ∧
    a (420 * k + 374) = 1894 * k + 1690 ∧
    a (420 * k + 375) = 1894 * k + 1688 ∧
    a (420 * k + 376) = 1894 * k + 1696 ∧
    a (420 * k + 377) = 2034 * k + 1826 := Count.a_closed46 k

/-- The closed form for n ≥ 2 with n - 2 mod 420 in 376 .. 383. -/
theorem a_closed47 (k : ℕ) :
    a (420 * k + 378) = 1754 * k + 1580 ∧
    a (420 * k + 379) = 2034 * k + 1834 ∧
    a (420 * k + 380) = 1894 * k + 1712 ∧
    a (420 * k + 381) = 1894 * k + 1722 ∧
    a (420 * k + 382) = 1894 * k + 1720 ∧
    a (420 * k + 383) = 2034 * k + 1854 ∧
    a (420 * k + 384) = 1754 * k + 1606 ∧
    a (420 * k + 385) = 2034 * k + 1862 := Count.a_closed47 k

/-- The closed form for n ≥ 2 with n - 2 mod 420 in 384 .. 391. -/
theorem a_closed48 (k : ℕ) :
    a (420 * k + 386) = 1894 * k + 1744 ∧
    a (420 * k + 387) = 1894 * k + 1742 ∧
    a (420 * k + 388) = 1894 * k + 1750 ∧
    a (420 * k + 389) = 2034 * k + 1886 ∧
    a (420 * k + 390) = 1754 * k + 1626 ∧
    a (420 * k + 391) = 2034 * k + 1896 ∧
    a (420 * k + 392) = 1894 * k + 1766 ∧
    a (420 * k + 393) = 1894 * k + 1772 := Count.a_closed48 k

/-- The closed form for n ≥ 2 with n - 2 mod 420 in 392 .. 399. -/
theorem a_closed49 (k : ℕ) :
    a (420 * k + 394) = 1894 * k + 1778 ∧
    a (420 * k + 395) = 2034 * k + 1912 ∧
    a (420 * k + 396) = 1754 * k + 1656 ∧
    a (420 * k + 397) = 2034 * k + 1918 ∧
    a (420 * k + 398) = 1894 * k + 1798 ∧
    a (420 * k + 399) = 1894 * k + 1800 ∧
    a (420 * k + 400) = 1894 * k + 1800 ∧
    a (420 * k + 401) = 2034 * k + 1946 := Count.a_closed49 k

/-- The closed form for n ≥ 2 with n - 2 mod 420 in 400 .. 407. -/
theorem a_closed50 (k : ℕ) :
    a (420 * k + 402) = 1754 * k + 1678 ∧
    a (420 * k + 403) = 2034 * k + 1950 ∧
    a (420 * k + 404) = 1894 * k + 1822 ∧
    a (420 * k + 405) = 1894 * k + 1826 ∧
    a (420 * k + 406) = 1894 * k + 1834 ∧
    a (420 * k + 407) = 2034 * k + 1968 ∧
    a (420 * k + 408) = 1754 * k + 1704 ∧
    a (420 * k + 409) = 2034 * k + 1982 := Count.a_closed50 k

/-- The closed form for n ≥ 2 with n - 2 mod 420 in 408 .. 415. -/
theorem a_closed51 (k : ℕ) :
    a (420 * k + 410) = 1894 * k + 1848 ∧
    a (420 * k + 411) = 1894 * k + 1854 ∧
    a (420 * k + 412) = 1894 * k + 1856 ∧
    a (420 * k + 413) = 2034 * k + 2002 ∧
    a (420 * k + 414) = 1754 * k + 1730 ∧
    a (420 * k + 415) = 2034 * k + 2006 ∧
    a (420 * k + 416) = 1894 * k + 1880 ∧
    a (420 * k + 417) = 1894 * k + 1878 := Count.a_closed51 k

/-- The closed form for n ≥ 2 with n - 2 mod 420 in 416 .. 419. -/
theorem a_closed52 (k : ℕ) :
    a (420 * k + 418) = 1894 * k + 1884 ∧
    a (420 * k + 419) = 2034 * k + 2032 ∧
    a (420 * k + 420) = 1754 * k + 1752 ∧
    a (420 * k + 421) = 2034 * k + 2040 := Count.a_closed52 k

open PowerSeries in
/-- main of the statement, word for word. -/
theorem conjecture :
    PowerSeries.mk (fun n => (a n : ℚ)) * ((X - 1) ^ 2 * (X + 1) ^ 2 * (X ^ 2 + 1) * (X ^ 2 - X + 1) * (X ^ 2 + X + 1) ^ 2 * (X ^ 4 + X ^ 3 + X ^ 2 + X + 1) * (X ^ 6 + X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + X + 1)) =
      -2 * X ^ 23 - 3 * X ^ 22 - X ^ 21 + 16 * X ^ 20 + 63 * X ^ 19 + 151 * X ^ 18 + 295 * X ^ 17 + 488 * X ^ 16 + 718 * X ^ 15 + 954 * X ^ 14 + 1158 * X ^ 13 + 1294 * X ^ 12 + 1338 * X ^ 11 + 1276 * X ^ 10 + 1130 * X ^ 9 + 922 * X ^ 8 + 690 * X ^ 7 + 470 * X ^ 6 + 287 * X ^ 5 + 155 * X ^ 4 + 71 * X ^ 3 + 26 * X ^ 2 + 7 * X + 1 ∧
    ∀ n : ℕ, 23 < n → (a n : ℤ) = -3 * a (n - 1) - 6 * a (n - 2) - 9 * a (n - 3) - 11 * a (n - 4) - 11 * a (n - 5) - 8 * a (n - 6) - 2 * a (n - 7) + 6 * a (n - 8) + 14 * a (n - 9) + 20 * a (n - 10) + 22 * a (n - 11) + 20 * a (n - 12) + 14 * a (n - 13) + 6 * a (n - 14) - 2 * a (n - 15) - 8 * a (n - 16) - 11 * a (n - 17) - 11 * a (n - 18) - 9 * a (n - 19) - 6 * a (n - 20) - 3 * a (n - 21) - a (n - 22) :=
  ⟨gf, recur⟩

end OMA.S_oeis_a312508

theorem OMA.solution : type_of% @OMA.S_oeis_a312508.main :=
  OMA.S_oeis_a312508.conjecture
