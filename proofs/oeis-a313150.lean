import OMAStatements.S_oeis_a313150

namespace OMA.S_oeis_a313150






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
  | 0 => 52182973360557788
  | 1 => 37791543832927673
  | 2 => 42934316464375944
  | 3 => 38130481444264328
  | 4 => 52521910971894443
  | 5 => 52523083783174554
  | 6 => 37792716644207784
  | 7 => 42595309848350138
  | 8 => 47738082479798409
  | 9 => 47719317767752089
  | 10 => 42915482747640473
  | 11 => 38111716732218008
  | 12 => 52503146259848123
  | 13 => 47718144956471978
  | 14 => 47397972057181643
  | 15 => 42596482659630249
  | 16 => 52201807077293259
  | 17 => 37811481356254104
  | 18 => 42896718035594153
  | 19 => 47699380244425658
  | _ => 0

/-- The potential t is Ac t * x + Bc t * y + Cc s t at (x, y, s) (packed tables). -/
def Ac (i : Fin 14) : ℤ := tget 19236625083766612 4 8 i.val

def Bc (i : Fin 14) : ℤ := tget 39071062618808902 4 8 i.val

def Cc (s : Fin 20) (i : Fin 14) : ℤ := tget (CcT s.val) 4 8 i.val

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
def R0N (s : Fin 20) : ℕ := tgetN 822632593829137810869754314293 5 s.val

def R0c (s : Fin 20) : ℤ := (R0N s : ℤ)

/-- The pairs (class s, potential t) and the classes whose rule, far, side and near checks are made;
here all of them. -/
def repB (s : Fin 20) (t : Fin 14) : Bool := decide (tgetN 1942668892225729070919461906823518906642406839052139521251812409738904285205208498175 1 (s.val * 14 + t.val) = 1)

def repC (s : Fin 20) : Bool := decide (tgetN 1048575 1 s.val = 1)

/-- The change of the potential j along the edge e. -/
def dl (e : Fin 20 × Fin 20 × ℤ × ℤ) (j : Fin 14) : ℤ := Ac j * e.2.2.1 + Bc j * e.2.2.2 + Cc e.2.1 j - Cc e.1 j

/-- Along an edge e the potential j changes by dl e j. -/
theorem shift (x y : ℤ) (e : Fin 20 × Fin 20 × ℤ × ℤ) (j : Fin 14) :
    pot (x + e.2.2.1, y + e.2.2.2, e.2.1) j = pot (x, y, e.1) j + dl e j := by
  simp only [pot, dl]
  ring

theorem pair_of {a f b : ℤ} (hl : a ≤ f) (hf : f = b) : a ≤ b + 0 := by omega

theorem bound_of {r f b : ℤ} (hr : r < f) (hf : f = b) : r + 1 ≤ b := by omega

theorem not_pair2 {a b : ℤ} (h : ¬ a ≤ b + (-2)) : b ≤ a + 1 := by omega

/-- Three facts pot a_k ≤ pot b_k + t_k and a bound r ≤ pot i0 at (x, y, s), with multipliers
whose x and y parts cancel and whose constants add up to a positive number, cannot hold together. -/
theorem farkas (x y : ℤ) (s : Fin 20) (a1 b1 a2 b2 a3 b3 i0 : Fin 14) (t1 t2 t3 r l1 l2 l3 l0 : ℤ)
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
  ⟨(tget 21995481586786414890014448590323917770243850998369314601490870960589 4 0 (t.val * 4 + k.val)).toNat % 14, Nat.mod_lt _ (by norm_num)⟩

/-- The slot k of t holds another potential. -/
def real (t : Fin 14) (k : Fin 4) : Bool := decide (nb t k ≠ t)

/-- The potential t is a facet: a slot on each side cannot both come within 1 of t beyond R0c. -/
def facetB (t : Fin 14) : Bool := decide (tget 8127 1 0 t.val = 1)

/-- The potential j is neither t nor in a slot of t. -/
def nonadj (t j : Fin 14) : Bool :=
  decide (j ≠ t) && decide (j ≠ nb t 0) && decide (j ≠ nb t 1) && decide (j ≠ nb t 2) && decide (j ≠ nb t 3)

/-- Certificates of the far facts, the same for every class: for maximal potential t and a potential
j that is not a neighbor of t, the fields k1, k2, m1, m2, m0, mj of entry t * 14 + j give the facts
pot k1 ≤ pot t, pot k2 ≤ pot t, R0c s + 1 ≤ pot t and pot t ≤ pot j + 1 with multipliers m1, m2, m0, mj. -/
def fd (t j : Fin 14) (f : ℕ) : ℤ := tget 604366744233595572729060692747385348842044222966357620009950240746487246122203341337454202136472904204946023541779367526527959026936716525164107389628459807783923541981077974479327208960114401060539219922756083768649935918273053408913125522804752942385455830824429515726629842960963080034741854923717309112997219862051764376659774884361456294776502159972844421514992867135038222351656455182976610495937006563170728057112820833833554630641633658441720474470900188451179233228246555800016407370607947475032283324824130324025856655336216660032754473800149172381811952184349540440637306050196964856852685936221728864402979821773692303564967885615673281342037870353678137766433539538757204569662201219361067700968677300912620748827160541385986876838113447380431840709587744880827293661216781064362445670004903833571082063220252523595730653220169225281877078214047010161802230251015480830592079975624859902714598259800184124834879672798783668112265916201762880584907883398120362495190725694588492007410223149769562511340492776507152310992519414286691811288322252125680096077134499021738113449931033245610830734867066061684651736472507206945351255347693201581056784956968165222670090776483465349633748786400247463338065807514798373481906777114244165022449815275147132258157609325992612202681477071017876402531213197076991670960932368514969511269889576051887578551906509301552177276570570182033653296596835262596757807936063128770643256182999609251484914150313809138651274774841668908004345300102621893790885374450098834314872946844782458276143132869884159171815164129854409266466064643942862817228624050664037839957011231737407434352155495983908727452907890468209257651785486077144792325291850548039826264414517931751432232175951598751269385003318736665416188802982703121381320769945146244151710624514534120596825017896274704518270101748053420054499665691191849580195172114763792691581554137706609421951513677952020545799244308829902530787515806965597444304707148009312233863114184952754483001694351909008670218216062109977434926106034760190470067465885147675801637344595249038228849594559351883149576890444464903431672567938453632970642701809307862719513111553832300352676781966796791878583320940030978110602620955693468277335864071078694282872313235673268778673441723666108385536501026693519353024522458819849254884461504003211243179152720024999590053659655001706175512064043832171196681466691133490094684298652737321784667174662090689362520324113222363197153144875380628802868617280 7 64 ((t.val * 14 + j.val) * 6 + f)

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
def farC (s : Fin 20) (t j : Fin 14) : Bool :=
  decide (0 < fd t j 2 * (Cc s (fk1 t j) - Cc s t - 0) + fd t j 3 * (Cc s (fk2 t j) - Cc s t - 0) +
    fd t j 5 * (Cc s t - Cc s j - 1) + fd t j 4 * (R0c s + 1 - Cc s t))

/-- The far certificates of the maximal potential t are valid. -/
def farsOK (t : Fin 14) : Bool :=
  (List.finRange 14).all fun j => !nonadj t j || (farXY t j && (List.finRange 20).all fun s => !repB s t || farC s t j)

/-- Beyond F = R0c s, a potential that is not a neighbor of a maximal potential t has slack at least 2. -/
theorem far (s : Fin 20) (t j : Fin 14) (hxy : farXY t j = true) (hc0 : farC s t j = true) (x y : ℤ)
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
def sd (t : Fin 14) (i f : ℕ) : ℤ := tget 27302482936694811924843156683771297352639317302937978082134473595367980861384476438269379579802348803928969038817593247122788197615264921238797920794337752554294641194716035844506844362837275843694463189173828646230699510747240105417024091769344796711352212802688478374788276546967428544461282329871008805923979635130452109823494625927284343204628938196144908840701370115196408285731803467223464313222660761295253723685437891577924628541240647987065360586101184664561081339630745295095380583828110996318240 6 32 ((t.val * 4 + i) * 5 + f)

def sk (t : Fin 14) (i : ℕ) : Fin 14 := ⟨(sd t i 0).toNat % 14, Nat.mod_lt _ (by norm_num)⟩

def sideXY (t : Fin 14) (kl kr : Fin 4) (i : ℕ) : Bool :=
  decide (0 ≤ sd t i 1 ∧ 0 ≤ sd t i 2 ∧ 0 ≤ sd t i 3 ∧ 0 ≤ sd t i 4 ∧
    sd t i 1 * (Ac (sk t i) - Ac t) + sd t i 2 * (Ac t - Ac (nb t kl)) + sd t i 3 * (Ac t - Ac (nb t kr)) -
      sd t i 4 * Ac t = 0 ∧
    sd t i 1 * (Bc (sk t i) - Bc t) + sd t i 2 * (Bc t - Bc (nb t kl)) + sd t i 3 * (Bc t - Bc (nb t kr)) -
      sd t i 4 * Bc t = 0)

def sideC (s : Fin 20) (t : Fin 14) (kl kr : Fin 4) (i : ℕ) : Bool :=
  decide (0 < sd t i 1 * (Cc s (sk t i) - Cc s t - 0) + sd t i 2 * (Cc s t - Cc s (nb t kl) - 1) +
    sd t i 3 * (Cc s t - Cc s (nb t kr) - 1) + sd t i 4 * (R0c s + 1 - Cc s t))

def sideOK (t : Fin 14) (kl kr : Fin 4) (i : ℕ) : Bool :=
  !(real t kl && real t kr) || (sideXY t kl kr i && (List.finRange 20).all fun s => !repB s t || sideC s t kl kr i)

/-- All side certificates are valid. -/
def sidesOK : Bool :=
  (List.finRange 14).all fun t =>
    !facetB t || (sideOK t 0 2 0 && sideOK t 0 3 1 && sideOK t 1 2 2 && sideOK t 1 3 3)

/-- Beyond F = R0c s, a facet t has no slot on each side within 1 of it. -/
theorem side (s : Fin 20) (t : Fin 14) (kl kr : Fin 4) (i : ℕ) (hxy : sideXY t kl kr i = true)
    (hc0 : sideC s t kl kr i = true) (x y : ℤ) (hL : pot (x, y, s) t ≤ pot (x, y, s) (nb t kl) + 1)
    (hR : pot (x, y, s) t ≤ pot (x, y, s) (nb t kr) + 1) (h : F (x, y, s) = pot (x, y, s) t)
    (hF : R0c s < F (x, y, s)) : False := by
  have q := of_decide_eq_true hxy
  exact farkas x y s (sk t i) t t (nb t kl) t (nb t kr) t 0 1 1 (R0c s + 1) (sd t i 1) (sd t i 2) (sd t i 3)
    (sd t i 4) ⟨q.1, q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2.1, q.2.2.2.2.2, of_decide_eq_true hc0⟩
    (pair_of (le_F _ _) h) hL hR (bound_of hF h)

/-- The edges of E by position p: source and target class, cell offset, and the potential changes dl
(entry p * 14 + j). -/
def srcv (p : ℕ) : ℕ := tgetN 1740163189068604628811107130138990975537852389177635908018629310276614203014347554155204306495895034957732092368747834614384344170496 5 p

def tgtv (p : ℕ) : ℕ := tgetN 1642580996493315561483996550663099287787506797950656592941927427118459935784817731642354787768129050550344311829781002039121972500641 5 p

def tgtF (p : ℕ) : Fin 20 := ⟨tgtv p % 20, Nat.mod_lt _ (by norm_num)⟩

def dxv (p : ℕ) : ℤ := tget 4892797047579506554403161933733361112783275833320707042360307222072149501605042761002212362181712596797319 4 8 p

def dyv (p : ℕ) : ℤ := tget 4892797047445485891436417908125112045902279516781863970501183356578834136508656993128579239396871268501624 4 8 p

/-- dlv p j + 8, as a natural number (the rule checks compare naturals). -/
def dlvN (p : ℕ) (j : Fin 14) : ℕ := tgetN 13958560040408419878264086592488935225552605876730077780880251406960468642047891590834561518328567338523667527823292018352654174321476997507680478243189219737261211113673229677887926685307214929015199491199304106054104861186099090887669718534141716047045486993481830442220837024388807714289919614850295971699773298764946241208700677534726573342050020060784343710559865452241167114402650332702324333837701609804499760856962079517540303801735388198967678918990019102128799644087504110467841260386844537827318209093369213996691554073752425102115402059440777871221653362150802642296006045036268862147327694943409505481270060805333306059537616654789748211311389454722520476876481323461656597048519285794611213646566318436542331582817952791614915204807095598379165381068329078892886549200766817198598279155391125213103038971190006052659719564253570965897686436872818963045451931265060202059759507334410217428199919446453261754191117402714678626432977521183848203458789521638140640949295003690963021780389350986288199358671213527103614777625715843661679217996822894372760067086834217188017167492808298881918029819424694784824988571454227874863774740741785848209045021019251856450899064703353768935363014569409430975045919979066469729424963225932425350871921061377070679864097894943291217192376286882139780213521363858175368043015808722572254645761970446525852525843771910309652831494520039766064629427271284090877186098303467985721594226522896382693672613309850886199129883953917022443112601 4 (p * 14 + j.val)

def dlv (p : ℕ) (j : Fin 14) : ℤ := (dlvN p j : ℤ) - 8

/-- The edge tables agree with the edges of a list l from position p on, every edge moves, and every
potential changes by at most one along every edge. -/
def dlOKl : List (Fin 20 × Fin 20 × ℤ × ℤ) → ℕ → Bool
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
def ruleT : ℕ := 366079789469517344874523536469846073064190860579086378780726188414331774472823425634989727774496572692306803491046843213400619143782993299122339529292881748090424508302134738147603814344941206214564167370058863580221799711944131460327731463642150924015160142252273077781075475030691049331355406324525928772190124676480464193401942146472869529247380813566462533659483684426980653693746435671111521210188849399722709978293218640089071889839266955988406440757273408422658958719331690375965364307139375771307180516507465747043569750840290242989144088118155892374214838165191749574898071698574214383436860191987528831893422516339534814631082547189633889304005768415868974317635477062953278325715405599551681490622050266533417343066740565896548536043103664659861920456791437349594096864080727713974367577779566463423351327050515530980180614889287341119904213253798075196111473734326980388432414781948731245690322183665702127487298449652017537641142609123153250020409359324794351349608275975083488866593189876217590021821414693935035253373629463085202993451997130134686662566346972244413700688796844631756408055264767780326702728632066471130031348143254043584759184230497147303289130916668092115220952752378767271445074914383231220007668434019159897629587836890034950144658710979820177348250683108052424860787477900985171845872221135677873222634667169590088275235164523324014880616518485103527575813347216858284659267998503023384623563929138214651086923835410116430694646540797041906420859486714817584593495065683190972414562056732568769159863419501979652946354520930257807092981024801860370263176070705330666174284340537789784366327004750805193367829410915809814815356085994014030917552635196126525353680771091713223883104770658909875614281988533976843545086466224677851491814943742535782230405428573304548960786292314691302691184269885928742489428869554503183170128921186779543153126364906201340378267555985061059153342993879658471693932152476555723096912697811897921762110772851275285664973202629486557013595700826510281424837396382895857199258703468106810758312398036114201650551346682385634920295318140602463098304936818065189011550237888158779165171839074130669906179251853974136543975738010762388042729883867953672826462391377047737224338154563527663188763947746668428301043243891338888045080506552906386981285536539080455557454817962183689482968476851060928036662616464511168720900232788232042077640828041473614441789729622733942012755397051851132974684793871851652799557517077100466970355043631771512160448019618282680295655044715538929476172067200032222991251102372709880949904726681291506764798264411087277102170757507268664985837405620613341534407823858808705390863246922021159120526581222384801143001932896946625554354931465016542766017775985400254767359203054537031650170780656540445741484120917587904859532501175190139707144824685503248856238073919612794873797614848568136299238556152579737747906149464635940068030924482784512159653796513226218102484045164729842452739464004261454169905926329345475516067056443834468584576436744860968307635971775440775970129220704761581370464714687805023570207531596491717734517059079189068989999278951469363337196043944586332266142664025209243812384502732939797248716826605730521520552429917146839274997212224073844868321326303217959321990492016977459095867777476379677339519687859316533022421164806558167170369396340636187117943104180546548099508957667956922797560483241855311529355585751301188652777367513540008480047029638996977807723669916145268341891682602096804050511692848988320437779518330244752213350242318441457604113570307290035326102966381170420100074296276247700060434700208543141039803304158580803737407329146968649212137367621854018803367181946828429176937712164718002113065345748989516369354926653690588237716488917008406672812444300523377704692666377968792744136384483411886802164844551497135197861722346256933101711138902175317995213075137809503857901947995025409119142742428169928301782427102361125385004503269394245212246647587764448783566486703901792377426937302648399781012695715040728337696746158458651069865577107448834234649574873738624163386594636162793533411125942466774044061608351326854620466738950047651729095925727258537004515801959949310807812914317538204808255717356933376212002653985180993379069455155997284210172116452231
def ruleV : ℕ := 25667260311635771764207161064189645347354761319226960128485622303711538567950657294529326603716726814240497078081448083464999350559434876681250171618418679749838422037326456774464171092189284338396019231543460239643119337002556737473560941724997114346941282102595819382565856715896774379327042498902321509624994223141325444230745558846174140805266834332874388512875348402523866030978058098387633102539796426559988276849178543460999618684916239501700833517899376194132028636716448119658652443271993077805213941213703475253865638762455089170358694805864487655569789133481218566978812947945716994333712508793506097705419786038635440923915312277656703756598446130261681306204640215483713681484449206801280377981053309511962894771222621882294964386876210085629323583533324940083568219932801110099147441398278789926545038245888

def rword (s : Fin 20) (t : Fin 14) (c0 c1 c2 c3 : ℕ) : ℕ :=
  tgetN ruleV 29 (tgetN ruleT 7 (Nat.add (Nat.mul s.val 102) (Nat.add (tgetN 231854679518488000605246981504 7 t.val) (tgetN 887482660822010038931184365948243659323719250007236309295543172533389115412604713181538861908400982306310435074229363721778482553945471373336131128929380158792344383037186510557315904883962134565516798327229364540988726912150035914948476667618624922089894230345574753612699088278998792128901522729598609476254293304677368724877412032220567127587889300749562741803538449648879530909358010627944090315038799774404559816072215265094433802196325812365172331077859815803169849569093667888955119270042845510227709240630798462467217942347225582853006308953736930530061792081139374110880907285120354784017783753411209402779008282211197878177983685148447770619379892587261876816254854830493398085250651423498884930614886378061359026160268529427850505637527176688718695420472990469855854175828138581365424952968675030671604914376016654925112621957908998869661937008044068973940561887941570728349164306865764485654660831529668092799806652103250117822915432940230957268074992854252635577898346493200445181341207784037427456124255670999172574366038413040954084536090118059620990130097115286987339309834380566882398848633911012313487110482017202277402462267180083798195168678095877720973226766427188077057889226471721884866222457205850144441453939609577091970458043805146131488674013473287779317671287324672 4
    (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul t.val 81) c0) (Nat.mul 3 c1)) (Nat.mul 9 c2)) (Nat.mul 27 c3))))))

/-- The field of B bits from bit o of the word w. -/
def fld (w o B : ℕ) : ℕ := Nat.mod (Nat.shiftRight w o) (Nat.pow 2 B)

def rk (s : Fin 20) (t : Fin 14) (c0 c1 c2 c3 : ℕ) : ℕ := fld (rword s t c0 c1 c2 c3) 0 2

def re (s : Fin 20) (t : Fin 14) (c0 c1 c2 c3 : ℕ) : ℕ := fld (rword s t c0 c1 c2 c3) 2 7

def rsl (s : Fin 20) (t : Fin 14) (c0 c1 c2 c3 : ℕ) (i : ℕ) : Fin 4 :=
  ⟨fld (rword s t c0 c1 c2 c3) (Nat.add 9 (Nat.mul 2 i)) 2 % 4, Nat.mod_lt _ (by norm_num)⟩

def rm (s : Fin 20) (t : Fin 14) (c0 c1 c2 c3 : ℕ) (i : ℕ) : ℤ := Int.subNatNat (fld (rword s t c0 c1 c2 c3) (Nat.add 15 (Nat.mul 4 i)) 4) 8

def rl0 (s : Fin 20) (t : Fin 14) (c0 c1 c2 c3 : ℕ) : ℤ := Int.ofNat (fld (rword s t c0 c1 c2 c3) 27 2)

/-- The class of slot k in the pattern (c0, c1, c2, c3). -/
def cv (c0 c1 c2 c3 : ℕ) (k : Fin 4) : ℕ := if k.val = 0 then c0 else if k.val = 1 then c1 else if k.val = 2 then c2 else c3

/-- The slack of the slot k below t in x and y, and its constant: pot t - pot (nb t k) at (x, y, s)
is dA t k * x + dB t k * y + dC s t k. -/
def dA (t : Fin 14) (k : Fin 4) : ℤ := Ac t - Ac (nb t k)

def dB (t : Fin 14) (k : Fin 4) : ℤ := Bc t - Bc (nb t k)

def dC (s : Fin 20) (t : Fin 14) (k : Fin 4) : ℤ := Cc s t - Cc s (nb t k)

/-- Kind 0: the edge at position re descends from class s for this pattern. -/
def ok0 (s : Fin 20) (t : Fin 14) (c0 c1 c2 c3 : ℕ) : Bool :=
  Nat.blt (re s t c0 c1 c2 c3) 88 && Nat.beq (srcv (re s t c0 c1 c2 c3)) s.val && Nat.ble (Nat.add (dlvN (re s t c0 c1 c2 c3) t) 1) 8 &&
    Nat.ble (Nat.add (dlvN (re s t c0 c1 c2 c3) (nb t 0)) 1) (Nat.add c0 8) &&
    Nat.ble (Nat.add (dlvN (re s t c0 c1 c2 c3) (nb t 1)) 1) (Nat.add c1 8) &&
    Nat.ble (Nat.add (dlvN (re s t c0 c1 c2 c3) (nb t 2)) 1) (Nat.add c2 8) &&
    Nat.ble (Nat.add (dlvN (re s t c0 c1 c2 c3) (nb t 3)) 1) (Nat.add c3 8)

/-- Kind 1: the Farkas certificate over the slot facts and the bound is valid. -/
def ok1 (s : Fin 20) (t : Fin 14) (c0 c1 c2 c3 : ℕ) : Bool :=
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
def ok2 (s : Fin 20) (t : Fin 14) (c0 c1 c2 c3 : ℕ) : Bool :=
  decide (cv c0 c1 c2 c3 (rsl s t c0 c1 c2 c3 0) ≤ 1 ∧ rl0 s t c0 c1 c2 c3 ∣ dA t (rsl s t c0 c1 c2 c3 0) ∧ rl0 s t c0 c1 c2 c3 ∣ dB t (rsl s t c0 c1 c2 c3 0) ∧
    ¬ rl0 s t c0 c1 c2 c3 ∣ (cv c0 c1 c2 c3 (rsl s t c0 c1 c2 c3 0) : ℤ) - dC s t (rsl s t c0 c1 c2 c3 0))

def ruleOK (s : Fin 20) (t : Fin 14) (c0 c1 c2 c3 : ℕ) : Bool :=
  if rk s t c0 c1 c2 c3 = 0 then ok0 s t c0 c1 c2 c3 else if rk s t c0 c1 c2 c3 = 1 then ok1 s t c0 c1 c2 c3 else if rk s t c0 c1 c2 c3 = 2 then ok2 s t c0 c1 c2 c3 else false

/-- Every pattern of slack classes that can occur at the maximal potential t has a valid rule. -/
def rulesOK (t : Fin 14) : Bool :=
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

theorem far_ok (s : Fin 20) (t j : Fin 14) (hrep : repB s t = true) (hjt : j ≠ t) (hjn : ∀ k, j ≠ nb t k) :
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

theorem side_ok (s : Fin 20) (t : Fin 14) (kl kr : Fin 4) (i : ℕ) (hrep : repB s t = true) (hsp : facetB t = true)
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

theorem rule_ok (s : Fin 20) (t : Fin 14) (c0 c1 c2 c3 : ℕ) (hrep : repB s t = true) (h0 : c0 < 3) (h1 : c1 < 3) (h2 : c2 < 3) (h3 : c3 < 3)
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

theorem E_len : E.length = 88 := by
  decide +kernel

/-- The edge at position p of E, read from the tables. -/
theorem edge_of (p : ℕ) (hp : p < 88) : ∃ e ∈ E, e.1.val = srcv p ∧ e.2.1.val = tgtv p ∧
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
theorem farkas_slot (x y : ℤ) (s : Fin 20) (t : Fin 14) (k1 k2 k3 : Fin 4) (c1 c2 c3 m1 m2 m3 l0 : ℤ)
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
theorem far_step (s : Fin 20) (t : Fin 14) (x y : ℤ) (h : F (x, y, s) = pot (x, y, s) t)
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
theorem farkas_ub (x y : ℤ) (s : Fin 20) (a1 a2 a3 : Fin 14) (t l1 l2 l3 px py q lq : ℤ)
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
def BXn (s : Fin 20) : ℕ := tgetN 838986578731129061 3 s.val

def BYn (s : Fin 20) : ℕ := tgetN 512158249386096284 3 s.val

theorem nb_c0 : ∀ s : Fin 20, 0 < 1 * (Cc s 13 - (R0c s)) + 0 * (Cc s 0 - (R0c s)) + 0 * (Cc s 0 - (R0c s)) + 4 * ((BXn s : ℤ) + 1) := by
  decide +kernel

theorem sb_c0 : ∀ s : Fin 20, 0 < 1 * (Cc s 13 - (4)) + 0 * (Cc s 0 - (4)) + 0 * (Cc s 0 - (4)) + 4 * (2) := by
  decide +kernel

theorem nb_c1 : ∀ s : Fin 20, 0 < 1 * (Cc s 6 - (R0c s)) + 0 * (Cc s 0 - (R0c s)) + 0 * (Cc s 0 - (R0c s)) + 4 * ((BXn s : ℤ) + 1) := by
  decide +kernel

theorem sb_c1 : ∀ s : Fin 20, 0 < 1 * (Cc s 6 - (4)) + 0 * (Cc s 0 - (4)) + 0 * (Cc s 0 - (4)) + 4 * (2) := by
  decide +kernel

theorem nb_c2 : ∀ s : Fin 20, 0 < 4 * (Cc s 2 - (R0c s)) + 1 * (Cc s 5 - (R0c s)) + 0 * (Cc s 0 - (R0c s)) + 26 * ((BYn s : ℤ) + 1) := by
  decide +kernel

theorem sb_c2 : ∀ s : Fin 20, 0 < 4 * (Cc s 4 - (4)) + 3 * (Cc s 13 - (4)) + 0 * (Cc s 0 - (4)) + 16 * (2) := by
  decide +kernel

theorem nb_c3 : ∀ s : Fin 20, 0 < 1 * (Cc s 9 - (R0c s)) + 1 * (Cc s 10 - (R0c s)) + 0 * (Cc s 0 - (R0c s)) + 12 * ((BYn s : ℤ) + 1) := by
  decide +kernel

theorem sb_c3 : ∀ s : Fin 20, 0 < 4 * (Cc s 9 - (4)) + 1 * (Cc s 13 - (4)) + 0 * (Cc s 0 - (4)) + 24 * (2) := by
  decide +kernel

theorem nn_c : ∀ s : Fin 20, 0 < 4 * (Cc s 6 - (-1)) + 4 * (Cc s 13 - (-1)) + 0 * (Cc s 0 - (-1)) + 0 * (0) := by
  decide +kernel

/-- Every vertex of class s with F at most R0c s lies in the near box of class s. -/
theorem near_box (x y : ℤ) (s : Fin 20) (hF : F (x, y, s) ≤ R0c s) :
    -(BXn s : ℤ) ≤ x ∧ x ≤ BXn s ∧ -(BYn s : ℤ) ≤ y ∧ y ≤ BYn s := by
  have u := fun k => (le_F (x, y, s) k).trans hF
  refine ⟨?_, ?_, ?_, ?_⟩ <;> by_contra hc
  · exact farkas_ub x y s 13 0 0 (R0c s) 1 0 0 (1) (0) ((BXn s : ℤ) + 1) 4 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, nb_c0 s⟩ (u _) (u _) (u _) (by omega)
  · exact farkas_ub x y s 6 0 0 (R0c s) 1 0 0 (-1) (0) ((BXn s : ℤ) + 1) 4 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, nb_c1 s⟩ (u _) (u _) (u _) (by omega)
  · exact farkas_ub x y s 2 5 0 (R0c s) 4 1 0 (0) (1) ((BYn s : ℤ) + 1) 26 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, nb_c2 s⟩ (u _) (u _) (u _) (by omega)
  · exact farkas_ub x y s 9 10 0 (R0c s) 1 1 0 (0) (-1) ((BYn s : ℤ) + 1) 12 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, nb_c3 s⟩ (u _) (u _) (u _) (by omega)

/-- Every vertex with F at most 4 lies in the cells |x| ≤ 1, |y| ≤ 1. -/
theorem small_box (x y : ℤ) (s : Fin 20) (hF : F (x, y, s) ≤ 4) :
    -1 ≤ x ∧ x ≤ 1 ∧ -1 ≤ y ∧ y ≤ 1 := by
  have u := fun k => (le_F (x, y, s) k).trans hF
  refine ⟨?_, ?_, ?_, ?_⟩ <;> by_contra hc
  · exact farkas_ub x y s 13 0 0 (4) 1 0 0 (1) (0) (2) 4 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, sb_c0 s⟩ (u _) (u _) (u _) (by omega)
  · exact farkas_ub x y s 6 0 0 (4) 1 0 0 (-1) (0) (2) 4 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, sb_c1 s⟩ (u _) (u _) (u _) (by omega)
  · exact farkas_ub x y s 4 13 0 (4) 4 3 0 (0) (1) (2) 16 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, sb_c2 s⟩ (u _) (u _) (u _) (by omega)
  · exact farkas_ub x y s 9 13 0 (4) 4 1 0 (0) (-1) (2) 24 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, sb_c3 s⟩ (u _) (u _) (u _) (by omega)

theorem F_nonneg (v : V) : 0 ≤ F v := by
  obtain ⟨x, y, s⟩ := v
  by_contra hc
  have u := fun k => (le_F (x, y, s) k).trans (show F (x, y, s) ≤ -1 by omega)
  exact farkas_ub x y s 6 13 0 (-1) 4 4 0 (0) (0) (0) 0 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, nn_c s⟩ (u _) (u _) (u _) (by norm_num)

/-- The vertices near v0 where the graph distance is not the largest potential, with the distance. -/
def O : List (V × ℤ) :=
  [((0, 0, 2), 0),
    ((0, 0, 8), 1),
    ((0, 0, 9), 1),
    ((0, 0, 5), 2)]

/-- The cells (x, y) of the vertices of O. -/
def obox (x y : ℤ) : Bool := decide (0 ≤ x ∧ x ≤ 0 ∧ 0 ≤ y ∧ y ≤ 0)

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

theorem Ook_all (k : Fin 4) : Ook k = true := by
  fin_cases k
  exacts [Ook0_dec.down, Ook1_dec.down, Ook2_dec.down, Ook3_dec.down]

theorem O_len : O.length = 4 := by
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
def apN (i : Fin 14) : ℕ := tgetN 194130432 3 i.val

def amN (i : Fin 14) : ℕ := tgetN 2500744708188 3 i.val

def bpN (i : Fin 14) : ℕ := tgetN 179117752320 3 i.val

def bmN (i : Fin 14) : ℕ := tgetN 85410 3 i.val

def kpN (s : Fin 20) (i : Fin 14) : ℕ := tgetN 18674423557701376446784784229867762983642165886263950925677137922769500067536809440501608705457781148366653217574067242837259513867227491399976988208008654431266273796998609887634461264153005946857149863504162996327891859451137422545337503446384892436255959121711804005919015338679554140201426826091433170791999544798969719712682853373027649171465867571327792688251607877762385105311063784414441977542501415654755913546511860040379052795726940150975179661631558456202945238625771584555773043095107759126816 6 (Nat.add (Nat.mul s.val 14) i.val)

def kmN (s : Fin 20) (i : Fin 14) : ℕ := tgetN 49383199338378907212142616591329262785778722368971170505505542081285721919102058032803903106373322332156564509669157241457597636166569102648330953763834246550733129306081452422464171973160031821837143581747894226631228036410882025045043609755769312744976277721247820662220646512245613271889982226550333654928514067734601374489043342740804717213197059643940572838618667964288283420025944195241509524125850089108974020740925565942161062583180547713137252316747043103469008705691024680175377504551305216 6 (Nat.add (Nat.mul s.val 14) i.val)

def pqOK : Bool :=
  (List.finRange 14).all fun i => decide ((apN i : ℤ) - amN i = Ac i ∧ (bpN i : ℤ) - bmN i = Bc i) &&
    (List.finRange 20).all fun s => decide ((kpN s i : ℤ) - kmN s i = Cc s i - Ac i * BXn s - Bc i * BYn s)

def pq_ok_dec : PLift (pqOK = true) := ⟨by
  decide +kernel⟩

theorem pq_ok : pqOK = true := pq_ok_dec.down

def potP (s : Fin 20) (a b : ℕ) (i : Fin 14) : ℕ :=
  Nat.add (Nat.add (Nat.mul (apN i) a) (Nat.mul (bpN i) b)) (kpN s i)

def potQ (s : Fin 20) (a b : ℕ) (i : Fin 14) : ℕ :=
  Nat.add (Nat.add (Nat.mul (amN i) a) (Nat.mul (bmN i) b)) (kmN s i)

theorem potPQ_val (s : Fin 20) (a b : ℕ) (i : Fin 14) :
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
  pmax (pmax (pmax (pmax (pmax (pmax (pmax (pmax (pmax (pmax (pmax (pmax (pmax ((potP s a b 0, potQ s a b 0)) (potP s a b 1, potQ s a b 1)) (potP s a b 2, potQ s a b 2)) (potP s a b 3, potQ s a b 3)) (potP s a b 4, potQ s a b 4)) (potP s a b 5, potQ s a b 5)) (potP s a b 6, potQ s a b 6)) (potP s a b 7, potQ s a b 7)) (potP s a b 8, potQ s a b 8)) (potP s a b 9, potQ s a b 9)) (potP s a b 10, potQ s a b 10)) (potP s a b 11, potQ s a b 11)) (potP s a b 12, potQ s a b 12)) (potP s a b 13, potQ s a b 13)

def FPn (s : Fin 20) (a b p : ℕ) : ℕ × ℕ :=
  pmax (pmax (pmax (pmax (pmax (pmax (pmax (pmax (pmax (pmax (pmax (pmax (pmax ((Nat.add (potP s a b 0) (dlvN p 0), Nat.add (potQ s a b 0) 8)) (Nat.add (potP s a b 1) (dlvN p 1), Nat.add (potQ s a b 1) 8)) (Nat.add (potP s a b 2) (dlvN p 2), Nat.add (potQ s a b 2) 8)) (Nat.add (potP s a b 3) (dlvN p 3), Nat.add (potQ s a b 3) 8)) (Nat.add (potP s a b 4) (dlvN p 4), Nat.add (potQ s a b 4) 8)) (Nat.add (potP s a b 5) (dlvN p 5), Nat.add (potQ s a b 5) 8)) (Nat.add (potP s a b 6) (dlvN p 6), Nat.add (potQ s a b 6) 8)) (Nat.add (potP s a b 7) (dlvN p 7), Nat.add (potQ s a b 7) 8)) (Nat.add (potP s a b 8) (dlvN p 8), Nat.add (potQ s a b 8) 8)) (Nat.add (potP s a b 9) (dlvN p 9), Nat.add (potQ s a b 9) 8)) (Nat.add (potP s a b 10) (dlvN p 10), Nat.add (potQ s a b 10) 8)) (Nat.add (potP s a b 11) (dlvN p 11), Nat.add (potQ s a b 11) 8)) (Nat.add (potP s a b 12) (dlvN p 12), Nat.add (potQ s a b 12) 8)) (Nat.add (potP s a b 13) (dlvN p 13), Nat.add (potQ s a b 13) 8)

theorem FP_val (s : Fin 20) (a b : ℕ) :
    ((FP s a b).1 : ℤ) - (FP s a b).2 = F ((a : ℤ) - BXn s, (b : ℤ) - BYn s, s) := by
  simp only [FP, F, pmax_val, potPQ_val]

theorem FPn_val (s : Fin 20) (a b p : ℕ) (hp : p < 88) (hs : srcv p = s.val) :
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

theorem fvNn_eq (s : Fin 20) (a b p : ℕ) (hp : p < 88) (hs : srcv p = s.val) :
    fvNn s a b p = fv ((a : ℤ) - BXn s + dxv p, (b : ℤ) - BYn s + dyv p, tgtF p) := by
  unfold fvNn
  split_ifs with h
  · rfl
  · rw [fv_out _ _ _ h, ← FPn_val s a b p hp hs, Int.subNatNat_eq_coe]

/-- For each class s and each cell of its near box with F at most R0c s, other than v0, the position
in E of an edge along which fv decreases. -/
def nearT (s : ℕ) : ℕ :=
  match s with
  | 0 => 3773962424823257552068957729943558797989125165177093465531297094185603372421642267065458583953252874086697714423871448990634547864940257868723222073090259475169955282944
  | 1 => 18953796737157120044681620412322288452647762235741800111041404788851138656436762439442663729618721108177832434185453984158842880
  | 2 => 34780437588980922438369015355407425971691167702000299254312400559670272
  | 3 => 296153074026718428195205072603381550614857409821315012478370886187458339736098920356614447555866221825030241682594709289041920
  | 4 => 1771225896765135614983693193548279754678848754349253118441660492607619327047120867477376284164518972063380637527126020215160177129524111550461826370087361183744
  | 5 => 18155219422140932783356652846489299791723693055215699812156090021416028158766970360106714988636214308235068288793965283549034803241503924064469657208360009728
  | 6 => 3858349013715970402292247093901377288393245912622631593390206441599523353487519590900353497058442122770182442913875870345820788359745371366994154549217015874890550579755711463050190666218811258713407488
  | 7 => 10482105363169588996470169340281559987937372768729008668878592342232906818553121592928085639433938740675598375340712700738147450880
  | 8 => 92786194079027530218181505994297034559347992752506783522412236975679786024835131868361592403161341696474176443528518756496588800
  | 9 => 14662947061957479466779369721358402894493564928477521792008258508869708030266437557959934823462532204839314499385797907049404268544
  | 10 => 125533867417327961877368307265183709928921909071885787080948415218724337741804797049884187253210496527291636398368265200977575936
  | 11 => 1036535759095361469778648508532894322078885614208738053659382337116365499850195429999959210054994089464726727810639705774489600
  | 12 => 5977887401583681295943700309819953829517178484074000240178204185907407731153956113998371882944769855186870301902359958379951793125412532785561690118829702643712
  | 13 => 201726537979812721019029702267265351453653483260114516740858480973250560
  | 14 => 69440871788194037602406467246605355935842735640936685054869788829720617402100398747359664748934201344
  | 15 => 1342990762755759573175981427396203762980774701965559493768964000548990722460097279655329982718935850200340568585852256282351456344276726137573398589205652252546410979496419168691399066278842676315357708288
  | 16 => 24801203171380097822831742562792022011933934673368458265647078586034809341640365843721010428620627078927530199293740093854235754496
  | 17 => 48399238777133666781184572240310259823127304524199659544114823428220815211799466855261353945780276512798400804028416
  | 18 => 8444903532852613763517131471384141119891321017250135056563774390024770299584603276516222841954460269095059083444790691528448836090364326634351245536147896786172081483262565921119953991309279647583141502980225123410132011905491116364922880
  | 19 => 72643503364445509313980239606892949803966645281674680468097069553527684613963948213929370864160184443842115275908481853077553188493211507492146232585107800064
  | _ => 0

def nearE (s : Fin 20) (a b : ℕ) : ℕ := tgetN (nearT s.val) 7 (a * (2 * BYn s + 1) + b)

/-- The near check of class s. -/
def nearOK (s : Fin 20) : Bool :=
  !repC s || (List.range (2 * BXn s + 1)).all fun a => (List.range (2 * BYn s + 1)).all fun b =>
    Nat.blt (Nat.add (R0N s) (FP s a b).2) (FP s a b).1 ||
      (Nat.beq a (BXn s) && Nat.beq b (BYn s) && Nat.beq s.val 2) ||
      (Nat.blt (nearE s a b) 88 && Nat.beq (srcv (nearE s a b)) s.val &&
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
    have hs0 : s = 2 := Fin.ext h4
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
def smallT (s : Fin 20) (n : ℕ) : ℕ := tgetN 366813851039661528841535203289867321164097979472 2 (Nat.add (Nat.mul s.val 4) n)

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
theorem small_vals : (List.range 4).map a = [1, 4, 9, 14] := by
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
from below, and for n ≥ 13 the other facets lie below by Farkas certificates (`certG_ok`,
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
def AW (i : ℕ) : ℕ := tgetN 19236625083766612 4 i

def BW (i : ℕ) : ℕ := tgetN 39071062618808902 4 i

def CW (s i : ℕ) : ℕ := tgetN (CcT s) 4 i

theorem A_W (i : Fin 14) : Ac i = (AW i.val : ℤ) - 8 := by rw [Ac, tget, Int.subNatNat_eq_coe]; rfl

theorem B_W (i : Fin 14) : Bc i = (BW i.val : ℤ) - 8 := by rw [Bc, tget, Int.subNatNat_eq_coe]; rfl

theorem C_W (s : Fin 20) (i : Fin 14) : Cc s i = (CW s.val i.val : ℤ) - 8 := by rw [Cc, tget, Int.subNatNat_eq_coe]; rfl

def gcV (k : ℕ) : ℕ := ctabN 2346282193482 3 k

def gcN (k : ℕ) : ℤ := (gcV k : ℤ)

def gc (i : Fin 14) : ℤ := gcN i.val

def ApV (k : ℕ) : ℕ := ctabN 1171027847297 3 k

def ApN (k : ℕ) : ℤ := (ApV k : ℤ) - 3

def Ap (i : Fin 14) : ℤ := ApN i.val

def BpV (k : ℕ) : ℕ := ctabN 29181908169654309 4 k

def BpN (k : ℕ) : ℤ := (BpV k : ℤ) - 6

def Bp (i : Fin 14) : ℤ := BpN i.val

def alV (k : ℕ) : ℕ := ctabN 25715849 2 k

def alN (k : ℕ) : ℤ := (alV k : ℤ) - 1

def al (i : Fin 14) : ℤ := alN i.val

def beV (k : ℕ) : ℕ := ctabN 110530640 2 k

def beN (k : ℕ) : ℤ := (beV k : ℤ) - 1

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
def par (s : Fin 20) (i : Fin 14) (c u : ℤ) : V :=
  (al i * c + Bp i * u, be i * c - Ap i * u, s)

theorem pot_par (s : Fin 20) (i j : Fin 14) (c u : ℤ) :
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

theorem par_inj (s : Fin 20) (i : Fin 14) (c : ℤ) : Function.Injective (par s i c) := by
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

def cf1V (k : ℕ) : ℕ := ctabN 218565816714446558123577233751453857215443824207968991389336331692936760428553487810555755303354945126237287802927072364748939903078705322084455483951900859584478168193233727762164332910672697754582036218188637107579256644666445004800 4 k

def cf2V (k : ℕ) : ℕ := ctabN 2294816334962557117030045748934086130573826673012014986221844595761736210972458114837448716515033235429857640535476666339145865863719940595971869389004977314168741445717954041198803700796198983233291011312715064461868311239424 4 k

def cf3V (k : ℕ) : ℕ := ctabN 9043573114421608860561545862194458547381155956595655647599911270888659133957782888738420566535483263292046696487489875527911513613855323707708905240633837915637542890370947904 3 k

def cf0V (k : ℕ) : ℕ := ctabN 30026266407689920278006080655083631676053440014671899067645576557566392149434527626465636008804512820675052291771818211152362052070483782531690992545354640180111795074022263015855644022915783339968881602989961744652509455258113945856 4 k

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
def certC (s : Fin 20) (i j : Fin 14) : Prop :=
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

def certCK2 : PLift (allI 14 6 certS = true) :=
  ⟨by decide +kernel⟩

theorem cert_ok (s : ℕ) (hs : s < 20) : certS s = true := by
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
theorem certC_ok (s : Fin 20) (i j : Fin 14) (e1 : j ≠ i - 1) (e2 : j ≠ i) (e3 : j ≠ i + 1) :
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
def lev (s : Fin 20) (i : Fin 14) (n : ℤ) : ℤ := (n - Cc s i) / gc i

theorem lev_mul (s : Fin 20) (i : Fin 14) (n : ℤ) (hd : (n - Cc s i) % gc i = 0) :
    gc i * lev s i n = n - Cc s i :=
  Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hd)

/-- The bound R in Dm i j * u ≤ R that says pot_j ≤ n - [j < i] on the piece (s, i). -/
def Rb (s : Fin 20) (i j : Fin 14) (n : ℤ) : ℤ :=
  n - (if j < i then 1 else 0) - ka i j * lev s i n - Cc s j

def hi (s : Fin 20) (i : Fin 14) (n : ℤ) : ℤ := Rb s i (i - 1) n / Dm i (i - 1)

def lo (s : Fin 20) (i : Fin 14) (n : ℤ) : ℤ := -(Rb s i (i + 1) n / (-Dm i (i + 1)))

theorem pot_le_iff (s : Fin 20) (i j : Fin 14) (n u : ℤ) :
    pot (par s i (lev s i n) u) j ≤ n - (if j < i then 1 else 0) ↔ Dm i j * u ≤ Rb s i j n := by
  rw [pot_par, Rb]
  constructor <;> intro h <;> linarith

theorem le_hi_iff (s : Fin 20) (i : Fin 14) (n u : ℤ) :
    u ≤ hi s i n ↔ Dm i (i - 1) * u ≤ Rb s i (i - 1) n := by
  rw [hi, Int.le_ediv_iff_mul_le (orient i).1, mul_comm]

theorem lo_le_iff (s : Fin 20) (i : Fin 14) (n u : ℤ) :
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

theorem pot_par_self (s : Fin 20) (i : Fin 14) (n u : ℤ) (hd : (n - Cc s i) % gc i = 0) :
    pot (par s i (lev s i n) u) i = n := by
  rw [pot_par, ka_self, Dm_self, lev_mul s i n hd]
  ring

/-- From n = 13 on, the points of the interval [lo, hi] are the piece. -/
theorem par_piece (s : Fin 20) (i : Fin 14) (n u : ℤ) (hn : 13 ≤ n)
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

/-- The class constants lie in [-6, 6]: a natural-number check. -/
def cbK : PLift ((allR 20 fun s => allR 14 fun i => Nat.ble (CW s i) 14 && Nat.ble 8 (Nat.add (CW s i) 6)) = true) :=
  ⟨by decide +kernel⟩

theorem Cbound (s : Fin 20) (j : Fin 14) : -6 ≤ Cc s j ∧ Cc s j ≤ 6 := by
  have h := (allR_iff _ _).1 ((allR_iff _ _).1 cbK.down s.val s.isLt) j.val j.isLt
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.add_eq] at h
  rw [C_W]
  omega

/-- The box that holds the sphere F = n. -/
noncomputable def Bx (n : ℤ) : Finset V :=
  Finset.Icc (-(1 * n + 6)) (1 * n + 6) ×ˢ
    (Finset.Icc (-(1 * n + 6)) (1 * n + 6) ×ˢ Finset.univ)

/-! Weighted pairs of facets whose gradients add up to a multiple of an axis direction. -/

def box_pairsK : PLift (1 * Ac 5 + 1 * Ac 7 = 8 ∧ 1 * Bc 5 + 1 * Bc 7 = 0 ∧
    1 * Ac 0 + 1 * Ac 12 = (-8) ∧ 1 * Bc 0 + 1 * Bc 12 = 0 ∧
    1 * Ac 9 + 1 * Ac 10 = 0 ∧ 1 * Bc 9 + 1 * Bc 10 = 12 ∧
    1 * Ac 2 + 1 * Ac 3 = 0 ∧ 1 * Bc 2 + 1 * Bc 3 = (-12)) :=
  ⟨by decide +kernel⟩

theorem box_pairs : 1 * Ac 5 + 1 * Ac 7 = 8 ∧ 1 * Bc 5 + 1 * Bc 7 = 0 ∧
    1 * Ac 0 + 1 * Ac 12 = (-8) ∧ 1 * Bc 0 + 1 * Bc 12 = 0 ∧
    1 * Ac 9 + 1 * Ac 10 = 0 ∧ 1 * Bc 9 + 1 * Bc 10 = 12 ∧
    1 * Ac 2 + 1 * Ac 3 = 0 ∧ 1 * Bc 2 + 1 * Bc 3 = (-12) := box_pairsK.down

/-- Each weighted pair of facets bounds one coordinate by F. -/
theorem coord_le (x y : ℤ) (s : Fin 20) :
    8 * x ≤ 2 * F (x, y, s) + 12 ∧
    8 * (-x) ≤ 2 * F (x, y, s) + 12 ∧
    12 * y ≤ 2 * F (x, y, s) + 12 ∧
    12 * (-y) ≤ 2 * F (x, y, s) + 12 := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩ := box_pairs
  have e0 : 1 * pot (x, y, s) 5 + 1 * pot (x, y, s) 7 =
      8 * x + 1 * Cc s 5 + 1 * Cc s 7 := by
    simp only [pot]; linear_combination x * p1 + y * p2
  have q0 := le_F (x, y, s) 5
  have r0 := le_F (x, y, s) 7
  have k0 := Cbound s 5
  have l0 := Cbound s 7
  have e1 : 1 * pot (x, y, s) 0 + 1 * pot (x, y, s) 12 =
      8 * (-x) + 1 * Cc s 0 + 1 * Cc s 12 := by
    simp only [pot]; linear_combination x * p3 + y * p4
  have q1 := le_F (x, y, s) 0
  have r1 := le_F (x, y, s) 12
  have k1 := Cbound s 0
  have l1 := Cbound s 12
  have e2 : 1 * pot (x, y, s) 9 + 1 * pot (x, y, s) 10 =
      12 * y + 1 * Cc s 9 + 1 * Cc s 10 := by
    simp only [pot]; linear_combination x * p5 + y * p6
  have q2 := le_F (x, y, s) 9
  have r2 := le_F (x, y, s) 10
  have k2 := Cbound s 9
  have l2 := Cbound s 10
  have e3 : 1 * pot (x, y, s) 2 + 1 * pot (x, y, s) 3 =
      12 * (-y) + 1 * Cc s 2 + 1 * Cc s 3 := by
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
noncomputable def PF (s : Fin 20) (i : Fin 14) (n : ℤ) : Finset V :=
  (Bx n).filter (fun v => v.2.2 = s ∧ F v = n ∧ fi v = i)

theorem piece_eq (s : Fin 20) (i : Fin 14) (n : ℤ) (hn : 13 ≤ n) :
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
def inner (s : Fin 20) (i : Fin 14) (n : ℤ) : ℤ :=
  if (n - Cc s i) % gc i = 0 then hi s i n + 1 - lo s i n else 0

theorem card_piece (s : Fin 20) (i : Fin 14) (n : ℤ) (hn : 13 ≤ n) :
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

theorem cnt_eq_sum (n : ℤ) : cnt n = ∑ p : Fin 20 × Fin 14, (PF p.1 p.2 n).card := by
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
def S (n : ℤ) : ℤ := ∑ p : Fin 20 × Fin 14, inner p.1 p.2 n

/-! Shifting n by 420 = gc i * Lq i moves each quotient of a piece length by an integer. -/

def LqV (k : ℕ) : ℕ := ctabN 17514533068523637893727111173347952850 9 k

def LqN (k : ℕ) : ℤ := (LqV k : ℤ)

def Lq (i : Fin 14) : ℤ := LqN i.val

def mhV (k : ℕ) : ℕ := ctabN 2436741596272515828596133542557409 8 k

def mhN (k : ℕ) : ℤ := (mhV k : ℤ) - 120

def mh (i : Fin 14) : ℤ := mhN i.val

def mkV (k : ℕ) : ℕ := ctabN 2451791695749127414440937180233764 8 k

def mkN (k : ℕ) : ℤ := (mkV k : ℤ) - 120

def mk (i : Fin 14) : ℤ := mkN i.val

def shift_okK : PLift (∀ i : Fin 14, (420 : ℤ) = gc i * Lq i ∧ 420 - ka i (i - 1) * Lq i = Dm i (i - 1) * mh i ∧ 420 - ka i (i + 1) * Lq i = (-Dm i (i + 1)) * mk i) :=
  ⟨by decide +kernel⟩

theorem shift_ok : ∀ i : Fin 14, (420 : ℤ) = gc i * Lq i ∧ 420 - ka i (i - 1) * Lq i = Dm i (i - 1) * mh i ∧ 420 - ka i (i + 1) * Lq i = (-Dm i (i + 1)) * mk i := shift_okK.down

theorem inner_shift (s : Fin 20) (i : Fin 14) (n : ℤ) :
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
  ∑ q : Fin 20 × Fin 14, (if (n - Cc q.1 q.2) % gc q.2 = 0 then mh q.2 + mk q.2 else 0)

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
the window start, n = 13 + r with r < 420: the level is QQ - 0 + tauN with tauN = (PP + r) / gc i, on
the levels with gc i ∣ PP + r, and the two numerators plus dh i WH, dk i WK are the natural numbers
numH, numK (`piece_facts`, `inner_nat`). -/

def uhPV (k : ℕ) : ℕ := ctabN 2326670 2 k

def uhMV (k : ℕ) : ℕ := ctabN 172067209344 3 k

def ukPV (k : ℕ) : ℕ := ctabN 46664480 2 k

def ukMV (k : ℕ) : ℕ := ctabN 2218787874 3 k

def dhV (k : ℕ) : ℕ := ctabN 10675065018306212 4 k

def dkV (k : ℕ) : ℕ := ctabN 10325300328721637 4 k

def mhkV (k : ℕ) : ℕ := ctabN 24439142540982429909 5 k

def uh (i : Fin 14) : ℤ := (uhPV i.val : ℤ) - uhMV i.val

def uk (i : Fin 14) : ℤ := (ukPV i.val : ℤ) - ukMV i.val

def dh (i : Fin 14) : ℤ := dhV i.val

def dk (i : Fin 14) : ℤ := dkV i.val

def tab_facetK : PLift (∀ i : Fin 14, uh i = gc i - ka i (i - 1) ∧ dh i = Dm i (i - 1) ∧ uk i = gc i - ka i (i + 1) ∧ dk i = -Dm i (i + 1) ∧ (mhkV i.val : ℤ) = mh i + mk i) :=
  ⟨by decide +kernel⟩

theorem tab_facet : ∀ i : Fin 14, uh i = gc i - ka i (i - 1) ∧ dh i = Dm i (i - 1) ∧ uk i = gc i - ka i (i + 1) ∧ dk i = -Dm i (i + 1) ∧ (mhkV i.val : ℤ) = mh i + mk i := tab_facetK.down

def PP (s i : ℕ) : ℕ := ctabN 2830817350133644812638918674301176257496624098107701636065259571964547271323518252214708768866239989721109610932108816083995548562885742376759062611128987988915663171585 2 (Nat.add i (Nat.mul 14 s))

def QQ (s i : ℕ) : ℕ := ctabN 1903668482480539567081013842264065676340948683495802191716929684800208058951331862472020380877891897758643839768192171069595981903171337506424451663138138925982093222574960138437328433446490321418564989825040142403346366506307246583753834154551233584778771567524822126748654584141761543583109886056596769946473063443223334091506163165967148817853954809320056664891653046554614725890092630073272957527256568709274823597316 5 (Nat.add i (Nat.mul 14 s))

def AH (s i : ℕ) : ℕ := ctabN 52588558642125432927270672637992071050456641755799403131838433426884861602562043480453844034668062599854499406678816047931565933798188740688234939771716356019678669727643734497310588727860491903599340880079568639855132169118556394611475685095341650336300296512443788703361408400105821896567924131639536640686632985220264778305558413395835607222803424717309067008989978149906934328944021619183534648875271786146043261128399786419640506413755472732984181143524996886398541208017301134923150343826000578057 6 (Nat.add i (Nat.mul 14 s))

def AK (s i : ℕ) : ℕ := ctabN 992462848345778217860515401315094932668740972402750171425574538254775222648003083349726714775025527605841851206691362403824526645760448316871953751964888557150848287925850981382805999405744368157492946754142948151834158182738282530968396613488888880698099529509728749649552031002280298477586499632634491535026235283271280177235495217674673223338652590293595390479093768120740083236562654164484322289311596223689452997550398081902507538080963461464019822268411398883548567824760829954510435021387602133569 6 (Nat.add i (Nat.mul 14 s))

def WH (s i : ℕ) : ℕ := ctabN 560660721130614342047614799618881289556588076469610494229559901617789702797606555757300331304010290325259970517199180664448715717883307675131316327607698303417826109260346322626454026032279314456774703410575950146657777419384245368793480283186869707852787246131627694733733968582018497341837204047338745201548141520902082659343571480452616301318151156660653534389042365165634854132708670829513369348844811636217230648622877882239874752302214578728022489668645168534973845916528741425996504396406845910777467531310545243245872239322224187905216241392141757354828710551684916996584250490880 7 (Nat.add i (Nat.mul 14 s))

def WK (s i : ℕ) : ℕ := ctabN 815820435328372313895711642613674619843091787380721978155463719700154254313621697110858945534779036510214613574045323039785654645315033963980819392773968915199192792761940114351181353195243564160518921502708420582552297202693576179714049705967414635025569809935087107689454669144031041674839662607646442069627148977227416682895263351969757024440315072761228589649062770247194050429507825121044907803748260415209996239941617895314997686421161872419881860877150501728029055522780441283523326815508686481948477084220057617922082538369741459189028875450767279877816277343548528300744866020822 7 (Nat.add i (Nat.mul 14 s))

/-- The constants of every piece at the window start, a natural-number check. -/
noncomputable def pieceOK : Bool :=
  allR 20 fun s => allR 14 fun i =>
    Nat.blt (PP s i) (gcV i) &&
    Nat.beq 21 (Nat.add (Nat.add (Nat.mul (gcV i) (QQ s i)) (PP s i)) (CW s i)) &&
    Nat.beq (Nat.add (Nat.add (Nat.add (Nat.add (AH s i) (Nat.mul (uhMV i) (QQ s i))) (CW s (prevF i))) (ehV i)) (Nat.mul (uhMV i) (LqV i)))
      (Nat.add (Nat.add (Nat.mul (uhPV i) (QQ s i)) (CW s i)) (Nat.mul (dhV i) (WH s i))) &&
    Nat.beq (Nat.add (Nat.add (Nat.add (Nat.add (AK s i) (Nat.mul (ukMV i) (QQ s i))) (CW s (nextF i))) (ekV i)) (Nat.mul (ukMV i) (LqV i)))
      (Nat.add (Nat.add (Nat.mul (ukPV i) (QQ s i)) (CW s i)) (Nat.mul (dkV i) (WK s i)))

def pieceOK_eqK : PLift (pieceOK = true) :=
  ⟨by decide +kernel⟩

theorem pieceOK_eq : pieceOK = true := pieceOK_eqK.down

theorem piece_facts (s : Fin 20) (i : Fin 14) :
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

theorem div_nat (s : Fin 20) (i : Fin 14) (r : ℕ) :
    ((13 : ℤ) + r - Cc s i) % gc i = 0 ↔ divN s.val i.val r = true := by
  obtain ⟨-, hQ, -, -⟩ := piece_facts s i
  rw [show (13 : ℤ) + r - Cc s i = ((PP s.val i.val + r : ℕ) : ℤ) + gc i * ((QQ s.val i.val : ℤ) - 0) by
    push_cast; linear_combination hQ, Int.add_mul_emod_self_left]
  simp only [divN, Nat.beq_eq, Nat.add_eq, nmod]
  rw [show gc i = ((gcV i.val : ℕ) : ℤ) from rfl, ← Int.natCast_emod, Nat.cast_eq_zero]

theorem inner_nat (s : Fin 20) (i : Fin 14) (r : ℕ) (hr : r < 420) :
    inner s i ((13 : ℤ) + r) = innerZ s.val i.val r := by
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

def dtabV (k : ℕ) : ℕ := ctabN 124016081913298647802562337389760525468435276691798117721796782033029028384887576368023446359435341639137966826815428021004184745937062797852235189538404032909363820281200921321713804775510722838583896182876639536676708497457565767139505277060399861688833349538729926296016952453524097301763935554295793142587174234101732644363956467898926945677555692259253985982354637588729942247403196890967755703561212682529408133268385813363731558648436460228854475275467803692920137642121737480442539296421927095185404942760749232498640431312434258317145958842680417725331237373517368964420684161942308272514379668736335483103341679979772570757790365153197115751918407305482750227287559685154271842116117540 11 k

def tblV (k : ℕ) : ℕ := ctabN 125770740665749393234342981700972616087695811972029718935289883360786750014861904983502695421845886224996866269264289768538467298950476226480763363160946804787888256462949446151795746840964466856047442745714854942419540892911034355021234380507456364365791526654987407382234841177099330003408442931073474627115946626036842356372738965501156093625621367550030737830204713468985871149498883315848427508586869379849275520589812969341403091703390291994102788027863661143563725140146592845561703829524177850120291380626918153357436251865378787676290876286271340997512281792481885236502440037039826364528353973769834299474582520009208364476779271752841127467401657892685143462737491073349319956734464020 11 k

def initV (k : ℕ) : ℕ := ctabN 59713 4 k

/-- The step of the closed form at residue t mod 210. -/
def dv (t : ℕ) : ℕ := dtabV (t % 210)

/-- The sequence in closed form: b(n + 210) = b(n) + dv (n - 4) for n ≥ 4. -/
def b (n : ℕ) : ℕ :=
  if n < 4 then initV n else dv (n - 4) * ((n - 4) / 210) + tblV ((n - 4) % 210)

theorem b_step (n : ℕ) (hn : 4 ≤ n) : b (n + 210) = b n + dv (n - 4) := by
  rw [b, b, if_neg (show ¬ (n + 210 < 4) by omega), if_neg (show ¬ (n < 4) by omega),
    show n + 210 - 4 = n - 4 + 210 by omega, dv, dv, Nat.add_mod_right,
    Nat.add_div_right _ (by norm_num : 0 < 210)]
  ring

theorem b_shift (n : ℕ) (hn : 4 ≤ n) : b (n + 420) = b n + 2 * dv (n - 4) := by
  rw [b, b, if_neg (show ¬ (n + 420 < 4) by omega), if_neg (show ¬ (n < 4) by omega),
    show n + 420 - 4 = n - 4 + 210 * 2 by omega, dv, dv, Nat.add_mul_mod_self_left,
    Nat.add_mul_div_left _ _ (by norm_num : 0 < 210)]
  ring

/-- b on the residue class of 4 + j mod 210. -/
theorem b_res (k j : ℕ) (hj : j < 210) : b (210 * k + (4 + j)) = dv j * k + tblV j := by
  rw [b, if_neg (show ¬ (210 * k + (4 + j) < 4) by omega),
    show 210 * k + (4 + j) - 4 = j + 210 * k by omega, dv, dv, Nat.add_mul_mod_self_left,
    Nat.add_mul_div_left _ _ (by norm_num : 0 < 210), Nat.mod_eq_of_lt hj, Nat.div_eq_of_lt hj]
  ring

/-- The window at n = 13 + r: every piece length is nonnegative, the closed form agrees with b, and
the growth over 420 terms agrees with the steps. -/
noncomputable def periodR (r : ℕ) : Bool :=
  (allR 20 fun s => allR 14 fun i => !divN s i r || Nat.ble (wN s i) (lenN s i r)) &&
    Nat.beq (sumR 20 fun s => sumR 14 fun i => cond (divN s i r) (Nat.sub (lenN s i r) (wN s i)) 0)
      (b (Nat.add 13 r)) &&
    Nat.beq (sumR 20 fun s => sumR 14 fun i => cond (divN s i r) (mhkV i) 0)
      (Nat.mul 2 (dv (Nat.add 9 r)))

/-! The window n = 13, ..., 432, checked by the kernel in pieces of consecutive levels. -/

def periodK0 : PLift (allI 0 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK1 : PLift (allI 5 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK2 : PLift (allI 10 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK3 : PLift (allI 15 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK4 : PLift (allI 20 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK5 : PLift (allI 25 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK6 : PLift (allI 30 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK7 : PLift (allI 35 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK8 : PLift (allI 40 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK9 : PLift (allI 45 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK10 : PLift (allI 50 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK11 : PLift (allI 55 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK12 : PLift (allI 60 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK13 : PLift (allI 65 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK14 : PLift (allI 70 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK15 : PLift (allI 75 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK16 : PLift (allI 80 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK17 : PLift (allI 85 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK18 : PLift (allI 90 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK19 : PLift (allI 95 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK20 : PLift (allI 100 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK21 : PLift (allI 105 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK22 : PLift (allI 110 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK23 : PLift (allI 115 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK24 : PLift (allI 120 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK25 : PLift (allI 125 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK26 : PLift (allI 130 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK27 : PLift (allI 135 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK28 : PLift (allI 140 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK29 : PLift (allI 145 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK30 : PLift (allI 150 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK31 : PLift (allI 155 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK32 : PLift (allI 160 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK33 : PLift (allI 165 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK34 : PLift (allI 170 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK35 : PLift (allI 175 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK36 : PLift (allI 180 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK37 : PLift (allI 185 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK38 : PLift (allI 190 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK39 : PLift (allI 195 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK40 : PLift (allI 200 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK41 : PLift (allI 205 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK42 : PLift (allI 210 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK43 : PLift (allI 215 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK44 : PLift (allI 220 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK45 : PLift (allI 225 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK46 : PLift (allI 230 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK47 : PLift (allI 235 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK48 : PLift (allI 240 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK49 : PLift (allI 245 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK50 : PLift (allI 250 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK51 : PLift (allI 255 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK52 : PLift (allI 260 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK53 : PLift (allI 265 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK54 : PLift (allI 270 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK55 : PLift (allI 275 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK56 : PLift (allI 280 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK57 : PLift (allI 285 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK58 : PLift (allI 290 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK59 : PLift (allI 295 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK60 : PLift (allI 300 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK61 : PLift (allI 305 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK62 : PLift (allI 310 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK63 : PLift (allI 315 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK64 : PLift (allI 320 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK65 : PLift (allI 325 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK66 : PLift (allI 330 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK67 : PLift (allI 335 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK68 : PLift (allI 340 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK69 : PLift (allI 345 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK70 : PLift (allI 350 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK71 : PLift (allI 355 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK72 : PLift (allI 360 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK73 : PLift (allI 365 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK74 : PLift (allI 370 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK75 : PLift (allI 375 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK76 : PLift (allI 380 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK77 : PLift (allI 385 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK78 : PLift (allI 390 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK79 : PLift (allI 395 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK80 : PLift (allI 400 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK81 : PLift (allI 405 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK82 : PLift (allI 410 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK83 : PLift (allI 415 5 periodR = true) :=
  ⟨by decide +kernel⟩

theorem period_facts (r : ℕ) (hr : r < 420) :
    (∀ s, s < 20 → ∀ i, i < 14 → divN s i r = true → wN s i ≤ lenN s i r) ∧
    (sumR 20 fun s => sumR 14 fun i => cond (divN s i r) (lenN s i r - wN s i) 0) = b (13 + r) ∧
    (sumR 20 fun s => sumR 14 fun i => cond (divN s i r) (mhkV i) 0) = 2 * dv (9 + r) := by
  have h : periodR r = true := by
    rcases (show r < 5 ∨ (5 ≤ r ∧ r < 10) ∨ (10 ≤ r ∧ r < 15) ∨ (15 ≤ r ∧ r < 20) ∨ (20 ≤ r ∧ r < 25) ∨ (25 ≤ r ∧ r < 30) ∨ (30 ≤ r ∧ r < 35) ∨ (35 ≤ r ∧ r < 40) ∨ (40 ≤ r ∧ r < 45) ∨ (45 ≤ r ∧ r < 50) ∨ (50 ≤ r ∧ r < 55) ∨ (55 ≤ r ∧ r < 60) ∨ (60 ≤ r ∧ r < 65) ∨ (65 ≤ r ∧ r < 70) ∨ (70 ≤ r ∧ r < 75) ∨ (75 ≤ r ∧ r < 80) ∨ (80 ≤ r ∧ r < 85) ∨ (85 ≤ r ∧ r < 90) ∨ (90 ≤ r ∧ r < 95) ∨ (95 ≤ r ∧ r < 100) ∨ (100 ≤ r ∧ r < 105) ∨ (105 ≤ r ∧ r < 110) ∨ (110 ≤ r ∧ r < 115) ∨ (115 ≤ r ∧ r < 120) ∨ (120 ≤ r ∧ r < 125) ∨ (125 ≤ r ∧ r < 130) ∨ (130 ≤ r ∧ r < 135) ∨ (135 ≤ r ∧ r < 140) ∨ (140 ≤ r ∧ r < 145) ∨ (145 ≤ r ∧ r < 150) ∨ (150 ≤ r ∧ r < 155) ∨ (155 ≤ r ∧ r < 160) ∨ (160 ≤ r ∧ r < 165) ∨ (165 ≤ r ∧ r < 170) ∨ (170 ≤ r ∧ r < 175) ∨ (175 ≤ r ∧ r < 180) ∨ (180 ≤ r ∧ r < 185) ∨ (185 ≤ r ∧ r < 190) ∨ (190 ≤ r ∧ r < 195) ∨ (195 ≤ r ∧ r < 200) ∨ (200 ≤ r ∧ r < 205) ∨ (205 ≤ r ∧ r < 210) ∨ (210 ≤ r ∧ r < 215) ∨ (215 ≤ r ∧ r < 220) ∨ (220 ≤ r ∧ r < 225) ∨ (225 ≤ r ∧ r < 230) ∨ (230 ≤ r ∧ r < 235) ∨ (235 ≤ r ∧ r < 240) ∨ (240 ≤ r ∧ r < 245) ∨ (245 ≤ r ∧ r < 250) ∨ (250 ≤ r ∧ r < 255) ∨ (255 ≤ r ∧ r < 260) ∨ (260 ≤ r ∧ r < 265) ∨ (265 ≤ r ∧ r < 270) ∨ (270 ≤ r ∧ r < 275) ∨ (275 ≤ r ∧ r < 280) ∨ (280 ≤ r ∧ r < 285) ∨ (285 ≤ r ∧ r < 290) ∨ (290 ≤ r ∧ r < 295) ∨ (295 ≤ r ∧ r < 300) ∨ (300 ≤ r ∧ r < 305) ∨ (305 ≤ r ∧ r < 310) ∨ (310 ≤ r ∧ r < 315) ∨ (315 ≤ r ∧ r < 320) ∨ (320 ≤ r ∧ r < 325) ∨ (325 ≤ r ∧ r < 330) ∨ (330 ≤ r ∧ r < 335) ∨ (335 ≤ r ∧ r < 340) ∨ (340 ≤ r ∧ r < 345) ∨ (345 ≤ r ∧ r < 350) ∨ (350 ≤ r ∧ r < 355) ∨ (355 ≤ r ∧ r < 360) ∨ (360 ≤ r ∧ r < 365) ∨ (365 ≤ r ∧ r < 370) ∨ (370 ≤ r ∧ r < 375) ∨ (375 ≤ r ∧ r < 380) ∨ (380 ≤ r ∧ r < 385) ∨ (385 ≤ r ∧ r < 390) ∨ (390 ≤ r ∧ r < 395) ∨ (395 ≤ r ∧ r < 400) ∨ (400 ≤ r ∧ r < 405) ∨ (405 ≤ r ∧ r < 410) ∨ (410 ≤ r ∧ r < 415) ∨ 415 ≤ r by omega) with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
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
    · exact allI_get _ _ _ periodK35.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK36.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK37.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK38.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK39.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK40.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK41.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK42.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK43.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK44.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK45.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK46.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK47.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK48.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK49.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK50.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK51.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK52.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK53.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK54.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK55.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK56.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK57.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK58.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK59.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK60.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK61.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK62.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK63.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK64.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK65.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK66.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK67.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK68.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK69.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK70.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK71.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK72.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK73.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK74.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK75.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK76.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK77.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK78.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK79.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK80.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK81.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK82.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK83.down r (by omega) (by omega)
  simp only [periodR, Bool.and_eq_true, Nat.beq_eq, Nat.add_eq, Nat.mul_eq, Nat.sub_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨fun s hs i hi hd => ?_, h2, h3⟩
  have h4 := (allR_iff _ _).1 ((allR_iff _ _).1 h1 s hs) i hi
  rw [hd] at h4
  simpa using h4

theorem innerZ_eq (s i r : ℕ) (hs : s < 20) (hi : i < 14) (hr : r < 420) :
    innerZ s i r = ((cond (divN s i r) (lenN s i r - wN s i) 0 : ℕ) : ℤ) := by
  rw [innerZ]
  cases hd : divN s i r
  · simp
  · rw [if_pos rfl, cond_true, Nat.cast_sub ((period_facts r hr).1 s hs i hi hd)]

theorem sumR2 (f : ℕ → ℕ → ℕ) :
    ((sumR 20 fun s => sumR 14 fun i => f s i : ℕ) : ℤ) = ∑ q : Fin 20 × Fin 14, (f q.1.val q.2.val : ℤ) := by
  rw [Fintype.sum_prod_type, sumR_eq, Nat.cast_sum,
    ← Fin.sum_univ_eq_sum_range (fun s => ((sumR 14 fun i => f s i : ℕ) : ℤ)) 20]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [sumR_eq, Nat.cast_sum, ← Fin.sum_univ_eq_sum_range (fun i => (f s.val i : ℤ)) 14]

theorem S_window (r : ℕ) (hr : r < 420) : S ((13 : ℤ) + r) = b (13 + r) := by
  have h := congrArg (Nat.cast : ℕ → ℤ) (period_facts r hr).2.1
  rw [sumR2] at h
  rw [← h, S]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  rw [inner_nat q.1 q.2 r hr, innerZ_eq _ _ _ q.1.isLt q.2.isLt hr]

theorem Gs_window (r : ℕ) (hr : r < 420) : Gs ((13 : ℤ) + r) = ((2 * dv (9 + r) : ℕ) : ℤ) := by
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
theorem inner_nonneg (s : Fin 20) (i : Fin 14) (n : ℤ) (hn : 13 ≤ n) : 0 ≤ inner s i n := by
  obtain ⟨t, rfl⟩ : ∃ t : ℕ, n = 13 + t := ⟨(n - 13).toNat, by omega⟩
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    by_cases ht : t < 420
    · rw [inner_nat s i t ht, innerZ_eq _ _ _ s.isLt i.isLt ht]
      exact Nat.cast_nonneg _
    · have := ih (t - 420) (by omega) (by omega)
      have e : (13 : ℤ) + t = (13 + (t - 420 : ℕ)) + 420 := by
        push_cast [Nat.cast_sub (by omega : 420 ≤ t)]; ring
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

/-- The growth of b over 420 terms is that of S, from the window by periodicity. -/
theorem grow (n : ℕ) (hn : 13 ≤ n) : (2 : ℤ) * (dv (n - 4) : ℤ) = Gs n := by
  have hr : (n - 13) % 420 < 420 := Nat.mod_lt _ (by norm_num)
  have e1 : (n : ℤ) = ((13 : ℤ) + (((n - 13) % 420 : ℕ) : ℤ)) + 420 * (((n - 13) / 420 : ℕ) : ℤ) := by
    omega
  have e2 : dv (n - 4) = dv (9 + (n - 13) % 420) := by
    simp only [dv]
    congr 1
    omega
  rw [e1, Gs_periodic, Gs_window _ hr, e2]
  push_cast
  ring

theorem S_eq_b (n : ℕ) (hn : 13 ≤ n) : S n = b n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n < 433
    · obtain ⟨r, rfl⟩ : ∃ r, n = 13 + r := ⟨n - 13, by omega⟩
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

The points with F ≤ 12 lie in the box -4 ≤ x ≤ 4, -3 ≤ y ≤ 3 (`small_box`). In natural-number
coordinates a = x + 4, b = y + 3 every potential is PtN - NtN (`pot_box`), so F is their largest
difference FN (`F_FN`), and the kernel counts the box points on each level (`smallOK`). -/

theorem small_box (x y : ℤ) (s : Fin 20) (h : F (x, y, s) ≤ 12) :
    -4 ≤ x ∧ x ≤ 4 ∧ -3 ≤ y ∧ y ≤ 3 := by
  obtain ⟨b1, b2, b3, b4⟩ := coord_le x y s
  omega

/-- Potential i at the box point ((a : ℤ) - 4, (b : ℤ) - 3, s) is PtN i a b s - NtN i a b. -/
def PtN (i a b s : ℕ) : ℕ := Nat.add (Nat.add (Nat.add (Nat.mul (AW i) a) 56) (Nat.mul (BW i) b)) (CW s i)

def NtN (i a b : ℕ) : ℕ := Nat.add (Nat.add (Nat.add (Nat.mul (AW i) 4) (Nat.mul (BW i) 3)) 8) (Nat.add (Nat.mul 8 a) (Nat.mul 8 b))

theorem pot_box (a b : ℕ) (s : Fin 20) (i : Fin 14) :
    pot ((a : ℤ) - 4, (b : ℤ) - 3, s) i = (PtN i.val a b s.val : ℤ) - NtN i.val a b := by
  simp only [pot, PtN, NtN, A_W, B_W, C_W, Nat.add_eq, Nat.mul_eq]
  push_cast
  ring

/-- F at the box point (a, b, s), in natural numbers. -/
noncomputable def FN (a b s : ℕ) : ℕ := maxR 14 fun i => Nat.sub (PtN i a b s) (NtN i a b)

theorem F_FN (a b : ℕ) (s : Fin 20) : F ((a : ℤ) - 4, (b : ℤ) - 3, s) = (FN a b s.val : ℤ) := by
  have h0 := F_nonneg ((a : ℤ) - 4, (b : ℤ) - 3, s)
  simp only [FN, Nat.sub_eq]
  apply le_antisymm
  · obtain ⟨k, hk⟩ := F_attained ((a : ℤ) - 4, (b : ℤ) - 3, s)
    have h1 := pot_box a b s k
    have h2 := le_maxR 14 (fun i => PtN i a b s.val - NtN i a b) k.val k.isLt
    omega
  · have h3 : (maxR 14 fun i => PtN i a b s.val - NtN i a b) ≤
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
  sumR 9 fun a => sumR 7 fun b => sumR 20 fun s => cond (Nat.beq (FN a b s) f) 1 0

/-- The small sphere f agrees with b. -/
noncomputable def smallR (f : ℕ) : Bool := Nat.beq (cntB f) (b f)

/-! The small spheres 4 .. 12, checked by the kernel in pieces of consecutive levels. -/

def smallK0 : PLift (allI 4 9 smallR = true) :=
  ⟨by decide +kernel⟩

theorem small_eq (n : ℕ) (h1 : 4 ≤ n) (h2 : n < 13) : cntB n = b n := by
  have h : smallR n = true := by
    exact allI_get _ _ _ smallK0.down n (by omega) (by omega)
  simpa only [smallR, Nat.beq_eq] using h

/-- The box points by natural-number coordinates. -/
def ib (q : ℕ × ℕ × Fin 20) : V := ((q.1 : ℤ) - 4, (q.2.1 : ℤ) - 3, q.2.2)

theorem ib_inj : Function.Injective ib := by
  rintro ⟨a, b, s⟩ ⟨a', b', s'⟩ h
  simp only [ib, Prod.mk.injEq] at h
  obtain ⟨h1, h2, rfl⟩ := h
  have e1 : a = a' := by omega
  have e2 : b = b' := by omega
  rw [e1, e2]

theorem cnt_small (f : ℕ) (hf : f ≤ 12) : cnt f = cntB f := by
  have hs : {v : V | F v = (f : ℤ)} = ↑(((Finset.range 9 ×ˢ (Finset.range 7 ×ˢ Finset.univ)).filter
      (fun q : ℕ × ℕ × Fin 20 => FN q.1 q.2.1 q.2.2.val = f)).image ib) := by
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
lists the terms below 4. The terms from 4 to 12 are counted in the box, those from 13 on
are S(n), and all agree with the closed form b (`a_eq_b`). The step from n to n + 210, the closed form
per residue (`a_closed`), the controls, the recurrence and the g.f. follow, their base cases checked by
the kernel on b. -/

theorem a_eq_cnt (n : ℕ) (hn : 4 ≤ n) : a n = cnt n := by
  rw [a_eq_F n hn, cnt]
  congr 1
  ext v
  simp only [Set.mem_ofPred_eq]
  have := F_nonneg v
  omega

theorem a_eq_S (n : ℕ) (hn : 13 ≤ n) : (a n : ℤ) = S n := by
  rw [a_eq_cnt n (by omega)]
  exact cnt_eq_S n (by exact_mod_cast hn)

def smallR0K : PLift ((List.range 4).map b = [1, 4, 9, 14]) :=
  ⟨by decide +kernel⟩

theorem a_lt_R0 (n : ℕ) (hn : n < 4) : a n = b n := by
  have h : (List.range 4).map a = (List.range 4).map b := by
    rw [small_vals]
    exact smallR0K.down.symm
  exact List.map_inj_left.1 h n (List.mem_range.2 hn)

/-- The coordination sequence in closed form. -/
theorem a_eq_b (n : ℕ) : a n = b n := by
  rcases (show n < 4 ∨ (4 ≤ n ∧ n < 13) ∨ 13 ≤ n by omega) with h | ⟨h1, h2⟩ | h
  · exact a_lt_R0 n h
  · rw [a_eq_cnt n h1, cnt_small _ (by omega)]
    exact small_eq n h1 h2
  · have h1 := a_eq_S n h
    rw [S_eq_b n h] at h1
    exact_mod_cast h1

def dconst_baseK : PLift (∀ r : ℕ, r < 210 → dtabV r = 1060) :=
  ⟨by decide +kernel⟩

theorem dconst_base : ∀ r : ℕ, r < 210 → dtabV r = 1060 := dconst_baseK.down

theorem dv_const : ∀ t : ℕ, dv t = 1060 := by
  intro t
  rw [dv]
  exact dconst_base _ (Nat.mod_lt _ (by norm_num))

/-- The step a(n + 210) = a(n) + 1060 for n ≥ 4. -/
theorem a_step (n : ℕ) (hn : 4 ≤ n) : a (n + 210) = a n + 1060 := by
  rw [a_eq_b, a_eq_b, b_step n hn, dv_const]

/-! The steps and the values on one period, by the kernel in pieces of 8 residues, and the closed form
per residue on each piece. -/

def closedK0 : PLift (dv 0 = 1060 ∧ tblV 0 = 20 ∧ dv 1 = 1060 ∧ tblV 1 = 26 ∧ dv 2 = 1060 ∧ tblV 2 = 30 ∧ dv 3 = 1060 ∧ tblV 3 = 35 ∧ dv 4 = 1060 ∧ tblV 4 = 41 ∧ dv 5 = 1060 ∧ tblV 5 = 45 ∧ dv 6 = 1060 ∧ tblV 6 = 51 ∧ dv 7 = 1060 ∧ tblV 7 = 57) :=
  ⟨by decide +kernel⟩

def closedK1 : PLift (dv 8 = 1060 ∧ tblV 8 = 59 ∧ dv 9 = 1060 ∧ tblV 9 = 64 ∧ dv 10 = 1060 ∧ tblV 10 = 72 ∧ dv 11 = 1060 ∧ tblV 11 = 75 ∧ dv 12 = 1060 ∧ tblV 12 = 80 ∧ dv 13 = 1060 ∧ tblV 13 = 89 ∧ dv 14 = 1060 ∧ tblV 14 = 91 ∧ dv 15 = 1060 ∧ tblV 15 = 93) :=
  ⟨by decide +kernel⟩

def closedK2 : PLift (dv 16 = 1060 ∧ tblV 16 = 102 ∧ dv 17 = 1060 ∧ tblV 17 = 107 ∧ dv 18 = 1060 ∧ tblV 18 = 109 ∧ dv 19 = 1060 ∧ tblV 19 = 117 ∧ dv 20 = 1060 ∧ tblV 20 = 123 ∧ dv 21 = 1060 ∧ tblV 21 = 124 ∧ dv 22 = 1060 ∧ tblV 22 = 130 ∧ dv 23 = 1060 ∧ tblV 23 = 138) :=
  ⟨by decide +kernel⟩

def closedK3 : PLift (dv 24 = 1060 ∧ tblV 24 = 142 ∧ dv 25 = 1060 ∧ tblV 25 = 146 ∧ dv 26 = 1060 ∧ tblV 26 = 152 ∧ dv 27 = 1060 ∧ tblV 27 = 157 ∧ dv 28 = 1060 ∧ tblV 28 = 160 ∧ dv 29 = 1060 ∧ tblV 29 = 165 ∧ dv 30 = 1060 ∧ tblV 30 = 173 ∧ dv 31 = 1060 ∧ tblV 31 = 178) :=
  ⟨by decide +kernel⟩

def closedK4 : PLift (dv 32 = 1060 ∧ tblV 32 = 180 ∧ dv 33 = 1060 ∧ tblV 33 = 187 ∧ dv 34 = 1060 ∧ tblV 34 = 194 ∧ dv 35 = 1060 ∧ tblV 35 = 195 ∧ dv 36 = 1060 ∧ tblV 36 = 201 ∧ dv 37 = 1060 ∧ tblV 37 = 210 ∧ dv 38 = 1060 ∧ tblV 38 = 211 ∧ dv 39 = 1060 ∧ tblV 39 = 214) :=
  ⟨by decide +kernel⟩

def closedK5 : PLift (dv 40 = 1060 ∧ tblV 40 = 224 ∧ dv 41 = 1060 ∧ tblV 41 = 228 ∧ dv 42 = 1060 ∧ tblV 42 = 230 ∧ dv 43 = 1060 ∧ tblV 43 = 239 ∧ dv 44 = 1060 ∧ tblV 44 = 244 ∧ dv 45 = 1060 ∧ tblV 45 = 245 ∧ dv 46 = 1060 ∧ tblV 46 = 252 ∧ dv 47 = 1060 ∧ tblV 47 = 259) :=
  ⟨by decide +kernel⟩

def closedK6 : PLift (dv 48 = 1060 ∧ tblV 48 = 262 ∧ dv 49 = 1060 ∧ tblV 49 = 267 ∧ dv 50 = 1060 ∧ tblV 50 = 273 ∧ dv 51 = 1060 ∧ tblV 51 = 277 ∧ dv 52 = 1060 ∧ tblV 52 = 282 ∧ dv 53 = 1060 ∧ tblV 53 = 288 ∧ dv 54 = 1060 ∧ tblV 54 = 294 ∧ dv 55 = 1060 ∧ tblV 55 = 299) :=
  ⟨by decide +kernel⟩

def closedK7 : PLift (dv 56 = 1060 ∧ tblV 56 = 302 ∧ dv 57 = 1060 ∧ tblV 57 = 307 ∧ dv 58 = 1060 ∧ tblV 58 = 313 ∧ dv 59 = 1060 ∧ tblV 59 = 317 ∧ dv 60 = 1060 ∧ tblV 60 = 323 ∧ dv 61 = 1060 ∧ tblV 61 = 330 ∧ dv 62 = 1060 ∧ tblV 62 = 333 ∧ dv 63 = 1060 ∧ tblV 63 = 337) :=
  ⟨by decide +kernel⟩

def closedK8 : PLift (dv 64 = 1060 ∧ tblV 64 = 344 ∧ dv 65 = 1060 ∧ tblV 65 = 348 ∧ dv 66 = 1060 ∧ tblV 66 = 353 ∧ dv 67 = 1060 ∧ tblV 67 = 360 ∧ dv 68 = 1060 ∧ tblV 68 = 363 ∧ dv 69 = 1060 ∧ tblV 69 = 367 ∧ dv 70 = 1060 ∧ tblV 70 = 374 ∧ dv 71 = 1060 ∧ tblV 71 = 378) :=
  ⟨by decide +kernel⟩

def closedK9 : PLift (dv 72 = 1060 ∧ tblV 72 = 383 ∧ dv 73 = 1060 ∧ tblV 73 = 391 ∧ dv 74 = 1060 ∧ tblV 74 = 394 ∧ dv 75 = 1060 ∧ tblV 75 = 397 ∧ dv 76 = 1060 ∧ tblV 76 = 405 ∧ dv 77 = 1060 ∧ tblV 77 = 409 ∧ dv 78 = 1060 ∧ tblV 78 = 412 ∧ dv 79 = 1060 ∧ tblV 79 = 420) :=
  ⟨by decide +kernel⟩

def closedK10 : PLift (dv 80 = 1060 ∧ tblV 80 = 425 ∧ dv 81 = 1060 ∧ tblV 81 = 427 ∧ dv 82 = 1060 ∧ tblV 82 = 434 ∧ dv 83 = 1060 ∧ tblV 83 = 441 ∧ dv 84 = 1060 ∧ tblV 84 = 444 ∧ dv 85 = 1060 ∧ tblV 85 = 449 ∧ dv 86 = 1060 ∧ tblV 86 = 455 ∧ dv 87 = 1060 ∧ tblV 87 = 459) :=
  ⟨by decide +kernel⟩

def closedK11 : PLift (dv 88 = 1060 ∧ tblV 88 = 463 ∧ dv 89 = 1060 ∧ tblV 89 = 469 ∧ dv 90 = 1060 ∧ tblV 90 = 476 ∧ dv 91 = 1060 ∧ tblV 91 = 480 ∧ dv 92 = 1060 ∧ tblV 92 = 483 ∧ dv 93 = 1060 ∧ tblV 93 = 490 ∧ dv 94 = 1060 ∧ tblV 94 = 496 ∧ dv 95 = 1060 ∧ tblV 95 = 498) :=
  ⟨by decide +kernel⟩

def closedK12 : PLift (dv 96 = 1060 ∧ tblV 96 = 505 ∧ dv 97 = 1060 ∧ tblV 97 = 513 ∧ dv 98 = 1060 ∧ tblV 98 = 513 ∧ dv 99 = 1060 ∧ tblV 99 = 517 ∧ dv 100 = 1060 ∧ tblV 100 = 527 ∧ dv 101 = 1060 ∧ tblV 101 = 530 ∧ dv 102 = 1060 ∧ tblV 102 = 533 ∧ dv 103 = 1060 ∧ tblV 103 = 543) :=
  ⟨by decide +kernel⟩

def closedK13 : PLift (dv 104 = 1060 ∧ tblV 104 = 547 ∧ dv 105 = 1060 ∧ tblV 105 = 547 ∧ dv 106 = 1060 ∧ tblV 106 = 555 ∧ dv 107 = 1060 ∧ tblV 107 = 562 ∧ dv 108 = 1060 ∧ tblV 108 = 564 ∧ dv 109 = 1060 ∧ tblV 109 = 570 ∧ dv 110 = 1060 ∧ tblV 110 = 577 ∧ dv 111 = 1060 ∧ tblV 111 = 580) :=
  ⟨by decide +kernel⟩

def closedK14 : PLift (dv 112 = 1060 ∧ tblV 112 = 584 ∧ dv 113 = 1060 ∧ tblV 113 = 591 ∧ dv 114 = 1060 ∧ tblV 114 = 597 ∧ dv 115 = 1060 ∧ tblV 115 = 601 ∧ dv 116 = 1060 ∧ tblV 116 = 605 ∧ dv 117 = 1060 ∧ tblV 117 = 611 ∧ dv 118 = 1060 ∧ tblV 118 = 616 ∧ dv 119 = 1060 ∧ tblV 119 = 619) :=
  ⟨by decide +kernel⟩

def closedK15 : PLift (dv 120 = 1060 ∧ tblV 120 = 626 ∧ dv 121 = 1060 ∧ tblV 121 = 633 ∧ dv 122 = 1060 ∧ tblV 122 = 635 ∧ dv 123 = 1060 ∧ tblV 123 = 640 ∧ dv 124 = 1060 ∧ tblV 124 = 648 ∧ dv 125 = 1060 ∧ tblV 125 = 651 ∧ dv 126 = 1060 ∧ tblV 126 = 655 ∧ dv 127 = 1060 ∧ tblV 127 = 663) :=
  ⟨by decide +kernel⟩

def closedK16 : PLift (dv 128 = 1060 ∧ tblV 128 = 666 ∧ dv 129 = 1060 ∧ tblV 129 = 669 ∧ dv 130 = 1060 ∧ tblV 130 = 677 ∧ dv 131 = 1060 ∧ tblV 131 = 682 ∧ dv 132 = 1060 ∧ tblV 132 = 686 ∧ dv 133 = 1060 ∧ tblV 133 = 693 ∧ dv 134 = 1060 ∧ tblV 134 = 697 ∧ dv 135 = 1060 ∧ tblV 135 = 700) :=
  ⟨by decide +kernel⟩

def closedK17 : PLift (dv 136 = 1060 ∧ tblV 136 = 707 ∧ dv 137 = 1060 ∧ tblV 137 = 712 ∧ dv 138 = 1060 ∧ tblV 138 = 716 ∧ dv 139 = 1060 ∧ tblV 139 = 723 ∧ dv 140 = 1060 ∧ tblV 140 = 727 ∧ dv 141 = 1060 ∧ tblV 141 = 730 ∧ dv 142 = 1060 ∧ tblV 142 = 737 ∧ dv 143 = 1060 ∧ tblV 143 = 743) :=
  ⟨by decide +kernel⟩

def closedK18 : PLift (dv 144 = 1060 ∧ tblV 144 = 747 ∧ dv 145 = 1060 ∧ tblV 145 = 753 ∧ dv 146 = 1060 ∧ tblV 146 = 758 ∧ dv 147 = 1060 ∧ tblV 147 = 761 ∧ dv 148 = 1060 ∧ tblV 148 = 766 ∧ dv 149 = 1060 ∧ tblV 149 = 772 ∧ dv 150 = 1060 ∧ tblV 150 = 778 ∧ dv 151 = 1060 ∧ tblV 151 = 783) :=
  ⟨by decide +kernel⟩

def closedK19 : PLift (dv 152 = 1060 ∧ tblV 152 = 787 ∧ dv 153 = 1060 ∧ tblV 153 = 793 ∧ dv 154 = 1060 ∧ tblV 154 = 798 ∧ dv 155 = 1060 ∧ tblV 155 = 801 ∧ dv 156 = 1060 ∧ tblV 156 = 808 ∧ dv 157 = 1060 ∧ tblV 157 = 815 ∧ dv 158 = 1060 ∧ tblV 158 = 816 ∧ dv 159 = 1060 ∧ tblV 159 = 821) :=
  ⟨by decide +kernel⟩

def closedK20 : PLift (dv 160 = 1060 ∧ tblV 160 = 830 ∧ dv 161 = 1060 ∧ tblV 161 = 832 ∧ dv 162 = 1060 ∧ tblV 162 = 836 ∧ dv 163 = 1060 ∧ tblV 163 = 846 ∧ dv 164 = 1060 ∧ tblV 164 = 849 ∧ dv 165 = 1060 ∧ tblV 165 = 850 ∧ dv 166 = 1060 ∧ tblV 166 = 859 ∧ dv 167 = 1060 ∧ tblV 167 = 865) :=
  ⟨by decide +kernel⟩

def closedK21 : PLift (dv 168 = 1060 ∧ tblV 168 = 866 ∧ dv 169 = 1060 ∧ tblV 169 = 873 ∧ dv 170 = 1060 ∧ tblV 170 = 880 ∧ dv 171 = 1060 ∧ tblV 171 = 882 ∧ dv 172 = 1060 ∧ tblV 172 = 887 ∧ dv 173 = 1060 ∧ tblV 173 = 895 ∧ dv 174 = 1060 ∧ tblV 174 = 900 ∧ dv 175 = 1060 ∧ tblV 175 = 903) :=
  ⟨by decide +kernel⟩

def closedK22 : PLift (dv 176 = 1060 ∧ tblV 176 = 908 ∧ dv 177 = 1060 ∧ tblV 177 = 914 ∧ dv 178 = 1060 ∧ tblV 178 = 918 ∧ dv 179 = 1060 ∧ tblV 179 = 922 ∧ dv 180 = 1060 ∧ tblV 180 = 930 ∧ dv 181 = 1060 ∧ tblV 181 = 936 ∧ dv 182 = 1060 ∧ tblV 182 = 937 ∧ dv 183 = 1060 ∧ tblV 183 = 943) :=
  ⟨by decide +kernel⟩

def closedK23 : PLift (dv 184 = 1060 ∧ tblV 184 = 951 ∧ dv 185 = 1060 ∧ tblV 185 = 953 ∧ dv 186 = 1060 ∧ tblV 186 = 958 ∧ dv 187 = 1060 ∧ tblV 187 = 967 ∧ dv 188 = 1060 ∧ tblV 188 = 969 ∧ dv 189 = 1060 ∧ tblV 189 = 971 ∧ dv 190 = 1060 ∧ tblV 190 = 980 ∧ dv 191 = 1060 ∧ tblV 191 = 985) :=
  ⟨by decide +kernel⟩

def closedK24 : PLift (dv 192 = 1060 ∧ tblV 192 = 988 ∧ dv 193 = 1060 ∧ tblV 193 = 996 ∧ dv 194 = 1060 ∧ tblV 194 = 1001 ∧ dv 195 = 1060 ∧ tblV 195 = 1003 ∧ dv 196 = 1060 ∧ tblV 196 = 1009 ∧ dv 197 = 1060 ∧ tblV 197 = 1015 ∧ dv 198 = 1060 ∧ tblV 198 = 1019 ∧ dv 199 = 1060 ∧ tblV 199 = 1025) :=
  ⟨by decide +kernel⟩

def closedK25 : PLift (dv 200 = 1060 ∧ tblV 200 = 1030 ∧ dv 201 = 1060 ∧ tblV 201 = 1034 ∧ dv 202 = 1060 ∧ tblV 202 = 1040 ∧ dv 203 = 1060 ∧ tblV 203 = 1045 ∧ dv 204 = 1060 ∧ tblV 204 = 1050 ∧ dv 205 = 1060 ∧ tblV 205 = 1056 ∧ dv 206 = 1060 ∧ tblV 206 = 1060 ∧ dv 207 = 1060 ∧ tblV 207 = 1064) :=
  ⟨by decide +kernel⟩

def closedK26 : PLift (dv 208 = 1060 ∧ tblV 208 = 1070 ∧ dv 209 = 1060 ∧ tblV 209 = 1075) :=
  ⟨by decide +kernel⟩

theorem a_closed0 (k : ℕ) :
    a (210 * k + 4) = 1060 * k + 20 ∧
    a (210 * k + 5) = 1060 * k + 26 ∧
    a (210 * k + 6) = 1060 * k + 30 ∧
    a (210 * k + 7) = 1060 * k + 35 ∧
    a (210 * k + 8) = 1060 * k + 41 ∧
    a (210 * k + 9) = 1060 * k + 45 ∧
    a (210 * k + 10) = 1060 * k + 51 ∧
    a (210 * k + 11) = 1060 * k + 57 := by
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15⟩ := closedK0.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 210 * k + 4 = 210 * k + (4 + 0) from rfl, b_res k 0 (by decide), c0, c1]
  · rw [show 210 * k + 5 = 210 * k + (4 + 1) from rfl, b_res k 1 (by decide), c2, c3]
  · rw [show 210 * k + 6 = 210 * k + (4 + 2) from rfl, b_res k 2 (by decide), c4, c5]
  · rw [show 210 * k + 7 = 210 * k + (4 + 3) from rfl, b_res k 3 (by decide), c6, c7]
  · rw [show 210 * k + 8 = 210 * k + (4 + 4) from rfl, b_res k 4 (by decide), c8, c9]
  · rw [show 210 * k + 9 = 210 * k + (4 + 5) from rfl, b_res k 5 (by decide), c10, c11]
  · rw [show 210 * k + 10 = 210 * k + (4 + 6) from rfl, b_res k 6 (by decide), c12, c13]
  · rw [show 210 * k + 11 = 210 * k + (4 + 7) from rfl, b_res k 7 (by decide), c14, c15]

theorem a_closed1 (k : ℕ) :
    a (210 * k + 12) = 1060 * k + 59 ∧
    a (210 * k + 13) = 1060 * k + 64 ∧
    a (210 * k + 14) = 1060 * k + 72 ∧
    a (210 * k + 15) = 1060 * k + 75 ∧
    a (210 * k + 16) = 1060 * k + 80 ∧
    a (210 * k + 17) = 1060 * k + 89 ∧
    a (210 * k + 18) = 1060 * k + 91 ∧
    a (210 * k + 19) = 1060 * k + 93 := by
  obtain ⟨c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30, c31⟩ := closedK1.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 210 * k + 12 = 210 * k + (4 + 8) from rfl, b_res k 8 (by decide), c16, c17]
  · rw [show 210 * k + 13 = 210 * k + (4 + 9) from rfl, b_res k 9 (by decide), c18, c19]
  · rw [show 210 * k + 14 = 210 * k + (4 + 10) from rfl, b_res k 10 (by decide), c20, c21]
  · rw [show 210 * k + 15 = 210 * k + (4 + 11) from rfl, b_res k 11 (by decide), c22, c23]
  · rw [show 210 * k + 16 = 210 * k + (4 + 12) from rfl, b_res k 12 (by decide), c24, c25]
  · rw [show 210 * k + 17 = 210 * k + (4 + 13) from rfl, b_res k 13 (by decide), c26, c27]
  · rw [show 210 * k + 18 = 210 * k + (4 + 14) from rfl, b_res k 14 (by decide), c28, c29]
  · rw [show 210 * k + 19 = 210 * k + (4 + 15) from rfl, b_res k 15 (by decide), c30, c31]

theorem a_closed2 (k : ℕ) :
    a (210 * k + 20) = 1060 * k + 102 ∧
    a (210 * k + 21) = 1060 * k + 107 ∧
    a (210 * k + 22) = 1060 * k + 109 ∧
    a (210 * k + 23) = 1060 * k + 117 ∧
    a (210 * k + 24) = 1060 * k + 123 ∧
    a (210 * k + 25) = 1060 * k + 124 ∧
    a (210 * k + 26) = 1060 * k + 130 ∧
    a (210 * k + 27) = 1060 * k + 138 := by
  obtain ⟨c32, c33, c34, c35, c36, c37, c38, c39, c40, c41, c42, c43, c44, c45, c46, c47⟩ := closedK2.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 210 * k + 20 = 210 * k + (4 + 16) from rfl, b_res k 16 (by decide), c32, c33]
  · rw [show 210 * k + 21 = 210 * k + (4 + 17) from rfl, b_res k 17 (by decide), c34, c35]
  · rw [show 210 * k + 22 = 210 * k + (4 + 18) from rfl, b_res k 18 (by decide), c36, c37]
  · rw [show 210 * k + 23 = 210 * k + (4 + 19) from rfl, b_res k 19 (by decide), c38, c39]
  · rw [show 210 * k + 24 = 210 * k + (4 + 20) from rfl, b_res k 20 (by decide), c40, c41]
  · rw [show 210 * k + 25 = 210 * k + (4 + 21) from rfl, b_res k 21 (by decide), c42, c43]
  · rw [show 210 * k + 26 = 210 * k + (4 + 22) from rfl, b_res k 22 (by decide), c44, c45]
  · rw [show 210 * k + 27 = 210 * k + (4 + 23) from rfl, b_res k 23 (by decide), c46, c47]

theorem a_closed3 (k : ℕ) :
    a (210 * k + 28) = 1060 * k + 142 ∧
    a (210 * k + 29) = 1060 * k + 146 ∧
    a (210 * k + 30) = 1060 * k + 152 ∧
    a (210 * k + 31) = 1060 * k + 157 ∧
    a (210 * k + 32) = 1060 * k + 160 ∧
    a (210 * k + 33) = 1060 * k + 165 ∧
    a (210 * k + 34) = 1060 * k + 173 ∧
    a (210 * k + 35) = 1060 * k + 178 := by
  obtain ⟨c48, c49, c50, c51, c52, c53, c54, c55, c56, c57, c58, c59, c60, c61, c62, c63⟩ := closedK3.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 210 * k + 28 = 210 * k + (4 + 24) from rfl, b_res k 24 (by decide), c48, c49]
  · rw [show 210 * k + 29 = 210 * k + (4 + 25) from rfl, b_res k 25 (by decide), c50, c51]
  · rw [show 210 * k + 30 = 210 * k + (4 + 26) from rfl, b_res k 26 (by decide), c52, c53]
  · rw [show 210 * k + 31 = 210 * k + (4 + 27) from rfl, b_res k 27 (by decide), c54, c55]
  · rw [show 210 * k + 32 = 210 * k + (4 + 28) from rfl, b_res k 28 (by decide), c56, c57]
  · rw [show 210 * k + 33 = 210 * k + (4 + 29) from rfl, b_res k 29 (by decide), c58, c59]
  · rw [show 210 * k + 34 = 210 * k + (4 + 30) from rfl, b_res k 30 (by decide), c60, c61]
  · rw [show 210 * k + 35 = 210 * k + (4 + 31) from rfl, b_res k 31 (by decide), c62, c63]

theorem a_closed4 (k : ℕ) :
    a (210 * k + 36) = 1060 * k + 180 ∧
    a (210 * k + 37) = 1060 * k + 187 ∧
    a (210 * k + 38) = 1060 * k + 194 ∧
    a (210 * k + 39) = 1060 * k + 195 ∧
    a (210 * k + 40) = 1060 * k + 201 ∧
    a (210 * k + 41) = 1060 * k + 210 ∧
    a (210 * k + 42) = 1060 * k + 211 ∧
    a (210 * k + 43) = 1060 * k + 214 := by
  obtain ⟨c64, c65, c66, c67, c68, c69, c70, c71, c72, c73, c74, c75, c76, c77, c78, c79⟩ := closedK4.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 210 * k + 36 = 210 * k + (4 + 32) from rfl, b_res k 32 (by decide), c64, c65]
  · rw [show 210 * k + 37 = 210 * k + (4 + 33) from rfl, b_res k 33 (by decide), c66, c67]
  · rw [show 210 * k + 38 = 210 * k + (4 + 34) from rfl, b_res k 34 (by decide), c68, c69]
  · rw [show 210 * k + 39 = 210 * k + (4 + 35) from rfl, b_res k 35 (by decide), c70, c71]
  · rw [show 210 * k + 40 = 210 * k + (4 + 36) from rfl, b_res k 36 (by decide), c72, c73]
  · rw [show 210 * k + 41 = 210 * k + (4 + 37) from rfl, b_res k 37 (by decide), c74, c75]
  · rw [show 210 * k + 42 = 210 * k + (4 + 38) from rfl, b_res k 38 (by decide), c76, c77]
  · rw [show 210 * k + 43 = 210 * k + (4 + 39) from rfl, b_res k 39 (by decide), c78, c79]

theorem a_closed5 (k : ℕ) :
    a (210 * k + 44) = 1060 * k + 224 ∧
    a (210 * k + 45) = 1060 * k + 228 ∧
    a (210 * k + 46) = 1060 * k + 230 ∧
    a (210 * k + 47) = 1060 * k + 239 ∧
    a (210 * k + 48) = 1060 * k + 244 ∧
    a (210 * k + 49) = 1060 * k + 245 ∧
    a (210 * k + 50) = 1060 * k + 252 ∧
    a (210 * k + 51) = 1060 * k + 259 := by
  obtain ⟨c80, c81, c82, c83, c84, c85, c86, c87, c88, c89, c90, c91, c92, c93, c94, c95⟩ := closedK5.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 210 * k + 44 = 210 * k + (4 + 40) from rfl, b_res k 40 (by decide), c80, c81]
  · rw [show 210 * k + 45 = 210 * k + (4 + 41) from rfl, b_res k 41 (by decide), c82, c83]
  · rw [show 210 * k + 46 = 210 * k + (4 + 42) from rfl, b_res k 42 (by decide), c84, c85]
  · rw [show 210 * k + 47 = 210 * k + (4 + 43) from rfl, b_res k 43 (by decide), c86, c87]
  · rw [show 210 * k + 48 = 210 * k + (4 + 44) from rfl, b_res k 44 (by decide), c88, c89]
  · rw [show 210 * k + 49 = 210 * k + (4 + 45) from rfl, b_res k 45 (by decide), c90, c91]
  · rw [show 210 * k + 50 = 210 * k + (4 + 46) from rfl, b_res k 46 (by decide), c92, c93]
  · rw [show 210 * k + 51 = 210 * k + (4 + 47) from rfl, b_res k 47 (by decide), c94, c95]

theorem a_closed6 (k : ℕ) :
    a (210 * k + 52) = 1060 * k + 262 ∧
    a (210 * k + 53) = 1060 * k + 267 ∧
    a (210 * k + 54) = 1060 * k + 273 ∧
    a (210 * k + 55) = 1060 * k + 277 ∧
    a (210 * k + 56) = 1060 * k + 282 ∧
    a (210 * k + 57) = 1060 * k + 288 ∧
    a (210 * k + 58) = 1060 * k + 294 ∧
    a (210 * k + 59) = 1060 * k + 299 := by
  obtain ⟨c96, c97, c98, c99, c100, c101, c102, c103, c104, c105, c106, c107, c108, c109, c110, c111⟩ := closedK6.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 210 * k + 52 = 210 * k + (4 + 48) from rfl, b_res k 48 (by decide), c96, c97]
  · rw [show 210 * k + 53 = 210 * k + (4 + 49) from rfl, b_res k 49 (by decide), c98, c99]
  · rw [show 210 * k + 54 = 210 * k + (4 + 50) from rfl, b_res k 50 (by decide), c100, c101]
  · rw [show 210 * k + 55 = 210 * k + (4 + 51) from rfl, b_res k 51 (by decide), c102, c103]
  · rw [show 210 * k + 56 = 210 * k + (4 + 52) from rfl, b_res k 52 (by decide), c104, c105]
  · rw [show 210 * k + 57 = 210 * k + (4 + 53) from rfl, b_res k 53 (by decide), c106, c107]
  · rw [show 210 * k + 58 = 210 * k + (4 + 54) from rfl, b_res k 54 (by decide), c108, c109]
  · rw [show 210 * k + 59 = 210 * k + (4 + 55) from rfl, b_res k 55 (by decide), c110, c111]

theorem a_closed7 (k : ℕ) :
    a (210 * k + 60) = 1060 * k + 302 ∧
    a (210 * k + 61) = 1060 * k + 307 ∧
    a (210 * k + 62) = 1060 * k + 313 ∧
    a (210 * k + 63) = 1060 * k + 317 ∧
    a (210 * k + 64) = 1060 * k + 323 ∧
    a (210 * k + 65) = 1060 * k + 330 ∧
    a (210 * k + 66) = 1060 * k + 333 ∧
    a (210 * k + 67) = 1060 * k + 337 := by
  obtain ⟨c112, c113, c114, c115, c116, c117, c118, c119, c120, c121, c122, c123, c124, c125, c126, c127⟩ := closedK7.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 210 * k + 60 = 210 * k + (4 + 56) from rfl, b_res k 56 (by decide), c112, c113]
  · rw [show 210 * k + 61 = 210 * k + (4 + 57) from rfl, b_res k 57 (by decide), c114, c115]
  · rw [show 210 * k + 62 = 210 * k + (4 + 58) from rfl, b_res k 58 (by decide), c116, c117]
  · rw [show 210 * k + 63 = 210 * k + (4 + 59) from rfl, b_res k 59 (by decide), c118, c119]
  · rw [show 210 * k + 64 = 210 * k + (4 + 60) from rfl, b_res k 60 (by decide), c120, c121]
  · rw [show 210 * k + 65 = 210 * k + (4 + 61) from rfl, b_res k 61 (by decide), c122, c123]
  · rw [show 210 * k + 66 = 210 * k + (4 + 62) from rfl, b_res k 62 (by decide), c124, c125]
  · rw [show 210 * k + 67 = 210 * k + (4 + 63) from rfl, b_res k 63 (by decide), c126, c127]

theorem a_closed8 (k : ℕ) :
    a (210 * k + 68) = 1060 * k + 344 ∧
    a (210 * k + 69) = 1060 * k + 348 ∧
    a (210 * k + 70) = 1060 * k + 353 ∧
    a (210 * k + 71) = 1060 * k + 360 ∧
    a (210 * k + 72) = 1060 * k + 363 ∧
    a (210 * k + 73) = 1060 * k + 367 ∧
    a (210 * k + 74) = 1060 * k + 374 ∧
    a (210 * k + 75) = 1060 * k + 378 := by
  obtain ⟨c128, c129, c130, c131, c132, c133, c134, c135, c136, c137, c138, c139, c140, c141, c142, c143⟩ := closedK8.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 210 * k + 68 = 210 * k + (4 + 64) from rfl, b_res k 64 (by decide), c128, c129]
  · rw [show 210 * k + 69 = 210 * k + (4 + 65) from rfl, b_res k 65 (by decide), c130, c131]
  · rw [show 210 * k + 70 = 210 * k + (4 + 66) from rfl, b_res k 66 (by decide), c132, c133]
  · rw [show 210 * k + 71 = 210 * k + (4 + 67) from rfl, b_res k 67 (by decide), c134, c135]
  · rw [show 210 * k + 72 = 210 * k + (4 + 68) from rfl, b_res k 68 (by decide), c136, c137]
  · rw [show 210 * k + 73 = 210 * k + (4 + 69) from rfl, b_res k 69 (by decide), c138, c139]
  · rw [show 210 * k + 74 = 210 * k + (4 + 70) from rfl, b_res k 70 (by decide), c140, c141]
  · rw [show 210 * k + 75 = 210 * k + (4 + 71) from rfl, b_res k 71 (by decide), c142, c143]

theorem a_closed9 (k : ℕ) :
    a (210 * k + 76) = 1060 * k + 383 ∧
    a (210 * k + 77) = 1060 * k + 391 ∧
    a (210 * k + 78) = 1060 * k + 394 ∧
    a (210 * k + 79) = 1060 * k + 397 ∧
    a (210 * k + 80) = 1060 * k + 405 ∧
    a (210 * k + 81) = 1060 * k + 409 ∧
    a (210 * k + 82) = 1060 * k + 412 ∧
    a (210 * k + 83) = 1060 * k + 420 := by
  obtain ⟨c144, c145, c146, c147, c148, c149, c150, c151, c152, c153, c154, c155, c156, c157, c158, c159⟩ := closedK9.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 210 * k + 76 = 210 * k + (4 + 72) from rfl, b_res k 72 (by decide), c144, c145]
  · rw [show 210 * k + 77 = 210 * k + (4 + 73) from rfl, b_res k 73 (by decide), c146, c147]
  · rw [show 210 * k + 78 = 210 * k + (4 + 74) from rfl, b_res k 74 (by decide), c148, c149]
  · rw [show 210 * k + 79 = 210 * k + (4 + 75) from rfl, b_res k 75 (by decide), c150, c151]
  · rw [show 210 * k + 80 = 210 * k + (4 + 76) from rfl, b_res k 76 (by decide), c152, c153]
  · rw [show 210 * k + 81 = 210 * k + (4 + 77) from rfl, b_res k 77 (by decide), c154, c155]
  · rw [show 210 * k + 82 = 210 * k + (4 + 78) from rfl, b_res k 78 (by decide), c156, c157]
  · rw [show 210 * k + 83 = 210 * k + (4 + 79) from rfl, b_res k 79 (by decide), c158, c159]

theorem a_closed10 (k : ℕ) :
    a (210 * k + 84) = 1060 * k + 425 ∧
    a (210 * k + 85) = 1060 * k + 427 ∧
    a (210 * k + 86) = 1060 * k + 434 ∧
    a (210 * k + 87) = 1060 * k + 441 ∧
    a (210 * k + 88) = 1060 * k + 444 ∧
    a (210 * k + 89) = 1060 * k + 449 ∧
    a (210 * k + 90) = 1060 * k + 455 ∧
    a (210 * k + 91) = 1060 * k + 459 := by
  obtain ⟨c160, c161, c162, c163, c164, c165, c166, c167, c168, c169, c170, c171, c172, c173, c174, c175⟩ := closedK10.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 210 * k + 84 = 210 * k + (4 + 80) from rfl, b_res k 80 (by decide), c160, c161]
  · rw [show 210 * k + 85 = 210 * k + (4 + 81) from rfl, b_res k 81 (by decide), c162, c163]
  · rw [show 210 * k + 86 = 210 * k + (4 + 82) from rfl, b_res k 82 (by decide), c164, c165]
  · rw [show 210 * k + 87 = 210 * k + (4 + 83) from rfl, b_res k 83 (by decide), c166, c167]
  · rw [show 210 * k + 88 = 210 * k + (4 + 84) from rfl, b_res k 84 (by decide), c168, c169]
  · rw [show 210 * k + 89 = 210 * k + (4 + 85) from rfl, b_res k 85 (by decide), c170, c171]
  · rw [show 210 * k + 90 = 210 * k + (4 + 86) from rfl, b_res k 86 (by decide), c172, c173]
  · rw [show 210 * k + 91 = 210 * k + (4 + 87) from rfl, b_res k 87 (by decide), c174, c175]

theorem a_closed11 (k : ℕ) :
    a (210 * k + 92) = 1060 * k + 463 ∧
    a (210 * k + 93) = 1060 * k + 469 ∧
    a (210 * k + 94) = 1060 * k + 476 ∧
    a (210 * k + 95) = 1060 * k + 480 ∧
    a (210 * k + 96) = 1060 * k + 483 ∧
    a (210 * k + 97) = 1060 * k + 490 ∧
    a (210 * k + 98) = 1060 * k + 496 ∧
    a (210 * k + 99) = 1060 * k + 498 := by
  obtain ⟨c176, c177, c178, c179, c180, c181, c182, c183, c184, c185, c186, c187, c188, c189, c190, c191⟩ := closedK11.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 210 * k + 92 = 210 * k + (4 + 88) from rfl, b_res k 88 (by decide), c176, c177]
  · rw [show 210 * k + 93 = 210 * k + (4 + 89) from rfl, b_res k 89 (by decide), c178, c179]
  · rw [show 210 * k + 94 = 210 * k + (4 + 90) from rfl, b_res k 90 (by decide), c180, c181]
  · rw [show 210 * k + 95 = 210 * k + (4 + 91) from rfl, b_res k 91 (by decide), c182, c183]
  · rw [show 210 * k + 96 = 210 * k + (4 + 92) from rfl, b_res k 92 (by decide), c184, c185]
  · rw [show 210 * k + 97 = 210 * k + (4 + 93) from rfl, b_res k 93 (by decide), c186, c187]
  · rw [show 210 * k + 98 = 210 * k + (4 + 94) from rfl, b_res k 94 (by decide), c188, c189]
  · rw [show 210 * k + 99 = 210 * k + (4 + 95) from rfl, b_res k 95 (by decide), c190, c191]

theorem a_closed12 (k : ℕ) :
    a (210 * k + 100) = 1060 * k + 505 ∧
    a (210 * k + 101) = 1060 * k + 513 ∧
    a (210 * k + 102) = 1060 * k + 513 ∧
    a (210 * k + 103) = 1060 * k + 517 ∧
    a (210 * k + 104) = 1060 * k + 527 ∧
    a (210 * k + 105) = 1060 * k + 530 ∧
    a (210 * k + 106) = 1060 * k + 533 ∧
    a (210 * k + 107) = 1060 * k + 543 := by
  obtain ⟨c192, c193, c194, c195, c196, c197, c198, c199, c200, c201, c202, c203, c204, c205, c206, c207⟩ := closedK12.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 210 * k + 100 = 210 * k + (4 + 96) from rfl, b_res k 96 (by decide), c192, c193]
  · rw [show 210 * k + 101 = 210 * k + (4 + 97) from rfl, b_res k 97 (by decide), c194, c195]
  · rw [show 210 * k + 102 = 210 * k + (4 + 98) from rfl, b_res k 98 (by decide), c196, c197]
  · rw [show 210 * k + 103 = 210 * k + (4 + 99) from rfl, b_res k 99 (by decide), c198, c199]
  · rw [show 210 * k + 104 = 210 * k + (4 + 100) from rfl, b_res k 100 (by decide), c200, c201]
  · rw [show 210 * k + 105 = 210 * k + (4 + 101) from rfl, b_res k 101 (by decide), c202, c203]
  · rw [show 210 * k + 106 = 210 * k + (4 + 102) from rfl, b_res k 102 (by decide), c204, c205]
  · rw [show 210 * k + 107 = 210 * k + (4 + 103) from rfl, b_res k 103 (by decide), c206, c207]

theorem a_closed13 (k : ℕ) :
    a (210 * k + 108) = 1060 * k + 547 ∧
    a (210 * k + 109) = 1060 * k + 547 ∧
    a (210 * k + 110) = 1060 * k + 555 ∧
    a (210 * k + 111) = 1060 * k + 562 ∧
    a (210 * k + 112) = 1060 * k + 564 ∧
    a (210 * k + 113) = 1060 * k + 570 ∧
    a (210 * k + 114) = 1060 * k + 577 ∧
    a (210 * k + 115) = 1060 * k + 580 := by
  obtain ⟨c208, c209, c210, c211, c212, c213, c214, c215, c216, c217, c218, c219, c220, c221, c222, c223⟩ := closedK13.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 210 * k + 108 = 210 * k + (4 + 104) from rfl, b_res k 104 (by decide), c208, c209]
  · rw [show 210 * k + 109 = 210 * k + (4 + 105) from rfl, b_res k 105 (by decide), c210, c211]
  · rw [show 210 * k + 110 = 210 * k + (4 + 106) from rfl, b_res k 106 (by decide), c212, c213]
  · rw [show 210 * k + 111 = 210 * k + (4 + 107) from rfl, b_res k 107 (by decide), c214, c215]
  · rw [show 210 * k + 112 = 210 * k + (4 + 108) from rfl, b_res k 108 (by decide), c216, c217]
  · rw [show 210 * k + 113 = 210 * k + (4 + 109) from rfl, b_res k 109 (by decide), c218, c219]
  · rw [show 210 * k + 114 = 210 * k + (4 + 110) from rfl, b_res k 110 (by decide), c220, c221]
  · rw [show 210 * k + 115 = 210 * k + (4 + 111) from rfl, b_res k 111 (by decide), c222, c223]

theorem a_closed14 (k : ℕ) :
    a (210 * k + 116) = 1060 * k + 584 ∧
    a (210 * k + 117) = 1060 * k + 591 ∧
    a (210 * k + 118) = 1060 * k + 597 ∧
    a (210 * k + 119) = 1060 * k + 601 ∧
    a (210 * k + 120) = 1060 * k + 605 ∧
    a (210 * k + 121) = 1060 * k + 611 ∧
    a (210 * k + 122) = 1060 * k + 616 ∧
    a (210 * k + 123) = 1060 * k + 619 := by
  obtain ⟨c224, c225, c226, c227, c228, c229, c230, c231, c232, c233, c234, c235, c236, c237, c238, c239⟩ := closedK14.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 210 * k + 116 = 210 * k + (4 + 112) from rfl, b_res k 112 (by decide), c224, c225]
  · rw [show 210 * k + 117 = 210 * k + (4 + 113) from rfl, b_res k 113 (by decide), c226, c227]
  · rw [show 210 * k + 118 = 210 * k + (4 + 114) from rfl, b_res k 114 (by decide), c228, c229]
  · rw [show 210 * k + 119 = 210 * k + (4 + 115) from rfl, b_res k 115 (by decide), c230, c231]
  · rw [show 210 * k + 120 = 210 * k + (4 + 116) from rfl, b_res k 116 (by decide), c232, c233]
  · rw [show 210 * k + 121 = 210 * k + (4 + 117) from rfl, b_res k 117 (by decide), c234, c235]
  · rw [show 210 * k + 122 = 210 * k + (4 + 118) from rfl, b_res k 118 (by decide), c236, c237]
  · rw [show 210 * k + 123 = 210 * k + (4 + 119) from rfl, b_res k 119 (by decide), c238, c239]

theorem a_closed15 (k : ℕ) :
    a (210 * k + 124) = 1060 * k + 626 ∧
    a (210 * k + 125) = 1060 * k + 633 ∧
    a (210 * k + 126) = 1060 * k + 635 ∧
    a (210 * k + 127) = 1060 * k + 640 ∧
    a (210 * k + 128) = 1060 * k + 648 ∧
    a (210 * k + 129) = 1060 * k + 651 ∧
    a (210 * k + 130) = 1060 * k + 655 ∧
    a (210 * k + 131) = 1060 * k + 663 := by
  obtain ⟨c240, c241, c242, c243, c244, c245, c246, c247, c248, c249, c250, c251, c252, c253, c254, c255⟩ := closedK15.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 210 * k + 124 = 210 * k + (4 + 120) from rfl, b_res k 120 (by decide), c240, c241]
  · rw [show 210 * k + 125 = 210 * k + (4 + 121) from rfl, b_res k 121 (by decide), c242, c243]
  · rw [show 210 * k + 126 = 210 * k + (4 + 122) from rfl, b_res k 122 (by decide), c244, c245]
  · rw [show 210 * k + 127 = 210 * k + (4 + 123) from rfl, b_res k 123 (by decide), c246, c247]
  · rw [show 210 * k + 128 = 210 * k + (4 + 124) from rfl, b_res k 124 (by decide), c248, c249]
  · rw [show 210 * k + 129 = 210 * k + (4 + 125) from rfl, b_res k 125 (by decide), c250, c251]
  · rw [show 210 * k + 130 = 210 * k + (4 + 126) from rfl, b_res k 126 (by decide), c252, c253]
  · rw [show 210 * k + 131 = 210 * k + (4 + 127) from rfl, b_res k 127 (by decide), c254, c255]

theorem a_closed16 (k : ℕ) :
    a (210 * k + 132) = 1060 * k + 666 ∧
    a (210 * k + 133) = 1060 * k + 669 ∧
    a (210 * k + 134) = 1060 * k + 677 ∧
    a (210 * k + 135) = 1060 * k + 682 ∧
    a (210 * k + 136) = 1060 * k + 686 ∧
    a (210 * k + 137) = 1060 * k + 693 ∧
    a (210 * k + 138) = 1060 * k + 697 ∧
    a (210 * k + 139) = 1060 * k + 700 := by
  obtain ⟨c256, c257, c258, c259, c260, c261, c262, c263, c264, c265, c266, c267, c268, c269, c270, c271⟩ := closedK16.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 210 * k + 132 = 210 * k + (4 + 128) from rfl, b_res k 128 (by decide), c256, c257]
  · rw [show 210 * k + 133 = 210 * k + (4 + 129) from rfl, b_res k 129 (by decide), c258, c259]
  · rw [show 210 * k + 134 = 210 * k + (4 + 130) from rfl, b_res k 130 (by decide), c260, c261]
  · rw [show 210 * k + 135 = 210 * k + (4 + 131) from rfl, b_res k 131 (by decide), c262, c263]
  · rw [show 210 * k + 136 = 210 * k + (4 + 132) from rfl, b_res k 132 (by decide), c264, c265]
  · rw [show 210 * k + 137 = 210 * k + (4 + 133) from rfl, b_res k 133 (by decide), c266, c267]
  · rw [show 210 * k + 138 = 210 * k + (4 + 134) from rfl, b_res k 134 (by decide), c268, c269]
  · rw [show 210 * k + 139 = 210 * k + (4 + 135) from rfl, b_res k 135 (by decide), c270, c271]

theorem a_closed17 (k : ℕ) :
    a (210 * k + 140) = 1060 * k + 707 ∧
    a (210 * k + 141) = 1060 * k + 712 ∧
    a (210 * k + 142) = 1060 * k + 716 ∧
    a (210 * k + 143) = 1060 * k + 723 ∧
    a (210 * k + 144) = 1060 * k + 727 ∧
    a (210 * k + 145) = 1060 * k + 730 ∧
    a (210 * k + 146) = 1060 * k + 737 ∧
    a (210 * k + 147) = 1060 * k + 743 := by
  obtain ⟨c272, c273, c274, c275, c276, c277, c278, c279, c280, c281, c282, c283, c284, c285, c286, c287⟩ := closedK17.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 210 * k + 140 = 210 * k + (4 + 136) from rfl, b_res k 136 (by decide), c272, c273]
  · rw [show 210 * k + 141 = 210 * k + (4 + 137) from rfl, b_res k 137 (by decide), c274, c275]
  · rw [show 210 * k + 142 = 210 * k + (4 + 138) from rfl, b_res k 138 (by decide), c276, c277]
  · rw [show 210 * k + 143 = 210 * k + (4 + 139) from rfl, b_res k 139 (by decide), c278, c279]
  · rw [show 210 * k + 144 = 210 * k + (4 + 140) from rfl, b_res k 140 (by decide), c280, c281]
  · rw [show 210 * k + 145 = 210 * k + (4 + 141) from rfl, b_res k 141 (by decide), c282, c283]
  · rw [show 210 * k + 146 = 210 * k + (4 + 142) from rfl, b_res k 142 (by decide), c284, c285]
  · rw [show 210 * k + 147 = 210 * k + (4 + 143) from rfl, b_res k 143 (by decide), c286, c287]

theorem a_closed18 (k : ℕ) :
    a (210 * k + 148) = 1060 * k + 747 ∧
    a (210 * k + 149) = 1060 * k + 753 ∧
    a (210 * k + 150) = 1060 * k + 758 ∧
    a (210 * k + 151) = 1060 * k + 761 ∧
    a (210 * k + 152) = 1060 * k + 766 ∧
    a (210 * k + 153) = 1060 * k + 772 ∧
    a (210 * k + 154) = 1060 * k + 778 ∧
    a (210 * k + 155) = 1060 * k + 783 := by
  obtain ⟨c288, c289, c290, c291, c292, c293, c294, c295, c296, c297, c298, c299, c300, c301, c302, c303⟩ := closedK18.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 210 * k + 148 = 210 * k + (4 + 144) from rfl, b_res k 144 (by decide), c288, c289]
  · rw [show 210 * k + 149 = 210 * k + (4 + 145) from rfl, b_res k 145 (by decide), c290, c291]
  · rw [show 210 * k + 150 = 210 * k + (4 + 146) from rfl, b_res k 146 (by decide), c292, c293]
  · rw [show 210 * k + 151 = 210 * k + (4 + 147) from rfl, b_res k 147 (by decide), c294, c295]
  · rw [show 210 * k + 152 = 210 * k + (4 + 148) from rfl, b_res k 148 (by decide), c296, c297]
  · rw [show 210 * k + 153 = 210 * k + (4 + 149) from rfl, b_res k 149 (by decide), c298, c299]
  · rw [show 210 * k + 154 = 210 * k + (4 + 150) from rfl, b_res k 150 (by decide), c300, c301]
  · rw [show 210 * k + 155 = 210 * k + (4 + 151) from rfl, b_res k 151 (by decide), c302, c303]

theorem a_closed19 (k : ℕ) :
    a (210 * k + 156) = 1060 * k + 787 ∧
    a (210 * k + 157) = 1060 * k + 793 ∧
    a (210 * k + 158) = 1060 * k + 798 ∧
    a (210 * k + 159) = 1060 * k + 801 ∧
    a (210 * k + 160) = 1060 * k + 808 ∧
    a (210 * k + 161) = 1060 * k + 815 ∧
    a (210 * k + 162) = 1060 * k + 816 ∧
    a (210 * k + 163) = 1060 * k + 821 := by
  obtain ⟨c304, c305, c306, c307, c308, c309, c310, c311, c312, c313, c314, c315, c316, c317, c318, c319⟩ := closedK19.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 210 * k + 156 = 210 * k + (4 + 152) from rfl, b_res k 152 (by decide), c304, c305]
  · rw [show 210 * k + 157 = 210 * k + (4 + 153) from rfl, b_res k 153 (by decide), c306, c307]
  · rw [show 210 * k + 158 = 210 * k + (4 + 154) from rfl, b_res k 154 (by decide), c308, c309]
  · rw [show 210 * k + 159 = 210 * k + (4 + 155) from rfl, b_res k 155 (by decide), c310, c311]
  · rw [show 210 * k + 160 = 210 * k + (4 + 156) from rfl, b_res k 156 (by decide), c312, c313]
  · rw [show 210 * k + 161 = 210 * k + (4 + 157) from rfl, b_res k 157 (by decide), c314, c315]
  · rw [show 210 * k + 162 = 210 * k + (4 + 158) from rfl, b_res k 158 (by decide), c316, c317]
  · rw [show 210 * k + 163 = 210 * k + (4 + 159) from rfl, b_res k 159 (by decide), c318, c319]

theorem a_closed20 (k : ℕ) :
    a (210 * k + 164) = 1060 * k + 830 ∧
    a (210 * k + 165) = 1060 * k + 832 ∧
    a (210 * k + 166) = 1060 * k + 836 ∧
    a (210 * k + 167) = 1060 * k + 846 ∧
    a (210 * k + 168) = 1060 * k + 849 ∧
    a (210 * k + 169) = 1060 * k + 850 ∧
    a (210 * k + 170) = 1060 * k + 859 ∧
    a (210 * k + 171) = 1060 * k + 865 := by
  obtain ⟨c320, c321, c322, c323, c324, c325, c326, c327, c328, c329, c330, c331, c332, c333, c334, c335⟩ := closedK20.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 210 * k + 164 = 210 * k + (4 + 160) from rfl, b_res k 160 (by decide), c320, c321]
  · rw [show 210 * k + 165 = 210 * k + (4 + 161) from rfl, b_res k 161 (by decide), c322, c323]
  · rw [show 210 * k + 166 = 210 * k + (4 + 162) from rfl, b_res k 162 (by decide), c324, c325]
  · rw [show 210 * k + 167 = 210 * k + (4 + 163) from rfl, b_res k 163 (by decide), c326, c327]
  · rw [show 210 * k + 168 = 210 * k + (4 + 164) from rfl, b_res k 164 (by decide), c328, c329]
  · rw [show 210 * k + 169 = 210 * k + (4 + 165) from rfl, b_res k 165 (by decide), c330, c331]
  · rw [show 210 * k + 170 = 210 * k + (4 + 166) from rfl, b_res k 166 (by decide), c332, c333]
  · rw [show 210 * k + 171 = 210 * k + (4 + 167) from rfl, b_res k 167 (by decide), c334, c335]

theorem a_closed21 (k : ℕ) :
    a (210 * k + 172) = 1060 * k + 866 ∧
    a (210 * k + 173) = 1060 * k + 873 ∧
    a (210 * k + 174) = 1060 * k + 880 ∧
    a (210 * k + 175) = 1060 * k + 882 ∧
    a (210 * k + 176) = 1060 * k + 887 ∧
    a (210 * k + 177) = 1060 * k + 895 ∧
    a (210 * k + 178) = 1060 * k + 900 ∧
    a (210 * k + 179) = 1060 * k + 903 := by
  obtain ⟨c336, c337, c338, c339, c340, c341, c342, c343, c344, c345, c346, c347, c348, c349, c350, c351⟩ := closedK21.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 210 * k + 172 = 210 * k + (4 + 168) from rfl, b_res k 168 (by decide), c336, c337]
  · rw [show 210 * k + 173 = 210 * k + (4 + 169) from rfl, b_res k 169 (by decide), c338, c339]
  · rw [show 210 * k + 174 = 210 * k + (4 + 170) from rfl, b_res k 170 (by decide), c340, c341]
  · rw [show 210 * k + 175 = 210 * k + (4 + 171) from rfl, b_res k 171 (by decide), c342, c343]
  · rw [show 210 * k + 176 = 210 * k + (4 + 172) from rfl, b_res k 172 (by decide), c344, c345]
  · rw [show 210 * k + 177 = 210 * k + (4 + 173) from rfl, b_res k 173 (by decide), c346, c347]
  · rw [show 210 * k + 178 = 210 * k + (4 + 174) from rfl, b_res k 174 (by decide), c348, c349]
  · rw [show 210 * k + 179 = 210 * k + (4 + 175) from rfl, b_res k 175 (by decide), c350, c351]

theorem a_closed22 (k : ℕ) :
    a (210 * k + 180) = 1060 * k + 908 ∧
    a (210 * k + 181) = 1060 * k + 914 ∧
    a (210 * k + 182) = 1060 * k + 918 ∧
    a (210 * k + 183) = 1060 * k + 922 ∧
    a (210 * k + 184) = 1060 * k + 930 ∧
    a (210 * k + 185) = 1060 * k + 936 ∧
    a (210 * k + 186) = 1060 * k + 937 ∧
    a (210 * k + 187) = 1060 * k + 943 := by
  obtain ⟨c352, c353, c354, c355, c356, c357, c358, c359, c360, c361, c362, c363, c364, c365, c366, c367⟩ := closedK22.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 210 * k + 180 = 210 * k + (4 + 176) from rfl, b_res k 176 (by decide), c352, c353]
  · rw [show 210 * k + 181 = 210 * k + (4 + 177) from rfl, b_res k 177 (by decide), c354, c355]
  · rw [show 210 * k + 182 = 210 * k + (4 + 178) from rfl, b_res k 178 (by decide), c356, c357]
  · rw [show 210 * k + 183 = 210 * k + (4 + 179) from rfl, b_res k 179 (by decide), c358, c359]
  · rw [show 210 * k + 184 = 210 * k + (4 + 180) from rfl, b_res k 180 (by decide), c360, c361]
  · rw [show 210 * k + 185 = 210 * k + (4 + 181) from rfl, b_res k 181 (by decide), c362, c363]
  · rw [show 210 * k + 186 = 210 * k + (4 + 182) from rfl, b_res k 182 (by decide), c364, c365]
  · rw [show 210 * k + 187 = 210 * k + (4 + 183) from rfl, b_res k 183 (by decide), c366, c367]

theorem a_closed23 (k : ℕ) :
    a (210 * k + 188) = 1060 * k + 951 ∧
    a (210 * k + 189) = 1060 * k + 953 ∧
    a (210 * k + 190) = 1060 * k + 958 ∧
    a (210 * k + 191) = 1060 * k + 967 ∧
    a (210 * k + 192) = 1060 * k + 969 ∧
    a (210 * k + 193) = 1060 * k + 971 ∧
    a (210 * k + 194) = 1060 * k + 980 ∧
    a (210 * k + 195) = 1060 * k + 985 := by
  obtain ⟨c368, c369, c370, c371, c372, c373, c374, c375, c376, c377, c378, c379, c380, c381, c382, c383⟩ := closedK23.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 210 * k + 188 = 210 * k + (4 + 184) from rfl, b_res k 184 (by decide), c368, c369]
  · rw [show 210 * k + 189 = 210 * k + (4 + 185) from rfl, b_res k 185 (by decide), c370, c371]
  · rw [show 210 * k + 190 = 210 * k + (4 + 186) from rfl, b_res k 186 (by decide), c372, c373]
  · rw [show 210 * k + 191 = 210 * k + (4 + 187) from rfl, b_res k 187 (by decide), c374, c375]
  · rw [show 210 * k + 192 = 210 * k + (4 + 188) from rfl, b_res k 188 (by decide), c376, c377]
  · rw [show 210 * k + 193 = 210 * k + (4 + 189) from rfl, b_res k 189 (by decide), c378, c379]
  · rw [show 210 * k + 194 = 210 * k + (4 + 190) from rfl, b_res k 190 (by decide), c380, c381]
  · rw [show 210 * k + 195 = 210 * k + (4 + 191) from rfl, b_res k 191 (by decide), c382, c383]

theorem a_closed24 (k : ℕ) :
    a (210 * k + 196) = 1060 * k + 988 ∧
    a (210 * k + 197) = 1060 * k + 996 ∧
    a (210 * k + 198) = 1060 * k + 1001 ∧
    a (210 * k + 199) = 1060 * k + 1003 ∧
    a (210 * k + 200) = 1060 * k + 1009 ∧
    a (210 * k + 201) = 1060 * k + 1015 ∧
    a (210 * k + 202) = 1060 * k + 1019 ∧
    a (210 * k + 203) = 1060 * k + 1025 := by
  obtain ⟨c384, c385, c386, c387, c388, c389, c390, c391, c392, c393, c394, c395, c396, c397, c398, c399⟩ := closedK24.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 210 * k + 196 = 210 * k + (4 + 192) from rfl, b_res k 192 (by decide), c384, c385]
  · rw [show 210 * k + 197 = 210 * k + (4 + 193) from rfl, b_res k 193 (by decide), c386, c387]
  · rw [show 210 * k + 198 = 210 * k + (4 + 194) from rfl, b_res k 194 (by decide), c388, c389]
  · rw [show 210 * k + 199 = 210 * k + (4 + 195) from rfl, b_res k 195 (by decide), c390, c391]
  · rw [show 210 * k + 200 = 210 * k + (4 + 196) from rfl, b_res k 196 (by decide), c392, c393]
  · rw [show 210 * k + 201 = 210 * k + (4 + 197) from rfl, b_res k 197 (by decide), c394, c395]
  · rw [show 210 * k + 202 = 210 * k + (4 + 198) from rfl, b_res k 198 (by decide), c396, c397]
  · rw [show 210 * k + 203 = 210 * k + (4 + 199) from rfl, b_res k 199 (by decide), c398, c399]

theorem a_closed25 (k : ℕ) :
    a (210 * k + 204) = 1060 * k + 1030 ∧
    a (210 * k + 205) = 1060 * k + 1034 ∧
    a (210 * k + 206) = 1060 * k + 1040 ∧
    a (210 * k + 207) = 1060 * k + 1045 ∧
    a (210 * k + 208) = 1060 * k + 1050 ∧
    a (210 * k + 209) = 1060 * k + 1056 ∧
    a (210 * k + 210) = 1060 * k + 1060 ∧
    a (210 * k + 211) = 1060 * k + 1064 := by
  obtain ⟨c400, c401, c402, c403, c404, c405, c406, c407, c408, c409, c410, c411, c412, c413, c414, c415⟩ := closedK25.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 210 * k + 204 = 210 * k + (4 + 200) from rfl, b_res k 200 (by decide), c400, c401]
  · rw [show 210 * k + 205 = 210 * k + (4 + 201) from rfl, b_res k 201 (by decide), c402, c403]
  · rw [show 210 * k + 206 = 210 * k + (4 + 202) from rfl, b_res k 202 (by decide), c404, c405]
  · rw [show 210 * k + 207 = 210 * k + (4 + 203) from rfl, b_res k 203 (by decide), c406, c407]
  · rw [show 210 * k + 208 = 210 * k + (4 + 204) from rfl, b_res k 204 (by decide), c408, c409]
  · rw [show 210 * k + 209 = 210 * k + (4 + 205) from rfl, b_res k 205 (by decide), c410, c411]
  · rw [show 210 * k + 210 = 210 * k + (4 + 206) from rfl, b_res k 206 (by decide), c412, c413]
  · rw [show 210 * k + 211 = 210 * k + (4 + 207) from rfl, b_res k 207 (by decide), c414, c415]

theorem a_closed26 (k : ℕ) :
    a (210 * k + 212) = 1060 * k + 1070 ∧
    a (210 * k + 213) = 1060 * k + 1075 := by
  obtain ⟨c416, c417, c418, c419⟩ := closedK26.down
  simp only [a_eq_b]
  refine ⟨?_, ?_⟩
  · rw [show 210 * k + 212 = 210 * k + (4 + 208) from rfl, b_res k 208 (by decide), c416, c417]
  · rw [show 210 * k + 213 = 210 * k + (4 + 209) from rfl, b_res k 209 (by decide), c418, c419]


def controlsK : PLift ((List.range 50).map b = [1, 4, 9, 14, 20, 26, 30, 35, 41, 45, 51, 57, 59, 64, 72, 75, 80, 89, 91, 93, 102, 107, 109, 117, 123, 124, 130, 138, 142, 146, 152, 157, 160, 165, 173, 178, 180, 187, 194, 195, 201, 210, 211, 214, 224, 228, 230, 239, 244, 245]) :=
  ⟨by decide +kernel⟩

/-- Controls: the entry's data a(0..49). -/
theorem controls : (List.range 50).map a =
    [1, 4, 9, 14, 20, 26, 30, 35, 41, 45, 51, 57, 59, 64, 72, 75, 80, 89, 91, 93, 102, 107, 109, 117, 123, 124, 130, 138, 142, 146, 152, 157, 160, 165, 173, 178, 180, 187, 194, 195, 201, 210, 211, 214, 224, 228, 230, 239, 244, 245] := by
  rw [show a = b from funext a_eq_b]
  exact controlsK.down

/-! The steps satisfy the recurrence, on one period of the residues (negative terms moved across). -/

def drec_baseK : PLift (∀ t : ℕ, t < 210 → dv (t + 16) + 3 * dv (t + 14) + 5 * dv (t + 12) + 4 * dv (t + 10) + 4 * dv (t + 8) + 4 * dv (t + 6) + 5 * dv (t + 4) + 3 * dv (t + 2) + dv (t + 0) = 2 * dv (t + 15) + 4 * dv (t + 13) + 5 * dv (t + 11) + 4 * dv (t + 9) + 4 * dv (t + 7) + 5 * dv (t + 5) + 4 * dv (t + 3) + 2 * dv (t + 1)) :=
  ⟨by decide +kernel⟩

theorem drec_base : ∀ t : ℕ, t < 210 → dv (t + 16) + 3 * dv (t + 14) + 5 * dv (t + 12) + 4 * dv (t + 10) + 4 * dv (t + 8) + 4 * dv (t + 6) + 5 * dv (t + 4) + 3 * dv (t + 2) + dv (t + 0) = 2 * dv (t + 15) + 4 * dv (t + 13) + 5 * dv (t + 11) + 4 * dv (t + 9) + 4 * dv (t + 7) + 5 * dv (t + 5) + 4 * dv (t + 3) + 2 * dv (t + 1) := drec_baseK.down

theorem drec (t : ℕ) : (dv (t + 16) : ℤ) = 2 * (dv (t + 15) : ℤ) - 3 * (dv (t + 14) : ℤ) + 4 * (dv (t + 13) : ℤ) - 5 * (dv (t + 12) : ℤ) + 5 * (dv (t + 11) : ℤ) - 4 * (dv (t + 10) : ℤ) + 4 * (dv (t + 9) : ℤ) - 4 * (dv (t + 8) : ℤ) + 4 * (dv (t + 7) : ℤ) - 4 * (dv (t + 6) : ℤ) + 5 * (dv (t + 5) : ℤ) - 5 * (dv (t + 4) : ℤ) + 4 * (dv (t + 3) : ℤ) - 3 * (dv (t + 2) : ℤ) + 2 * (dv (t + 1) : ℤ) - (dv (t + 0) : ℤ) := by
  have e : ∀ o : ℕ, dv (t + o) = dv (t % 210 + o) := fun o => by
    rw [dv, dv, Nat.mod_add_mod]
  rw [e 0, e 1, e 2, e 3, e 4, e 5, e 6, e 7, e 8, e 9, e 10, e 11, e 12, e 13, e 14, e 15, e 16]
  have h := congrArg (Nat.cast : ℕ → ℤ) (drec_base (t % 210) (Nat.mod_lt _ (by norm_num)))
  push_cast at h
  linarith

/-! The recurrence on its first 210 terms, by the kernel (negative terms moved across). -/

def recur_baseK : PLift (∀ q : ℕ, q < 210 → b (q + 20) + 3 * b (q + 18) + 5 * b (q + 16) + 4 * b (q + 14) + 4 * b (q + 12) + 4 * b (q + 10) + 5 * b (q + 8) + 3 * b (q + 6) + b (q + 4) = 2 * b (q + 19) + 4 * b (q + 17) + 5 * b (q + 15) + 4 * b (q + 13) + 4 * b (q + 11) + 5 * b (q + 9) + 4 * b (q + 7) + 2 * b (q + 5)) :=
  ⟨by decide +kernel⟩

theorem recur_base : ∀ q : ℕ, q < 210 → b (q + 20) + 3 * b (q + 18) + 5 * b (q + 16) + 4 * b (q + 14) + 4 * b (q + 12) + 4 * b (q + 10) + 5 * b (q + 8) + 3 * b (q + 6) + b (q + 4) = 2 * b (q + 19) + 4 * b (q + 17) + 5 * b (q + 15) + 4 * b (q + 13) + 4 * b (q + 11) + 5 * b (q + 9) + 4 * b (q + 7) + 2 * b (q + 5) := recur_baseK.down

theorem b_recur (q : ℕ) : (b (q + 20) : ℤ) = 2 * b (q + 19) - 3 * b (q + 18) + 4 * b (q + 17) - 5 * b (q + 16) + 5 * b (q + 15) - 4 * b (q + 14) + 4 * b (q + 13) - 4 * b (q + 12) + 4 * b (q + 11) - 4 * b (q + 10) + 5 * b (q + 9) - 5 * b (q + 8) + 4 * b (q + 7) - 3 * b (q + 6) + 2 * b (q + 5) - b (q + 4) := by
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    rcases (show q < 210 ∨ 210 ≤ q by omega) with hq | hq
    · have h := congrArg (Nat.cast : ℕ → ℤ) (recur_base q hq)
      push_cast at h
      linarith
    · obtain ⟨v, rfl⟩ : ∃ v, q = v + 210 := ⟨q - 210, by omega⟩
      have h0 : (b (v + 20) : ℤ) = 2 * b (v + 19) - 3 * b (v + 18) + 4 * b (v + 17) - 5 * b (v + 16) + 5 * b (v + 15) - 4 * b (v + 14) + 4 * b (v + 13) - 4 * b (v + 12) + 4 * b (v + 11) - 4 * b (v + 10) + 5 * b (v + 9) - 5 * b (v + 8) + 4 * b (v + 7) - 3 * b (v + 6) + 2 * b (v + 5) - b (v + 4) := ih (v + 0) (by omega)
      have hd := drec v
      have s4 : (b (v + 214) : ℤ) = b (v + 4) + dv (v + 0) := by
        have h := b_step (v + 4) (le_trans (by decide : 4 ≤ 4) (Nat.le_add_left _ v))
        rw [show v + 4 + 210 = v + 214 from Nat.add_assoc _ _ _,
          show v + 4 - 4 = v + 0 from Nat.add_sub_assoc (by decide : 4 ≤ 4) v] at h
        exact_mod_cast h
      have s5 : (b (v + 215) : ℤ) = b (v + 5) + dv (v + 1) := by
        have h := b_step (v + 5) (le_trans (by decide : 4 ≤ 5) (Nat.le_add_left _ v))
        rw [show v + 5 + 210 = v + 215 from Nat.add_assoc _ _ _,
          show v + 5 - 4 = v + 1 from Nat.add_sub_assoc (by decide : 4 ≤ 5) v] at h
        exact_mod_cast h
      have s6 : (b (v + 216) : ℤ) = b (v + 6) + dv (v + 2) := by
        have h := b_step (v + 6) (le_trans (by decide : 4 ≤ 6) (Nat.le_add_left _ v))
        rw [show v + 6 + 210 = v + 216 from Nat.add_assoc _ _ _,
          show v + 6 - 4 = v + 2 from Nat.add_sub_assoc (by decide : 4 ≤ 6) v] at h
        exact_mod_cast h
      have s7 : (b (v + 217) : ℤ) = b (v + 7) + dv (v + 3) := by
        have h := b_step (v + 7) (le_trans (by decide : 4 ≤ 7) (Nat.le_add_left _ v))
        rw [show v + 7 + 210 = v + 217 from Nat.add_assoc _ _ _,
          show v + 7 - 4 = v + 3 from Nat.add_sub_assoc (by decide : 4 ≤ 7) v] at h
        exact_mod_cast h
      have s8 : (b (v + 218) : ℤ) = b (v + 8) + dv (v + 4) := by
        have h := b_step (v + 8) (le_trans (by decide : 4 ≤ 8) (Nat.le_add_left _ v))
        rw [show v + 8 + 210 = v + 218 from Nat.add_assoc _ _ _,
          show v + 8 - 4 = v + 4 from Nat.add_sub_assoc (by decide : 4 ≤ 8) v] at h
        exact_mod_cast h
      have s9 : (b (v + 219) : ℤ) = b (v + 9) + dv (v + 5) := by
        have h := b_step (v + 9) (le_trans (by decide : 4 ≤ 9) (Nat.le_add_left _ v))
        rw [show v + 9 + 210 = v + 219 from Nat.add_assoc _ _ _,
          show v + 9 - 4 = v + 5 from Nat.add_sub_assoc (by decide : 4 ≤ 9) v] at h
        exact_mod_cast h
      have s10 : (b (v + 220) : ℤ) = b (v + 10) + dv (v + 6) := by
        have h := b_step (v + 10) (le_trans (by decide : 4 ≤ 10) (Nat.le_add_left _ v))
        rw [show v + 10 + 210 = v + 220 from Nat.add_assoc _ _ _,
          show v + 10 - 4 = v + 6 from Nat.add_sub_assoc (by decide : 4 ≤ 10) v] at h
        exact_mod_cast h
      have s11 : (b (v + 221) : ℤ) = b (v + 11) + dv (v + 7) := by
        have h := b_step (v + 11) (le_trans (by decide : 4 ≤ 11) (Nat.le_add_left _ v))
        rw [show v + 11 + 210 = v + 221 from Nat.add_assoc _ _ _,
          show v + 11 - 4 = v + 7 from Nat.add_sub_assoc (by decide : 4 ≤ 11) v] at h
        exact_mod_cast h
      have s12 : (b (v + 222) : ℤ) = b (v + 12) + dv (v + 8) := by
        have h := b_step (v + 12) (le_trans (by decide : 4 ≤ 12) (Nat.le_add_left _ v))
        rw [show v + 12 + 210 = v + 222 from Nat.add_assoc _ _ _,
          show v + 12 - 4 = v + 8 from Nat.add_sub_assoc (by decide : 4 ≤ 12) v] at h
        exact_mod_cast h
      have s13 : (b (v + 223) : ℤ) = b (v + 13) + dv (v + 9) := by
        have h := b_step (v + 13) (le_trans (by decide : 4 ≤ 13) (Nat.le_add_left _ v))
        rw [show v + 13 + 210 = v + 223 from Nat.add_assoc _ _ _,
          show v + 13 - 4 = v + 9 from Nat.add_sub_assoc (by decide : 4 ≤ 13) v] at h
        exact_mod_cast h
      have s14 : (b (v + 224) : ℤ) = b (v + 14) + dv (v + 10) := by
        have h := b_step (v + 14) (le_trans (by decide : 4 ≤ 14) (Nat.le_add_left _ v))
        rw [show v + 14 + 210 = v + 224 from Nat.add_assoc _ _ _,
          show v + 14 - 4 = v + 10 from Nat.add_sub_assoc (by decide : 4 ≤ 14) v] at h
        exact_mod_cast h
      have s15 : (b (v + 225) : ℤ) = b (v + 15) + dv (v + 11) := by
        have h := b_step (v + 15) (le_trans (by decide : 4 ≤ 15) (Nat.le_add_left _ v))
        rw [show v + 15 + 210 = v + 225 from Nat.add_assoc _ _ _,
          show v + 15 - 4 = v + 11 from Nat.add_sub_assoc (by decide : 4 ≤ 15) v] at h
        exact_mod_cast h
      have s16 : (b (v + 226) : ℤ) = b (v + 16) + dv (v + 12) := by
        have h := b_step (v + 16) (le_trans (by decide : 4 ≤ 16) (Nat.le_add_left _ v))
        rw [show v + 16 + 210 = v + 226 from Nat.add_assoc _ _ _,
          show v + 16 - 4 = v + 12 from Nat.add_sub_assoc (by decide : 4 ≤ 16) v] at h
        exact_mod_cast h
      have s17 : (b (v + 227) : ℤ) = b (v + 17) + dv (v + 13) := by
        have h := b_step (v + 17) (le_trans (by decide : 4 ≤ 17) (Nat.le_add_left _ v))
        rw [show v + 17 + 210 = v + 227 from Nat.add_assoc _ _ _,
          show v + 17 - 4 = v + 13 from Nat.add_sub_assoc (by decide : 4 ≤ 17) v] at h
        exact_mod_cast h
      have s18 : (b (v + 228) : ℤ) = b (v + 18) + dv (v + 14) := by
        have h := b_step (v + 18) (le_trans (by decide : 4 ≤ 18) (Nat.le_add_left _ v))
        rw [show v + 18 + 210 = v + 228 from Nat.add_assoc _ _ _,
          show v + 18 - 4 = v + 14 from Nat.add_sub_assoc (by decide : 4 ≤ 18) v] at h
        exact_mod_cast h
      have s19 : (b (v + 229) : ℤ) = b (v + 19) + dv (v + 15) := by
        have h := b_step (v + 19) (le_trans (by decide : 4 ≤ 19) (Nat.le_add_left _ v))
        rw [show v + 19 + 210 = v + 229 from Nat.add_assoc _ _ _,
          show v + 19 - 4 = v + 15 from Nat.add_sub_assoc (by decide : 4 ≤ 19) v] at h
        exact_mod_cast h
      have s20 : (b (v + 230) : ℤ) = b (v + 20) + dv (v + 16) := by
        have h := b_step (v + 20) (le_trans (by decide : 4 ≤ 20) (Nat.le_add_left _ v))
        rw [show v + 20 + 210 = v + 230 from Nat.add_assoc _ _ _,
          show v + 20 - 4 = v + 16 from Nat.add_sub_assoc (by decide : 4 ≤ 20) v] at h
        exact_mod_cast h
      show (b (v + 230) : ℤ) = 2 * b (v + 229) - 3 * b (v + 228) + 4 * b (v + 227) - 5 * b (v + 226) + 5 * b (v + 225) - 4 * b (v + 224) + 4 * b (v + 223) - 4 * b (v + 222) + 4 * b (v + 221) - 4 * b (v + 220) + 5 * b (v + 219) - 5 * b (v + 218) + 4 * b (v + 217) - 3 * b (v + 216) + 2 * b (v + 215) - b (v + 214)
      linear_combination s20 - (2) * s19 - (-3) * s18 - (4) * s17 - (-5) * s16 - (5) * s15 - (-4) * s14 - (4) * s13 - (-4) * s12 - (4) * s11 - (-4) * s10 - (5) * s9 - (-5) * s8 - (4) * s7 - (-3) * s6 - (2) * s5 - (-1) * s4 + h0 + hd

/-- The recurrence. -/
theorem recur : ∀ n : ℕ, 19 < n → (a n : ℤ) = 2 * a (n - 1) - 3 * a (n - 2) + 4 * a (n - 3) - 5 * a (n - 4) + 5 * a (n - 5) - 4 * a (n - 6) + 4 * a (n - 7) - 4 * a (n - 8) + 4 * a (n - 9) - 4 * a (n - 10) + 5 * a (n - 11) - 5 * a (n - 12) + 4 * a (n - 13) - 3 * a (n - 14) + 2 * a (n - 15) - a (n - 16) := by
  intro n hn
  obtain ⟨q, rfl⟩ : ∃ q, n = q + 20 := ⟨n - 20, by omega⟩
  rw [show q + 20 - 1 = q + 19 from Nat.add_sub_assoc (by decide : 1 ≤ 20) q, show q + 20 - 2 = q + 18 from Nat.add_sub_assoc (by decide : 2 ≤ 20) q, show q + 20 - 3 = q + 17 from Nat.add_sub_assoc (by decide : 3 ≤ 20) q, show q + 20 - 4 = q + 16 from Nat.add_sub_assoc (by decide : 4 ≤ 20) q, show q + 20 - 5 = q + 15 from Nat.add_sub_assoc (by decide : 5 ≤ 20) q, show q + 20 - 6 = q + 14 from Nat.add_sub_assoc (by decide : 6 ≤ 20) q, show q + 20 - 7 = q + 13 from Nat.add_sub_assoc (by decide : 7 ≤ 20) q, show q + 20 - 8 = q + 12 from Nat.add_sub_assoc (by decide : 8 ≤ 20) q, show q + 20 - 9 = q + 11 from Nat.add_sub_assoc (by decide : 9 ≤ 20) q, show q + 20 - 10 = q + 10 from Nat.add_sub_assoc (by decide : 10 ≤ 20) q, show q + 20 - 11 = q + 9 from Nat.add_sub_assoc (by decide : 11 ≤ 20) q, show q + 20 - 12 = q + 8 from Nat.add_sub_assoc (by decide : 12 ≤ 20) q, show q + 20 - 13 = q + 7 from Nat.add_sub_assoc (by decide : 13 ≤ 20) q, show q + 20 - 14 = q + 6 from Nat.add_sub_assoc (by decide : 14 ≤ 20) q, show q + 20 - 15 = q + 5 from Nat.add_sub_assoc (by decide : 15 ≤ 20) q, show q + 20 - 16 = q + 4 from Nat.add_sub_assoc (by decide : 16 ≤ 20) q]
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

/-- The coefficients of A * DEN and NUM agree below 20, in natural numbers (negative terms moved
across). -/
def gfL (n : ℕ) : ℕ := Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (b n) (Nat.mul 3 (bk n 2))) (Nat.mul 5 (bk n 4))) (Nat.mul 4 (bk n 6))) (Nat.mul 4 (bk n 8))) (Nat.mul 4 (bk n 10))) (Nat.mul 5 (bk n 12))) (Nat.mul 3 (bk n 14))) (bk n 16)) (ind n 17)) (ind n 19)

def gfR (n : ℕ) : ℕ := Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul 2 (bk n 1)) (Nat.mul 4 (bk n 3))) (Nat.mul 5 (bk n 5))) (Nat.mul 4 (bk n 7))) (Nat.mul 4 (bk n 9))) (Nat.mul 5 (bk n 11))) (Nat.mul 4 (bk n 13))) (Nat.mul 2 (bk n 15))) (ind n 0)) (Nat.mul 2 (ind n 1))) (Nat.mul 4 (ind n 2))) (Nat.mul 4 (ind n 3))) (Nat.mul 8 (ind n 4))) (Nat.mul 7 (ind n 5))) (Nat.mul 11 (ind n 6))) (Nat.mul 10 (ind n 7))) (Nat.mul 11 (ind n 8))) (Nat.mul 10 (ind n 9))) (Nat.mul 12 (ind n 10))) (Nat.mul 6 (ind n 11))) (Nat.mul 9 (ind n 12))) (Nat.mul 4 (ind n 13))) (Nat.mul 5 (ind n 14))) (ind n 15)) (Nat.mul 2 (ind n 16))) (ind n 18)

def gfK : PLift ((allR 20 fun n => Nat.beq (gfL n) (gfR n)) = true) :=
  ⟨by decide +kernel⟩

/-- The coefficient identity of the g.f. below 20, from the kernel check. -/
theorem gf_low (n : ℕ) (hn : n < 20) :
    1 * (b (n) : ℚ) - 2 * (if 1 ≤ n then (b (n - 1) : ℚ) else 0) + 3 * (if 2 ≤ n then (b (n - 2) : ℚ) else 0) - 4 * (if 3 ≤ n then (b (n - 3) : ℚ) else 0) + 5 * (if 4 ≤ n then (b (n - 4) : ℚ) else 0) - 5 * (if 5 ≤ n then (b (n - 5) : ℚ) else 0) + 4 * (if 6 ≤ n then (b (n - 6) : ℚ) else 0) - 4 * (if 7 ≤ n then (b (n - 7) : ℚ) else 0) + 4 * (if 8 ≤ n then (b (n - 8) : ℚ) else 0) - 4 * (if 9 ≤ n then (b (n - 9) : ℚ) else 0) + 4 * (if 10 ≤ n then (b (n - 10) : ℚ) else 0) - 5 * (if 11 ≤ n then (b (n - 11) : ℚ) else 0) + 5 * (if 12 ≤ n then (b (n - 12) : ℚ) else 0) - 4 * (if 13 ≤ n then (b (n - 13) : ℚ) else 0) + 3 * (if 14 ≤ n then (b (n - 14) : ℚ) else 0) - 2 * (if 15 ≤ n then (b (n - 15) : ℚ) else 0) + 1 * (if 16 ≤ n then (b (n - 16) : ℚ) else 0) =
      (if n = 0 then (1 : ℚ) else 0) * 1 + (if n = 1 then (1 : ℚ) else 0) * 2 + (if n = 2 then (1 : ℚ) else 0) * 4 + (if n = 3 then (1 : ℚ) else 0) * 4 + (if n = 4 then (1 : ℚ) else 0) * 8 + (if n = 5 then (1 : ℚ) else 0) * 7 + (if n = 6 then (1 : ℚ) else 0) * 11 + (if n = 7 then (1 : ℚ) else 0) * 10 + (if n = 8 then (1 : ℚ) else 0) * 11 + (if n = 9 then (1 : ℚ) else 0) * 10 + (if n = 10 then (1 : ℚ) else 0) * 12 + (if n = 11 then (1 : ℚ) else 0) * 6 + (if n = 12 then (1 : ℚ) else 0) * 9 + (if n = 13 then (1 : ℚ) else 0) * 4 + (if n = 14 then (1 : ℚ) else 0) * 5 + (if n = 15 then (1 : ℚ) else 0) * 1 + (if n = 16 then (1 : ℚ) else 0) * 2 - (if n = 17 then (1 : ℚ) else 0) * 1 + (if n = 18 then (1 : ℚ) else 0) * 1 - (if n = 19 then (1 : ℚ) else 0) * 1 := by
  have h := (allR_iff _ _).1 gfK.down n hn
  rw [Nat.beq_eq] at h
  have hq := congrArg (Nat.cast : ℕ → ℚ) h
  simp only [gfL, gfR, Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
    Nat.cast_zero, cast_bk, cast_ind] at hq
  linarith

/-- The coefficient identity of the g.f. from 20 on, from the recurrence. -/
theorem gf_high (q : ℕ) :
    1 * (b (q + 20) : ℚ) - 2 * (if 1 ≤ q + 20 then (b (q + 20 - 1) : ℚ) else 0) + 3 * (if 2 ≤ q + 20 then (b (q + 20 - 2) : ℚ) else 0) - 4 * (if 3 ≤ q + 20 then (b (q + 20 - 3) : ℚ) else 0) + 5 * (if 4 ≤ q + 20 then (b (q + 20 - 4) : ℚ) else 0) - 5 * (if 5 ≤ q + 20 then (b (q + 20 - 5) : ℚ) else 0) + 4 * (if 6 ≤ q + 20 then (b (q + 20 - 6) : ℚ) else 0) - 4 * (if 7 ≤ q + 20 then (b (q + 20 - 7) : ℚ) else 0) + 4 * (if 8 ≤ q + 20 then (b (q + 20 - 8) : ℚ) else 0) - 4 * (if 9 ≤ q + 20 then (b (q + 20 - 9) : ℚ) else 0) + 4 * (if 10 ≤ q + 20 then (b (q + 20 - 10) : ℚ) else 0) - 5 * (if 11 ≤ q + 20 then (b (q + 20 - 11) : ℚ) else 0) + 5 * (if 12 ≤ q + 20 then (b (q + 20 - 12) : ℚ) else 0) - 4 * (if 13 ≤ q + 20 then (b (q + 20 - 13) : ℚ) else 0) + 3 * (if 14 ≤ q + 20 then (b (q + 20 - 14) : ℚ) else 0) - 2 * (if 15 ≤ q + 20 then (b (q + 20 - 15) : ℚ) else 0) + 1 * (if 16 ≤ q + 20 then (b (q + 20 - 16) : ℚ) else 0) =
      (if q + 20 = 0 then (1 : ℚ) else 0) * 1 + (if q + 20 = 1 then (1 : ℚ) else 0) * 2 + (if q + 20 = 2 then (1 : ℚ) else 0) * 4 + (if q + 20 = 3 then (1 : ℚ) else 0) * 4 + (if q + 20 = 4 then (1 : ℚ) else 0) * 8 + (if q + 20 = 5 then (1 : ℚ) else 0) * 7 + (if q + 20 = 6 then (1 : ℚ) else 0) * 11 + (if q + 20 = 7 then (1 : ℚ) else 0) * 10 + (if q + 20 = 8 then (1 : ℚ) else 0) * 11 + (if q + 20 = 9 then (1 : ℚ) else 0) * 10 + (if q + 20 = 10 then (1 : ℚ) else 0) * 12 + (if q + 20 = 11 then (1 : ℚ) else 0) * 6 + (if q + 20 = 12 then (1 : ℚ) else 0) * 9 + (if q + 20 = 13 then (1 : ℚ) else 0) * 4 + (if q + 20 = 14 then (1 : ℚ) else 0) * 5 + (if q + 20 = 15 then (1 : ℚ) else 0) * 1 + (if q + 20 = 16 then (1 : ℚ) else 0) * 2 - (if q + 20 = 17 then (1 : ℚ) else 0) * 1 + (if q + 20 = 18 then (1 : ℚ) else 0) * 1 - (if q + 20 = 19 then (1 : ℚ) else 0) * 1 := by
  have h : (b (q + 20) : ℤ) = 2 * b (q + 19) - 3 * b (q + 18) + 4 * b (q + 17) - 5 * b (q + 16) + 5 * b (q + 15) - 4 * b (q + 14) + 4 * b (q + 13) - 4 * b (q + 12) + 4 * b (q + 11) - 4 * b (q + 10) + 5 * b (q + 9) - 5 * b (q + 8) + 4 * b (q + 7) - 3 * b (q + 6) + 2 * b (q + 5) - b (q + 4) := b_recur (q + 0)
  have hq := congrArg (fun z : ℤ => (z : ℚ)) h
  push_cast at hq
  simp only [show q + 20 - 1 = q + 19 from Nat.add_sub_assoc (by decide : 1 ≤ 20) q, show q + 20 - 2 = q + 18 from Nat.add_sub_assoc (by decide : 2 ≤ 20) q, show q + 20 - 3 = q + 17 from Nat.add_sub_assoc (by decide : 3 ≤ 20) q, show q + 20 - 4 = q + 16 from Nat.add_sub_assoc (by decide : 4 ≤ 20) q, show q + 20 - 5 = q + 15 from Nat.add_sub_assoc (by decide : 5 ≤ 20) q, show q + 20 - 6 = q + 14 from Nat.add_sub_assoc (by decide : 6 ≤ 20) q, show q + 20 - 7 = q + 13 from Nat.add_sub_assoc (by decide : 7 ≤ 20) q, show q + 20 - 8 = q + 12 from Nat.add_sub_assoc (by decide : 8 ≤ 20) q, show q + 20 - 9 = q + 11 from Nat.add_sub_assoc (by decide : 9 ≤ 20) q, show q + 20 - 10 = q + 10 from Nat.add_sub_assoc (by decide : 10 ≤ 20) q, show q + 20 - 11 = q + 9 from Nat.add_sub_assoc (by decide : 11 ≤ 20) q, show q + 20 - 12 = q + 8 from Nat.add_sub_assoc (by decide : 12 ≤ 20) q, show q + 20 - 13 = q + 7 from Nat.add_sub_assoc (by decide : 13 ≤ 20) q, show q + 20 - 14 = q + 6 from Nat.add_sub_assoc (by decide : 14 ≤ 20) q, show q + 20 - 15 = q + 5 from Nat.add_sub_assoc (by decide : 15 ≤ 20) q, show q + 20 - 16 = q + 4 from Nat.add_sub_assoc (by decide : 16 ≤ 20) q, show 1 ≤ q + 20 from le_trans (by decide : 1 ≤ 20) (Nat.le_add_left 20 q), show 2 ≤ q + 20 from le_trans (by decide : 2 ≤ 20) (Nat.le_add_left 20 q), show 3 ≤ q + 20 from le_trans (by decide : 3 ≤ 20) (Nat.le_add_left 20 q), show 4 ≤ q + 20 from le_trans (by decide : 4 ≤ 20) (Nat.le_add_left 20 q), show 5 ≤ q + 20 from le_trans (by decide : 5 ≤ 20) (Nat.le_add_left 20 q), show 6 ≤ q + 20 from le_trans (by decide : 6 ≤ 20) (Nat.le_add_left 20 q), show 7 ≤ q + 20 from le_trans (by decide : 7 ≤ 20) (Nat.le_add_left 20 q), show 8 ≤ q + 20 from le_trans (by decide : 8 ≤ 20) (Nat.le_add_left 20 q), show 9 ≤ q + 20 from le_trans (by decide : 9 ≤ 20) (Nat.le_add_left 20 q), show 10 ≤ q + 20 from le_trans (by decide : 10 ≤ 20) (Nat.le_add_left 20 q), show 11 ≤ q + 20 from le_trans (by decide : 11 ≤ 20) (Nat.le_add_left 20 q), show 12 ≤ q + 20 from le_trans (by decide : 12 ≤ 20) (Nat.le_add_left 20 q), show 13 ≤ q + 20 from le_trans (by decide : 13 ≤ 20) (Nat.le_add_left 20 q), show 14 ≤ q + 20 from le_trans (by decide : 14 ≤ 20) (Nat.le_add_left 20 q), show 15 ≤ q + 20 from le_trans (by decide : 15 ≤ 20) (Nat.le_add_left 20 q), show 16 ≤ q + 20 from le_trans (by decide : 16 ≤ 20) (Nat.le_add_left 20 q), show ¬ q + 20 = 0 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0 < 20) (Nat.le_add_left 20 q)), show ¬ q + 20 = 1 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 1 < 20) (Nat.le_add_left 20 q)), show ¬ q + 20 = 2 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 2 < 20) (Nat.le_add_left 20 q)), show ¬ q + 20 = 3 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 3 < 20) (Nat.le_add_left 20 q)), show ¬ q + 20 = 4 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 4 < 20) (Nat.le_add_left 20 q)), show ¬ q + 20 = 5 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 5 < 20) (Nat.le_add_left 20 q)), show ¬ q + 20 = 6 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 6 < 20) (Nat.le_add_left 20 q)), show ¬ q + 20 = 7 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 7 < 20) (Nat.le_add_left 20 q)), show ¬ q + 20 = 8 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 8 < 20) (Nat.le_add_left 20 q)), show ¬ q + 20 = 9 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 9 < 20) (Nat.le_add_left 20 q)), show ¬ q + 20 = 10 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 10 < 20) (Nat.le_add_left 20 q)), show ¬ q + 20 = 11 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 11 < 20) (Nat.le_add_left 20 q)), show ¬ q + 20 = 12 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 12 < 20) (Nat.le_add_left 20 q)), show ¬ q + 20 = 13 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 13 < 20) (Nat.le_add_left 20 q)), show ¬ q + 20 = 14 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 14 < 20) (Nat.le_add_left 20 q)), show ¬ q + 20 = 15 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 15 < 20) (Nat.le_add_left 20 q)), show ¬ q + 20 = 16 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 16 < 20) (Nat.le_add_left 20 q)), show ¬ q + 20 = 17 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 17 < 20) (Nat.le_add_left 20 q)), show ¬ q + 20 = 18 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 18 < 20) (Nat.le_add_left 20 q)), show ¬ q + 20 = 19 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 19 < 20) (Nat.le_add_left 20 q)), if_true, if_false]
  linear_combination (1) * hq

open PowerSeries in
/-- The denominator times A, as a sum of monomials. -/
theorem gf_den (A : ℚ⟦X⟧) : A * ((X - 1) ^ 2 * (X ^ 2 - X + 1) * (X ^ 2 + X + 1) * (X ^ 4 - X ^ 3 + X ^ 2 - X + 1) * (X ^ 6 + X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + X + 1)) = C 1 * A - C 2 * (A * X ^ 1) + C 3 * (A * X ^ 2) - C 4 * (A * X ^ 3) + C 5 * (A * X ^ 4) - C 5 * (A * X ^ 5) + C 4 * (A * X ^ 6) - C 4 * (A * X ^ 7) + C 4 * (A * X ^ 8) - C 4 * (A * X ^ 9) + C 4 * (A * X ^ 10) - C 5 * (A * X ^ 11) + C 5 * (A * X ^ 12) - C 4 * (A * X ^ 13) + C 3 * (A * X ^ 14) - C 2 * (A * X ^ 15) + C 1 * (A * X ^ 16) := by
  simp only [map_ofNat, map_one]
  ring

open PowerSeries in
/-- The numerator as a sum of monomials. -/
theorem gf_num : (-X ^ 19 + X ^ 18 - X ^ 17 + 2 * X ^ 16 + X ^ 15 + 5 * X ^ 14 + 4 * X ^ 13 + 9 * X ^ 12 + 6 * X ^ 11 + 12 * X ^ 10 + 10 * X ^ 9 + 11 * X ^ 8 + 10 * X ^ 7 + 11 * X ^ 6 + 7 * X ^ 5 + 8 * X ^ 4 + 4 * X ^ 3 + 4 * X ^ 2 + 2 * X + 1 : ℚ⟦X⟧) = X ^ 0 * C 1 + X ^ 1 * C 2 + X ^ 2 * C 4 + X ^ 3 * C 4 + X ^ 4 * C 8 + X ^ 5 * C 7 + X ^ 6 * C 11 + X ^ 7 * C 10 + X ^ 8 * C 11 + X ^ 9 * C 10 + X ^ 10 * C 12 + X ^ 11 * C 6 + X ^ 12 * C 9 + X ^ 13 * C 4 + X ^ 14 * C 5 + X ^ 15 * C 1 + X ^ 16 * C 2 - X ^ 17 * C 1 + X ^ 18 * C 1 - X ^ 19 * C 1 := by
  simp only [map_ofNat, map_one]
  ring

open PowerSeries in
/-- The generating function. -/
theorem gf : PowerSeries.mk (fun n => (a n : ℚ)) * ((X - 1) ^ 2 * (X ^ 2 - X + 1) * (X ^ 2 + X + 1) * (X ^ 4 - X ^ 3 + X ^ 2 - X + 1) * (X ^ 6 + X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + X + 1)) =
      -X ^ 19 + X ^ 18 - X ^ 17 + 2 * X ^ 16 + X ^ 15 + 5 * X ^ 14 + 4 * X ^ 13 + 9 * X ^ 12 + 6 * X ^ 11 + 12 * X ^ 10 + 10 * X ^ 9 + 11 * X ^ 8 + 10 * X ^ 7 + 11 * X ^ 6 + 7 * X ^ 5 + 8 * X ^ 4 + 4 * X ^ 3 + 4 * X ^ 2 + 2 * X + 1 := by
  set A : ℚ⟦X⟧ := PowerSeries.mk (fun n => (a n : ℚ)) with hA
  rw [gf_den A, gf_num]
  ext n
  have hc : ∀ k, coeff k A = (b k : ℚ) := fun k => by rw [hA, coeff_mk, a_eq_b]
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_C, coeff_X_pow, coeff_mul_X_pow', hc]
  rcases Nat.lt_or_ge n 20 with hn | hn
  · linarith [gf_low n hn]
  · obtain ⟨q, rfl⟩ : ∃ q, n = q + 20 := ⟨n - 20, by omega⟩
    linarith [gf_high q]

end Count

open PowerSeries in
/-- The generating function. -/
theorem gf : PowerSeries.mk (fun n => (a n : ℚ)) * ((X - 1) ^ 2 * (X ^ 2 - X + 1) * (X ^ 2 + X + 1) * (X ^ 4 - X ^ 3 + X ^ 2 - X + 1) * (X ^ 6 + X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + X + 1)) =
      -X ^ 19 + X ^ 18 - X ^ 17 + 2 * X ^ 16 + X ^ 15 + 5 * X ^ 14 + 4 * X ^ 13 + 9 * X ^ 12 + 6 * X ^ 11 + 12 * X ^ 10 + 10 * X ^ 9 + 11 * X ^ 8 + 10 * X ^ 7 + 11 * X ^ 6 + 7 * X ^ 5 + 8 * X ^ 4 + 4 * X ^ 3 + 4 * X ^ 2 + 2 * X + 1 := Count.gf

/-- The recurrence. -/
theorem recur : ∀ n : ℕ, 19 < n → (a n : ℤ) = 2 * a (n - 1) - 3 * a (n - 2) + 4 * a (n - 3) - 5 * a (n - 4) + 5 * a (n - 5) - 4 * a (n - 6) + 4 * a (n - 7) - 4 * a (n - 8) + 4 * a (n - 9) - 4 * a (n - 10) + 5 * a (n - 11) - 5 * a (n - 12) + 4 * a (n - 13) - 3 * a (n - 14) + 2 * a (n - 15) - a (n - 16) := Count.recur

/-- Controls: the entry's data a(0..49). -/
theorem controls : (List.range 50).map a =
    [1, 4, 9, 14, 20, 26, 30, 35, 41, 45, 51, 57, 59, 64, 72, 75, 80, 89, 91, 93, 102, 107, 109, 117, 123, 124, 130, 138, 142, 146, 152, 157, 160, 165, 173, 178, 180, 187, 194, 195, 201, 210, 211, 214, 224, 228, 230, 239, 244, 245] := Count.controls

/-- The step a(n + 210) = a(n) + 1060 for n ≥ 4. -/
theorem a_step (n : ℕ) (hn : 4 ≤ n) : a (n + 210) = a n + 1060 := Count.a_step n hn

/-- The closed form for n ≥ 4 with n - 4 mod 210 in 0 .. 7. -/
theorem a_closed0 (k : ℕ) :
    a (210 * k + 4) = 1060 * k + 20 ∧
    a (210 * k + 5) = 1060 * k + 26 ∧
    a (210 * k + 6) = 1060 * k + 30 ∧
    a (210 * k + 7) = 1060 * k + 35 ∧
    a (210 * k + 8) = 1060 * k + 41 ∧
    a (210 * k + 9) = 1060 * k + 45 ∧
    a (210 * k + 10) = 1060 * k + 51 ∧
    a (210 * k + 11) = 1060 * k + 57 := Count.a_closed0 k

/-- The closed form for n ≥ 4 with n - 4 mod 210 in 8 .. 15. -/
theorem a_closed1 (k : ℕ) :
    a (210 * k + 12) = 1060 * k + 59 ∧
    a (210 * k + 13) = 1060 * k + 64 ∧
    a (210 * k + 14) = 1060 * k + 72 ∧
    a (210 * k + 15) = 1060 * k + 75 ∧
    a (210 * k + 16) = 1060 * k + 80 ∧
    a (210 * k + 17) = 1060 * k + 89 ∧
    a (210 * k + 18) = 1060 * k + 91 ∧
    a (210 * k + 19) = 1060 * k + 93 := Count.a_closed1 k

/-- The closed form for n ≥ 4 with n - 4 mod 210 in 16 .. 23. -/
theorem a_closed2 (k : ℕ) :
    a (210 * k + 20) = 1060 * k + 102 ∧
    a (210 * k + 21) = 1060 * k + 107 ∧
    a (210 * k + 22) = 1060 * k + 109 ∧
    a (210 * k + 23) = 1060 * k + 117 ∧
    a (210 * k + 24) = 1060 * k + 123 ∧
    a (210 * k + 25) = 1060 * k + 124 ∧
    a (210 * k + 26) = 1060 * k + 130 ∧
    a (210 * k + 27) = 1060 * k + 138 := Count.a_closed2 k

/-- The closed form for n ≥ 4 with n - 4 mod 210 in 24 .. 31. -/
theorem a_closed3 (k : ℕ) :
    a (210 * k + 28) = 1060 * k + 142 ∧
    a (210 * k + 29) = 1060 * k + 146 ∧
    a (210 * k + 30) = 1060 * k + 152 ∧
    a (210 * k + 31) = 1060 * k + 157 ∧
    a (210 * k + 32) = 1060 * k + 160 ∧
    a (210 * k + 33) = 1060 * k + 165 ∧
    a (210 * k + 34) = 1060 * k + 173 ∧
    a (210 * k + 35) = 1060 * k + 178 := Count.a_closed3 k

/-- The closed form for n ≥ 4 with n - 4 mod 210 in 32 .. 39. -/
theorem a_closed4 (k : ℕ) :
    a (210 * k + 36) = 1060 * k + 180 ∧
    a (210 * k + 37) = 1060 * k + 187 ∧
    a (210 * k + 38) = 1060 * k + 194 ∧
    a (210 * k + 39) = 1060 * k + 195 ∧
    a (210 * k + 40) = 1060 * k + 201 ∧
    a (210 * k + 41) = 1060 * k + 210 ∧
    a (210 * k + 42) = 1060 * k + 211 ∧
    a (210 * k + 43) = 1060 * k + 214 := Count.a_closed4 k

/-- The closed form for n ≥ 4 with n - 4 mod 210 in 40 .. 47. -/
theorem a_closed5 (k : ℕ) :
    a (210 * k + 44) = 1060 * k + 224 ∧
    a (210 * k + 45) = 1060 * k + 228 ∧
    a (210 * k + 46) = 1060 * k + 230 ∧
    a (210 * k + 47) = 1060 * k + 239 ∧
    a (210 * k + 48) = 1060 * k + 244 ∧
    a (210 * k + 49) = 1060 * k + 245 ∧
    a (210 * k + 50) = 1060 * k + 252 ∧
    a (210 * k + 51) = 1060 * k + 259 := Count.a_closed5 k

/-- The closed form for n ≥ 4 with n - 4 mod 210 in 48 .. 55. -/
theorem a_closed6 (k : ℕ) :
    a (210 * k + 52) = 1060 * k + 262 ∧
    a (210 * k + 53) = 1060 * k + 267 ∧
    a (210 * k + 54) = 1060 * k + 273 ∧
    a (210 * k + 55) = 1060 * k + 277 ∧
    a (210 * k + 56) = 1060 * k + 282 ∧
    a (210 * k + 57) = 1060 * k + 288 ∧
    a (210 * k + 58) = 1060 * k + 294 ∧
    a (210 * k + 59) = 1060 * k + 299 := Count.a_closed6 k

/-- The closed form for n ≥ 4 with n - 4 mod 210 in 56 .. 63. -/
theorem a_closed7 (k : ℕ) :
    a (210 * k + 60) = 1060 * k + 302 ∧
    a (210 * k + 61) = 1060 * k + 307 ∧
    a (210 * k + 62) = 1060 * k + 313 ∧
    a (210 * k + 63) = 1060 * k + 317 ∧
    a (210 * k + 64) = 1060 * k + 323 ∧
    a (210 * k + 65) = 1060 * k + 330 ∧
    a (210 * k + 66) = 1060 * k + 333 ∧
    a (210 * k + 67) = 1060 * k + 337 := Count.a_closed7 k

/-- The closed form for n ≥ 4 with n - 4 mod 210 in 64 .. 71. -/
theorem a_closed8 (k : ℕ) :
    a (210 * k + 68) = 1060 * k + 344 ∧
    a (210 * k + 69) = 1060 * k + 348 ∧
    a (210 * k + 70) = 1060 * k + 353 ∧
    a (210 * k + 71) = 1060 * k + 360 ∧
    a (210 * k + 72) = 1060 * k + 363 ∧
    a (210 * k + 73) = 1060 * k + 367 ∧
    a (210 * k + 74) = 1060 * k + 374 ∧
    a (210 * k + 75) = 1060 * k + 378 := Count.a_closed8 k

/-- The closed form for n ≥ 4 with n - 4 mod 210 in 72 .. 79. -/
theorem a_closed9 (k : ℕ) :
    a (210 * k + 76) = 1060 * k + 383 ∧
    a (210 * k + 77) = 1060 * k + 391 ∧
    a (210 * k + 78) = 1060 * k + 394 ∧
    a (210 * k + 79) = 1060 * k + 397 ∧
    a (210 * k + 80) = 1060 * k + 405 ∧
    a (210 * k + 81) = 1060 * k + 409 ∧
    a (210 * k + 82) = 1060 * k + 412 ∧
    a (210 * k + 83) = 1060 * k + 420 := Count.a_closed9 k

/-- The closed form for n ≥ 4 with n - 4 mod 210 in 80 .. 87. -/
theorem a_closed10 (k : ℕ) :
    a (210 * k + 84) = 1060 * k + 425 ∧
    a (210 * k + 85) = 1060 * k + 427 ∧
    a (210 * k + 86) = 1060 * k + 434 ∧
    a (210 * k + 87) = 1060 * k + 441 ∧
    a (210 * k + 88) = 1060 * k + 444 ∧
    a (210 * k + 89) = 1060 * k + 449 ∧
    a (210 * k + 90) = 1060 * k + 455 ∧
    a (210 * k + 91) = 1060 * k + 459 := Count.a_closed10 k

/-- The closed form for n ≥ 4 with n - 4 mod 210 in 88 .. 95. -/
theorem a_closed11 (k : ℕ) :
    a (210 * k + 92) = 1060 * k + 463 ∧
    a (210 * k + 93) = 1060 * k + 469 ∧
    a (210 * k + 94) = 1060 * k + 476 ∧
    a (210 * k + 95) = 1060 * k + 480 ∧
    a (210 * k + 96) = 1060 * k + 483 ∧
    a (210 * k + 97) = 1060 * k + 490 ∧
    a (210 * k + 98) = 1060 * k + 496 ∧
    a (210 * k + 99) = 1060 * k + 498 := Count.a_closed11 k

/-- The closed form for n ≥ 4 with n - 4 mod 210 in 96 .. 103. -/
theorem a_closed12 (k : ℕ) :
    a (210 * k + 100) = 1060 * k + 505 ∧
    a (210 * k + 101) = 1060 * k + 513 ∧
    a (210 * k + 102) = 1060 * k + 513 ∧
    a (210 * k + 103) = 1060 * k + 517 ∧
    a (210 * k + 104) = 1060 * k + 527 ∧
    a (210 * k + 105) = 1060 * k + 530 ∧
    a (210 * k + 106) = 1060 * k + 533 ∧
    a (210 * k + 107) = 1060 * k + 543 := Count.a_closed12 k

/-- The closed form for n ≥ 4 with n - 4 mod 210 in 104 .. 111. -/
theorem a_closed13 (k : ℕ) :
    a (210 * k + 108) = 1060 * k + 547 ∧
    a (210 * k + 109) = 1060 * k + 547 ∧
    a (210 * k + 110) = 1060 * k + 555 ∧
    a (210 * k + 111) = 1060 * k + 562 ∧
    a (210 * k + 112) = 1060 * k + 564 ∧
    a (210 * k + 113) = 1060 * k + 570 ∧
    a (210 * k + 114) = 1060 * k + 577 ∧
    a (210 * k + 115) = 1060 * k + 580 := Count.a_closed13 k

/-- The closed form for n ≥ 4 with n - 4 mod 210 in 112 .. 119. -/
theorem a_closed14 (k : ℕ) :
    a (210 * k + 116) = 1060 * k + 584 ∧
    a (210 * k + 117) = 1060 * k + 591 ∧
    a (210 * k + 118) = 1060 * k + 597 ∧
    a (210 * k + 119) = 1060 * k + 601 ∧
    a (210 * k + 120) = 1060 * k + 605 ∧
    a (210 * k + 121) = 1060 * k + 611 ∧
    a (210 * k + 122) = 1060 * k + 616 ∧
    a (210 * k + 123) = 1060 * k + 619 := Count.a_closed14 k

/-- The closed form for n ≥ 4 with n - 4 mod 210 in 120 .. 127. -/
theorem a_closed15 (k : ℕ) :
    a (210 * k + 124) = 1060 * k + 626 ∧
    a (210 * k + 125) = 1060 * k + 633 ∧
    a (210 * k + 126) = 1060 * k + 635 ∧
    a (210 * k + 127) = 1060 * k + 640 ∧
    a (210 * k + 128) = 1060 * k + 648 ∧
    a (210 * k + 129) = 1060 * k + 651 ∧
    a (210 * k + 130) = 1060 * k + 655 ∧
    a (210 * k + 131) = 1060 * k + 663 := Count.a_closed15 k

/-- The closed form for n ≥ 4 with n - 4 mod 210 in 128 .. 135. -/
theorem a_closed16 (k : ℕ) :
    a (210 * k + 132) = 1060 * k + 666 ∧
    a (210 * k + 133) = 1060 * k + 669 ∧
    a (210 * k + 134) = 1060 * k + 677 ∧
    a (210 * k + 135) = 1060 * k + 682 ∧
    a (210 * k + 136) = 1060 * k + 686 ∧
    a (210 * k + 137) = 1060 * k + 693 ∧
    a (210 * k + 138) = 1060 * k + 697 ∧
    a (210 * k + 139) = 1060 * k + 700 := Count.a_closed16 k

/-- The closed form for n ≥ 4 with n - 4 mod 210 in 136 .. 143. -/
theorem a_closed17 (k : ℕ) :
    a (210 * k + 140) = 1060 * k + 707 ∧
    a (210 * k + 141) = 1060 * k + 712 ∧
    a (210 * k + 142) = 1060 * k + 716 ∧
    a (210 * k + 143) = 1060 * k + 723 ∧
    a (210 * k + 144) = 1060 * k + 727 ∧
    a (210 * k + 145) = 1060 * k + 730 ∧
    a (210 * k + 146) = 1060 * k + 737 ∧
    a (210 * k + 147) = 1060 * k + 743 := Count.a_closed17 k

/-- The closed form for n ≥ 4 with n - 4 mod 210 in 144 .. 151. -/
theorem a_closed18 (k : ℕ) :
    a (210 * k + 148) = 1060 * k + 747 ∧
    a (210 * k + 149) = 1060 * k + 753 ∧
    a (210 * k + 150) = 1060 * k + 758 ∧
    a (210 * k + 151) = 1060 * k + 761 ∧
    a (210 * k + 152) = 1060 * k + 766 ∧
    a (210 * k + 153) = 1060 * k + 772 ∧
    a (210 * k + 154) = 1060 * k + 778 ∧
    a (210 * k + 155) = 1060 * k + 783 := Count.a_closed18 k

/-- The closed form for n ≥ 4 with n - 4 mod 210 in 152 .. 159. -/
theorem a_closed19 (k : ℕ) :
    a (210 * k + 156) = 1060 * k + 787 ∧
    a (210 * k + 157) = 1060 * k + 793 ∧
    a (210 * k + 158) = 1060 * k + 798 ∧
    a (210 * k + 159) = 1060 * k + 801 ∧
    a (210 * k + 160) = 1060 * k + 808 ∧
    a (210 * k + 161) = 1060 * k + 815 ∧
    a (210 * k + 162) = 1060 * k + 816 ∧
    a (210 * k + 163) = 1060 * k + 821 := Count.a_closed19 k

/-- The closed form for n ≥ 4 with n - 4 mod 210 in 160 .. 167. -/
theorem a_closed20 (k : ℕ) :
    a (210 * k + 164) = 1060 * k + 830 ∧
    a (210 * k + 165) = 1060 * k + 832 ∧
    a (210 * k + 166) = 1060 * k + 836 ∧
    a (210 * k + 167) = 1060 * k + 846 ∧
    a (210 * k + 168) = 1060 * k + 849 ∧
    a (210 * k + 169) = 1060 * k + 850 ∧
    a (210 * k + 170) = 1060 * k + 859 ∧
    a (210 * k + 171) = 1060 * k + 865 := Count.a_closed20 k

/-- The closed form for n ≥ 4 with n - 4 mod 210 in 168 .. 175. -/
theorem a_closed21 (k : ℕ) :
    a (210 * k + 172) = 1060 * k + 866 ∧
    a (210 * k + 173) = 1060 * k + 873 ∧
    a (210 * k + 174) = 1060 * k + 880 ∧
    a (210 * k + 175) = 1060 * k + 882 ∧
    a (210 * k + 176) = 1060 * k + 887 ∧
    a (210 * k + 177) = 1060 * k + 895 ∧
    a (210 * k + 178) = 1060 * k + 900 ∧
    a (210 * k + 179) = 1060 * k + 903 := Count.a_closed21 k

/-- The closed form for n ≥ 4 with n - 4 mod 210 in 176 .. 183. -/
theorem a_closed22 (k : ℕ) :
    a (210 * k + 180) = 1060 * k + 908 ∧
    a (210 * k + 181) = 1060 * k + 914 ∧
    a (210 * k + 182) = 1060 * k + 918 ∧
    a (210 * k + 183) = 1060 * k + 922 ∧
    a (210 * k + 184) = 1060 * k + 930 ∧
    a (210 * k + 185) = 1060 * k + 936 ∧
    a (210 * k + 186) = 1060 * k + 937 ∧
    a (210 * k + 187) = 1060 * k + 943 := Count.a_closed22 k

/-- The closed form for n ≥ 4 with n - 4 mod 210 in 184 .. 191. -/
theorem a_closed23 (k : ℕ) :
    a (210 * k + 188) = 1060 * k + 951 ∧
    a (210 * k + 189) = 1060 * k + 953 ∧
    a (210 * k + 190) = 1060 * k + 958 ∧
    a (210 * k + 191) = 1060 * k + 967 ∧
    a (210 * k + 192) = 1060 * k + 969 ∧
    a (210 * k + 193) = 1060 * k + 971 ∧
    a (210 * k + 194) = 1060 * k + 980 ∧
    a (210 * k + 195) = 1060 * k + 985 := Count.a_closed23 k

/-- The closed form for n ≥ 4 with n - 4 mod 210 in 192 .. 199. -/
theorem a_closed24 (k : ℕ) :
    a (210 * k + 196) = 1060 * k + 988 ∧
    a (210 * k + 197) = 1060 * k + 996 ∧
    a (210 * k + 198) = 1060 * k + 1001 ∧
    a (210 * k + 199) = 1060 * k + 1003 ∧
    a (210 * k + 200) = 1060 * k + 1009 ∧
    a (210 * k + 201) = 1060 * k + 1015 ∧
    a (210 * k + 202) = 1060 * k + 1019 ∧
    a (210 * k + 203) = 1060 * k + 1025 := Count.a_closed24 k

/-- The closed form for n ≥ 4 with n - 4 mod 210 in 200 .. 207. -/
theorem a_closed25 (k : ℕ) :
    a (210 * k + 204) = 1060 * k + 1030 ∧
    a (210 * k + 205) = 1060 * k + 1034 ∧
    a (210 * k + 206) = 1060 * k + 1040 ∧
    a (210 * k + 207) = 1060 * k + 1045 ∧
    a (210 * k + 208) = 1060 * k + 1050 ∧
    a (210 * k + 209) = 1060 * k + 1056 ∧
    a (210 * k + 210) = 1060 * k + 1060 ∧
    a (210 * k + 211) = 1060 * k + 1064 := Count.a_closed25 k

/-- The closed form for n ≥ 4 with n - 4 mod 210 in 208 .. 209. -/
theorem a_closed26 (k : ℕ) :
    a (210 * k + 212) = 1060 * k + 1070 ∧
    a (210 * k + 213) = 1060 * k + 1075 := Count.a_closed26 k

open PowerSeries in
/-- main of the statement, word for word. -/
theorem conjecture :
    PowerSeries.mk (fun n => (a n : ℚ)) * ((X - 1) ^ 2 * (X ^ 2 - X + 1) * (X ^ 2 + X + 1) * (X ^ 4 - X ^ 3 + X ^ 2 - X + 1) * (X ^ 6 + X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + X + 1)) =
      -X ^ 19 + X ^ 18 - X ^ 17 + 2 * X ^ 16 + X ^ 15 + 5 * X ^ 14 + 4 * X ^ 13 + 9 * X ^ 12 + 6 * X ^ 11 + 12 * X ^ 10 + 10 * X ^ 9 + 11 * X ^ 8 + 10 * X ^ 7 + 11 * X ^ 6 + 7 * X ^ 5 + 8 * X ^ 4 + 4 * X ^ 3 + 4 * X ^ 2 + 2 * X + 1 ∧
    ∀ n : ℕ, 19 < n → (a n : ℤ) = 2 * a (n - 1) - 3 * a (n - 2) + 4 * a (n - 3) - 5 * a (n - 4) + 5 * a (n - 5) - 4 * a (n - 6) + 4 * a (n - 7) - 4 * a (n - 8) + 4 * a (n - 9) - 4 * a (n - 10) + 5 * a (n - 11) - 5 * a (n - 12) + 4 * a (n - 13) - 3 * a (n - 14) + 2 * a (n - 15) - a (n - 16) :=
  ⟨gf, recur⟩

end OMA.S_oeis_a313150

theorem OMA.solution : type_of% @OMA.S_oeis_a313150.main :=
  OMA.S_oeis_a313150.conjecture
