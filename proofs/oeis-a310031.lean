import OMAStatements.S_oeis_a310031

namespace OMA.S_oeis_a310031






/-- The vertex of class s in the cell (x, y) of the translation lattice is (x, y, s). -/
abbrev V := ℤ × ℤ × Fin 18

/-- Field k of the B-bit fields packed in the natural number T. -/
def tgetN (T B k : ℕ) : ℕ := T >>> (B * k) % 2 ^ B

/-- Field k of the B-bit fields packed in the natural number T, each stored as value + off. -/
def tget (T B off k : ℕ) : ℤ := (tgetN T B k : ℤ) - (off : ℤ)

def CcT (s : ℕ) : ℕ :=
  match s with
  | 0 => 150119987579016
  | 1 => 154884179768136
  | 2 => 136119217112151
  | 3 => 117359086294086
  | 4 => 98603250443061
  | 5 => 79916134064676
  | 6 => 63496760283411
  | 7 => 58732568094291
  | 8 => 77497530750276
  | 9 => 96257661568341
  | 10 => 115013497419366
  | 11 => 133700613797751
  | 12 => 61151171408691
  | 13 => 152538590893416
  | 14 => 133778460075351
  | 15 => 79838287787076
  | 16 => 152465576453736
  | 17 => 61078156969011
  | _ => 0

/-- The potential of facet i is Ac i * x + Bc i * y + Cc s i at (x, y, s) (packed tables, which
the kernel reads in constant time). -/
def Ac (i : Fin 12) : ℤ := tget 39976732243266 4 8 i.val

def Bc (i : Fin 12) : ℤ := tget 173649175978551 4 8 i.val

def Cc (s : Fin 18) (i : Fin 12) : ℤ := tget (CcT s.val) 4 8 i.val

/-- The same tables in natural numbers, for the kernel checks: each value is stored as value + 8. -/
def AcN (i : ℕ) : ℕ := tgetN 39976732243266 4 i

def BcN (i : ℕ) : ℕ := tgetN 173649175978551 4 i

def CcN (s i : ℕ) : ℕ := tgetN (CcT s) 4 i

theorem Ac_eq (i : Fin 12) : Ac i = (AcN i.val : ℤ) - 8 := rfl

theorem Bc_eq (i : Fin 12) : Bc i = (BcN i.val : ℤ) - 8 := rfl

theorem Cc_eq (s : Fin 18) (i : Fin 12) : Cc s i = (CcN s.val i.val : ℤ) - 8 := rfl


/-- The potential of facet i at v (facets in angular order around the growth polygon). -/
def pot (v : V) (i : Fin 12) : ℤ := Ac i * v.1 + Bc i * v.2.1 + Cc v.2.2 i

/-- The largest facet potential at v. -/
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

/-- A statement about every vertex class follows from the statements about each class. -/
theorem cls (P : Fin 18 → Prop) (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) (h6 : P 6) (h7 : P 7) (h8 : P 8) (h9 : P 9) (h10 : P 10) (h11 : P 11) (h12 : P 12) (h13 : P 13) (h14 : P 14) (h15 : P 15) (h16 : P 16) (h17 : P 17) : ∀ s, P s := by
  intro s
  fin_cases s
  exacts [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]

/-- The change of the potential of facet j along the edge e. -/
def dl (e : Fin 18 × Fin 18 × ℤ × ℤ) (j : Fin 12) : ℤ := Ac j * e.2.2.1 + Bc j * e.2.2.2 + Cc e.2.1 j - Cc e.1 j

theorem E_step : ∀ e ∈ E, ∀ j : Fin 12, dl e j ≤ 1 ∧ -dl e j ≤ 1 := by
  decide +kernel

theorem E_move : ∀ e ∈ E, e.2.2.1 ≠ 0 ∨ e.2.2.2 ≠ 0 ∨ e.1 ≠ e.2.1 := by
  decide +kernel

theorem adj_of_mem (e : Fin 18 × Fin 18 × ℤ × ℤ) (he : e ∈ E) (x y : ℤ) :
    G.Adj (x, y, e.1) (x + e.2.2.1, y + e.2.2.2, e.2.1) := by
  rw [G, SimpleGraph.fromRel_adj]
  refine ⟨?_, Or.inl ⟨e, he, rfl, rfl, rfl, rfl⟩⟩
  intro h
  simp only [Prod.mk.injEq] at h
  rcases E_move e he with h' | h' | h' <;> omega

/-- Along an edge e the potential of facet j changes by dl e j. -/
theorem shift (x y : ℤ) (e : Fin 18 × Fin 18 × ℤ × ℤ) (j : Fin 12) :
    pot (x + e.2.2.1, y + e.2.2.2, e.2.1) j = pot (x, y, e.1) j + dl e j := by
  simp only [pot, dl]
  ring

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

theorem pair_of {a f b : ℤ} (hl : a ≤ f) (hf : f = b) : a ≤ b + 0 := by omega

theorem bound_of {r f b : ℤ} (hr : r < f) (hf : f = b) : r + 1 ≤ b := by omega

theorem not_pair2 {a b : ℤ} (h : ¬ a ≤ b + (-2)) : b ≤ a + 1 := by omega

/-- Three facts pot a_k ≤ pot b_k + t_k and a bound r ≤ pot i0 at (x, y, s), with multipliers
whose x and y parts cancel and whose constants add up to a positive number, cannot hold together. -/
theorem farkas (x y : ℤ) (s : Fin 18) (a1 b1 a2 b2 a3 b3 i0 : Fin 12) (t1 t2 t3 r l1 l2 l3 l0 : ℤ)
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

/-- Certificates of the far facts, the same for every class: for maximal facet i and a facet j not
adjacent to i, the fields k1, k2, m1, m2, m0, mj of entry i * 12 + j give the facts pot k1 ≤ pot i,
pot k2 ≤ pot i, 23 ≤ pot i and pot i ≤ pot j + 1 with multipliers m1, m2, m0, mj. -/
def fdN (i j f : ℕ) : ℕ := tgetN 4476294975078739279895170608519590277900213493167183588636056961590508554547085291735880066988053791852987215843987358842999640075719889257284783539424608758266354246307259761306893249384431425439737403408171275437955640518350875596082097031352759980950374399363873795276959549804913097436063259872030392467496578362198389204482587114707546617394240019256895836456204773528094925053940529000489605808883179247319477009889244538507257015177438258288595871118675351250379628540311962706601689248332781848279052395269154200519700098647979875772525715253845212709602733973035677445463283060633210965496943053044689345847339774897176937641846816810190396601023911523279621889089762152347775586450509712429753200808736594176519986193261538810561897298736711786354397569610008784215425211728244909199737536592060113293100889985041895357376041718828330793118603264989018693893061697496951844042375181592780036002237736218698728106553541479323572008003639964173140694099910386230916942930097086914033748929186584694391323622921948631431059367294326462619831611383089656682701000073407507876280066023842520151004778715966779104489895649479811656585077627547270983992424422571569435035607897665367754481791746948258098107295271051495321517738384544289113777687416541147230720466232194727562965285027420459447726799021820921793430507686091987415754118590098186896793605486914608368300466817384846145148910687451633193247785895616901497096739666504986916111867232501649911334443632460504865652225057488442609868184883241102558775451820984952311796940206254933733891473828867800804453885879003853563725581177816711275583702054780078282282971326114306855968082635081472677072127063924830872525241103626350324785323040249501304677838180541316696248529917200164602672253942633949273854390803868203600492290375680 7 ((i * 12 + j) * 6 + f)

def fd (i j : Fin 12) (f : ℕ) : ℤ := (fdN i.val j.val f : ℤ)

def fk1 (i j : Fin 12) : Fin 12 := ⟨fdN i.val j.val 0 % 12, Nat.mod_lt _ (by norm_num)⟩

def fk2 (i j : Fin 12) : Fin 12 := ⟨fdN i.val j.val 1 % 12, Nat.mod_lt _ (by norm_num)⟩

def fm1 (i j : Fin 12) : ℤ := fd i j 2

def fm2 (i j : Fin 12) : ℤ := fd i j 3

def fm0 (i j : Fin 12) : ℤ := fd i j 4

def fmj (i j : Fin 12) : ℤ := fd i j 5

/-- The edges of E by position p, in natural numbers: source and target class, dx + 1, dy + 1, and
the potential changes dl + 8 at entry p * 12 + j. -/
def srcv (p : ℕ) : ℕ := tgetN 1117084182419855437601285805632067316532930034688256347575598390590293776907666894680522752 5 p

def dstv (p : ℕ) : ℕ := tgetN 1049119967952455997546890450568090596134263558958985605765127051619719094146457449816665313 5 p

def dxv (p : ℕ) : ℕ := tgetN 774084923321750405140898923062579537 2 p

def dyv (p : ℕ) : ℕ := tgetN 443075998594971957634585860752364948 2 p

def dlvN (p j : ℕ) : ℕ := tgetN 431941155898149998917183161837829723795523010794695797262528154245580964995746139848608682646409084241041569022059619815407222323205018925819631515086179644511175192189871242730509072138436906482410652731802792074509821149119650611254726374871259431031091465842756833097387570986528012240523281586253813107551880669960538123479368333542357061108703771294256698266285089059189730156540114903240726040436917616199869029564422993761947531525098423843867077982320768791580323713380505777083198880882457051242512409249481247078923360611173480929331672279944906143133752312809674849424518665691193740512060040104706616500530660833195485731629766712568933885563716940081758265495982714411530638920400455832939272558097482222846361860313767870048176391763534911005531787128220058470147403162303883224442016528476112427656734606691376659869220577531093840325946614737027045785 4 (p * 12 + j)

def dlv (p : ℕ) (j : Fin 12) : ℤ := (dlvN p j.val : ℤ) - 8

theorem dlv_neg (p : ℕ) (j : Fin 12) (h : dlvN p j.val + 1 ≤ 8) : dlv p j ≤ -1 := by
  unfold dlv
  omega

theorem dlv_le (p : ℕ) (j : Fin 12) (c : ℕ) (h : dlvN p j.val + 1 ≤ c + 8) : dlv p j ≤ (c : ℤ) - 1 := by
  unfold dlv
  omega

/-- The next and the previous facet around the growth polygon. -/
def nxt (i : Fin 12) : Fin 12 := ⟨(i.val + 1) % 12, Nat.mod_lt _ (by norm_num)⟩

def prv (i : Fin 12) : Fin 12 := ⟨(i.val + 11) % 12, Nat.mod_lt _ (by norm_num)⟩

/-- The facets i and j are not equal and not adjacent sides of the growth polygon. -/
def nonadj (i j : Fin 12) : Prop := j ≠ i ∧ j ≠ nxt i ∧ j ≠ prv i

instance : DecidableRel nonadj := fun i j => by unfold nonadj; infer_instance

/-- The x and y parts of the far certificate of (i, j) cancel, in natural numbers (Ac = AcN - 8). -/
def farXYN (i j : ℕ) : Bool :=
  (fdN i j 2 * AcN (fdN i j 0 % 12) + fdN i j 3 * AcN (fdN i j 1 % 12) + fdN i j 5 * AcN i + fdN i j 4 * 8 ==
      (fdN i j 2 + fdN i j 3 + fdN i j 4) * AcN i + fdN i j 5 * AcN j) &&
    (fdN i j 2 * BcN (fdN i j 0 % 12) + fdN i j 3 * BcN (fdN i j 1 % 12) + fdN i j 5 * BcN i + fdN i j 4 * 8 ==
      (fdN i j 2 + fdN i j 3 + fdN i j 4) * BcN i + fdN i j 5 * BcN j)

/-- The constants of the far certificate of (i, j) at class s add up to a positive number. -/
def farCN (s i j : ℕ) : Bool :=
  Nat.blt ((fdN i j 2 + fdN i j 3 + fdN i j 4) * CcN s i + fdN i j 5 * (CcN s j + 1))
    (fdN i j 2 * CcN s (fdN i j 0 % 12) + fdN i j 3 * CcN s (fdN i j 1 % 12) + fdN i j 5 * CcN s i +
      fdN i j 4 * 31)

/-- j is i or a neighbor of i around the growth polygon. -/
def nearB (i j : ℕ) : Bool := j == i || j == (i + 1) % 12 || j == (i + 11) % 12

def farOK : Bool := (List.range 12).all fun i => (List.range 12).all fun j => nearB i j || farXYN i j

def farCOK : Bool :=
  (List.range 18).all fun s => (List.range 12).all fun i => (List.range 12).all fun j => nearB i j || farCN s i j

/-- The edge tables agree with E; dl in natural numbers, moved across (Ac = AcN - 8, dx = dxv - 1). -/
def dlOK : Bool :=
  (List.range 60).all fun p =>
    decide ((E.getD p (0, 0, 0, 0)).1.val = srcv p ∧ (E.getD p (0, 0, 0, 0)).2.1.val = dstv p ∧
      (E.getD p (0, 0, 0, 0)).2.2.1 + 1 = (dxv p : ℤ) ∧ (E.getD p (0, 0, 0, 0)).2.2.2 + 1 = (dyv p : ℤ)) &&
    (List.range 12).all fun j =>
      dlvN p j + 1 * AcN j + 8 * dxv p + 1 * BcN j + 8 * dyv p + CcN (srcv p) j ==
        AcN j * dxv p + BcN j * dyv p + 16 + CcN (dstv p) j + 8

/-- The far certificate of (i, j) at class s, in the integers. -/
def farCert (s : Fin 18) (i j : Fin 12) : Prop :=
  0 ≤ fm1 i j ∧ 0 ≤ fm2 i j ∧ 0 ≤ fmj i j ∧ 0 ≤ fm0 i j ∧
    fm1 i j * (Ac (fk1 i j) - Ac i) + fm2 i j * (Ac (fk2 i j) - Ac i) + fmj i j * (Ac i - Ac j) - fm0 i j * Ac i = 0 ∧
    fm1 i j * (Bc (fk1 i j) - Bc i) + fm2 i j * (Bc (fk2 i j) - Bc i) + fmj i j * (Bc i - Bc j) - fm0 i j * Bc i = 0 ∧
    0 < fm1 i j * (Cc s (fk1 i j) - Cc s i - 0) + fm2 i j * (Cc s (fk2 i j) - Cc s i - 0) +
      fmj i j * (Cc s i - Cc s j - 1) + fm0 i j * (23 - Cc s i)

/-- Beyond F = 22, a facet that is not adjacent to a maximal facet i has slack at least 2. -/
theorem far (s : Fin 18) (i j : Fin 12) (hc : farCert s i j) (x y : ℤ)
    (h : F (x, y, s) = pot (x, y, s) i) (hF : 22 < F (x, y, s)) :
    pot (x, y, s) j ≤ pot (x, y, s) i + (-2) := by
  by_contra hc'
  exact farkas x y s (fk1 i j) i (fk2 i j) i i j i 0 0 1 23 (fm1 i j) (fm2 i j) (fmj i j) (fm0 i j) hc
    (pair_of (le_F _ _) h) (pair_of (le_F _ _) h) (not_pair2 hc') (bound_of hF h)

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

/-- Descent rules beyond F = 22, for class s, maximal facet i and the slack classes c1, c2 of the
next and the previous facet: kind 0 names an edge by its position in E; kind 1 is a corner point
within F ≤ 22 (multipliers mu1, mu2, mu0); kinds 2 and 3 are a line of the next or the previous
facet without lattice points (modulus g). -/
def ruleT : ℕ := 12317668867261385146500718339549784691953655426427624972904297052000402149891759035100326395683888169380104597762605141346287897089934430145814700895165333955495623398978334765139327673712408595382865672328724028802776344264773944461618196044345445805301855735730271584061668962581200486387116745968483462182362354018453596860432121265596586136081178578332263563505112389826322223365049692143856483631667216061666492562151167066057607180286573541107139971815516006624223458574986555289886521552544173878942058475372433368897553305699120642948099766574376089441276852152433585725627979517071457913509110765073916709680704161678517661690802296027182341380644514210900393910120514142133230229537498873798001143403059973000308608638921719039122172542893067164316741356438340989397097840143135373795327097291258704220831994988343551777792964997447882038627430131531017394193691870434627457756606924786712457680318834269973458886805857670333578887941538593228558892958965560967510020001323837803406915637754052577622583635323921308839710124447907302631422616044974765331765246197748400993707013494386378561598379538755157127352014318149287648788778656311660828840888536161045656447715243929245334133493216003933677283866681528542834246291910317909314605734211668797920963443089686848877880620908087519131652206659288832688539659769153971245451289230497747019714638502240667945976792797915712266134764624256411492773931065558616713335971353174471593598874976078526477089232838962728401191275853187693505684293632789191807343502298936508886126489021384120801033861948346619676259438738412591301974206044190580550699697035407787145992099723136383220536065827908894923278388193432578646724185066471943731083908395376511781929188627259992716422540169609621662448558886322856807952376797703551781103143055459482487728859305211206421777493928338416739757820738761584115641980661664074359090905301725553119906866895050184130093140927624824641553063793668107713257329990618008852855455120228472746244244150207626004127574745157707757066089383029577344403382139048558958598529220543402042527714802192325152840354989121755658853097468794657660862420233942250505188770400977870178536050908466013650190267252854246597752543492216934838664519040063620699662374992985351363253187949435346580890302251270689500109735483260780485639684694545364903698095453313923289947104559270693052814274722881314454883665713524676764908355008118168923392028459147978072195508127940605095931868020112684490133798893571803801856779944779667430041612005963818092332324217184197853058464718307630500212952038104087123381531640748054606375346391864039984531790031492717560758532583804155378808620233530392782088852343067774988444652811744614680386248702555476085005444274026354445351776243481825928798128457792101631485901688355980366907550301554252957673615435401760786541554734979736560788354649627887257044277393402822212818180921273495414447899446741653877333866795603038246245569738105535961725905859496104137427404672352488553334912212516276151837278822208045320602165316132963566111767807308719038714067126842149767246398039327612658949591262335142022276864954691016071035153309441520002208075658436999784638000261418049752820275363218548951884999880394411983244934719796823479865957603420747327627078312270962400877070060300762222874563770532253742019466528991323784553122880254168793033529463326623018990030598040888414439673499470530182592717806077789567435782263983365635972385972715792172554570739420869701200506734571894133258814958207321499001994803767314110835377052829816646257917414903340708140438384495975479544256535940509922612891344844592346746881439552685522957379812914981156407381004280564128222999024555505221964649777034010312169662466651960755559904699469503737671018854412817414086913779123574566506246469589811735473925298305216547868136356613244625321873426454287545295114005336938335400778035010522169543797089948310051229421386955969230201419186080187332982518352748046620883530092207043412845444234609593115800723039409426295650249422756738123855999897405483231456380511880371488157564918637195913731293571
def ruleV : ℕ := 133638266545041345772229243335428112372954205657149535598844875814029187181521463403586665208998620120379552617351348798827708805353376092344059176393379920196820935458297207655037102227297426825943242940053282246968251997604274931186460453205028107132691363093187179808455904482595144410166829751591482411245246119338348641419901725699062473957039841917785830092413386580357788629524673336448465711943146636939368312468584217100585063732953300538938724855077723189689692412242666829701357235528365407231520447730803672962970361736331916291209963408343418214708722724619613676373269767434230489826946215083552922964355572906724955730019702681939745307524048868680270322618687718008657397072924444728145446380483436016614365121595327467022899801930718684703480478980812687681056681669041039940472465881154409584730523951479214897838500436463579987317830530274889245980098560
def ruleW (s k : ℕ) : ℕ := ruleV >>> (42 * (ruleT >>> (7 * (s * 108 + k)) % 2 ^ 7)) % 2 ^ 42

def rd (s : Fin 18) (i : Fin 12) (c1 c2 : Fin 3) (f : ℕ) : ℤ :=
  tget (ruleW s.val (((i.val * 3 + c1.val) * 3 + c2.val))) 7 64 f

def rk (s : Fin 18) (i : Fin 12) (c1 c2 : Fin 3) : ℕ := (rd s i c1 c2 0).toNat

def re (s : Fin 18) (i : Fin 12) (c1 c2 : Fin 3) : ℕ := (rd s i c1 c2 1).toNat

def r1 (s : Fin 18) (i : Fin 12) (c1 c2 : Fin 3) : ℤ := rd s i c1 c2 2

def r2 (s : Fin 18) (i : Fin 12) (c1 c2 : Fin 3) : ℤ := rd s i c1 c2 3

def r0 (s : Fin 18) (i : Fin 12) (c1 c2 : Fin 3) : ℤ := rd s i c1 c2 4

def rg (s : Fin 18) (i : Fin 12) (c1 c2 : Fin 3) : ℤ := rd s i c1 c2 5

def ruleOK (s : Fin 18) (i : Fin 12) (c1 c2 : Fin 3) : Bool :=
  if rk s i c1 c2 = 0 then
    decide (re s i c1 c2 < 60 ∧ srcv (re s i c1 c2) = s.val ∧ dlvN (re s i c1 c2) i.val + 1 ≤ 8 ∧
      dlvN (re s i c1 c2) (nxt i).val + 1 ≤ c1.val + 8 ∧ dlvN (re s i c1 c2) (prv i).val + 1 ≤ c2.val + 8)
  else if rk s i c1 c2 = 1 then
    decide (c1.val ≤ 1 ∧ c2.val ≤ 1 ∧ 0 < r0 s i c1 c2 ∧
      r1 s i c1 c2 * (Ac i - Ac (nxt i)) + r2 s i c1 c2 * (Ac i - Ac (prv i)) = r0 s i c1 c2 * Ac i ∧
      r1 s i c1 c2 * (Bc i - Bc (nxt i)) + r2 s i c1 c2 * (Bc i - Bc (prv i)) = r0 s i c1 c2 * Bc i ∧
      r1 s i c1 c2 * ((c1.val : ℤ) - (Cc s i - Cc s (nxt i))) +
        r2 s i c1 c2 * ((c2.val : ℤ) - (Cc s i - Cc s (prv i))) + r0 s i c1 c2 * Cc s i ≤ r0 s i c1 c2 * 22)
  else if rk s i c1 c2 = 2 then
    decide (c1.val ≤ 1 ∧ rg s i c1 c2 ∣ Ac i - Ac (nxt i) ∧ rg s i c1 c2 ∣ Bc i - Bc (nxt i) ∧
      ¬ rg s i c1 c2 ∣ (c1.val : ℤ) - (Cc s i - Cc s (nxt i)))
  else if rk s i c1 c2 = 3 then
    decide (c2.val ≤ 1 ∧ rg s i c1 c2 ∣ Ac i - Ac (prv i) ∧ rg s i c1 c2 ∣ Bc i - Bc (prv i) ∧
      ¬ rg s i c1 c2 ∣ (c2.val : ℤ) - (Cc s i - Cc s (prv i)))
  else false

/-- All the tables: the far certificates for non-adjacent facets, the edge tables and the descent
rules. -/
theorem tables_ok : farOK = true ∧ farCOK = true ∧ dlOK = true ∧ (∀ s i c1 c2, ruleOK s i c1 c2 = true) := by
  decide +kernel

/-- The far certificates hold in the integers: the natural-number checks moved across. -/
theorem far_cert (s : Fin 18) (i j : Fin 12) (hij : nonadj i j) : farCert s i j := by
  have hn : nearB i.val j.val = false := by
    obtain ⟨h1, h2, h3⟩ := hij
    have e1 : j.val ≠ i.val := fun h => h1 (Fin.ext h)
    have e2 : j.val ≠ (i.val + 1) % 12 := fun h => h2 (Fin.ext h)
    have e3 : j.val ≠ (i.val + 11) % 12 := fun h => h3 (Fin.ext h)
    simp only [nearB, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    exact ⟨⟨e1, e2⟩, e3⟩
  have hxy := tables_ok.1
  have hc := tables_ok.2.1
  unfold farOK at hxy
  unfold farCOK at hc
  simp only [List.all_eq_true, List.mem_range] at hxy hc
  have hx := hxy i.val i.isLt j.val j.isLt
  have hk := hc s.val s.isLt i.val i.isLt j.val j.isLt
  rw [hn, Bool.false_or] at hx hk
  simp only [farXYN, Bool.and_eq_true, beq_iff_eq] at hx
  simp only [farCN, Nat.blt_eq] at hk
  obtain ⟨hA, hB⟩ := hx
  have cA := congrArg (Nat.cast : ℕ → ℤ) hA
  have cB := congrArg (Nat.cast : ℕ → ℤ) hB
  have ck := (Nat.cast_lt (α := ℤ)).mpr hk
  push_cast at cA cB ck
  simp only [farCert, fm1, fm2, fmj, fm0, fd, Ac_eq, Bc_eq, Cc_eq, fk1, fk2]
  refine ⟨by positivity, by positivity, by positivity, by positivity, by linear_combination cA,
    by linear_combination cB, ?_⟩
  ring_nf at ck ⊢
  linarith

theorem edge_at (p : ℕ) (hp : p < 60) :
    srcv p = (E.getD p (0, 0, 0, 0)).1.val ∧ ∀ j, dlv p j = dl (E.getD p (0, 0, 0, 0)) j := by
  have h := tables_ok.2.2.1
  unfold dlOK at h
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := h p hp
  refine ⟨h1.symm, fun j => ?_⟩
  have hN := congrArg (Nat.cast : ℕ → ℤ) (h5 j.val j.isLt)
  push_cast at hN
  generalize E.getD p (0, 0, 0, 0) = e at h1 h2 h3 h4 ⊢
  obtain ⟨s1, s2, dx, dy⟩ := e
  simp only at h1 h2 h3 h4
  have ex : dx = (dxv p : ℤ) - 1 := by omega
  have ey : dy = (dyv p : ℤ) - 1 := by omega
  subst ex ey
  simp only [dlv, dl, Ac_eq, Bc_eq, Cc_eq, h1, h2]
  linear_combination hN

theorem edge_tab (p : ℕ) (hp : p < 60) :
    (E.getD p (0, 0, 0, 0)).1.val = srcv p ∧ (E.getD p (0, 0, 0, 0)).2.1.val = dstv p ∧
      (E.getD p (0, 0, 0, 0)).2.2.1 + 1 = (dxv p : ℤ) ∧ (E.getD p (0, 0, 0, 0)).2.2.2 + 1 = (dyv p : ℤ) := by
  have h := tables_ok.2.2.1
  unfold dlOK at h
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact (h p hp).1

theorem point_contra (x y : ℤ) (s : Fin 18) (i : Fin 12) (c1 c2 : ℤ) (u1 u2 u0 : ℤ) (hu0 : 0 < u0)
    (ha : u1 * (Ac i - Ac (nxt i)) + u2 * (Ac i - Ac (prv i)) = u0 * Ac i)
    (hb : u1 * (Bc i - Bc (nxt i)) + u2 * (Bc i - Bc (prv i)) = u0 * Bc i)
    (hc : u1 * (c1 - (Cc s i - Cc s (nxt i))) + u2 * (c2 - (Cc s i - Cc s (prv i))) + u0 * Cc s i ≤ u0 * 22)
    (e1 : pot (x, y, s) i - pot (x, y, s) (nxt i) = c1) (e2 : pot (x, y, s) i - pot (x, y, s) (prv i) = c2)
    (hF : 22 < pot (x, y, s) i) : False := by
  have m1 : u1 * (pot (x, y, s) i - pot (x, y, s) (nxt i)) = u1 * c1 := by rw [e1]
  have m2 : u2 * (pot (x, y, s) i - pot (x, y, s) (prv i)) = u2 * c2 := by rw [e2]
  have key := mul_lt_mul_of_pos_left hF hu0
  have ha' : (u1 * (Ac i - Ac (nxt i)) + u2 * (Ac i - Ac (prv i))) * x = u0 * Ac i * x := by rw [ha]
  have hb' : (u1 * (Bc i - Bc (nxt i)) + u2 * (Bc i - Bc (prv i))) * y = u0 * Bc i * y := by rw [hb]
  simp only [pot] at m1 m2 key
  nlinarith [ha', hb', m1, m2, key, hc]

theorem dvd_contra (x y : ℤ) (a b c g : ℤ) (ha : g ∣ a) (hb : g ∣ b) (hc : ¬ g ∣ c) (e : a * x + b * y = c) :
    False :=
  hc (e ▸ dvd_add (dvd_mul_of_dvd_left ha x) (dvd_mul_of_dvd_left hb y))

/-- Beyond F = 22 every vertex has a neighbor where F is one less. -/
theorem far_step (s : Fin 18) (i : Fin 12) (x y : ℤ) (h : F (x, y, s) = pot (x, y, s) i)
    (hF : 22 < F (x, y, s)) : ∃ w, G.Adj (x, y, s) w ∧ F w + 1 = F (x, y, s) := by
  have p1 : 0 ≤ pot (x, y, s) i - pot (x, y, s) (nxt i) := by have := le_F (x, y, s) (nxt i); omega
  have p2 : 0 ≤ pot (x, y, s) i - pot (x, y, s) (prv i) := by have := le_F (x, y, s) (prv i); omega
  have hv := tables_ok.2.2.2 s i (scl (pot (x, y, s) i - pot (x, y, s) (nxt i)))
    (scl (pot (x, y, s) i - pot (x, y, s) (prv i)))
  have q1 := scl_le _ p1
  have q2 := scl_le _ p2
  unfold ruleOK at hv
  split_ifs at hv with k0 k1 k2 k3
  · -- an edge that descends
    simp only [decide_eq_true_eq] at hv
    obtain ⟨hlen, hsrc, hdi, hdn, hdp⟩ := hv
    have hdi := dlv_neg _ _ hdi
    have hdn := dlv_le _ _ _ hdn
    have hdp := dlv_le _ _ _ hdp
    obtain ⟨hs0, hdl⟩ := edge_at _ hlen
    have hmem : E.getD (re s i (scl (pot (x, y, s) i - pot (x, y, s) (nxt i)))
        (scl (pot (x, y, s) i - pot (x, y, s) (prv i)))) (0, 0, 0, 0) ∈ E := by
      rw [List.getD_eq_getElem _ _ hlen]
      exact List.getElem_mem hlen
    rw [hdl] at hdi hdn hdp
    rw [hs0] at hsrc
    generalize E.getD (re s i (scl (pot (x, y, s) i - pot (x, y, s) (nxt i)))
        (scl (pot (x, y, s) i - pot (x, y, s) (prv i)))) (0, 0, 0, 0) = e at hmem hsrc hdi hdn hdp
    have hs : e.1 = s := Fin.ext hsrc
    have ha := adj_of_mem e hmem x y
    rw [hs] at ha
    refine ⟨_, ha, step_down _ _ ha (fun j => ?_)⟩
    have hsh := shift x y e j
    rw [hs] at hsh
    rw [hsh]
    have hst := (E_step e hmem j).1
    have hj := le_F (x, y, s) j
    by_cases hji : j = i
    · subst hji
      omega
    by_cases hjn : j = nxt i
    · subst hjn
      omega
    by_cases hjp : j = prv i
    · subst hjp
      omega
    have hna : nonadj i j := ⟨hji, hjn, hjp⟩
    have := far s i j (far_cert s i j hna) x y h hF
    omega
  · -- a corner point within F ≤ 22
    simp only [decide_eq_true_eq] at hv
    obtain ⟨hc1, hc2, hu0, ha, hb, hc⟩ := hv
    exact (point_contra x y s i _ _ _ _ _ hu0 ha hb hc (scl_eq _ p1 hc1) (scl_eq _ p2 hc2) (h ▸ hF)).elim
  · -- the line of the next facet has no lattice point
    simp only [decide_eq_true_eq] at hv
    obtain ⟨hc1, ha, hb, hc⟩ := hv
    have e1 := scl_eq _ p1 hc1
    generalize scl (pot (x, y, s) i - pot (x, y, s) (nxt i)) = c at e1 ha hb hc
    simp only [pot] at e1
    exact (dvd_contra x y _ _ _ _ ha hb hc (by linear_combination e1)).elim
  · -- the line of the previous facet has no lattice point
    simp only [decide_eq_true_eq] at hv
    obtain ⟨hc2, ha, hb, hc⟩ := hv
    have e2 := scl_eq _ p2 hc2
    generalize scl (pot (x, y, s) i - pot (x, y, s) (prv i)) = c at e2 ha hb hc
    simp only [pot] at e2
    exact (dvd_contra x y _ _ _ _ ha hb hc (by linear_combination e2)).elim

theorem far_desc (v : V) (hF : 22 < F v) : ∃ w, G.Adj v w ∧ F w + 1 = F v := by
  obtain ⟨x, y, s⟩ := v
  obtain ⟨i, hi⟩ := exists_F (x, y, s)
  exact far_step s i x y hi hF

/-- Three bounds pot a_k ≤ t and one linear fact px x + py y + q ≤ 0 at (x, y, s), with
multipliers whose x and y parts cancel and whose constants add up to a positive number, cannot
hold together. -/
theorem farkas_ub (x y : ℤ) (s : Fin 18) (a1 a2 a3 : Fin 12) (t l1 l2 l3 px py q lq : ℤ)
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

theorem box_c0 : ∀ s : Fin 18, 0 < 1 * (Cc s 2 - 22) + 6 * (Cc s 11 - 22) + 0 * (Cc s 0 - 22) + 39 * 5 := by
  decide +kernel

theorem box_c1 : ∀ s : Fin 18, 0 < 6 * (Cc s 5 - 22) + 1 * (Cc s 9 - 22) + 0 * (Cc s 0 - 22) + 33 * 5 := by
  decide +kernel

theorem box_c2 : ∀ s : Fin 18, 0 < 4 * (Cc s 2 - 22) + 3 * (Cc s 4 - 22) + 0 * (Cc s 0 - 22) + 39 * 5 := by
  decide +kernel

theorem box_c3 : ∀ s : Fin 18, 0 < 4 * (Cc s 8 - 22) + 3 * (Cc s 10 - 22) + 0 * (Cc s 0 - 22) + 39 * 5 := by
  decide +kernel

theorem box_c4 : ∀ s : Fin 18, 0 < 6 * (Cc s 5 - (-1)) + 6 * (Cc s 11 - (-1)) + 0 * (Cc s 0 - (-1)) + 0 * 0 := by
  decide +kernel

/-- Every vertex with F at most 22 lies in the cells |x| ≤ 4, |y| ≤ 4 (one certificate per
direction for all classes). -/
theorem near_box (x y : ℤ) (s : Fin 18) (hF : F (x, y, s) ≤ 22) :
    -4 ≤ x ∧ x ≤ 4 ∧ -4 ≤ y ∧ y ≤ 4 := by
  have u := fun k => (le_F (x, y, s) k).trans hF
  refine ⟨?_, ?_, ?_, ?_⟩ <;> by_contra hc
  · exact farkas_ub x y s 2 11 0 22 1 6 0 1 0 5 39 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, box_c0 s⟩ (u _) (u _) (u _) (by omega)
  · exact farkas_ub x y s 5 9 0 22 6 1 0 (-1) 0 5 33 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, box_c1 s⟩ (u _) (u _) (u _) (by omega)
  · exact farkas_ub x y s 2 4 0 22 4 3 0 0 1 5 39 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, box_c2 s⟩ (u _) (u _) (u _) (by omega)
  · exact farkas_ub x y s 8 10 0 22 4 3 0 0 (-1) 5 39 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, box_c3 s⟩ (u _) (u _) (u _) (by omega)

theorem F_nonneg (v : V) : 0 ≤ F v := by
  obtain ⟨x, y, s⟩ := v
  by_contra hc
  have u := fun k => (le_F (x, y, s) k).trans (show F (x, y, s) ≤ -1 by omega)
  exact farkas_ub x y s 5 11 0 (-1) 6 6 0 0 0 0 0 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, box_c4 s⟩ (u _) (u _) (u _) (by norm_num)

/-- For the cell (a - 4, b - 4) and class s of the box, the position in E of an edge along which
F descends (0 where none is needed). -/
def hint (a b s : ℕ) : ℕ := 2532913356955360971077949213700323423041325754340355349017355996839718218007775578105126589358236524755843193259991902878488983474656449933204639014295347394636083400748132897371398774435365469115300559015060606583122694044476736532441251528970309061058851237800907315907167900923772979494168463949232715943553771081845709330358694652436025117045656057472383880693213378031250723343148694707537491863672105978813198994490698382698163842466293134637900620332617697049444307616550819683994522449291039628955407359774235507230131483781120344311398407403244326286161206979871032746209537184253304488916073423916348387819580720813478093014781364231279441826160856664165841578715262627347413184893461232781432659045663773025936948929250360331736553705312972551123342481667814827801771026090250449092371699066379222814875757072076409534830934001991000047099103663872804158796138378683716006284120394267694421044001175329274608950751661374379561147588283052256466869422473310569107603426592099779597474075369272524328146218943897529146205474411842503824458782874412126110208742243871359847203826760994431364339529521206766283318303157874863755395866781830774817501319195573821293646395551883459096897795741979216429837110512540481557097891357413581498094608048516373432447749811973176359137207964266913826775291663008503053468353007137632544544380946938680596103571968319335186128262797843886471057132867962131996363451644161994376866941250323509682637575777052565906121273801406121545364945420915314166864886804642329027186339965197748977705467267883329649223000163594683573679981238980270745749383549421713711184886948738685467997261660218760151351650755021414860754233320107591040903425169035181966183348148389998081134482498595200108439677913579727983032660491418217278666046742290168024127908280965011031562809968417454189403272042398351525961717130653809197764184226692121384746168033978283955726057373224178975578005832983774863943424861831328868913699142309825261783066838050620852388211427222923888055847636146179860281394091713375272358739594114417652718404246774840217391454259139665852061188032053818436903721294020664588934048435594605967183343081499630517149636350132840677293665083254722575179380348142008310393671592523765280105562112 >>> (6 * ((a * 9 + b) * 18 + s)) % 2 ^ 6

/-- The near box in natural numbers: at the cell (a - 4, b - 4) and class s, potential i plus
36 + 6 a + 6 b, with non-negative coefficients. -/
def fnt (a b s : ℕ) (i : Fin 12) : ℕ :=
  tgetN 2446735348512 4 i.val * a + tgetN 136119179083797 4 i.val * b + tgetN 57515323482494349172607947424355953927030362221723498256729237187205814572372788464161937179909724736574126929210068603062061988641421918112842712072171973076482364346381340213194076292477321397128656591787300233199358345338866029482521112482643250562339773239880811074667007706198312986226818933700289993606330506768175104452483179026816466790852970754788355572948637635011881786852842750175079991387073622049075875949375693541960213721246675977312019520 7 (s * 12 + i.val)

def FN (a b s : ℕ) : ℕ := max (max (max (max (max (max (max (max (max (max (max (fnt a b s 0) (fnt a b s 1)) (fnt a b s 2)) (fnt a b s 3)) (fnt a b s 4)) (fnt a b s 5)) (fnt a b s 6)) (fnt a b s 7)) (fnt a b s 8)) (fnt a b s 9)) (fnt a b s 10)) (fnt a b s 11)

theorem fnt_tab : ∀ s : Fin 18, ∀ i : Fin 12, (tgetN 2446735348512 4 i.val : ℤ) = Ac i + 6 ∧
    (tgetN 136119179083797 4 i.val : ℤ) = Bc i + 6 ∧
    (tgetN 57515323482494349172607947424355953927030362221723498256729237187205814572372788464161937179909724736574126929210068603062061988641421918112842712072171973076482364346381340213194076292477321397128656591787300233199358345338866029482521112482643250562339773239880811074667007706198312986226818933700289993606330506768175104452483179026816466790852970754788355572948637635011881786852842750175079991387073622049075875949375693541960213721246675977312019520 7 (s.val * 12 + i.val) : ℤ) = Cc s i - Ac i * 4 - Bc i * 4 + 36 := by
  decide +kernel

theorem fnt_eq (a b : ℕ) (s : Fin 18) (i : Fin 12) :
    (fnt a b s.val i : ℤ) = pot ((a : ℤ) - 4, (b : ℤ) - 4, s) i + (36 + 6 * a + 6 * b) := by
  obtain ⟨h1, h2, h3⟩ := fnt_tab s i
  simp only [fnt, pot]
  push_cast
  rw [h1, h2, h3]
  ring

theorem FN_eq (a b : ℕ) (s : Fin 18) :
    (FN a b s.val : ℤ) = F ((a : ℤ) - 4, (b : ℤ) - 4, s) + (36 + 6 * a + 6 * b) := by
  simp only [FN, F, Nat.cast_max, fnt_eq, max_add_add_right]

/-- Every vertex of the box with F at most 22, other than v0, has a neighbor where F is one less:
the edge at position hint (FN of the neighbor + 1 + (6 + 6) 1 = FN + 6 dx' + 6 dy', with
dx' = dx + 1 and dy' = dy + 1). -/
def nearOK : Bool :=
  (List.range 9).all fun a => (List.range 9).all fun b => (List.range 18).all fun s =>
    Nat.blt (58 + 6 * a + 6 * b) (FN a b s) || (a == 4 && b == 4 && s == 0) ||
      (Nat.blt (hint a b s) 60 && srcv (hint a b s) == s && Nat.ble 1 (a + dxv (hint a b s)) &&
        Nat.ble 1 (b + dyv (hint a b s)) &&
        FN (a + dxv (hint a b s) - 1) (b + dyv (hint a b s) - 1) (dstv (hint a b s)) + 1 + 12 ==
          FN a b s + 6 * dxv (hint a b s) + 6 * dyv (hint a b s))

theorem nearOK_eq : nearOK = true := by
  decide +kernel

theorem near_desc (v : V) (hF : F v ≤ 22) (hv : v ≠ v0) : ∃ w, G.Adj v w ∧ F w + 1 = F v := by
  obtain ⟨x, y, s⟩ := v
  obtain ⟨hx1, hx2, hy1, hy2⟩ := near_box x y s hF
  have h := nearOK_eq
  unfold nearOK at h
  simp only [List.all_eq_true, List.mem_range] at h
  have h' := h (x + 4).toNat (by omega) (y + 4).toNat (by omega) s.val s.isLt
  have ex : (((x + 4).toNat : ℕ) : ℤ) - 4 = x := by omega
  have ey : (((y + 4).toNat : ℕ) : ℤ) - 4 = y := by omega
  generalize (x + 4).toNat = a at h' ex
  generalize (y + 4).toNat = b at h' ey
  have fv := FN_eq a b s
  rw [ex, ey] at fv
  simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, beq_iff_eq] at h'
  rcases h' with (h1 | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨⟨⟨hlen, hs⟩, hdx⟩, hdy⟩, hfe⟩
  · have c1 := (Nat.cast_lt (α := ℤ)).mpr h1
    push_cast at c1
    omega
  · exfalso
    apply hv
    have hx0 : x = 0 := by omega
    have hy0 : y = 0 := by omega
    have hs0 : s = 0 := Fin.ext (by rw [h3]; rfl)
    subst hx0 hy0 hs0
    rfl
  · obtain ⟨e1, e2, e3, e4⟩ := edge_tab _ hlen
    have he : E.getD (hint a b s.val) (0, 0, 0, 0) ∈ E := by
      rw [List.getD_eq_getElem _ _ hlen]
      exact List.getElem_mem hlen
    rw [← e2] at hfe
    generalize E.getD (hint a b s.val) (0, 0, 0, 0) = e at he e1 e2 e3 e4 hfe
    obtain ⟨s1, s2, dx, dy⟩ := e
    simp only at e1 e2 e3 e4 hfe
    have hs1 : s1 = s := Fin.ext (e1.trans hs)
    have ha := adj_of_mem _ he x y
    simp only at ha
    rw [hs1] at ha
    refine ⟨_, ha, ?_⟩
    have fw := FN_eq (a + dxv (hint a b s.val) - 1) (b + dyv (hint a b s.val) - 1) s2
    have cw1 : (((a + dxv (hint a b s.val) - 1 : ℕ) : ℤ)) - 4 = x + dx := by omega
    have cw2 : (((b + dyv (hint a b s.val) - 1 : ℕ) : ℤ)) - 4 = y + dy := by omega
    rw [cw1, cw2] at fw
    have cf := congrArg (Nat.cast : ℕ → ℤ) hfe
    push_cast at cf
    omega

theorem desc (v : V) (hv : v ≠ v0) : ∃ w, G.Adj v w ∧ F w + 1 = F v := by
  by_cases hF : F v ≤ 22
  · exact near_desc v hF hv
  · exact far_desc v (by omega)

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

/-- The graph distance from v0 is the largest facet potential. -/
theorem dist_eq (v : V) : G.dist v0 v = (F v).toNat := by
  apply dist_eq_of_potential G v0 (fun v => (F v).toNat)
  · show (F v0).toNat = 0
    decide
  · intro u w h
    have := lip u w h
    have := F_nonneg w
    have := F_nonneg u
    show (F w).toNat ≤ (F u).toNat + 1
    omega
  · intro v hv
    obtain ⟨w, hw, he⟩ := desc v hv
    refine ⟨w, hw, ?_⟩
    have := F_nonneg w
    show (F w).toNat + 1 = (F v).toNat
    omega


/-! ## Counting the spheres

The sphere F = n splits into pieces: class s and the first facet i attaining the maximum. The
gradient of facet i is gc i times the primitive vector (Ap i, Bp i), so the points of class s with
pot_i = n lie on the line Ap i x + Bp i y = c with c = lev s i n, and only when gc i divides
n - Cc s i. That line is par s i c u = (al i c + Bp i u, be i c - Ap i u), and potential j is
ka i j c + Dm i j u + Cc s j there (`pot_par`). The previous facet bounds u from above, the next one
from below, and for n ≥ 14 the other facets lie below by Farkas certificates (`certG_ok`,
`certC_ok`). So each piece is an interval of integers (`piece_eq`), the sphere size is a sum of floor
quotients (`cnt_eq_S`), and shifting n by 234 moves every quotient by an integer (`inner_shift`,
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
def AW (i : ℕ) : ℕ := tgetN 39976732243266 4 i

def BW (i : ℕ) : ℕ := tgetN 173649175978551 4 i

def CW (s i : ℕ) : ℕ := tgetN (CcT s) 4 i

theorem A_W (i : Fin 12) : Ac i = (AW i.val : ℤ) - 8 := rfl

theorem B_W (i : Fin 12) : Bc i = (BW i.val : ℤ) - 8 := rfl

theorem C_W (s : Fin 18) (i : Fin 12) : Cc s i = (CW s.val i.val : ℤ) - 8 := rfl

def gcV (k : ℕ) : ℕ := ctabN 6247925 2 k

def gcN (k : ℕ) : ℤ := (gcV k : ℤ)

def gc (i : Fin 12) : ℤ := gcN i.val

def ApV (k : ℕ) : ℕ := ctabN 2575584359712 4 k

def ApN (k : ℕ) : ℤ := (ApV k : ℤ) - 6

def Ap (i : Fin 12) : ℤ := ApN i.val

def BpV (k : ℕ) : ℕ := ctabN 117062122877700 4 k

def BpN (k : ℕ) : ℤ := (BpV k : ℤ) - 5

def Bp (i : Fin 12) : ℤ := BpN i.val

def alV (k : ℕ) : ℕ := ctabN 6951945 2 k

def alN (k : ℕ) : ℤ := (alV k : ℤ) - 1

def al (i : Fin 12) : ℤ := alN i.val

def beV (k : ℕ) : ℕ := ctabN 11116560 2 k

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
def par (s : Fin 18) (i : Fin 12) (c u : ℤ) : V :=
  (al i * c + Bp i * u, be i * c - Ap i * u, s)

theorem pot_par (s : Fin 18) (i j : Fin 12) (c u : ℤ) :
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

theorem par_inj (s : Fin 18) (i : Fin 12) (c : ℤ) : Function.Injective (par s i c) := by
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
(pot_i ≤ pot_j) plus cf0 times (14 ≤ pot_i) is a contradiction, for every class. -/

def cf1V (k : ℕ) : ℕ := ctabN 521442781076855689110869060314515342588609961329816636122698537807511318436457426981321077593939088876637509179961028117621583935955769415984875549711897804140865182208430929539635393893197532000316291325812015104 5 k

def cf2V (k : ℕ) : ℕ := ctabN 469585317169355986365805810957248900790601441180921708321066409330536790490158953841571611845461730787520167837330333637736600294409494921551356770632280124129273515837284641699556648770470308422361330045222654947762158485890634627966424840134368779177984 6 k

def cf3V (k : ℕ) : ℕ := ctabN 347503030714050003000092313945142887579640985985516153829851486868844346795207296115111437965382636521159146541047246112945177530072976986723508943035273917420889766425575336029749227168891704709254349668998014976 5 k

def cf0V (k : ℕ) : ℕ := ctabN 10849030610472052240781190648605129488412436682286261882266584542310791135658068382336807591970406168943582785321505402566771639299904273809911597121470968804362654574938780638905235925201474385626601623119792128 5 k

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
def certC (s : Fin 18) (i j : Fin 12) : Prop :=
  let h := i - 1
  let k := i + 1
  0 < cf1 i j * (Cc s h - Cc s i + (if h < i then 1 else 0)) +
    cf2 i j * (Cc s k - Cc s i + (if k < i then 1 else 0)) + cf3 i j * (Cc s i - Cc s j) +
    cf0 i j * (14 - Cc s i)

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
    (Nat.add (Nat.add (Nat.add (Nat.mul (cf1V (Nat.add j (Nat.mul 12 i))) (Nat.add (CW s (prevF i)) (ehV i))) (Nat.mul (cf2V (Nat.add j (Nat.mul 12 i))) (Nat.add (CW s (nextF i)) (ekV i)))) (Nat.mul (cf3V (Nat.add j (Nat.mul 12 i))) (CW s i))) (Nat.mul (cf0V (Nat.add j (Nat.mul 12 i))) 22))

def certGK : PLift ((allR 12 fun i => allR 12 fun j => nearB i j || certGN i j) = true) :=
  ⟨by decide +kernel⟩

/-- The constant parts of the certificates for class s. -/
noncomputable def certS (s : ℕ) : Bool := allR 12 fun i => allR 12 fun j => nearB i j || certCN s i j

/-! The constant parts, checked by the kernel in pieces of consecutive classes. -/

def certCK0 : PLift (allI 0 10 certS = true) :=
  ⟨by decide +kernel⟩

def certCK1 : PLift (allI 10 8 certS = true) :=
  ⟨by decide +kernel⟩

theorem cert_ok (s : ℕ) (hs : s < 18) : certS s = true := by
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
theorem certC_ok (s : Fin 18) (i j : Fin 12) (e1 : j ≠ i - 1) (e2 : j ≠ i) (e3 : j ≠ i + 1) :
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
def lev (s : Fin 18) (i : Fin 12) (n : ℤ) : ℤ := (n - Cc s i) / gc i

theorem lev_mul (s : Fin 18) (i : Fin 12) (n : ℤ) (hd : (n - Cc s i) % gc i = 0) :
    gc i * lev s i n = n - Cc s i :=
  Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hd)

/-- The bound R in Dm i j * u ≤ R that says pot_j ≤ n - [j < i] on the piece (s, i). -/
def Rb (s : Fin 18) (i j : Fin 12) (n : ℤ) : ℤ :=
  n - (if j < i then 1 else 0) - ka i j * lev s i n - Cc s j

def hi (s : Fin 18) (i : Fin 12) (n : ℤ) : ℤ := Rb s i (i - 1) n / Dm i (i - 1)

def lo (s : Fin 18) (i : Fin 12) (n : ℤ) : ℤ := -(Rb s i (i + 1) n / (-Dm i (i + 1)))

theorem pot_le_iff (s : Fin 18) (i j : Fin 12) (n u : ℤ) :
    pot (par s i (lev s i n) u) j ≤ n - (if j < i then 1 else 0) ↔ Dm i j * u ≤ Rb s i j n := by
  rw [pot_par, Rb]
  constructor <;> intro h <;> linarith

theorem le_hi_iff (s : Fin 18) (i : Fin 12) (n u : ℤ) :
    u ≤ hi s i n ↔ Dm i (i - 1) * u ≤ Rb s i (i - 1) n := by
  rw [hi, Int.le_ediv_iff_mul_le (orient i).1, mul_comm]

theorem lo_le_iff (s : Fin 18) (i : Fin 12) (n u : ℤ) :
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

theorem pot_par_self (s : Fin 18) (i : Fin 12) (n u : ℤ) (hd : (n - Cc s i) % gc i = 0) :
    pot (par s i (lev s i n) u) i = n := by
  rw [pot_par, ka_self, Dm_self, lev_mul s i n hd]
  ring

/-- From n = 14 on, the points of the interval [lo, hi] are the piece. -/
theorem par_piece (s : Fin 18) (i : Fin 12) (n u : ℤ) (hn : 14 ≤ n)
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
  exact farkas4 (par s i (lev s i n) u) (i - 1) i (i + 1) j _ _ 14 _ _ _ _ ⟨c1, c2, c3, c0⟩ cx cy cc
    (by rw [hi']; exact hh) (by rw [hi']; exact hk) f3 (by rw [hi']; exact hn)

/-- The class constants lie in [-7, 7]: a natural-number check. -/
def cbK : PLift ((allR 18 fun s => allR 12 fun i => Nat.ble (CW s i) 15 && Nat.ble 8 (Nat.add (CW s i) 7)) = true) :=
  ⟨by decide +kernel⟩

theorem Cbound (s : Fin 18) (j : Fin 12) : -7 ≤ Cc s j ∧ Cc s j ≤ 7 := by
  have h := (allR_iff _ _).1 ((allR_iff _ _).1 cbK.down s.val s.isLt) j.val j.isLt
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.add_eq] at h
  rw [C_W]
  omega

/-- The box that holds the sphere F = n. -/
noncomputable def Bx (n : ℤ) : Finset V :=
  Finset.Icc (-(1 * n + 7)) (1 * n + 7) ×ˢ
    (Finset.Icc (-(1 * n + 7)) (1 * n + 7) ×ˢ Finset.univ)

/-! Weighted pairs of facets whose gradients add up to a multiple of an axis direction. -/

def box_pairsK : PLift (1 * Ac 5 + 1 * Ac 6 = 12 ∧ 1 * Bc 5 + 1 * Bc 6 = 0 ∧
    1 * Ac 0 + 1 * Ac 11 = (-12) ∧ 1 * Bc 0 + 1 * Bc 11 = 0 ∧
    1 * Ac 8 + 1 * Ac 9 = 0 ∧ 1 * Bc 8 + 1 * Bc 9 = 12 ∧
    1 * Ac 2 + 1 * Ac 3 = 0 ∧ 1 * Bc 2 + 1 * Bc 3 = (-12)) :=
  ⟨by decide +kernel⟩

theorem box_pairs : 1 * Ac 5 + 1 * Ac 6 = 12 ∧ 1 * Bc 5 + 1 * Bc 6 = 0 ∧
    1 * Ac 0 + 1 * Ac 11 = (-12) ∧ 1 * Bc 0 + 1 * Bc 11 = 0 ∧
    1 * Ac 8 + 1 * Ac 9 = 0 ∧ 1 * Bc 8 + 1 * Bc 9 = 12 ∧
    1 * Ac 2 + 1 * Ac 3 = 0 ∧ 1 * Bc 2 + 1 * Bc 3 = (-12) := box_pairsK.down

/-- Each weighted pair of facets bounds one coordinate by F. -/
theorem coord_le (x y : ℤ) (s : Fin 18) :
    12 * x ≤ 2 * F (x, y, s) + 14 ∧
    12 * (-x) ≤ 2 * F (x, y, s) + 14 ∧
    12 * y ≤ 2 * F (x, y, s) + 14 ∧
    12 * (-y) ≤ 2 * F (x, y, s) + 14 := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩ := box_pairs
  have e0 : 1 * pot (x, y, s) 5 + 1 * pot (x, y, s) 6 =
      12 * x + 1 * Cc s 5 + 1 * Cc s 6 := by
    simp only [pot]; linear_combination x * p1 + y * p2
  have q0 := le_F (x, y, s) 5
  have r0 := le_F (x, y, s) 6
  have k0 := Cbound s 5
  have l0 := Cbound s 6
  have e1 : 1 * pot (x, y, s) 0 + 1 * pot (x, y, s) 11 =
      12 * (-x) + 1 * Cc s 0 + 1 * Cc s 11 := by
    simp only [pot]; linear_combination x * p3 + y * p4
  have q1 := le_F (x, y, s) 0
  have r1 := le_F (x, y, s) 11
  have k1 := Cbound s 0
  have l1 := Cbound s 11
  have e2 : 1 * pot (x, y, s) 8 + 1 * pot (x, y, s) 9 =
      12 * y + 1 * Cc s 8 + 1 * Cc s 9 := by
    simp only [pot]; linear_combination x * p5 + y * p6
  have q2 := le_F (x, y, s) 8
  have r2 := le_F (x, y, s) 9
  have k2 := Cbound s 8
  have l2 := Cbound s 9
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
noncomputable def PF (s : Fin 18) (i : Fin 12) (n : ℤ) : Finset V :=
  (Bx n).filter (fun v => v.2.2 = s ∧ F v = n ∧ fi v = i)

theorem piece_eq (s : Fin 18) (i : Fin 12) (n : ℤ) (hn : 14 ≤ n) :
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
def inner (s : Fin 18) (i : Fin 12) (n : ℤ) : ℤ :=
  if (n - Cc s i) % gc i = 0 then hi s i n + 1 - lo s i n else 0

theorem card_piece (s : Fin 18) (i : Fin 12) (n : ℤ) (hn : 14 ≤ n) :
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

theorem cnt_eq_sum (n : ℤ) : cnt n = ∑ p : Fin 18 × Fin 12, (PF p.1 p.2 n).card := by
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
def S (n : ℤ) : ℤ := ∑ p : Fin 18 × Fin 12, inner p.1 p.2 n

/-! Shifting n by 234 = gc i * Lq i moves each quotient of a piece length by an integer. -/

def LqV (k : ℕ) : ℕ := ctabN 72702750740343871331634178794 8 k

def LqN (k : ℕ) : ℤ := (LqV k : ℤ)

def Lq (i : Fin 12) : ℤ := LqN i.val

def mhV (k : ℕ) : ℕ := ctabN 2417973476636649526310235 7 k

def mhN (k : ℕ) : ℤ := (mhV k : ℤ) - 52

def mh (i : Fin 12) : ℤ := mhN i.val

def mkV (k : ℕ) : ℕ := ctabN 13877639697918866962694160 7 k

def mkN (k : ℕ) : ℤ := (mkV k : ℤ) - 52

def mk (i : Fin 12) : ℤ := mkN i.val

def shift_okK : PLift (∀ i : Fin 12, (234 : ℤ) = gc i * Lq i ∧ 234 - ka i (i - 1) * Lq i = Dm i (i - 1) * mh i ∧ 234 - ka i (i + 1) * Lq i = (-Dm i (i + 1)) * mk i) :=
  ⟨by decide +kernel⟩

theorem shift_ok : ∀ i : Fin 12, (234 : ℤ) = gc i * Lq i ∧ 234 - ka i (i - 1) * Lq i = Dm i (i - 1) * mh i ∧ 234 - ka i (i + 1) * Lq i = (-Dm i (i + 1)) * mk i := shift_okK.down

theorem inner_shift (s : Fin 18) (i : Fin 12) (n : ℤ) :
    inner s i (n + 234) = inner s i n + (if (n - Cc s i) % gc i = 0 then mh i + mk i else 0) := by
  obtain ⟨e0, e1, e2⟩ := shift_ok i
  have hg := (prim i).2.2.1
  have hx : n + 234 - Cc s i = (n - Cc s i) + gc i * Lq i := by linear_combination e0
  have hm : (n + 234 - Cc s i) % gc i = (n - Cc s i) % gc i := by
    rw [hx, Int.add_mul_emod_self_left]
  have hl : lev s i (n + 234) = lev s i n + Lq i := by
    rw [lev, lev, hx, Int.add_mul_ediv_left _ _ (ne_of_gt hg)]
  have r1 : Rb s i (i - 1) (n + 234) = Rb s i (i - 1) n + Dm i (i - 1) * mh i := by
    rw [← e1]; simp only [Rb, hl]; ring
  have r2 : Rb s i (i + 1) (n + 234) = Rb s i (i + 1) n + (-Dm i (i + 1)) * mk i := by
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
  ∑ q : Fin 18 × Fin 12, (if (n - Cc q.1 q.2) % gc q.2 = 0 then mh q.2 + mk q.2 else 0)

theorem S_shift (n : ℤ) : S (n + 234) = S n + Gs n := by
  simp only [S, Gs, inner_shift, Finset.sum_add_distrib]

theorem Gs_periodic (x q : ℤ) : Gs (x + 234 * q) = Gs x := by
  simp only [Gs]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  have e : x + 234 * q - Cc r.1 r.2 = (x - Cc r.1 r.2) + gc r.2 * (Lq r.2 * q) := by
    linear_combination q * (shift_ok r.2).1
  rw [e, Int.add_mul_emod_self_left]

/-! ## The period in natural numbers

On the line of facet i a piece length is (uh i c + vh)/dh i + (uk i c + vk)/dk i + 1 at level c. From
the window start, n = 14 + r with r < 234: the level is QQ - 0 + tauN with tauN = (PP + r) / gc i, on
the levels with gc i ∣ PP + r, and the two numerators plus dh i WH, dk i WK are the natural numbers
numH, numK (`piece_facts`, `inner_nat`). -/

def uhPV (k : ℕ) : ℕ := ctabN 13107250 3 k

def uhMV (k : ℕ) : ℕ := ctabN 37329448000 3 k

def ukPV (k : ℕ) : ℕ := ctabN 23991510400 3 k

def ukMV (k : ℕ) : ℕ := ctabN 5242900 3 k

def dhV (k : ℕ) : ℕ := ctabN 947308239774945100 5 k

def dkV (k : ℕ) : ℕ := ctabN 461738046646235450 5 k

def mhkV (k : ℕ) : ℕ := ctabN 55925359697187 4 k

def uh (i : Fin 12) : ℤ := (uhPV i.val : ℤ) - uhMV i.val

def uk (i : Fin 12) : ℤ := (ukPV i.val : ℤ) - ukMV i.val

def dh (i : Fin 12) : ℤ := dhV i.val

def dk (i : Fin 12) : ℤ := dkV i.val

def tab_facetK : PLift (∀ i : Fin 12, uh i = gc i - ka i (i - 1) ∧ dh i = Dm i (i - 1) ∧ uk i = gc i - ka i (i + 1) ∧ dk i = -Dm i (i + 1) ∧ (mhkV i.val : ℤ) = mh i + mk i) :=
  ⟨by decide +kernel⟩

theorem tab_facet : ∀ i : Fin 12, uh i = gc i - ka i (i - 1) ∧ dh i = Dm i (i - 1) ∧ uk i = gc i - ka i (i + 1) ∧ dk i = -Dm i (i + 1) ∧ (mhkV i.val : ℤ) = mh i + mk i := tab_facetK.down

def PP (s i : ℕ) : ℕ := ctabN 389991290902897671515043782904069614095011844220590586480060340101632078814476220536946290759856659294343932998451004325317181600 2 (Nat.add i (Nat.mul 12 s))

def QQ (s i : ℕ) : ℕ := ctabN 7882659653306556895266424532270918577048834205611613787433662580535067104549536778618933993825596498035567437657150557077845074264934368243519494521396627125736900316937555442125432955776157211704626610363261286821267927168306268672717575290053651911694323785060230632694613547637952290604375480662067142115436871905089556942 5 (Nat.add i (Nat.mul 12 s))

def AH (s i : ℕ) : ℕ := ctabN 25850506269147922346622263299220059221089263917391067207971540949278895394099833840737722090915051826184467365737815119159981898186714725073330861201266833830421537647702096965068753325985032654602041679038227621005435667726425892628702353443194348137760040730541107696355883172305251676168579464093309471011591997024826303396179567650721020196227096198470711196784626868999351409458130863435813195745469180946492241781477135206921353904686225018314582428 7 (Nat.add i (Nat.mul 12 s))

def AK (s i : ℕ) : ℕ := ctabN 42353282824183784584108761771422152503621361975331593444307510501825385416923699728857640027477744421896109046235065110838840137028057043753251632201410468995402456586898266443819864196616201217830972505975364020429641946347235768185038158876033456628839349805291953680124221784912644850834657385877692594638917997235860414712573185874378012285065908878436653464150699138953371025309970926344864694981505909176892952992923808423625490331453080903094764566 7 (Nat.add i (Nat.mul 12 s))

def WH (s i : ℕ) : ℕ := ctabN 871489663203058271465391914757365062538781160653126126602994359029030443219749677867766724667912793978939265448274390809506086014727552508042842911140858407436284520040044967945566602535423262470222188266963908013783043467196399179202405241923881925036677187482575547344406801809503675383375256299419011705523211332528041853548095409130367295160965542290361458311216888813688629994923343872 6 (Nat.add i (Nat.mul 12 s))

def WK (s i : ℕ) : ℕ := ctabN 69361334016257908356935928640327208564783741248754591536188425440313137374871782090666315739513910499291210482540654997503914056263154405068341829597222367207036907579380066118459608984248223294522136602136923825063679288077343497377581468991305860780722096450050450055972382971226072591223663717728339903832121391048173909026024023890564100595990122061797008994117319812789051592231 6 (Nat.add i (Nat.mul 12 s))

/-- The constants of every piece at the window start, a natural-number check. -/
noncomputable def pieceOK : Bool :=
  allR 18 fun s => allR 12 fun i =>
    Nat.blt (PP s i) (gcV i) &&
    Nat.beq 22 (Nat.add (Nat.add (Nat.mul (gcV i) (QQ s i)) (PP s i)) (CW s i)) &&
    Nat.beq (Nat.add (Nat.add (Nat.add (Nat.add (AH s i) (Nat.mul (uhMV i) (QQ s i))) (CW s (prevF i))) (ehV i)) (Nat.mul (uhMV i) (LqV i)))
      (Nat.add (Nat.add (Nat.mul (uhPV i) (QQ s i)) (CW s i)) (Nat.mul (dhV i) (WH s i))) &&
    Nat.beq (Nat.add (Nat.add (Nat.add (Nat.add (AK s i) (Nat.mul (ukMV i) (QQ s i))) (CW s (nextF i))) (ekV i)) (Nat.mul (ukMV i) (LqV i)))
      (Nat.add (Nat.add (Nat.mul (ukPV i) (QQ s i)) (CW s i)) (Nat.mul (dkV i) (WK s i)))

def pieceOK_eqK : PLift (pieceOK = true) :=
  ⟨by decide +kernel⟩

theorem pieceOK_eq : pieceOK = true := pieceOK_eqK.down

theorem piece_facts (s : Fin 18) (i : Fin 12) :
    PP s.val i.val < gcV i.val ∧
    (14 : ℤ) - Cc s i = gc i * ((QQ s.val i.val : ℤ) - 0) + PP s.val i.val ∧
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

/-- Piece (s, i) at n = 14 + r: the level step, whether the level has points, the two numerators
shifted by WH and WK, and the length plus WH + WK. -/
def tauN (s i r : ℕ) : ℕ := Nat.div (Nat.add (PP s i) r) (gcV i)

def divN (s i r : ℕ) : Bool := Nat.beq (Nat.mod (Nat.add (PP s i) r) (gcV i)) 0

def numH (s i r : ℕ) : ℕ :=
  Nat.add (Nat.add (AH s i) (Nat.mul (uhPV i) (tauN s i r))) (Nat.mul (uhMV i) (Nat.sub (LqV i) (tauN s i r)))

def numK (s i r : ℕ) : ℕ :=
  Nat.add (Nat.add (AK s i) (Nat.mul (ukPV i) (tauN s i r))) (Nat.mul (ukMV i) (Nat.sub (LqV i) (tauN s i r)))

def lenN (s i r : ℕ) : ℕ := Nat.add (Nat.add (Nat.div (numH s i r) (dhV i)) (Nat.div (numK s i r) (dkV i))) 1

def wN (s i : ℕ) : ℕ := Nat.add (WH s i) (WK s i)

/-- The length of piece (s, i) at 14 + r from its natural-number form. -/
def innerZ (s i r : ℕ) : ℤ := if divN s i r = true then (lenN s i r : ℤ) - (wN s i : ℤ) else 0

theorem ediv_shift (X : ℤ) (N W d : ℕ) (hd : 0 < d) (h : X + d * W = N) :
    X / d = ((N / d : ℕ) : ℤ) - W := by
  rw [Int.natCast_ediv, show X = (N : ℤ) + (-(W : ℤ)) * d by linear_combination h,
    Int.add_mul_ediv_right _ _ (by exact_mod_cast hd.ne')]
  ring

theorem div_nat (s : Fin 18) (i : Fin 12) (r : ℕ) :
    ((14 : ℤ) + r - Cc s i) % gc i = 0 ↔ divN s.val i.val r = true := by
  obtain ⟨-, hQ, -, -⟩ := piece_facts s i
  rw [show (14 : ℤ) + r - Cc s i = ((PP s.val i.val + r : ℕ) : ℤ) + gc i * ((QQ s.val i.val : ℤ) - 0) by
    push_cast; linear_combination hQ, Int.add_mul_emod_self_left]
  simp only [divN, Nat.beq_eq, Nat.add_eq, nmod]
  rw [show gc i = ((gcV i.val : ℕ) : ℤ) from rfl, ← Int.natCast_emod, Nat.cast_eq_zero]

theorem inner_nat (s : Fin 18) (i : Fin 12) (r : ℕ) (hr : r < 234) :
    inner s i ((14 : ℤ) + r) = innerZ s.val i.val r := by
  obtain ⟨hP, hQ, hAh, hAk⟩ := piece_facts s i
  obtain ⟨f1, f2, f3, f4, -⟩ := tab_facet i
  obtain ⟨o1, o2⟩ := orient i
  have hL : (234 : ℤ) = gc i * Lq i := (shift_ok i).1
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
      have h2 : 234 = gcV i.val * LqV i.val := by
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
    have hl : lev s i ((14 : ℤ) + r) = ((QQ s.val i.val : ℤ) - 0) + tauN s.val i.val r := by
      rw [lev, show (14 : ℤ) + r - Cc s i = gc i * (((QQ s.val i.val : ℤ) - 0) + tauN s.val i.val r) by
        linear_combination hQ + hτg, Int.mul_ediv_cancel_left _ (ne_of_gt (prim i).2.2.1)]
    have hka : ka i (i - 1) = gc i - uh i := by linarith
    have hkb : ka i (i + 1) = gc i - uk i := by linarith
    have kh : Rb s i (i - 1) ((14 : ℤ) + r) + (dhV i.val : ℤ) * (WH s.val i.val : ℤ) =
        (numH s.val i.val r : ℤ) := by
      simp only [numH, Nat.add_eq, Nat.mul_eq, Nat.sub_eq]
      push_cast [Nat.cast_sub hτ]
      rw [Rb, hl, hka]
      simp only [uh, dh] at hAh ⊢
      linear_combination hQ + hτg - hAh
    have kk : Rb s i (i + 1) ((14 : ℤ) + r) + (dkV i.val : ℤ) * (WK s.val i.val : ℤ) =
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

def dtabV (k : ℕ) : ℕ := ctabN 61154037077503382602803694163415363193651576958371475785183723240837404584981506023172085016891850104263358162942633370049825622414269427825843729392722693240203666361293379769033623134432 8 k

def tblV (k : ℕ) : ℕ := ctabN 61150829371532501355623333240836747376937048312557693816940997702802217872712038896505872411196692724007600974671484100205334244668397852367142222794383344417745877438217783079853414155523 8 k

def initV (k : ℕ) : ℕ := ctabN 1 1 k

/-- The step of the closed form at residue t mod 78. -/
def dv (t : ℕ) : ℕ := dtabV (t % 78)

/-- The sequence in closed form: b(n + 78) = b(n) + dv (n - 1) for n ≥ 1. -/
def b (n : ℕ) : ℕ :=
  if n < 1 then initV n else dv (n - 1) * ((n - 1) / 78) + tblV ((n - 1) % 78)

theorem b_step (n : ℕ) (hn : 1 ≤ n) : b (n + 78) = b n + dv (n - 1) := by
  rw [b, b, if_neg (show ¬ (n + 78 < 1) by omega), if_neg (show ¬ (n < 1) by omega),
    show n + 78 - 1 = n - 1 + 78 by omega, dv, dv, Nat.add_mod_right,
    Nat.add_div_right _ (by norm_num : 0 < 78)]
  ring

theorem b_shift (n : ℕ) (hn : 1 ≤ n) : b (n + 234) = b n + 3 * dv (n - 1) := by
  rw [b, b, if_neg (show ¬ (n + 234 < 1) by omega), if_neg (show ¬ (n < 1) by omega),
    show n + 234 - 1 = n - 1 + 78 * 3 by omega, dv, dv, Nat.add_mul_mod_self_left,
    Nat.add_mul_div_left _ _ (by norm_num : 0 < 78)]
  ring

/-- b on the residue class of 1 + j mod 78. -/
theorem b_res (k j : ℕ) (hj : j < 78) : b (78 * k + (1 + j)) = dv j * k + tblV j := by
  rw [b, if_neg (show ¬ (78 * k + (1 + j) < 1) by omega),
    show 78 * k + (1 + j) - 1 = j + 78 * k by omega, dv, dv, Nat.add_mul_mod_self_left,
    Nat.add_mul_div_left _ _ (by norm_num : 0 < 78), Nat.mod_eq_of_lt hj, Nat.div_eq_of_lt hj]
  ring

/-- The window at n = 14 + r: every piece length is nonnegative, the closed form agrees with b, and
the growth over 234 terms agrees with the steps. -/
noncomputable def periodR (r : ℕ) : Bool :=
  (allR 18 fun s => allR 12 fun i => !divN s i r || Nat.ble (wN s i) (lenN s i r)) &&
    Nat.beq (sumR 18 fun s => sumR 12 fun i => cond (divN s i r) (Nat.sub (lenN s i r) (wN s i)) 0)
      (b (Nat.add 14 r)) &&
    Nat.beq (sumR 18 fun s => sumR 12 fun i => cond (divN s i r) (mhkV i) 0)
      (Nat.mul 3 (dv (Nat.add 13 r)))

/-! The window n = 14, ..., 247, checked by the kernel in pieces of consecutive levels. -/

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

def periodK6 : PLift (allI 36 6 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK7 : PLift (allI 42 6 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK8 : PLift (allI 48 6 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK9 : PLift (allI 54 6 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK10 : PLift (allI 60 6 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK11 : PLift (allI 66 6 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK12 : PLift (allI 72 6 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK13 : PLift (allI 78 6 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK14 : PLift (allI 84 6 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK15 : PLift (allI 90 6 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK16 : PLift (allI 96 6 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK17 : PLift (allI 102 6 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK18 : PLift (allI 108 6 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK19 : PLift (allI 114 6 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK20 : PLift (allI 120 6 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK21 : PLift (allI 126 6 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK22 : PLift (allI 132 6 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK23 : PLift (allI 138 6 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK24 : PLift (allI 144 6 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK25 : PLift (allI 150 6 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK26 : PLift (allI 156 6 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK27 : PLift (allI 162 6 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK28 : PLift (allI 168 6 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK29 : PLift (allI 174 6 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK30 : PLift (allI 180 6 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK31 : PLift (allI 186 6 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK32 : PLift (allI 192 6 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK33 : PLift (allI 198 6 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK34 : PLift (allI 204 6 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK35 : PLift (allI 210 6 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK36 : PLift (allI 216 6 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK37 : PLift (allI 222 6 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK38 : PLift (allI 228 6 periodR = true) :=
  ⟨by decide +kernel⟩

theorem period_facts (r : ℕ) (hr : r < 234) :
    (∀ s, s < 18 → ∀ i, i < 12 → divN s i r = true → wN s i ≤ lenN s i r) ∧
    (sumR 18 fun s => sumR 12 fun i => cond (divN s i r) (lenN s i r - wN s i) 0) = b (14 + r) ∧
    (sumR 18 fun s => sumR 12 fun i => cond (divN s i r) (mhkV i) 0) = 3 * dv (13 + r) := by
  have h : periodR r = true := by
    rcases (show r < 6 ∨ (6 ≤ r ∧ r < 12) ∨ (12 ≤ r ∧ r < 18) ∨ (18 ≤ r ∧ r < 24) ∨ (24 ≤ r ∧ r < 30) ∨ (30 ≤ r ∧ r < 36) ∨ (36 ≤ r ∧ r < 42) ∨ (42 ≤ r ∧ r < 48) ∨ (48 ≤ r ∧ r < 54) ∨ (54 ≤ r ∧ r < 60) ∨ (60 ≤ r ∧ r < 66) ∨ (66 ≤ r ∧ r < 72) ∨ (72 ≤ r ∧ r < 78) ∨ (78 ≤ r ∧ r < 84) ∨ (84 ≤ r ∧ r < 90) ∨ (90 ≤ r ∧ r < 96) ∨ (96 ≤ r ∧ r < 102) ∨ (102 ≤ r ∧ r < 108) ∨ (108 ≤ r ∧ r < 114) ∨ (114 ≤ r ∧ r < 120) ∨ (120 ≤ r ∧ r < 126) ∨ (126 ≤ r ∧ r < 132) ∨ (132 ≤ r ∧ r < 138) ∨ (138 ≤ r ∧ r < 144) ∨ (144 ≤ r ∧ r < 150) ∨ (150 ≤ r ∧ r < 156) ∨ (156 ≤ r ∧ r < 162) ∨ (162 ≤ r ∧ r < 168) ∨ (168 ≤ r ∧ r < 174) ∨ (174 ≤ r ∧ r < 180) ∨ (180 ≤ r ∧ r < 186) ∨ (186 ≤ r ∧ r < 192) ∨ (192 ≤ r ∧ r < 198) ∨ (198 ≤ r ∧ r < 204) ∨ (204 ≤ r ∧ r < 210) ∨ (210 ≤ r ∧ r < 216) ∨ (216 ≤ r ∧ r < 222) ∨ (222 ≤ r ∧ r < 228) ∨ 228 ≤ r by omega) with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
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
  simp only [periodR, Bool.and_eq_true, Nat.beq_eq, Nat.add_eq, Nat.mul_eq, Nat.sub_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨fun s hs i hi hd => ?_, h2, h3⟩
  have h4 := (allR_iff _ _).1 ((allR_iff _ _).1 h1 s hs) i hi
  rw [hd] at h4
  simpa using h4

theorem innerZ_eq (s i r : ℕ) (hs : s < 18) (hi : i < 12) (hr : r < 234) :
    innerZ s i r = ((cond (divN s i r) (lenN s i r - wN s i) 0 : ℕ) : ℤ) := by
  rw [innerZ]
  cases hd : divN s i r
  · simp
  · rw [if_pos rfl, cond_true, Nat.cast_sub ((period_facts r hr).1 s hs i hi hd)]

theorem sumR2 (f : ℕ → ℕ → ℕ) :
    ((sumR 18 fun s => sumR 12 fun i => f s i : ℕ) : ℤ) = ∑ q : Fin 18 × Fin 12, (f q.1.val q.2.val : ℤ) := by
  rw [Fintype.sum_prod_type, sumR_eq, Nat.cast_sum,
    ← Fin.sum_univ_eq_sum_range (fun s => ((sumR 12 fun i => f s i : ℕ) : ℤ)) 18]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [sumR_eq, Nat.cast_sum, ← Fin.sum_univ_eq_sum_range (fun i => (f s.val i : ℤ)) 12]

theorem S_window (r : ℕ) (hr : r < 234) : S ((14 : ℤ) + r) = b (14 + r) := by
  have h := congrArg (Nat.cast : ℕ → ℤ) (period_facts r hr).2.1
  rw [sumR2] at h
  rw [← h, S]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  rw [inner_nat q.1 q.2 r hr, innerZ_eq _ _ _ q.1.isLt q.2.isLt hr]

theorem Gs_window (r : ℕ) (hr : r < 234) : Gs ((14 : ℤ) + r) = ((3 * dv (13 + r) : ℕ) : ℤ) := by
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

/-- Every piece length is nonnegative from n = 14 on: checked on one period, then shifted. -/
theorem inner_nonneg (s : Fin 18) (i : Fin 12) (n : ℤ) (hn : 14 ≤ n) : 0 ≤ inner s i n := by
  obtain ⟨t, rfl⟩ : ∃ t : ℕ, n = 14 + t := ⟨(n - 14).toNat, by omega⟩
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    by_cases ht : t < 234
    · rw [inner_nat s i t ht, innerZ_eq _ _ _ s.isLt i.isLt ht]
      exact Nat.cast_nonneg _
    · have := ih (t - 234) (by omega) (by omega)
      have e : (14 : ℤ) + t = (14 + (t - 234 : ℕ)) + 234 := by
        push_cast [Nat.cast_sub (by omega : 234 ≤ t)]; ring
      rw [e, inner_shift]
      have hpos : 0 ≤ mh i + mk i := by
        rw [← (tab_facet i).2.2.2.2]
        exact Nat.cast_nonneg _
      split_ifs <;> linarith

theorem cnt_eq_S (n : ℤ) (hn : 14 ≤ n) : (cnt n : ℤ) = S n := by
  rw [cnt_eq_sum, S, Nat.cast_sum]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [card_piece p.1 p.2 n hn]
  exact Int.toNat_of_nonneg (inner_nonneg p.1 p.2 n hn)

/-- The growth of b over 234 terms is that of S, from the window by periodicity. -/
theorem grow (n : ℕ) (hn : 14 ≤ n) : (3 : ℤ) * (dv (n - 1) : ℤ) = Gs n := by
  have hr : (n - 14) % 234 < 234 := Nat.mod_lt _ (by norm_num)
  have e1 : (n : ℤ) = ((14 : ℤ) + (((n - 14) % 234 : ℕ) : ℤ)) + 234 * (((n - 14) / 234 : ℕ) : ℤ) := by
    omega
  have e2 : dv (n - 1) = dv (13 + (n - 14) % 234) := by
    simp only [dv]
    congr 1
    omega
  rw [e1, Gs_periodic, Gs_window _ hr, e2]
  push_cast
  ring

theorem S_eq_b (n : ℕ) (hn : 14 ≤ n) : S n = b n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n < 248
    · obtain ⟨r, rfl⟩ : ∃ r, n = 14 + r := ⟨n - 14, by omega⟩
      push_cast
      exact S_window r (by omega)
    · have h1 := ih (n - 234) (by omega) (by omega)
      have h2 := S_shift ((n - 234 : ℕ) : ℤ)
      have h3 := b_shift (n - 234) (by omega)
      have h4 := grow (n - 234) (by omega)
      rw [show n - 234 + 234 = n by omega] at h3
      rw [show ((n - 234 : ℕ) : ℤ) + 234 = n by omega] at h2
      rw [h2, h1, h3]
      push_cast
      linarith

/-! ## The small spheres

The points with F ≤ 13 lie in the box -3 ≤ x ≤ 3, -3 ≤ y ≤ 3 (`small_box`). In natural-number
coordinates a = x + 3, b = y + 3 every potential is PtN - NtN (`pot_box`), so F is their largest
difference FN (`F_FN`), and the kernel counts the box points on each level (`smallOK`). -/

theorem small_box (x y : ℤ) (s : Fin 18) (h : F (x, y, s) ≤ 13) :
    -3 ≤ x ∧ x ≤ 3 ∧ -3 ≤ y ∧ y ≤ 3 := by
  obtain ⟨b1, b2, b3, b4⟩ := coord_le x y s
  omega

/-- Potential i at the box point ((a : ℤ) - 3, (b : ℤ) - 3, s) is PtN i a b s - NtN i a b. -/
def PtN (i a b s : ℕ) : ℕ := Nat.add (Nat.add (Nat.add (Nat.mul (AW i) a) 48) (Nat.mul (BW i) b)) (CW s i)

def NtN (i a b : ℕ) : ℕ := Nat.add (Nat.add (Nat.add (Nat.mul (AW i) 3) (Nat.mul (BW i) 3)) 8) (Nat.add (Nat.mul 8 a) (Nat.mul 8 b))

theorem pot_box (a b : ℕ) (s : Fin 18) (i : Fin 12) :
    pot ((a : ℤ) - 3, (b : ℤ) - 3, s) i = (PtN i.val a b s.val : ℤ) - NtN i.val a b := by
  simp only [pot, PtN, NtN, A_W, B_W, C_W, Nat.add_eq, Nat.mul_eq]
  push_cast
  ring

/-- F at the box point (a, b, s), in natural numbers. -/
noncomputable def FN (a b s : ℕ) : ℕ := maxR 12 fun i => Nat.sub (PtN i a b s) (NtN i a b)

theorem F_FN (a b : ℕ) (s : Fin 18) : F ((a : ℤ) - 3, (b : ℤ) - 3, s) = (FN a b s.val : ℤ) := by
  have h0 := F_nonneg ((a : ℤ) - 3, (b : ℤ) - 3, s)
  simp only [FN, Nat.sub_eq]
  apply le_antisymm
  · obtain ⟨k, hk⟩ := F_attained ((a : ℤ) - 3, (b : ℤ) - 3, s)
    have h1 := pot_box a b s k
    have h2 := le_maxR 12 (fun i => PtN i a b s.val - NtN i a b) k.val k.isLt
    omega
  · have h3 : (maxR 12 fun i => PtN i a b s.val - NtN i a b) ≤
        (F ((a : ℤ) - 3, (b : ℤ) - 3, s)).toNat := by
      apply maxR_le
      intro k hk
      have h1 : pot ((a : ℤ) - 3, (b : ℤ) - 3, s) ⟨k, hk⟩ = (PtN k a b s.val : ℤ) - NtN k a b :=
        pot_box a b s ⟨k, hk⟩
      have h2 := le_F ((a : ℤ) - 3, (b : ℤ) - 3, s) ⟨k, hk⟩
      omega
    omega

/-- The number of box points with FN = f. -/
noncomputable def cntB (f : ℕ) : ℕ :=
  sumR 7 fun a => sumR 7 fun b => sumR 18 fun s => cond (Nat.beq (FN a b s) f) 1 0

/-- The small sphere f agrees with b. -/
noncomputable def smallR (f : ℕ) : Bool := Nat.beq (cntB f) (b f)

/-! The small spheres 0 .. 13, checked by the kernel in pieces of consecutive levels. -/

def smallK0 : PLift (allI 0 14 smallR = true) :=
  ⟨by decide +kernel⟩

theorem small_eq (n : ℕ) (h1 : 0 ≤ n) (h2 : n < 14) : cntB n = b n := by
  have h : smallR n = true := by
    exact allI_get _ _ _ smallK0.down n (by omega) (by omega)
  simpa only [smallR, Nat.beq_eq] using h

/-- The box points by natural-number coordinates. -/
def ib (q : ℕ × ℕ × Fin 18) : V := ((q.1 : ℤ) - 3, (q.2.1 : ℤ) - 3, q.2.2)

theorem ib_inj : Function.Injective ib := by
  rintro ⟨a, b, s⟩ ⟨a', b', s'⟩ h
  simp only [ib, Prod.mk.injEq] at h
  obtain ⟨h1, h2, rfl⟩ := h
  have e1 : a = a' := by omega
  have e2 : b = b' := by omega
  rw [e1, e2]

theorem cnt_small (f : ℕ) (hf : f ≤ 13) : cnt f = cntB f := by
  have hs : {v : V | F v = (f : ℤ)} = ↑(((Finset.range 7 ×ˢ (Finset.range 7 ×ˢ Finset.univ)).filter
      (fun q : ℕ × ℕ × Fin 18 => FN q.1 q.2.1 q.2.2.val = f)).image ib) := by
    ext ⟨x, y, s⟩
    simp only [Set.mem_ofPred_eq, Finset.coe_image, Finset.coe_filter, Set.mem_image, Finset.mem_product,
      Finset.mem_range, Finset.mem_univ, and_true, Prod.exists]
    constructor
    · intro h
      obtain ⟨hx1, hx2, hy1, hy2⟩ := small_box x y s (by omega)
      refine ⟨(x + 3).toNat, (y + 3).toNat, s, ⟨⟨by omega, by omega⟩, ?_⟩, ?_⟩
      · have e := F_FN (x + 3).toNat (y + 3).toNat s
        rw [show (((x + 3).toNat : ℕ) : ℤ) - 3 = x by omega,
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
  rw [sumR_eq, ← Fin.sum_univ_eq_sum_range (fun s => cond (Nat.beq (FN a b s) f) 1 0) 18]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  dsimp only
  cases h : Nat.beq (FN a b s.val) f
  · rw [if_neg (Nat.ne_of_beq_eq_false h)]
    rfl
  · rw [if_pos (Nat.eq_of_beq_eq_true h)]
    rfl

/-! ## The coordination sequence

`a n` counts the level set F = n (`a_eq_cnt`, from `dist_eq`). The terms below 14 are counted in the
box, those from 14 on are S(n), and both agree with the closed form b (`a_eq_b`). The step from n to
n + 78, the closed form per residue (`a_closed`), the controls, the recurrence and the g.f. follow,
their base cases checked by the kernel on b. -/

/-- The sphere of radius n in the graph is the level set F = n. -/
theorem a_eq_cnt (n : ℕ) : a n = cnt n := by
  rw [a, cnt]
  congr 1
  ext v
  simp only [Set.mem_ofPred_eq, dist_eq]
  have := F_nonneg v
  omega

theorem a_eq_S (n : ℕ) (hn : 14 ≤ n) : (a n : ℤ) = S n := by
  rw [a_eq_cnt]
  exact cnt_eq_S n (by exact_mod_cast hn)

/-- The coordination sequence in closed form. -/
theorem a_eq_b (n : ℕ) : a n = b n := by
  rcases (show n < 14 ∨ 14 ≤ n by omega) with h | h
  · rw [a_eq_cnt, cnt_small _ (by omega)]
    exact small_eq n (by omega) h
  · have h1 := a_eq_S n h
    rw [S_eq_b n h] at h1
    exact_mod_cast h1

def dconst_baseK : PLift (∀ r : ℕ, r < 78 → dtabV r = 224) :=
  ⟨by decide +kernel⟩

theorem dconst_base : ∀ r : ℕ, r < 78 → dtabV r = 224 := dconst_baseK.down

theorem dv_const : ∀ t : ℕ, dv t = 224 := by
  intro t
  rw [dv]
  exact dconst_base _ (Nat.mod_lt _ (by norm_num))

/-- The step a(n + 78) = a(n) + 224 for n ≥ 1. -/
theorem a_step (n : ℕ) (hn : 1 ≤ n) : a (n + 78) = a n + 224 := by
  rw [a_eq_b, a_eq_b, b_step n hn, dv_const]

/-! The steps and the values on one period, by the kernel in pieces of 8 residues, and the closed form
per residue on each piece. -/

def closedK0 : PLift (dv 0 = 224 ∧ tblV 0 = 3 ∧ dv 1 = 224 ∧ tblV 1 = 5 ∧ dv 2 = 224 ∧ tblV 2 = 8 ∧ dv 3 = 224 ∧ tblV 3 = 12 ∧ dv 4 = 224 ∧ tblV 4 = 16 ∧ dv 5 = 224 ∧ tblV 5 = 19 ∧ dv 6 = 224 ∧ tblV 6 = 20 ∧ dv 7 = 224 ∧ tblV 7 = 21) :=
  ⟨by decide +kernel⟩

def closedK1 : PLift (dv 8 = 224 ∧ tblV 8 = 24 ∧ dv 9 = 224 ∧ tblV 9 = 28 ∧ dv 10 = 224 ∧ tblV 10 = 32 ∧ dv 11 = 224 ∧ tblV 11 = 36 ∧ dv 12 = 224 ∧ tblV 12 = 39 ∧ dv 13 = 224 ∧ tblV 13 = 40 ∧ dv 14 = 224 ∧ tblV 14 = 41 ∧ dv 15 = 224 ∧ tblV 15 = 44) :=
  ⟨by decide +kernel⟩

def closedK2 : PLift (dv 16 = 224 ∧ tblV 16 = 49 ∧ dv 17 = 224 ∧ tblV 17 = 55 ∧ dv 18 = 224 ∧ tblV 18 = 58 ∧ dv 19 = 224 ∧ tblV 19 = 57 ∧ dv 20 = 224 ∧ tblV 20 = 57 ∧ dv 21 = 224 ∧ tblV 21 = 60 ∧ dv 22 = 224 ∧ tblV 22 = 65 ∧ dv 23 = 224 ∧ tblV 23 = 71) :=
  ⟨by decide +kernel⟩

def closedK3 : PLift (dv 24 = 224 ∧ tblV 24 = 75 ∧ dv 25 = 224 ∧ tblV 25 = 76 ∧ dv 26 = 224 ∧ tblV 26 = 76 ∧ dv 27 = 224 ∧ tblV 27 = 77 ∧ dv 28 = 224 ∧ tblV 28 = 81 ∧ dv 29 = 224 ∧ tblV 29 = 88 ∧ dv 30 = 224 ∧ tblV 30 = 94 ∧ dv 31 = 224 ∧ tblV 31 = 95) :=
  ⟨by decide +kernel⟩

def closedK4 : PLift (dv 32 = 224 ∧ tblV 32 = 93 ∧ dv 33 = 224 ∧ tblV 33 = 93 ∧ dv 34 = 224 ∧ tblV 34 = 97 ∧ dv 35 = 224 ∧ tblV 35 = 104 ∧ dv 36 = 224 ∧ tblV 36 = 110 ∧ dv 37 = 224 ∧ tblV 37 = 112 ∧ dv 38 = 224 ∧ tblV 38 = 112 ∧ dv 39 = 224 ∧ tblV 39 = 112) :=
  ⟨by decide +kernel⟩

def closedK5 : PLift (dv 40 = 224 ∧ tblV 40 = 114 ∧ dv 41 = 224 ∧ tblV 41 = 120 ∧ dv 42 = 224 ∧ tblV 42 = 127 ∧ dv 43 = 224 ∧ tblV 43 = 131 ∧ dv 44 = 224 ∧ tblV 44 = 131 ∧ dv 45 = 224 ∧ tblV 45 = 129 ∧ dv 46 = 224 ∧ tblV 46 = 130 ∧ dv 47 = 224 ∧ tblV 47 = 136) :=
  ⟨by decide +kernel⟩

def closedK6 : PLift (dv 48 = 224 ∧ tblV 48 = 143 ∧ dv 49 = 224 ∧ tblV 49 = 147 ∧ dv 50 = 224 ∧ tblV 50 = 148 ∧ dv 51 = 224 ∧ tblV 51 = 148 ∧ dv 52 = 224 ∧ tblV 52 = 149 ∧ dv 53 = 224 ∧ tblV 53 = 153 ∧ dv 54 = 224 ∧ tblV 54 = 159 ∧ dv 55 = 224 ∧ tblV 55 = 164) :=
  ⟨by decide +kernel⟩

def closedK7 : PLift (dv 56 = 224 ∧ tblV 56 = 167 ∧ dv 57 = 224 ∧ tblV 57 = 167 ∧ dv 58 = 224 ∧ tblV 58 = 166 ∧ dv 59 = 224 ∧ tblV 59 = 169 ∧ dv 60 = 224 ∧ tblV 60 = 175 ∧ dv 61 = 224 ∧ tblV 61 = 180 ∧ dv 62 = 224 ∧ tblV 62 = 183 ∧ dv 63 = 224 ∧ tblV 63 = 184) :=
  ⟨by decide +kernel⟩

def closedK8 : PLift (dv 64 = 224 ∧ tblV 64 = 185 ∧ dv 65 = 224 ∧ tblV 65 = 188 ∧ dv 66 = 224 ∧ tblV 66 = 192 ∧ dv 67 = 224 ∧ tblV 67 = 196 ∧ dv 68 = 224 ∧ tblV 68 = 200 ∧ dv 69 = 224 ∧ tblV 69 = 203 ∧ dv 70 = 224 ∧ tblV 70 = 204 ∧ dv 71 = 224 ∧ tblV 71 = 205) :=
  ⟨by decide +kernel⟩

def closedK9 : PLift (dv 72 = 224 ∧ tblV 72 = 208 ∧ dv 73 = 224 ∧ tblV 73 = 212 ∧ dv 74 = 224 ∧ tblV 74 = 216 ∧ dv 75 = 224 ∧ tblV 75 = 219 ∧ dv 76 = 224 ∧ tblV 76 = 221 ∧ dv 77 = 224 ∧ tblV 77 = 224) :=
  ⟨by decide +kernel⟩

theorem a_closed0 (k : ℕ) :
    a (78 * k + 1) = 224 * k + 3 ∧
    a (78 * k + 2) = 224 * k + 5 ∧
    a (78 * k + 3) = 224 * k + 8 ∧
    a (78 * k + 4) = 224 * k + 12 ∧
    a (78 * k + 5) = 224 * k + 16 ∧
    a (78 * k + 6) = 224 * k + 19 ∧
    a (78 * k + 7) = 224 * k + 20 ∧
    a (78 * k + 8) = 224 * k + 21 := by
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15⟩ := closedK0.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 78 * k + 1 = 78 * k + (1 + 0) from rfl, b_res k 0 (by decide), c0, c1]
  · rw [show 78 * k + 2 = 78 * k + (1 + 1) from rfl, b_res k 1 (by decide), c2, c3]
  · rw [show 78 * k + 3 = 78 * k + (1 + 2) from rfl, b_res k 2 (by decide), c4, c5]
  · rw [show 78 * k + 4 = 78 * k + (1 + 3) from rfl, b_res k 3 (by decide), c6, c7]
  · rw [show 78 * k + 5 = 78 * k + (1 + 4) from rfl, b_res k 4 (by decide), c8, c9]
  · rw [show 78 * k + 6 = 78 * k + (1 + 5) from rfl, b_res k 5 (by decide), c10, c11]
  · rw [show 78 * k + 7 = 78 * k + (1 + 6) from rfl, b_res k 6 (by decide), c12, c13]
  · rw [show 78 * k + 8 = 78 * k + (1 + 7) from rfl, b_res k 7 (by decide), c14, c15]

theorem a_closed1 (k : ℕ) :
    a (78 * k + 9) = 224 * k + 24 ∧
    a (78 * k + 10) = 224 * k + 28 ∧
    a (78 * k + 11) = 224 * k + 32 ∧
    a (78 * k + 12) = 224 * k + 36 ∧
    a (78 * k + 13) = 224 * k + 39 ∧
    a (78 * k + 14) = 224 * k + 40 ∧
    a (78 * k + 15) = 224 * k + 41 ∧
    a (78 * k + 16) = 224 * k + 44 := by
  obtain ⟨c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30, c31⟩ := closedK1.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 78 * k + 9 = 78 * k + (1 + 8) from rfl, b_res k 8 (by decide), c16, c17]
  · rw [show 78 * k + 10 = 78 * k + (1 + 9) from rfl, b_res k 9 (by decide), c18, c19]
  · rw [show 78 * k + 11 = 78 * k + (1 + 10) from rfl, b_res k 10 (by decide), c20, c21]
  · rw [show 78 * k + 12 = 78 * k + (1 + 11) from rfl, b_res k 11 (by decide), c22, c23]
  · rw [show 78 * k + 13 = 78 * k + (1 + 12) from rfl, b_res k 12 (by decide), c24, c25]
  · rw [show 78 * k + 14 = 78 * k + (1 + 13) from rfl, b_res k 13 (by decide), c26, c27]
  · rw [show 78 * k + 15 = 78 * k + (1 + 14) from rfl, b_res k 14 (by decide), c28, c29]
  · rw [show 78 * k + 16 = 78 * k + (1 + 15) from rfl, b_res k 15 (by decide), c30, c31]

theorem a_closed2 (k : ℕ) :
    a (78 * k + 17) = 224 * k + 49 ∧
    a (78 * k + 18) = 224 * k + 55 ∧
    a (78 * k + 19) = 224 * k + 58 ∧
    a (78 * k + 20) = 224 * k + 57 ∧
    a (78 * k + 21) = 224 * k + 57 ∧
    a (78 * k + 22) = 224 * k + 60 ∧
    a (78 * k + 23) = 224 * k + 65 ∧
    a (78 * k + 24) = 224 * k + 71 := by
  obtain ⟨c32, c33, c34, c35, c36, c37, c38, c39, c40, c41, c42, c43, c44, c45, c46, c47⟩ := closedK2.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 78 * k + 17 = 78 * k + (1 + 16) from rfl, b_res k 16 (by decide), c32, c33]
  · rw [show 78 * k + 18 = 78 * k + (1 + 17) from rfl, b_res k 17 (by decide), c34, c35]
  · rw [show 78 * k + 19 = 78 * k + (1 + 18) from rfl, b_res k 18 (by decide), c36, c37]
  · rw [show 78 * k + 20 = 78 * k + (1 + 19) from rfl, b_res k 19 (by decide), c38, c39]
  · rw [show 78 * k + 21 = 78 * k + (1 + 20) from rfl, b_res k 20 (by decide), c40, c41]
  · rw [show 78 * k + 22 = 78 * k + (1 + 21) from rfl, b_res k 21 (by decide), c42, c43]
  · rw [show 78 * k + 23 = 78 * k + (1 + 22) from rfl, b_res k 22 (by decide), c44, c45]
  · rw [show 78 * k + 24 = 78 * k + (1 + 23) from rfl, b_res k 23 (by decide), c46, c47]

theorem a_closed3 (k : ℕ) :
    a (78 * k + 25) = 224 * k + 75 ∧
    a (78 * k + 26) = 224 * k + 76 ∧
    a (78 * k + 27) = 224 * k + 76 ∧
    a (78 * k + 28) = 224 * k + 77 ∧
    a (78 * k + 29) = 224 * k + 81 ∧
    a (78 * k + 30) = 224 * k + 88 ∧
    a (78 * k + 31) = 224 * k + 94 ∧
    a (78 * k + 32) = 224 * k + 95 := by
  obtain ⟨c48, c49, c50, c51, c52, c53, c54, c55, c56, c57, c58, c59, c60, c61, c62, c63⟩ := closedK3.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 78 * k + 25 = 78 * k + (1 + 24) from rfl, b_res k 24 (by decide), c48, c49]
  · rw [show 78 * k + 26 = 78 * k + (1 + 25) from rfl, b_res k 25 (by decide), c50, c51]
  · rw [show 78 * k + 27 = 78 * k + (1 + 26) from rfl, b_res k 26 (by decide), c52, c53]
  · rw [show 78 * k + 28 = 78 * k + (1 + 27) from rfl, b_res k 27 (by decide), c54, c55]
  · rw [show 78 * k + 29 = 78 * k + (1 + 28) from rfl, b_res k 28 (by decide), c56, c57]
  · rw [show 78 * k + 30 = 78 * k + (1 + 29) from rfl, b_res k 29 (by decide), c58, c59]
  · rw [show 78 * k + 31 = 78 * k + (1 + 30) from rfl, b_res k 30 (by decide), c60, c61]
  · rw [show 78 * k + 32 = 78 * k + (1 + 31) from rfl, b_res k 31 (by decide), c62, c63]

theorem a_closed4 (k : ℕ) :
    a (78 * k + 33) = 224 * k + 93 ∧
    a (78 * k + 34) = 224 * k + 93 ∧
    a (78 * k + 35) = 224 * k + 97 ∧
    a (78 * k + 36) = 224 * k + 104 ∧
    a (78 * k + 37) = 224 * k + 110 ∧
    a (78 * k + 38) = 224 * k + 112 ∧
    a (78 * k + 39) = 224 * k + 112 ∧
    a (78 * k + 40) = 224 * k + 112 := by
  obtain ⟨c64, c65, c66, c67, c68, c69, c70, c71, c72, c73, c74, c75, c76, c77, c78, c79⟩ := closedK4.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 78 * k + 33 = 78 * k + (1 + 32) from rfl, b_res k 32 (by decide), c64, c65]
  · rw [show 78 * k + 34 = 78 * k + (1 + 33) from rfl, b_res k 33 (by decide), c66, c67]
  · rw [show 78 * k + 35 = 78 * k + (1 + 34) from rfl, b_res k 34 (by decide), c68, c69]
  · rw [show 78 * k + 36 = 78 * k + (1 + 35) from rfl, b_res k 35 (by decide), c70, c71]
  · rw [show 78 * k + 37 = 78 * k + (1 + 36) from rfl, b_res k 36 (by decide), c72, c73]
  · rw [show 78 * k + 38 = 78 * k + (1 + 37) from rfl, b_res k 37 (by decide), c74, c75]
  · rw [show 78 * k + 39 = 78 * k + (1 + 38) from rfl, b_res k 38 (by decide), c76, c77]
  · rw [show 78 * k + 40 = 78 * k + (1 + 39) from rfl, b_res k 39 (by decide), c78, c79]

theorem a_closed5 (k : ℕ) :
    a (78 * k + 41) = 224 * k + 114 ∧
    a (78 * k + 42) = 224 * k + 120 ∧
    a (78 * k + 43) = 224 * k + 127 ∧
    a (78 * k + 44) = 224 * k + 131 ∧
    a (78 * k + 45) = 224 * k + 131 ∧
    a (78 * k + 46) = 224 * k + 129 ∧
    a (78 * k + 47) = 224 * k + 130 ∧
    a (78 * k + 48) = 224 * k + 136 := by
  obtain ⟨c80, c81, c82, c83, c84, c85, c86, c87, c88, c89, c90, c91, c92, c93, c94, c95⟩ := closedK5.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 78 * k + 41 = 78 * k + (1 + 40) from rfl, b_res k 40 (by decide), c80, c81]
  · rw [show 78 * k + 42 = 78 * k + (1 + 41) from rfl, b_res k 41 (by decide), c82, c83]
  · rw [show 78 * k + 43 = 78 * k + (1 + 42) from rfl, b_res k 42 (by decide), c84, c85]
  · rw [show 78 * k + 44 = 78 * k + (1 + 43) from rfl, b_res k 43 (by decide), c86, c87]
  · rw [show 78 * k + 45 = 78 * k + (1 + 44) from rfl, b_res k 44 (by decide), c88, c89]
  · rw [show 78 * k + 46 = 78 * k + (1 + 45) from rfl, b_res k 45 (by decide), c90, c91]
  · rw [show 78 * k + 47 = 78 * k + (1 + 46) from rfl, b_res k 46 (by decide), c92, c93]
  · rw [show 78 * k + 48 = 78 * k + (1 + 47) from rfl, b_res k 47 (by decide), c94, c95]

theorem a_closed6 (k : ℕ) :
    a (78 * k + 49) = 224 * k + 143 ∧
    a (78 * k + 50) = 224 * k + 147 ∧
    a (78 * k + 51) = 224 * k + 148 ∧
    a (78 * k + 52) = 224 * k + 148 ∧
    a (78 * k + 53) = 224 * k + 149 ∧
    a (78 * k + 54) = 224 * k + 153 ∧
    a (78 * k + 55) = 224 * k + 159 ∧
    a (78 * k + 56) = 224 * k + 164 := by
  obtain ⟨c96, c97, c98, c99, c100, c101, c102, c103, c104, c105, c106, c107, c108, c109, c110, c111⟩ := closedK6.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 78 * k + 49 = 78 * k + (1 + 48) from rfl, b_res k 48 (by decide), c96, c97]
  · rw [show 78 * k + 50 = 78 * k + (1 + 49) from rfl, b_res k 49 (by decide), c98, c99]
  · rw [show 78 * k + 51 = 78 * k + (1 + 50) from rfl, b_res k 50 (by decide), c100, c101]
  · rw [show 78 * k + 52 = 78 * k + (1 + 51) from rfl, b_res k 51 (by decide), c102, c103]
  · rw [show 78 * k + 53 = 78 * k + (1 + 52) from rfl, b_res k 52 (by decide), c104, c105]
  · rw [show 78 * k + 54 = 78 * k + (1 + 53) from rfl, b_res k 53 (by decide), c106, c107]
  · rw [show 78 * k + 55 = 78 * k + (1 + 54) from rfl, b_res k 54 (by decide), c108, c109]
  · rw [show 78 * k + 56 = 78 * k + (1 + 55) from rfl, b_res k 55 (by decide), c110, c111]

theorem a_closed7 (k : ℕ) :
    a (78 * k + 57) = 224 * k + 167 ∧
    a (78 * k + 58) = 224 * k + 167 ∧
    a (78 * k + 59) = 224 * k + 166 ∧
    a (78 * k + 60) = 224 * k + 169 ∧
    a (78 * k + 61) = 224 * k + 175 ∧
    a (78 * k + 62) = 224 * k + 180 ∧
    a (78 * k + 63) = 224 * k + 183 ∧
    a (78 * k + 64) = 224 * k + 184 := by
  obtain ⟨c112, c113, c114, c115, c116, c117, c118, c119, c120, c121, c122, c123, c124, c125, c126, c127⟩ := closedK7.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 78 * k + 57 = 78 * k + (1 + 56) from rfl, b_res k 56 (by decide), c112, c113]
  · rw [show 78 * k + 58 = 78 * k + (1 + 57) from rfl, b_res k 57 (by decide), c114, c115]
  · rw [show 78 * k + 59 = 78 * k + (1 + 58) from rfl, b_res k 58 (by decide), c116, c117]
  · rw [show 78 * k + 60 = 78 * k + (1 + 59) from rfl, b_res k 59 (by decide), c118, c119]
  · rw [show 78 * k + 61 = 78 * k + (1 + 60) from rfl, b_res k 60 (by decide), c120, c121]
  · rw [show 78 * k + 62 = 78 * k + (1 + 61) from rfl, b_res k 61 (by decide), c122, c123]
  · rw [show 78 * k + 63 = 78 * k + (1 + 62) from rfl, b_res k 62 (by decide), c124, c125]
  · rw [show 78 * k + 64 = 78 * k + (1 + 63) from rfl, b_res k 63 (by decide), c126, c127]

theorem a_closed8 (k : ℕ) :
    a (78 * k + 65) = 224 * k + 185 ∧
    a (78 * k + 66) = 224 * k + 188 ∧
    a (78 * k + 67) = 224 * k + 192 ∧
    a (78 * k + 68) = 224 * k + 196 ∧
    a (78 * k + 69) = 224 * k + 200 ∧
    a (78 * k + 70) = 224 * k + 203 ∧
    a (78 * k + 71) = 224 * k + 204 ∧
    a (78 * k + 72) = 224 * k + 205 := by
  obtain ⟨c128, c129, c130, c131, c132, c133, c134, c135, c136, c137, c138, c139, c140, c141, c142, c143⟩ := closedK8.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 78 * k + 65 = 78 * k + (1 + 64) from rfl, b_res k 64 (by decide), c128, c129]
  · rw [show 78 * k + 66 = 78 * k + (1 + 65) from rfl, b_res k 65 (by decide), c130, c131]
  · rw [show 78 * k + 67 = 78 * k + (1 + 66) from rfl, b_res k 66 (by decide), c132, c133]
  · rw [show 78 * k + 68 = 78 * k + (1 + 67) from rfl, b_res k 67 (by decide), c134, c135]
  · rw [show 78 * k + 69 = 78 * k + (1 + 68) from rfl, b_res k 68 (by decide), c136, c137]
  · rw [show 78 * k + 70 = 78 * k + (1 + 69) from rfl, b_res k 69 (by decide), c138, c139]
  · rw [show 78 * k + 71 = 78 * k + (1 + 70) from rfl, b_res k 70 (by decide), c140, c141]
  · rw [show 78 * k + 72 = 78 * k + (1 + 71) from rfl, b_res k 71 (by decide), c142, c143]

theorem a_closed9 (k : ℕ) :
    a (78 * k + 73) = 224 * k + 208 ∧
    a (78 * k + 74) = 224 * k + 212 ∧
    a (78 * k + 75) = 224 * k + 216 ∧
    a (78 * k + 76) = 224 * k + 219 ∧
    a (78 * k + 77) = 224 * k + 221 ∧
    a (78 * k + 78) = 224 * k + 224 := by
  obtain ⟨c144, c145, c146, c147, c148, c149, c150, c151, c152, c153, c154, c155⟩ := closedK9.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 78 * k + 73 = 78 * k + (1 + 72) from rfl, b_res k 72 (by decide), c144, c145]
  · rw [show 78 * k + 74 = 78 * k + (1 + 73) from rfl, b_res k 73 (by decide), c146, c147]
  · rw [show 78 * k + 75 = 78 * k + (1 + 74) from rfl, b_res k 74 (by decide), c148, c149]
  · rw [show 78 * k + 76 = 78 * k + (1 + 75) from rfl, b_res k 75 (by decide), c150, c151]
  · rw [show 78 * k + 77 = 78 * k + (1 + 76) from rfl, b_res k 76 (by decide), c152, c153]
  · rw [show 78 * k + 78 = 78 * k + (1 + 77) from rfl, b_res k 77 (by decide), c154, c155]

/-- The closed form per residue of n mod 78, for n ≥ 1. -/
theorem a_closed (k : ℕ) :
    a (78 * k + 1) = 224 * k + 3 ∧
    a (78 * k + 2) = 224 * k + 5 ∧
    a (78 * k + 3) = 224 * k + 8 ∧
    a (78 * k + 4) = 224 * k + 12 ∧
    a (78 * k + 5) = 224 * k + 16 ∧
    a (78 * k + 6) = 224 * k + 19 ∧
    a (78 * k + 7) = 224 * k + 20 ∧
    a (78 * k + 8) = 224 * k + 21 ∧
    a (78 * k + 9) = 224 * k + 24 ∧
    a (78 * k + 10) = 224 * k + 28 ∧
    a (78 * k + 11) = 224 * k + 32 ∧
    a (78 * k + 12) = 224 * k + 36 ∧
    a (78 * k + 13) = 224 * k + 39 ∧
    a (78 * k + 14) = 224 * k + 40 ∧
    a (78 * k + 15) = 224 * k + 41 ∧
    a (78 * k + 16) = 224 * k + 44 ∧
    a (78 * k + 17) = 224 * k + 49 ∧
    a (78 * k + 18) = 224 * k + 55 ∧
    a (78 * k + 19) = 224 * k + 58 ∧
    a (78 * k + 20) = 224 * k + 57 ∧
    a (78 * k + 21) = 224 * k + 57 ∧
    a (78 * k + 22) = 224 * k + 60 ∧
    a (78 * k + 23) = 224 * k + 65 ∧
    a (78 * k + 24) = 224 * k + 71 ∧
    a (78 * k + 25) = 224 * k + 75 ∧
    a (78 * k + 26) = 224 * k + 76 ∧
    a (78 * k + 27) = 224 * k + 76 ∧
    a (78 * k + 28) = 224 * k + 77 ∧
    a (78 * k + 29) = 224 * k + 81 ∧
    a (78 * k + 30) = 224 * k + 88 ∧
    a (78 * k + 31) = 224 * k + 94 ∧
    a (78 * k + 32) = 224 * k + 95 ∧
    a (78 * k + 33) = 224 * k + 93 ∧
    a (78 * k + 34) = 224 * k + 93 ∧
    a (78 * k + 35) = 224 * k + 97 ∧
    a (78 * k + 36) = 224 * k + 104 ∧
    a (78 * k + 37) = 224 * k + 110 ∧
    a (78 * k + 38) = 224 * k + 112 ∧
    a (78 * k + 39) = 224 * k + 112 ∧
    a (78 * k + 40) = 224 * k + 112 ∧
    a (78 * k + 41) = 224 * k + 114 ∧
    a (78 * k + 42) = 224 * k + 120 ∧
    a (78 * k + 43) = 224 * k + 127 ∧
    a (78 * k + 44) = 224 * k + 131 ∧
    a (78 * k + 45) = 224 * k + 131 ∧
    a (78 * k + 46) = 224 * k + 129 ∧
    a (78 * k + 47) = 224 * k + 130 ∧
    a (78 * k + 48) = 224 * k + 136 ∧
    a (78 * k + 49) = 224 * k + 143 ∧
    a (78 * k + 50) = 224 * k + 147 ∧
    a (78 * k + 51) = 224 * k + 148 ∧
    a (78 * k + 52) = 224 * k + 148 ∧
    a (78 * k + 53) = 224 * k + 149 ∧
    a (78 * k + 54) = 224 * k + 153 ∧
    a (78 * k + 55) = 224 * k + 159 ∧
    a (78 * k + 56) = 224 * k + 164 ∧
    a (78 * k + 57) = 224 * k + 167 ∧
    a (78 * k + 58) = 224 * k + 167 ∧
    a (78 * k + 59) = 224 * k + 166 ∧
    a (78 * k + 60) = 224 * k + 169 ∧
    a (78 * k + 61) = 224 * k + 175 ∧
    a (78 * k + 62) = 224 * k + 180 ∧
    a (78 * k + 63) = 224 * k + 183 ∧
    a (78 * k + 64) = 224 * k + 184 ∧
    a (78 * k + 65) = 224 * k + 185 ∧
    a (78 * k + 66) = 224 * k + 188 ∧
    a (78 * k + 67) = 224 * k + 192 ∧
    a (78 * k + 68) = 224 * k + 196 ∧
    a (78 * k + 69) = 224 * k + 200 ∧
    a (78 * k + 70) = 224 * k + 203 ∧
    a (78 * k + 71) = 224 * k + 204 ∧
    a (78 * k + 72) = 224 * k + 205 ∧
    a (78 * k + 73) = 224 * k + 208 ∧
    a (78 * k + 74) = 224 * k + 212 ∧
    a (78 * k + 75) = 224 * k + 216 ∧
    a (78 * k + 76) = 224 * k + 219 ∧
    a (78 * k + 77) = 224 * k + 221 ∧
    a (78 * k + 78) = 224 * k + 224 := by
  obtain ⟨x0, x1, x2, x3, x4, x5, x6, x7⟩ := a_closed0 k
  obtain ⟨x8, x9, x10, x11, x12, x13, x14, x15⟩ := a_closed1 k
  obtain ⟨x16, x17, x18, x19, x20, x21, x22, x23⟩ := a_closed2 k
  obtain ⟨x24, x25, x26, x27, x28, x29, x30, x31⟩ := a_closed3 k
  obtain ⟨x32, x33, x34, x35, x36, x37, x38, x39⟩ := a_closed4 k
  obtain ⟨x40, x41, x42, x43, x44, x45, x46, x47⟩ := a_closed5 k
  obtain ⟨x48, x49, x50, x51, x52, x53, x54, x55⟩ := a_closed6 k
  obtain ⟨x56, x57, x58, x59, x60, x61, x62, x63⟩ := a_closed7 k
  obtain ⟨x64, x65, x66, x67, x68, x69, x70, x71⟩ := a_closed8 k
  obtain ⟨x72, x73, x74, x75, x76, x77⟩ := a_closed9 k
  exact ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69, x70, x71, x72, x73, x74, x75, x76, x77⟩

def controlsK : PLift ((List.range 50).map b = [1, 3, 5, 8, 12, 16, 19, 20, 21, 24, 28, 32, 36, 39, 40, 41, 44, 49, 55, 58, 57, 57, 60, 65, 71, 75, 76, 76, 77, 81, 88, 94, 95, 93, 93, 97, 104, 110, 112, 112, 112, 114, 120, 127, 131, 131, 129, 130, 136, 143]) :=
  ⟨by decide +kernel⟩

/-- Controls: the entry's data a(0..49). -/
theorem controls : (List.range 50).map a =
    [1, 3, 5, 8, 12, 16, 19, 20, 21, 24, 28, 32, 36, 39, 40, 41, 44, 49, 55, 58, 57, 57, 60, 65, 71, 75, 76, 76, 77, 81, 88, 94, 95, 93, 93, 97, 104, 110, 112, 112, 112, 114, 120, 127, 131, 131, 129, 130, 136, 143] := by
  rw [show a = b from funext a_eq_b]
  exact controlsK.down

/-! The steps satisfy the recurrence, on one period of the residues (negative terms moved across). -/

def drec_baseK : PLift (∀ t : ℕ, t < 78 → dv (t + 18) + dv (t + 16) + dv (t + 14) + dv (t + 4) + dv (t + 2) + dv (t + 0) = dv (t + 17) + dv (t + 15) + dv (t + 13) + dv (t + 5) + dv (t + 3) + dv (t + 1)) :=
  ⟨by decide +kernel⟩

theorem drec_base : ∀ t : ℕ, t < 78 → dv (t + 18) + dv (t + 16) + dv (t + 14) + dv (t + 4) + dv (t + 2) + dv (t + 0) = dv (t + 17) + dv (t + 15) + dv (t + 13) + dv (t + 5) + dv (t + 3) + dv (t + 1) := drec_baseK.down

theorem drec (t : ℕ) : (dv (t + 18) : ℤ) = (dv (t + 17) : ℤ) - (dv (t + 16) : ℤ) + (dv (t + 15) : ℤ) - (dv (t + 14) : ℤ) + (dv (t + 13) : ℤ) + (dv (t + 5) : ℤ) - (dv (t + 4) : ℤ) + (dv (t + 3) : ℤ) - (dv (t + 2) : ℤ) + (dv (t + 1) : ℤ) - (dv (t + 0) : ℤ) := by
  have e : ∀ o : ℕ, dv (t + o) = dv (t % 78 + o) := fun o => by
    rw [dv, dv, Nat.mod_add_mod]
  rw [e 0, e 1, e 2, e 3, e 4, e 5, e 13, e 14, e 15, e 16, e 17, e 18]
  have h := congrArg (Nat.cast : ℕ → ℤ) (drec_base (t % 78) (Nat.mod_lt _ (by norm_num)))
  push_cast at h
  linarith

/-! The recurrence on its first 78 terms, by the kernel (negative terms moved across). -/

def recur_baseK : PLift (∀ q : ℕ, q < 78 → b (q + 19) + b (q + 17) + b (q + 15) + b (q + 5) + b (q + 3) + b (q + 1) = b (q + 18) + b (q + 16) + b (q + 14) + b (q + 6) + b (q + 4) + b (q + 2)) :=
  ⟨by decide +kernel⟩

theorem recur_base : ∀ q : ℕ, q < 78 → b (q + 19) + b (q + 17) + b (q + 15) + b (q + 5) + b (q + 3) + b (q + 1) = b (q + 18) + b (q + 16) + b (q + 14) + b (q + 6) + b (q + 4) + b (q + 2) := recur_baseK.down

theorem b_recur (q : ℕ) : (b (q + 19) : ℤ) = b (q + 18) - b (q + 17) + b (q + 16) - b (q + 15) + b (q + 14) + b (q + 6) - b (q + 5) + b (q + 4) - b (q + 3) + b (q + 2) - b (q + 1) := by
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    rcases (show q < 78 ∨ 78 ≤ q by omega) with hq | hq
    · have h := congrArg (Nat.cast : ℕ → ℤ) (recur_base q hq)
      push_cast at h
      linarith
    · obtain ⟨v, rfl⟩ : ∃ v, q = v + 78 := ⟨q - 78, by omega⟩
      have h0 : (b (v + 19) : ℤ) = b (v + 18) - b (v + 17) + b (v + 16) - b (v + 15) + b (v + 14) + b (v + 6) - b (v + 5) + b (v + 4) - b (v + 3) + b (v + 2) - b (v + 1) := ih (v + 0) (by omega)
      have hd := drec v
      have s1 : (b (v + 79) : ℤ) = b (v + 1) + dv (v + 0) := by
        have h := b_step (v + 1) (le_trans (by decide : 1 ≤ 1) (Nat.le_add_left _ v))
        rw [show v + 1 + 78 = v + 79 from Nat.add_assoc _ _ _,
          show v + 1 - 1 = v + 0 from Nat.add_sub_assoc (by decide : 1 ≤ 1) v] at h
        exact_mod_cast h
      have s2 : (b (v + 80) : ℤ) = b (v + 2) + dv (v + 1) := by
        have h := b_step (v + 2) (le_trans (by decide : 1 ≤ 2) (Nat.le_add_left _ v))
        rw [show v + 2 + 78 = v + 80 from Nat.add_assoc _ _ _,
          show v + 2 - 1 = v + 1 from Nat.add_sub_assoc (by decide : 1 ≤ 2) v] at h
        exact_mod_cast h
      have s3 : (b (v + 81) : ℤ) = b (v + 3) + dv (v + 2) := by
        have h := b_step (v + 3) (le_trans (by decide : 1 ≤ 3) (Nat.le_add_left _ v))
        rw [show v + 3 + 78 = v + 81 from Nat.add_assoc _ _ _,
          show v + 3 - 1 = v + 2 from Nat.add_sub_assoc (by decide : 1 ≤ 3) v] at h
        exact_mod_cast h
      have s4 : (b (v + 82) : ℤ) = b (v + 4) + dv (v + 3) := by
        have h := b_step (v + 4) (le_trans (by decide : 1 ≤ 4) (Nat.le_add_left _ v))
        rw [show v + 4 + 78 = v + 82 from Nat.add_assoc _ _ _,
          show v + 4 - 1 = v + 3 from Nat.add_sub_assoc (by decide : 1 ≤ 4) v] at h
        exact_mod_cast h
      have s5 : (b (v + 83) : ℤ) = b (v + 5) + dv (v + 4) := by
        have h := b_step (v + 5) (le_trans (by decide : 1 ≤ 5) (Nat.le_add_left _ v))
        rw [show v + 5 + 78 = v + 83 from Nat.add_assoc _ _ _,
          show v + 5 - 1 = v + 4 from Nat.add_sub_assoc (by decide : 1 ≤ 5) v] at h
        exact_mod_cast h
      have s6 : (b (v + 84) : ℤ) = b (v + 6) + dv (v + 5) := by
        have h := b_step (v + 6) (le_trans (by decide : 1 ≤ 6) (Nat.le_add_left _ v))
        rw [show v + 6 + 78 = v + 84 from Nat.add_assoc _ _ _,
          show v + 6 - 1 = v + 5 from Nat.add_sub_assoc (by decide : 1 ≤ 6) v] at h
        exact_mod_cast h
      have s14 : (b (v + 92) : ℤ) = b (v + 14) + dv (v + 13) := by
        have h := b_step (v + 14) (le_trans (by decide : 1 ≤ 14) (Nat.le_add_left _ v))
        rw [show v + 14 + 78 = v + 92 from Nat.add_assoc _ _ _,
          show v + 14 - 1 = v + 13 from Nat.add_sub_assoc (by decide : 1 ≤ 14) v] at h
        exact_mod_cast h
      have s15 : (b (v + 93) : ℤ) = b (v + 15) + dv (v + 14) := by
        have h := b_step (v + 15) (le_trans (by decide : 1 ≤ 15) (Nat.le_add_left _ v))
        rw [show v + 15 + 78 = v + 93 from Nat.add_assoc _ _ _,
          show v + 15 - 1 = v + 14 from Nat.add_sub_assoc (by decide : 1 ≤ 15) v] at h
        exact_mod_cast h
      have s16 : (b (v + 94) : ℤ) = b (v + 16) + dv (v + 15) := by
        have h := b_step (v + 16) (le_trans (by decide : 1 ≤ 16) (Nat.le_add_left _ v))
        rw [show v + 16 + 78 = v + 94 from Nat.add_assoc _ _ _,
          show v + 16 - 1 = v + 15 from Nat.add_sub_assoc (by decide : 1 ≤ 16) v] at h
        exact_mod_cast h
      have s17 : (b (v + 95) : ℤ) = b (v + 17) + dv (v + 16) := by
        have h := b_step (v + 17) (le_trans (by decide : 1 ≤ 17) (Nat.le_add_left _ v))
        rw [show v + 17 + 78 = v + 95 from Nat.add_assoc _ _ _,
          show v + 17 - 1 = v + 16 from Nat.add_sub_assoc (by decide : 1 ≤ 17) v] at h
        exact_mod_cast h
      have s18 : (b (v + 96) : ℤ) = b (v + 18) + dv (v + 17) := by
        have h := b_step (v + 18) (le_trans (by decide : 1 ≤ 18) (Nat.le_add_left _ v))
        rw [show v + 18 + 78 = v + 96 from Nat.add_assoc _ _ _,
          show v + 18 - 1 = v + 17 from Nat.add_sub_assoc (by decide : 1 ≤ 18) v] at h
        exact_mod_cast h
      have s19 : (b (v + 97) : ℤ) = b (v + 19) + dv (v + 18) := by
        have h := b_step (v + 19) (le_trans (by decide : 1 ≤ 19) (Nat.le_add_left _ v))
        rw [show v + 19 + 78 = v + 97 from Nat.add_assoc _ _ _,
          show v + 19 - 1 = v + 18 from Nat.add_sub_assoc (by decide : 1 ≤ 19) v] at h
        exact_mod_cast h
      show (b (v + 97) : ℤ) = b (v + 96) - b (v + 95) + b (v + 94) - b (v + 93) + b (v + 92) + b (v + 84) - b (v + 83) + b (v + 82) - b (v + 81) + b (v + 80) - b (v + 79)
      linear_combination s19 - (1) * s18 - (-1) * s17 - (1) * s16 - (-1) * s15 - (1) * s14 - (1) * s6 - (-1) * s5 - (1) * s4 - (-1) * s3 - (1) * s2 - (-1) * s1 + h0 + hd

/-- The recurrence. -/
theorem recur : ∀ n : ℕ, 18 < n → (a n : ℤ) = a (n - 1) - a (n - 2) + a (n - 3) - a (n - 4) + a (n - 5) + a (n - 13) - a (n - 14) + a (n - 15) - a (n - 16) + a (n - 17) - a (n - 18) := by
  intro n hn
  obtain ⟨q, rfl⟩ : ∃ q, n = q + 19 := ⟨n - 19, by omega⟩
  rw [show q + 19 - 1 = q + 18 from Nat.add_sub_assoc (by decide : 1 ≤ 19) q, show q + 19 - 2 = q + 17 from Nat.add_sub_assoc (by decide : 2 ≤ 19) q, show q + 19 - 3 = q + 16 from Nat.add_sub_assoc (by decide : 3 ≤ 19) q, show q + 19 - 4 = q + 15 from Nat.add_sub_assoc (by decide : 4 ≤ 19) q, show q + 19 - 5 = q + 14 from Nat.add_sub_assoc (by decide : 5 ≤ 19) q, show q + 19 - 13 = q + 6 from Nat.add_sub_assoc (by decide : 13 ≤ 19) q, show q + 19 - 14 = q + 5 from Nat.add_sub_assoc (by decide : 14 ≤ 19) q, show q + 19 - 15 = q + 4 from Nat.add_sub_assoc (by decide : 15 ≤ 19) q, show q + 19 - 16 = q + 3 from Nat.add_sub_assoc (by decide : 16 ≤ 19) q, show q + 19 - 17 = q + 2 from Nat.add_sub_assoc (by decide : 17 ≤ 19) q, show q + 19 - 18 = q + 1 from Nat.add_sub_assoc (by decide : 18 ≤ 19) q]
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

/-- The coefficients of A * DEN and NUM agree below 19, in natural numbers (negative terms moved
across). -/
def gfL (n : ℕ) : ℕ := Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (b n) (bk n 2)) (bk n 4)) (bk n 14)) (bk n 16)) (bk n 18)

def gfR (n : ℕ) : ℕ := Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (bk n 1) (bk n 3)) (bk n 5)) (bk n 13)) (bk n 15)) (bk n 17)) (ind n 0)) (Nat.mul 2 (ind n 1))) (Nat.mul 3 (ind n 2))) (Nat.mul 5 (ind n 3))) (Nat.mul 7 (ind n 4))) (Nat.mul 9 (ind n 5))) (Nat.mul 9 (ind n 6))) (Nat.mul 8 (ind n 7))) (Nat.mul 8 (ind n 8))) (Nat.mul 8 (ind n 9))) (Nat.mul 8 (ind n 10))) (Nat.mul 8 (ind n 11))) (Nat.mul 9 (ind n 12))) (Nat.mul 9 (ind n 13))) (Nat.mul 7 (ind n 14))) (Nat.mul 5 (ind n 15))) (Nat.mul 3 (ind n 16))) (Nat.mul 2 (ind n 17))) (ind n 18)

def gfK : PLift ((allR 19 fun n => Nat.beq (gfL n) (gfR n)) = true) :=
  ⟨by decide +kernel⟩

/-- The coefficient identity of the g.f. below 19, from the kernel check. -/
theorem gf_low (n : ℕ) (hn : n < 19) :
    1 * (b (n) : ℚ) - 1 * (if 1 ≤ n then (b (n - 1) : ℚ) else 0) + 1 * (if 2 ≤ n then (b (n - 2) : ℚ) else 0) - 1 * (if 3 ≤ n then (b (n - 3) : ℚ) else 0) + 1 * (if 4 ≤ n then (b (n - 4) : ℚ) else 0) - 1 * (if 5 ≤ n then (b (n - 5) : ℚ) else 0) - 1 * (if 13 ≤ n then (b (n - 13) : ℚ) else 0) + 1 * (if 14 ≤ n then (b (n - 14) : ℚ) else 0) - 1 * (if 15 ≤ n then (b (n - 15) : ℚ) else 0) + 1 * (if 16 ≤ n then (b (n - 16) : ℚ) else 0) - 1 * (if 17 ≤ n then (b (n - 17) : ℚ) else 0) + 1 * (if 18 ≤ n then (b (n - 18) : ℚ) else 0) =
      (if n = 0 then (1 : ℚ) else 0) * 1 + (if n = 1 then (1 : ℚ) else 0) * 2 + (if n = 2 then (1 : ℚ) else 0) * 3 + (if n = 3 then (1 : ℚ) else 0) * 5 + (if n = 4 then (1 : ℚ) else 0) * 7 + (if n = 5 then (1 : ℚ) else 0) * 9 + (if n = 6 then (1 : ℚ) else 0) * 9 + (if n = 7 then (1 : ℚ) else 0) * 8 + (if n = 8 then (1 : ℚ) else 0) * 8 + (if n = 9 then (1 : ℚ) else 0) * 8 + (if n = 10 then (1 : ℚ) else 0) * 8 + (if n = 11 then (1 : ℚ) else 0) * 8 + (if n = 12 then (1 : ℚ) else 0) * 9 + (if n = 13 then (1 : ℚ) else 0) * 9 + (if n = 14 then (1 : ℚ) else 0) * 7 + (if n = 15 then (1 : ℚ) else 0) * 5 + (if n = 16 then (1 : ℚ) else 0) * 3 + (if n = 17 then (1 : ℚ) else 0) * 2 + (if n = 18 then (1 : ℚ) else 0) * 1 := by
  have h := (allR_iff _ _).1 gfK.down n hn
  rw [Nat.beq_eq] at h
  have hq := congrArg (Nat.cast : ℕ → ℚ) h
  simp only [gfL, gfR, Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
    Nat.cast_zero, cast_bk, cast_ind] at hq
  linarith

/-- The coefficient identity of the g.f. from 19 on, from the recurrence. -/
theorem gf_high (q : ℕ) :
    1 * (b (q + 19) : ℚ) - 1 * (if 1 ≤ q + 19 then (b (q + 19 - 1) : ℚ) else 0) + 1 * (if 2 ≤ q + 19 then (b (q + 19 - 2) : ℚ) else 0) - 1 * (if 3 ≤ q + 19 then (b (q + 19 - 3) : ℚ) else 0) + 1 * (if 4 ≤ q + 19 then (b (q + 19 - 4) : ℚ) else 0) - 1 * (if 5 ≤ q + 19 then (b (q + 19 - 5) : ℚ) else 0) - 1 * (if 13 ≤ q + 19 then (b (q + 19 - 13) : ℚ) else 0) + 1 * (if 14 ≤ q + 19 then (b (q + 19 - 14) : ℚ) else 0) - 1 * (if 15 ≤ q + 19 then (b (q + 19 - 15) : ℚ) else 0) + 1 * (if 16 ≤ q + 19 then (b (q + 19 - 16) : ℚ) else 0) - 1 * (if 17 ≤ q + 19 then (b (q + 19 - 17) : ℚ) else 0) + 1 * (if 18 ≤ q + 19 then (b (q + 19 - 18) : ℚ) else 0) =
      (if q + 19 = 0 then (1 : ℚ) else 0) * 1 + (if q + 19 = 1 then (1 : ℚ) else 0) * 2 + (if q + 19 = 2 then (1 : ℚ) else 0) * 3 + (if q + 19 = 3 then (1 : ℚ) else 0) * 5 + (if q + 19 = 4 then (1 : ℚ) else 0) * 7 + (if q + 19 = 5 then (1 : ℚ) else 0) * 9 + (if q + 19 = 6 then (1 : ℚ) else 0) * 9 + (if q + 19 = 7 then (1 : ℚ) else 0) * 8 + (if q + 19 = 8 then (1 : ℚ) else 0) * 8 + (if q + 19 = 9 then (1 : ℚ) else 0) * 8 + (if q + 19 = 10 then (1 : ℚ) else 0) * 8 + (if q + 19 = 11 then (1 : ℚ) else 0) * 8 + (if q + 19 = 12 then (1 : ℚ) else 0) * 9 + (if q + 19 = 13 then (1 : ℚ) else 0) * 9 + (if q + 19 = 14 then (1 : ℚ) else 0) * 7 + (if q + 19 = 15 then (1 : ℚ) else 0) * 5 + (if q + 19 = 16 then (1 : ℚ) else 0) * 3 + (if q + 19 = 17 then (1 : ℚ) else 0) * 2 + (if q + 19 = 18 then (1 : ℚ) else 0) * 1 := by
  have h : (b (q + 19) : ℤ) = b (q + 18) - b (q + 17) + b (q + 16) - b (q + 15) + b (q + 14) + b (q + 6) - b (q + 5) + b (q + 4) - b (q + 3) + b (q + 2) - b (q + 1) := b_recur (q + 0)
  have hq := congrArg (fun z : ℤ => (z : ℚ)) h
  push_cast at hq
  simp only [show q + 19 - 1 = q + 18 from Nat.add_sub_assoc (by decide : 1 ≤ 19) q, show q + 19 - 2 = q + 17 from Nat.add_sub_assoc (by decide : 2 ≤ 19) q, show q + 19 - 3 = q + 16 from Nat.add_sub_assoc (by decide : 3 ≤ 19) q, show q + 19 - 4 = q + 15 from Nat.add_sub_assoc (by decide : 4 ≤ 19) q, show q + 19 - 5 = q + 14 from Nat.add_sub_assoc (by decide : 5 ≤ 19) q, show q + 19 - 13 = q + 6 from Nat.add_sub_assoc (by decide : 13 ≤ 19) q, show q + 19 - 14 = q + 5 from Nat.add_sub_assoc (by decide : 14 ≤ 19) q, show q + 19 - 15 = q + 4 from Nat.add_sub_assoc (by decide : 15 ≤ 19) q, show q + 19 - 16 = q + 3 from Nat.add_sub_assoc (by decide : 16 ≤ 19) q, show q + 19 - 17 = q + 2 from Nat.add_sub_assoc (by decide : 17 ≤ 19) q, show q + 19 - 18 = q + 1 from Nat.add_sub_assoc (by decide : 18 ≤ 19) q, show 1 ≤ q + 19 from le_trans (by decide : 1 ≤ 19) (Nat.le_add_left 19 q), show 2 ≤ q + 19 from le_trans (by decide : 2 ≤ 19) (Nat.le_add_left 19 q), show 3 ≤ q + 19 from le_trans (by decide : 3 ≤ 19) (Nat.le_add_left 19 q), show 4 ≤ q + 19 from le_trans (by decide : 4 ≤ 19) (Nat.le_add_left 19 q), show 5 ≤ q + 19 from le_trans (by decide : 5 ≤ 19) (Nat.le_add_left 19 q), show 13 ≤ q + 19 from le_trans (by decide : 13 ≤ 19) (Nat.le_add_left 19 q), show 14 ≤ q + 19 from le_trans (by decide : 14 ≤ 19) (Nat.le_add_left 19 q), show 15 ≤ q + 19 from le_trans (by decide : 15 ≤ 19) (Nat.le_add_left 19 q), show 16 ≤ q + 19 from le_trans (by decide : 16 ≤ 19) (Nat.le_add_left 19 q), show 17 ≤ q + 19 from le_trans (by decide : 17 ≤ 19) (Nat.le_add_left 19 q), show 18 ≤ q + 19 from le_trans (by decide : 18 ≤ 19) (Nat.le_add_left 19 q), show ¬ q + 19 = 0 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0 < 19) (Nat.le_add_left 19 q)), show ¬ q + 19 = 1 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 1 < 19) (Nat.le_add_left 19 q)), show ¬ q + 19 = 2 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 2 < 19) (Nat.le_add_left 19 q)), show ¬ q + 19 = 3 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 3 < 19) (Nat.le_add_left 19 q)), show ¬ q + 19 = 4 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 4 < 19) (Nat.le_add_left 19 q)), show ¬ q + 19 = 5 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 5 < 19) (Nat.le_add_left 19 q)), show ¬ q + 19 = 6 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 6 < 19) (Nat.le_add_left 19 q)), show ¬ q + 19 = 7 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 7 < 19) (Nat.le_add_left 19 q)), show ¬ q + 19 = 8 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 8 < 19) (Nat.le_add_left 19 q)), show ¬ q + 19 = 9 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 9 < 19) (Nat.le_add_left 19 q)), show ¬ q + 19 = 10 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 10 < 19) (Nat.le_add_left 19 q)), show ¬ q + 19 = 11 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 11 < 19) (Nat.le_add_left 19 q)), show ¬ q + 19 = 12 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 12 < 19) (Nat.le_add_left 19 q)), show ¬ q + 19 = 13 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 13 < 19) (Nat.le_add_left 19 q)), show ¬ q + 19 = 14 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 14 < 19) (Nat.le_add_left 19 q)), show ¬ q + 19 = 15 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 15 < 19) (Nat.le_add_left 19 q)), show ¬ q + 19 = 16 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 16 < 19) (Nat.le_add_left 19 q)), show ¬ q + 19 = 17 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 17 < 19) (Nat.le_add_left 19 q)), show ¬ q + 19 = 18 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 18 < 19) (Nat.le_add_left 19 q)), if_true, if_false]
  linear_combination (1) * hq

open PowerSeries in
/-- The denominator times A, as a sum of monomials. -/
theorem gf_den (A : ℚ⟦X⟧) : A * (X ^ 18 - X ^ 17 + X ^ 16 - X ^ 15 + X ^ 14 - X ^ 13 - X ^ 5 + X ^ 4 - X ^ 3 + X ^ 2 - X + 1) = C 1 * A - C 1 * (A * X ^ 1) + C 1 * (A * X ^ 2) - C 1 * (A * X ^ 3) + C 1 * (A * X ^ 4) - C 1 * (A * X ^ 5) - C 1 * (A * X ^ 13) + C 1 * (A * X ^ 14) - C 1 * (A * X ^ 15) + C 1 * (A * X ^ 16) - C 1 * (A * X ^ 17) + C 1 * (A * X ^ 18) := by
  simp only [map_one]
  ring

open PowerSeries in
/-- The numerator as a sum of monomials. -/
theorem gf_num : (X ^ 18 + 2 * X ^ 17 + 3 * X ^ 16 + 5 * X ^ 15 + 7 * X ^ 14 + 9 * X ^ 13 + 9 * X ^ 12 + 8 * X ^ 11 + 8 * X ^ 10 + 8 * X ^ 9 + 8 * X ^ 8 + 8 * X ^ 7 + 9 * X ^ 6 + 9 * X ^ 5 + 7 * X ^ 4 + 5 * X ^ 3 + 3 * X ^ 2 + 2 * X + 1 : ℚ⟦X⟧) = X ^ 0 * C 1 + X ^ 1 * C 2 + X ^ 2 * C 3 + X ^ 3 * C 5 + X ^ 4 * C 7 + X ^ 5 * C 9 + X ^ 6 * C 9 + X ^ 7 * C 8 + X ^ 8 * C 8 + X ^ 9 * C 8 + X ^ 10 * C 8 + X ^ 11 * C 8 + X ^ 12 * C 9 + X ^ 13 * C 9 + X ^ 14 * C 7 + X ^ 15 * C 5 + X ^ 16 * C 3 + X ^ 17 * C 2 + X ^ 18 * C 1 := by
  simp only [map_ofNat, map_one]
  ring

open PowerSeries in
/-- The generating function. -/
theorem gf : PowerSeries.mk (fun n => (a n : ℚ)) * (X ^ 18 - X ^ 17 + X ^ 16 - X ^ 15 + X ^ 14 - X ^ 13 - X ^ 5 + X ^ 4 - X ^ 3 + X ^ 2 - X + 1) =
      X ^ 18 + 2 * X ^ 17 + 3 * X ^ 16 + 5 * X ^ 15 + 7 * X ^ 14 + 9 * X ^ 13 + 9 * X ^ 12 + 8 * X ^ 11 + 8 * X ^ 10 + 8 * X ^ 9 + 8 * X ^ 8 + 8 * X ^ 7 + 9 * X ^ 6 + 9 * X ^ 5 + 7 * X ^ 4 + 5 * X ^ 3 + 3 * X ^ 2 + 2 * X + 1 := by
  set A : ℚ⟦X⟧ := PowerSeries.mk (fun n => (a n : ℚ)) with hA
  rw [gf_den A, gf_num]
  ext n
  have hc : ∀ k, coeff k A = (b k : ℚ) := fun k => by rw [hA, coeff_mk, a_eq_b]
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_C, coeff_X_pow, coeff_mul_X_pow', hc]
  rcases Nat.lt_or_ge n 19 with hn | hn
  · linarith [gf_low n hn]
  · obtain ⟨q, rfl⟩ : ∃ q, n = q + 19 := ⟨n - 19, by omega⟩
    linarith [gf_high q]

end Count

open PowerSeries in
/-- The generating function. -/
theorem gf : PowerSeries.mk (fun n => (a n : ℚ)) * (X ^ 18 - X ^ 17 + X ^ 16 - X ^ 15 + X ^ 14 - X ^ 13 - X ^ 5 + X ^ 4 - X ^ 3 + X ^ 2 - X + 1) =
      X ^ 18 + 2 * X ^ 17 + 3 * X ^ 16 + 5 * X ^ 15 + 7 * X ^ 14 + 9 * X ^ 13 + 9 * X ^ 12 + 8 * X ^ 11 + 8 * X ^ 10 + 8 * X ^ 9 + 8 * X ^ 8 + 8 * X ^ 7 + 9 * X ^ 6 + 9 * X ^ 5 + 7 * X ^ 4 + 5 * X ^ 3 + 3 * X ^ 2 + 2 * X + 1 := Count.gf

/-- The recurrence. -/
theorem recur : ∀ n : ℕ, 18 < n → (a n : ℤ) = a (n - 1) - a (n - 2) + a (n - 3) - a (n - 4) + a (n - 5) + a (n - 13) - a (n - 14) + a (n - 15) - a (n - 16) + a (n - 17) - a (n - 18) := Count.recur

/-- Controls: the entry's data a(0..49). -/
theorem controls : (List.range 50).map a =
    [1, 3, 5, 8, 12, 16, 19, 20, 21, 24, 28, 32, 36, 39, 40, 41, 44, 49, 55, 58, 57, 57, 60, 65, 71, 75, 76, 76, 77, 81, 88, 94, 95, 93, 93, 97, 104, 110, 112, 112, 112, 114, 120, 127, 131, 131, 129, 130, 136, 143] := Count.controls

/-- The step a(n + 78) = a(n) + 224 for n ≥ 1. -/
theorem a_step (n : ℕ) (hn : 1 ≤ n) : a (n + 78) = a n + 224 := Count.a_step n hn

/-- The closed form per residue of n mod 78, for n ≥ 1. -/
theorem a_closed (k : ℕ) :
    a (78 * k + 1) = 224 * k + 3 ∧
    a (78 * k + 2) = 224 * k + 5 ∧
    a (78 * k + 3) = 224 * k + 8 ∧
    a (78 * k + 4) = 224 * k + 12 ∧
    a (78 * k + 5) = 224 * k + 16 ∧
    a (78 * k + 6) = 224 * k + 19 ∧
    a (78 * k + 7) = 224 * k + 20 ∧
    a (78 * k + 8) = 224 * k + 21 ∧
    a (78 * k + 9) = 224 * k + 24 ∧
    a (78 * k + 10) = 224 * k + 28 ∧
    a (78 * k + 11) = 224 * k + 32 ∧
    a (78 * k + 12) = 224 * k + 36 ∧
    a (78 * k + 13) = 224 * k + 39 ∧
    a (78 * k + 14) = 224 * k + 40 ∧
    a (78 * k + 15) = 224 * k + 41 ∧
    a (78 * k + 16) = 224 * k + 44 ∧
    a (78 * k + 17) = 224 * k + 49 ∧
    a (78 * k + 18) = 224 * k + 55 ∧
    a (78 * k + 19) = 224 * k + 58 ∧
    a (78 * k + 20) = 224 * k + 57 ∧
    a (78 * k + 21) = 224 * k + 57 ∧
    a (78 * k + 22) = 224 * k + 60 ∧
    a (78 * k + 23) = 224 * k + 65 ∧
    a (78 * k + 24) = 224 * k + 71 ∧
    a (78 * k + 25) = 224 * k + 75 ∧
    a (78 * k + 26) = 224 * k + 76 ∧
    a (78 * k + 27) = 224 * k + 76 ∧
    a (78 * k + 28) = 224 * k + 77 ∧
    a (78 * k + 29) = 224 * k + 81 ∧
    a (78 * k + 30) = 224 * k + 88 ∧
    a (78 * k + 31) = 224 * k + 94 ∧
    a (78 * k + 32) = 224 * k + 95 ∧
    a (78 * k + 33) = 224 * k + 93 ∧
    a (78 * k + 34) = 224 * k + 93 ∧
    a (78 * k + 35) = 224 * k + 97 ∧
    a (78 * k + 36) = 224 * k + 104 ∧
    a (78 * k + 37) = 224 * k + 110 ∧
    a (78 * k + 38) = 224 * k + 112 ∧
    a (78 * k + 39) = 224 * k + 112 ∧
    a (78 * k + 40) = 224 * k + 112 ∧
    a (78 * k + 41) = 224 * k + 114 ∧
    a (78 * k + 42) = 224 * k + 120 ∧
    a (78 * k + 43) = 224 * k + 127 ∧
    a (78 * k + 44) = 224 * k + 131 ∧
    a (78 * k + 45) = 224 * k + 131 ∧
    a (78 * k + 46) = 224 * k + 129 ∧
    a (78 * k + 47) = 224 * k + 130 ∧
    a (78 * k + 48) = 224 * k + 136 ∧
    a (78 * k + 49) = 224 * k + 143 ∧
    a (78 * k + 50) = 224 * k + 147 ∧
    a (78 * k + 51) = 224 * k + 148 ∧
    a (78 * k + 52) = 224 * k + 148 ∧
    a (78 * k + 53) = 224 * k + 149 ∧
    a (78 * k + 54) = 224 * k + 153 ∧
    a (78 * k + 55) = 224 * k + 159 ∧
    a (78 * k + 56) = 224 * k + 164 ∧
    a (78 * k + 57) = 224 * k + 167 ∧
    a (78 * k + 58) = 224 * k + 167 ∧
    a (78 * k + 59) = 224 * k + 166 ∧
    a (78 * k + 60) = 224 * k + 169 ∧
    a (78 * k + 61) = 224 * k + 175 ∧
    a (78 * k + 62) = 224 * k + 180 ∧
    a (78 * k + 63) = 224 * k + 183 ∧
    a (78 * k + 64) = 224 * k + 184 ∧
    a (78 * k + 65) = 224 * k + 185 ∧
    a (78 * k + 66) = 224 * k + 188 ∧
    a (78 * k + 67) = 224 * k + 192 ∧
    a (78 * k + 68) = 224 * k + 196 ∧
    a (78 * k + 69) = 224 * k + 200 ∧
    a (78 * k + 70) = 224 * k + 203 ∧
    a (78 * k + 71) = 224 * k + 204 ∧
    a (78 * k + 72) = 224 * k + 205 ∧
    a (78 * k + 73) = 224 * k + 208 ∧
    a (78 * k + 74) = 224 * k + 212 ∧
    a (78 * k + 75) = 224 * k + 216 ∧
    a (78 * k + 76) = 224 * k + 219 ∧
    a (78 * k + 77) = 224 * k + 221 ∧
    a (78 * k + 78) = 224 * k + 224 := Count.a_closed k

open PowerSeries in
/-- main of the statement, word for word. -/
theorem conjecture :
    PowerSeries.mk (fun n => (a n : ℚ)) * (X ^ 18 - X ^ 17 + X ^ 16 - X ^ 15 + X ^ 14 - X ^ 13 - X ^ 5 + X ^ 4 - X ^ 3 + X ^ 2 - X + 1) =
      X ^ 18 + 2 * X ^ 17 + 3 * X ^ 16 + 5 * X ^ 15 + 7 * X ^ 14 + 9 * X ^ 13 + 9 * X ^ 12 + 8 * X ^ 11 + 8 * X ^ 10 + 8 * X ^ 9 + 8 * X ^ 8 + 8 * X ^ 7 + 9 * X ^ 6 + 9 * X ^ 5 + 7 * X ^ 4 + 5 * X ^ 3 + 3 * X ^ 2 + 2 * X + 1 ∧
    ∀ n : ℕ, 18 < n → (a n : ℤ) = a (n - 1) - a (n - 2) + a (n - 3) - a (n - 4) + a (n - 5) + a (n - 13) - a (n - 14) + a (n - 15) - a (n - 16) + a (n - 17) - a (n - 18) :=
  ⟨gf, recur⟩

end OMA.S_oeis_a310031

theorem OMA.solution : type_of% @OMA.S_oeis_a310031.main :=
  OMA.S_oeis_a310031.conjecture
