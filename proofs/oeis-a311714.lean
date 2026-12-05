import OMAStatements.S_oeis_a311714

namespace OMA.S_oeis_a311714






/-- The vertex of class s in the cell (x, y) of the translation lattice is (x, y, s). -/
abbrev V := ℤ × ℤ × Fin 16

/-- Field k of the B-bit fields packed in the natural number T. -/
def tgetN (T B k : ℕ) : ℕ := T >>> (B * k) % 2 ^ B

/-- Field k of the B-bit fields packed in the natural number T, each stored as value + off. -/
def tget (T B off k : ℕ) : ℤ := (tgetN T B k : ℤ) - (off : ℤ)

def CcT (s : ℕ) : ℕ :=
  match s with
  | 0 => 566381528625
  | 1 => 567489872400
  | 2 => 532091028975
  | 3 => 712753161450
  | 4 => 748152004875
  | 5 => 602956873200
  | 6 => 604065216975
  | 7 => 568666373550
  | 8 => 677285112075
  | 9 => 712683955500
  | 10 => 639532217775
  | 11 => 640640561550
  | 12 => 605241718125
  | 13 => 711575611725
  | 14 => 640709767500
  | 15 => 676108610925
  | _ => 0

/-- The potential of facet i is Ac i * x + Bc i * y + Cc s i at (x, y, s) (packed tables, which
the kernel reads in constant time). -/
def Ac (i : Fin 8) : ℤ := tget 497732371950 5 16 i.val

def Bc (i : Fin 8) : ℤ := tget 784727349450 5 16 i.val

def Cc (s : Fin 16) (i : Fin 8) : ℤ := tget (CcT s.val) 5 16 i.val

/-- The same tables in natural numbers, for the kernel checks: each value is stored as value + 16. -/
def AcN (i : ℕ) : ℕ := tgetN 497732371950 5 i

def BcN (i : ℕ) : ℕ := tgetN 784727349450 5 i

def CcN (s i : ℕ) : ℕ := tgetN (CcT s) 5 i

theorem Ac_eq (i : Fin 8) : Ac i = (AcN i.val : ℤ) - 16 := rfl

theorem Bc_eq (i : Fin 8) : Bc i = (BcN i.val : ℤ) - 16 := rfl

theorem Cc_eq (s : Fin 16) (i : Fin 8) : Cc s i = (CcN s.val i.val : ℤ) - 16 := rfl


/-- The potential of facet i at v (facets in angular order around the growth polygon). -/
def pot (v : V) (i : Fin 8) : ℤ := Ac i * v.1 + Bc i * v.2.1 + Cc v.2.2 i

/-- The largest facet potential at v. -/
def F (v : V) : ℤ := max (max (max (max (max (max (max (pot v 0) (pot v 1)) (pot v 2)) (pot v 3)) (pot v 4)) (pot v 5)) (pot v 6)) (pot v 7)

theorem le_F0 (v : V) : pot v 0 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_refl _)))))))
theorem le_F1 (v : V) : pot v 1 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_right _ _))))))
theorem le_F2 (v : V) : pot v 2 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_right _ _)))))
theorem le_F3 (v : V) : pot v 3 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_right _ _))))
theorem le_F4 (v : V) : pot v 4 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_right _ _)))
theorem le_F5 (v : V) : pot v 5 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_right _ _))
theorem le_F6 (v : V) : pot v 6 ≤ F v := le_max_of_le_left (le_max_right _ _)
theorem le_F7 (v : V) : pot v 7 ≤ F v := le_max_right _ _

theorem le_F (v : V) (i : Fin 8) : pot v i ≤ F v := by
  fin_cases i
  exacts [le_F0 v, le_F1 v, le_F2 v, le_F3 v, le_F4 v, le_F5 v, le_F6 v, le_F7 v]

theorem F_le (v : V) (t : ℤ) (h0 : pot v 0 ≤ t) (h1 : pot v 1 ≤ t) (h2 : pot v 2 ≤ t) (h3 : pot v 3 ≤ t) (h4 : pot v 4 ≤ t) (h5 : pot v 5 ≤ t) (h6 : pot v 6 ≤ t) (h7 : pot v 7 ≤ t) : F v ≤ t :=
  max_le (max_le (max_le (max_le (max_le (max_le (max_le (h0) h1) h2) h3) h4) h5) h6) h7

theorem F_le_all (v : V) (t : ℤ) (h : ∀ i, pot v i ≤ t) : F v ≤ t :=
  F_le v t (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7)

theorem max_ex {v : V} {a b : ℤ} (ha : ∃ i, a = pot v i) (hb : ∃ i, b = pot v i) :
    ∃ i, max a b = pot v i := by
  rcases max_choice a b with h | h <;> rw [h] <;> assumption

theorem exists_F (v : V) : ∃ i, F v = pot v i :=
  max_ex (max_ex (max_ex (max_ex (max_ex (max_ex (max_ex (⟨0, rfl⟩) ⟨1, rfl⟩) ⟨2, rfl⟩) ⟨3, rfl⟩) ⟨4, rfl⟩) ⟨5, rfl⟩) ⟨6, rfl⟩) ⟨7, rfl⟩

/-- A statement about every vertex class follows from the statements about each class. -/
theorem cls (P : Fin 16 → Prop) (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) (h6 : P 6) (h7 : P 7) (h8 : P 8) (h9 : P 9) (h10 : P 10) (h11 : P 11) (h12 : P 12) (h13 : P 13) (h14 : P 14) (h15 : P 15) : ∀ s, P s := by
  intro s
  fin_cases s
  exacts [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]

/-- The change of the potential of facet j along the edge e. -/
def dl (e : Fin 16 × Fin 16 × ℤ × ℤ) (j : Fin 8) : ℤ := Ac j * e.2.2.1 + Bc j * e.2.2.2 + Cc e.2.1 j - Cc e.1 j

theorem E_step : ∀ e ∈ E, ∀ j : Fin 8, dl e j ≤ 1 ∧ -dl e j ≤ 1 := by
  decide +kernel

theorem E_move : ∀ e ∈ E, e.2.2.1 ≠ 0 ∨ e.2.2.2 ≠ 0 ∨ e.1 ≠ e.2.1 := by
  decide +kernel

theorem adj_of_mem (e : Fin 16 × Fin 16 × ℤ × ℤ) (he : e ∈ E) (x y : ℤ) :
    G.Adj (x, y, e.1) (x + e.2.2.1, y + e.2.2.2, e.2.1) := by
  rw [G, SimpleGraph.fromRel_adj]
  refine ⟨?_, Or.inl ⟨e, he, rfl, rfl, rfl, rfl⟩⟩
  intro h
  simp only [Prod.mk.injEq] at h
  rcases E_move e he with h' | h' | h' <;> omega

/-- Along an edge e the potential of facet j changes by dl e j. -/
theorem shift (x y : ℤ) (e : Fin 16 × Fin 16 × ℤ × ℤ) (j : Fin 8) :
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
theorem farkas (x y : ℤ) (s : Fin 16) (a1 b1 a2 b2 a3 b3 i0 : Fin 8) (t1 t2 t3 r l1 l2 l3 l0 : ℤ)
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
adjacent to i, the fields k1, k2, m1, m2, m0, mj of entry i * 8 + j give the facts pot k1 ≤ pot i,
pot k2 ≤ pot i, 7 ≤ pot i and pot i ≤ pot j + 1 with multipliers m1, m2, m0, mj. -/
def fdN (i j f : ℕ) : ℕ := tgetN 174888747313018747212922043024544492694176466639422534235270372883728604673295172102081751939026375640601858465724327747122919141884308631381661709322039733353448345415704339278617081792867235785270229298688522486081601831894307382276005463407759270082118827436903003382651743358755993833468344331722884580738717158816294102157534595379423719351745434601388762266689274654774594727055569592265012442352562352656782203404659485703535440216961162187425858247803586669518892875268006070271823512499715592619540238088972507708419297285222768620209062035790743188643405175647113562517032019053353757109754988520273083291315096155527740091407629248792395905337090355097308758016 6 ((i * 8 + j) * 6 + f)

def fd (i j : Fin 8) (f : ℕ) : ℤ := (fdN i.val j.val f : ℤ)

def fk1 (i j : Fin 8) : Fin 8 := ⟨fdN i.val j.val 0 % 8, Nat.mod_lt _ (by norm_num)⟩

def fk2 (i j : Fin 8) : Fin 8 := ⟨fdN i.val j.val 1 % 8, Nat.mod_lt _ (by norm_num)⟩

def fm1 (i j : Fin 8) : ℤ := fd i j 2

def fm2 (i j : Fin 8) : ℤ := fd i j 3

def fm0 (i j : Fin 8) : ℤ := fd i j 4

def fmj (i j : Fin 8) : ℤ := fd i j 5

/-- The edges of E by position p, in natural numbers: source and target class, dx + 1, dy + 1, and
the potential changes dl + 8 at entry p * 8 + j. -/
def srcv (p : ℕ) : ℕ := tgetN 115791971445714519661311201614588054148727523110761831921185882415803053178880 4 p

def dstv (p : ℕ) : ℕ := tgetN 108039163373322795029107943764910962967870200169647594225448700095477118419745 4 p

def dxv (p : ℕ) : ℕ := tgetN 92512540438729871727923779043022229825 2 p

def dyv (p : ℕ) : ℕ := tgetN 113427455640312821154458202481567814917 2 p

def dlvN (p j : ℕ) : ℕ := tgetN 15098101018079900579421356960464866950579728102684136770348667299573054789291136502920187497053086633400464055511172724222731489612257132562233407797134593683782282843213871415369036648503502468144557411868377859179765471761035802817042659851466893848163310837397973261918812802261981986376561358639193355514250781783396916780435015570721452907692202699049628117134394422924103492482875662405904652162809519854520814670231692060577947697607346489408697009288305300298811272588602766360471619917158770927740392313275119335240795227769771433609739339769934074138703170358419357571406667764306873357500004762507976214391 4 (p * 8 + j)

def dlv (p : ℕ) (j : Fin 8) : ℤ := (dlvN p j.val : ℤ) - 8

theorem dlv_neg (p : ℕ) (j : Fin 8) (h : dlvN p j.val + 1 ≤ 8) : dlv p j ≤ -1 := by
  unfold dlv
  omega

theorem dlv_le (p : ℕ) (j : Fin 8) (c : ℕ) (h : dlvN p j.val + 1 ≤ c + 8) : dlv p j ≤ (c : ℤ) - 1 := by
  unfold dlv
  omega

/-- The next and the previous facet around the growth polygon. -/
def nxt (i : Fin 8) : Fin 8 := ⟨(i.val + 1) % 8, Nat.mod_lt _ (by norm_num)⟩

def prv (i : Fin 8) : Fin 8 := ⟨(i.val + 7) % 8, Nat.mod_lt _ (by norm_num)⟩

/-- The facets i and j are not equal and not adjacent sides of the growth polygon. -/
def nonadj (i j : Fin 8) : Prop := j ≠ i ∧ j ≠ nxt i ∧ j ≠ prv i

instance : DecidableRel nonadj := fun i j => by unfold nonadj; infer_instance

/-- The x and y parts of the far certificate of (i, j) cancel, in natural numbers (Ac = AcN - 16). -/
def farXYN (i j : ℕ) : Bool :=
  (fdN i j 2 * AcN (fdN i j 0 % 8) + fdN i j 3 * AcN (fdN i j 1 % 8) + fdN i j 5 * AcN i + fdN i j 4 * 16 ==
      (fdN i j 2 + fdN i j 3 + fdN i j 4) * AcN i + fdN i j 5 * AcN j) &&
    (fdN i j 2 * BcN (fdN i j 0 % 8) + fdN i j 3 * BcN (fdN i j 1 % 8) + fdN i j 5 * BcN i + fdN i j 4 * 16 ==
      (fdN i j 2 + fdN i j 3 + fdN i j 4) * BcN i + fdN i j 5 * BcN j)

/-- The constants of the far certificate of (i, j) at class s add up to a positive number. -/
def farCN (s i j : ℕ) : Bool :=
  Nat.blt ((fdN i j 2 + fdN i j 3 + fdN i j 4) * CcN s i + fdN i j 5 * (CcN s j + 1))
    (fdN i j 2 * CcN s (fdN i j 0 % 8) + fdN i j 3 * CcN s (fdN i j 1 % 8) + fdN i j 5 * CcN s i +
      fdN i j 4 * 23)

/-- j is i or a neighbor of i around the growth polygon. -/
def nearB (i j : ℕ) : Bool := j == i || j == (i + 1) % 8 || j == (i + 7) % 8

def farOK : Bool := (List.range 8).all fun i => (List.range 8).all fun j => nearB i j || farXYN i j

def farCOK : Bool :=
  (List.range 16).all fun s => (List.range 8).all fun i => (List.range 8).all fun j => nearB i j || farCN s i j

/-- The edge tables agree with E; dl in natural numbers, moved across (Ac = AcN - 16, dx = dxv - 1). -/
def dlOK : Bool :=
  (List.range 64).all fun p =>
    decide ((E.getD p (0, 0, 0, 0)).1.val = srcv p ∧ (E.getD p (0, 0, 0, 0)).2.1.val = dstv p ∧
      (E.getD p (0, 0, 0, 0)).2.2.1 + 1 = (dxv p : ℤ) ∧ (E.getD p (0, 0, 0, 0)).2.2.2 + 1 = (dyv p : ℤ)) &&
    (List.range 8).all fun j =>
      dlvN p j + 1 * AcN j + 16 * dxv p + 1 * BcN j + 16 * dyv p + CcN (srcv p) j ==
        AcN j * dxv p + BcN j * dyv p + 32 + CcN (dstv p) j + 8

/-- The far certificate of (i, j) at class s, in the integers. -/
def farCert (s : Fin 16) (i j : Fin 8) : Prop :=
  0 ≤ fm1 i j ∧ 0 ≤ fm2 i j ∧ 0 ≤ fmj i j ∧ 0 ≤ fm0 i j ∧
    fm1 i j * (Ac (fk1 i j) - Ac i) + fm2 i j * (Ac (fk2 i j) - Ac i) + fmj i j * (Ac i - Ac j) - fm0 i j * Ac i = 0 ∧
    fm1 i j * (Bc (fk1 i j) - Bc i) + fm2 i j * (Bc (fk2 i j) - Bc i) + fmj i j * (Bc i - Bc j) - fm0 i j * Bc i = 0 ∧
    0 < fm1 i j * (Cc s (fk1 i j) - Cc s i - 0) + fm2 i j * (Cc s (fk2 i j) - Cc s i - 0) +
      fmj i j * (Cc s i - Cc s j - 1) + fm0 i j * (7 - Cc s i)

/-- Beyond F = 6, a facet that is not adjacent to a maximal facet i has slack at least 2. -/
theorem far (s : Fin 16) (i j : Fin 8) (hc : farCert s i j) (x y : ℤ)
    (h : F (x, y, s) = pot (x, y, s) i) (hF : 6 < F (x, y, s)) :
    pot (x, y, s) j ≤ pot (x, y, s) i + (-2) := by
  by_contra hc'
  exact farkas x y s (fk1 i j) i (fk2 i j) i i j i 0 0 1 7 (fm1 i j) (fm2 i j) (fmj i j) (fm0 i j) hc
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

/-- Descent rules beyond F = 6, for class s, maximal facet i and the slack classes c1, c2 of the
next and the previous facet: kind 0 names an edge by its position in E; kind 1 is a corner point
within F ≤ 6 (multipliers mu1, mu2, mu0); kinds 2 and 3 are a line of the next or the previous
facet without lattice points (modulus g). -/
def ruleT (s : ℕ) : ℕ :=
  match s with
  | 0 => 10401192663568270608655559001636779019304442313327286684226287025007274000680154076082737869777022849917783748659997257419464231648559298574495163081643512852608276044760373194384834295004088861155413477619787978733807855252949338918888572610038866266384013775223104169051310185996331835440195332121162901491256640548285494683280080246652446610660485680034758339477181454546575965187800927151481064368973420702074556440947319175874949073227665050490243418357383484992184584384568771486200258762820146789419494459271694590088701814089023102348884220080057694626114513476523880169655219286832218605534337610097931742134694873986231312778246485896288071879468977199733584761195855821111080009440382387491608637131553723908152634556896361762948339131815508690538706677460172543234921921659580164995237011741681165557843728045700780684400515604043106551462889549990481038900680636852530285276745640818261007611076673
  | 1 => 10401192665370368150884167740824300858554500035547379211354864364742054107507401331767566095660598158194351896977429120566141616043313865689199732151324670679109080070944649926892073829946365942314901788292920023764709189029531709144673387706016455184333161469629425611123628475290549881575951353147611553761218063386802776114927639737835971377522335155283008898395899835745989152352969151285895899004046031874339205139323030439896999530841111013093650650676425425059727989619385912693083115966968048170992169221488027576915336172417218448782761707144728089690392779037493758520655582300382191485404934377943146265662485111030153243509987319415118090133857895865572380031619684411954995134402231174939679555969063783550826935427733866297680295881244570686725052300851564731184388540605370333092343565545287917301144368858188980208025651990613499330480179838624352876813128980022601019576561226743712489726288704
  | 2 => 10401192666571766512369906900282648751387871850360774229440582591231907512059077751591793018415429318488289699427444352326679894520912196155922041783282244005284404876706245402245226882417772093659458941102611671911931927419150546786459032699269906483033949364764280359739745055666068774855311827604303782909500319856140966652298917252847782906488064741118466641785872258458131707941170490052309697061175406503501007976292612064541824853393685670087190380596228078414047869373268372158780226028202233996861127466437376319712554411427772039020604031420778224239804845051340254380139130119412670183633434708529449131643805496035498507031528593252253584671721551787359287775687910417934620096172161400722238386813587379348157363459406610347851335788851025907813639886226980436851671748485568337713090312525289649615044044881154963304845455526293197030002681341871047743898222314369889671737778220646297365143494721
  | 3 => 10401192670175961596827124378657692460943407062730694650009552978514136419164147777244859370426244433195008447198710869711600170474959617637184432944364824780633071419925034482411144745597520829270878230414033012450938786528850802452641747745130121420748508556641676746149623400424729065489593408555619408426392320194680499150082545694380817753234917008519076714661143405842969381975847248367953962587727666902200480379151667562283388487513024881168858357574571476001367260062612691315648773288364763435415683875870891840624526159811680294501220387994769680476997868281379623719353756252906772259786552832158266428898359633944897245128525684750423888673235038142266857084775191125292989210562853983403194973066685009536128449478640787648579788573848702421015929134786426781877653908187147628644344523272237510329930176287485336593806342296150024091307871857117974957122180264753190589606611594069859110437134401
  | 4 => 10401192672578758319798602697574388215554730924427749319869173723681174534817459850711931586229431027551429077676762568108528696253301683784353759648256882480174250909590825232615195354857026576089815787449401338305770123001918579462416535413082737785399115715931320710423786671708603467207271296593818357094173050087491932180468742655927902721848158235993637813770453124881781627000281717940740138149334328689783471863453469626617250915047567122198107663222687200389512638905647361171077434375777420638130737992705361659079716159180591305667350533449520142894679951009100653501279126545276491463498241671267870267574811245483076445380017093451814739559114849947340063475266092619537484983716228173374521367037294201845500402215887436253400829494142043587635554768752617693945485876791799534538629568247365695290372583396782748237230976802463381773051822969499483675264788854635087654086374195004212099175950656
  | 5 => 10401192673780156681284341857032736108388102739241144337954891950171027939369403644585844582972651117265296775353844064973026115571459079305462368414612498816583960116918674201637208914426257139405418585026330536860007419472402362460643244117525088142320093804232378513941426646019032911123109447328712442213506117307292329199766866762058781590474169244704620319936977411928562348449963629971609860328874534642567171517508274031331846000243559753449175918402580772351535783855590423494892272423647677740468240394211306114756876752182945879506213052861741935602810948702817956359355329568530209998635412511743897024769160484419547553000017105916569575208919359082873862807230628639648262397390149524785201226367650694413996825742687123200125390636068160746976217094927216126994770115145223202026607088197092882906529714388214647466218403989363353238802650758302302363666338013143041886857951002260622027028570177
  | 6 => 10401192677384351765741559335407779786888218183681329392212046629640588153024165530008175246608652940456147198142984866470116830708851005208865540715822348192913007050629438562309501750113911839343518773180525763450024959935617819904746381249760243101454721166409657650583304819787260378998230887637351097958637013946456754421763708744532423823103284545420567575929440009094870198034169264986363099642582730854450794047036212062989900050609511038659555293609337541335046717026021015851973047806605706845479910769910258992985332995503737685716897653607339247020829454706856118215722687680483287825081716722813601671805860251117922358742130172333157930596415782960272112743675210788951520787555060399116495663116683782212411425812350474093420293094064260066686957539631159317509823283430938230278993629086226562223093081584392243692641022529796249103985053066529418368210513331886574166372145236204815371306282304
  | 7 => 10401192678585750127227298494866127679721589998494724410297764856130441557575841949832402169363484100750085000507176149537838086624461643099237509499721203138704667262442550035829313321866718004694871486001891028077289734216946651271683576330087806818933052817929101226190133868656527830977380718059411417649297442458064807033302357160896683660663973560258009172098796679405763978084086834191468613471474881442690069491217925860880789282309134378546028003233673367848272233960452150134820018582310182711513569672399838260260213566527717312543267117783274443972403818034136631867291345619982580083893634730049211786417261819158583484768856316174420706972447030063860426825394686723631245970713995181808826801493925940789145698471401620356348343120151704442256666481462519263257210784758582353546930965689264836047264175951218258324862601283242680677704794298721626695369730454715741082498490184910478132404166721
  | 8 => 10401192682189945211684515973241171389277125210864644830866735243403339368168664103312284289671522013328715381152962435856059341513739884851733516771746755335281269671642407818639399282921406772583357085909192324765556594360104578068407593560141122813624356223890115975117659645046807779819264287469627142707024175554259169107111540566184609754235547989964772135364275870507711726379671618765474582554382182895823360548852130778637119137310010826631603680098648716289137502483987977251311529328845911811641703386203623341949900429333582790258299658980341907467137197469343689884274923034453640858006571505573067587246771098055416898629565085266383047304334889445621920345723550283970084260630977987582220571851093329414362277098317325779036443595749170243664019395404137993658375313925829494334367650729627093078281075150366152977645938052767791004816762467147664462979084670003649136137330442571452906938441793
  | 9 => 10401192684592741934655994292157867143888449072561699500726355988579708580334224048952540737177485809813224378842318314012503910918838823304019568212754559993978177889275613868032623275024572473118432772337528491322197085521277796702630316341661784506738238171245132363512125875130066359726135983958124598150091295956786891612108648344647853537548386075556385264205710222904584507920904240969101182949550445763095906941030155171612013236498236851190705186482491672937340375849041309078425202895339372598711549158350498729535779053408511466792631855658522529031343010865738123336404165803766805595390654739258919887533238234405631554690847671033215955777449995670891426881723895275582098940011156484734270008266948717885202061115927944017727997077515006728431558319288183761261045121513690980671509620100949711652489025365220546649910914091412916261471649059625503523327099896439978428964710690820565316429427520
  | 10 => 10401192685794140296141733451616215036721820887375094518812074215069561984886167842824793657320449078850606218523075603271333066415655565952773883690210922593541652937647013578615537329836759376780814484528497245698583545566984904099519913274760666646921875367101721932277343162852072933127136485548353416263199847413080101309594697792867673906079795962053556147790318396213971416419068331776415183013452548903984657539377499916508616640517373276270397841945000799714949634490809629976275841045972589116315895483917779472568526339062759700535865576514181355996274843020971893671971265387097127813303761124868031652747034791744625174564616465738343235268335236052589308810766982675109532337537392102096759596520262567491055045427142264277383064140345780616676538966892600733066929017351984561004915823068512853037601393339804520797767306102721840851278622191448596233134748440730910624004604791107043168437542977
  | 11 => 10401192689398335380598950929991258715221936331815279573069228894539122198540929728248784397556707722717942499308540612374092045374388144728531349280320025706716934030314227197726929670281457736372135758068131503135340730841703930664819374793504031018576280863189889690042981164283970876420510422127090642156055964506110732728599777751228876268684233935558126253462980182443751243715369378686830300281119429834562382954749393686082800570377911064225459936542249657610365444432656119010862979646243365519967652318332490409120279749548193158578305102000766797718376929763775317631004592491997190335438704334096387904819495810539475762968363730514064119393162343953173987121414525191825418062289458072521163898592564233121819536903528845585820011380921138991614180062500685262376345124179613607208128713575783639747682848554428356989066061096631866746320717620640078657265723587496154467570844708352526659041113920
  | 12 => 10401192690599733742084690089449606608055308146628674591154947121028975603092606148073011320311538883011880301586907946748996278728011090042552977216160162272124929648178854669413399761315663915730284030901170384242647541014742755756908119960905707154832156271093922092640522681646986887099449608514519052389094565059988647414305797068945584414839882379397551702411721100353396248227003178330627529881774356381879131006143239657219753711224583087004865625871118657282496598547635928110859811136418131426166011878362300200807872721627662586065930204145770663705002791016933009354443561120552489984153834751568974441190718142281668462506184039096587829273172508336732224082767677013505757606429109854882510475950973183441987656971724441788401189924292314052881579517361915102201645138763350813382007150120800278927248323892844286024135567432785929875450717755911453675739865038836649269156003207301528130430574657
  | 13 => 10401192694804628007284777147553824232972109498475557154454960913743462519023740991504005463081297550039588300899999256995062303843470163857505102798199414672698277378654055574528488175071394678331442816325421421714105783098863947179967912418851370378348645838683397056724693129762235892650665631492229434020460338823333702168832440926755566631235115145141991491895868013688639541907473151843974903348876257781760020097807306477334552737939580209825420419567675556132879370484719210156160420673387602087843466920841304834054450514006173619940773781936231008263693196961030363862002534832299230258747866612901847787449762892862202222486513016423208496845221880647718664908158240700747016574179663692372152197786183344254844856265020806433357334209864363664691432001523492135471560958162099388148787987490380883923503394090131833011585414182886679319395320843416003860096820712599841058999167437684814005696602177
  | 14 => 10401192695405327188027646727282998179388795405903438218303024609781633333244755016815595485359177607913030974012024901969774140224814684863646401740898907839790447716125659434770205226524713181210697560357314633926681296601577159021298068429130382524498033836815986552093225048042643297367526411679904268342564585460803889604282792255139845441128638466813505988692716184942794767377915620048796676054541921216954247126479485750050955186692977716908132745066273928455476296472826139526405310712519769305750158758824824194797758670459555383041785889274322143637665594044745726072836044969802461144593175351110475583299790143439560669780028889159556971881283200811874404280862013046701505134983758549394551130185727531873051238397166951263158160085312229605767945318234956466438901802342693481807145992009412279017568417655767932681440041827442728949328389526174991354389986057939738142397343257544023744512925761
  | 15 => 10401192697808123910999125046199693965055539035530228254474461062752009061898267004121660577841039430994177989839712738864854476687784128579281100272231153140281187875178034155793229221933303042806339235442108806591010922187213554263707674734959694022521300934030894588773207102462621404409413708891044479170282172938819273083965476754926277244925701404992968620937284631198550219138679346183453953411208092698703963365586781204617169995845073384670301128146185970648257401591896964604646426246515608063504472672043146574712599668200858031428391265688493565572010983143800400869395459642020715542045127432830758435431719212495428475208203055994757713237105989044105449360100796530937769604278792743435374830767313931117138896811453478033100225151465349377547902886993478954185582372871452916204937675103497227158900891080632387969985914792156529347999865242336886817244807301541442411134774816645788328285716416
  | _ => 0

def rd (s : Fin 16) (i : Fin 8) (c1 c2 : Fin 3) (f : ℕ) : ℤ :=
  tget (ruleT s.val) 7 64 (((i.val * 3 + c1.val) * 3 + c2.val) * 6 + f)

def rk (s : Fin 16) (i : Fin 8) (c1 c2 : Fin 3) : ℕ := (rd s i c1 c2 0).toNat

def re (s : Fin 16) (i : Fin 8) (c1 c2 : Fin 3) : ℕ := (rd s i c1 c2 1).toNat

def r1 (s : Fin 16) (i : Fin 8) (c1 c2 : Fin 3) : ℤ := rd s i c1 c2 2

def r2 (s : Fin 16) (i : Fin 8) (c1 c2 : Fin 3) : ℤ := rd s i c1 c2 3

def r0 (s : Fin 16) (i : Fin 8) (c1 c2 : Fin 3) : ℤ := rd s i c1 c2 4

def rg (s : Fin 16) (i : Fin 8) (c1 c2 : Fin 3) : ℤ := rd s i c1 c2 5

def ruleOK (s : Fin 16) (i : Fin 8) (c1 c2 : Fin 3) : Bool :=
  if rk s i c1 c2 = 0 then
    decide (re s i c1 c2 < 64 ∧ srcv (re s i c1 c2) = s.val ∧ dlvN (re s i c1 c2) i.val + 1 ≤ 8 ∧
      dlvN (re s i c1 c2) (nxt i).val + 1 ≤ c1.val + 8 ∧ dlvN (re s i c1 c2) (prv i).val + 1 ≤ c2.val + 8)
  else if rk s i c1 c2 = 1 then
    decide (c1.val ≤ 1 ∧ c2.val ≤ 1 ∧ 0 < r0 s i c1 c2 ∧
      r1 s i c1 c2 * (Ac i - Ac (nxt i)) + r2 s i c1 c2 * (Ac i - Ac (prv i)) = r0 s i c1 c2 * Ac i ∧
      r1 s i c1 c2 * (Bc i - Bc (nxt i)) + r2 s i c1 c2 * (Bc i - Bc (prv i)) = r0 s i c1 c2 * Bc i ∧
      r1 s i c1 c2 * ((c1.val : ℤ) - (Cc s i - Cc s (nxt i))) +
        r2 s i c1 c2 * ((c2.val : ℤ) - (Cc s i - Cc s (prv i))) + r0 s i c1 c2 * Cc s i ≤ r0 s i c1 c2 * 6)
  else if rk s i c1 c2 = 2 then
    decide (c1.val ≤ 1 ∧ rg s i c1 c2 ∣ Ac i - Ac (nxt i) ∧ rg s i c1 c2 ∣ Bc i - Bc (nxt i) ∧
      ¬ rg s i c1 c2 ∣ (c1.val : ℤ) - (Cc s i - Cc s (nxt i)))
  else if rk s i c1 c2 = 3 then
    decide (c2.val ≤ 1 ∧ rg s i c1 c2 ∣ Ac i - Ac (prv i) ∧ rg s i c1 c2 ∣ Bc i - Bc (prv i) ∧
      ¬ rg s i c1 c2 ∣ (c2.val : ℤ) - (Cc s i - Cc s (prv i)))
  else false

/-- All the tables: the far certificates for non-adjacent facets, the edge tables and the descent
rules, the rules 6 classes at a time. The kernel checks these pieces one after another and frees
each one's working memory before the next (separate theorems are checked in parallel). -/
theorem tables_ok : farOK = true ∧ farCOK = true ∧ dlOK = true ∧ (∀ s i c1 c2, ruleOK s i c1 c2 = true) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  have h : ∀ q : ℕ, q < 3 → ∀ s : Fin 16, s.val / 6 = q → ∀ i c1 c2, ruleOK s i c1 c2 = true := by
    intro q hq
    interval_cases q <;> decide +kernel
  exact fun s => h _ (by have := s.isLt; omega) s rfl

/-- The far certificates hold in the integers: the natural-number checks moved across. -/
theorem far_cert (s : Fin 16) (i j : Fin 8) (hij : nonadj i j) : farCert s i j := by
  have hn : nearB i.val j.val = false := by
    obtain ⟨h1, h2, h3⟩ := hij
    have e1 : j.val ≠ i.val := fun h => h1 (Fin.ext h)
    have e2 : j.val ≠ (i.val + 1) % 8 := fun h => h2 (Fin.ext h)
    have e3 : j.val ≠ (i.val + 7) % 8 := fun h => h3 (Fin.ext h)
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

theorem edge_at (p : ℕ) (hp : p < 64) :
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

theorem edge_tab (p : ℕ) (hp : p < 64) :
    (E.getD p (0, 0, 0, 0)).1.val = srcv p ∧ (E.getD p (0, 0, 0, 0)).2.1.val = dstv p ∧
      (E.getD p (0, 0, 0, 0)).2.2.1 + 1 = (dxv p : ℤ) ∧ (E.getD p (0, 0, 0, 0)).2.2.2 + 1 = (dyv p : ℤ) := by
  have h := tables_ok.2.2.1
  unfold dlOK at h
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact (h p hp).1

theorem point_contra (x y : ℤ) (s : Fin 16) (i : Fin 8) (c1 c2 : ℤ) (u1 u2 u0 : ℤ) (hu0 : 0 < u0)
    (ha : u1 * (Ac i - Ac (nxt i)) + u2 * (Ac i - Ac (prv i)) = u0 * Ac i)
    (hb : u1 * (Bc i - Bc (nxt i)) + u2 * (Bc i - Bc (prv i)) = u0 * Bc i)
    (hc : u1 * (c1 - (Cc s i - Cc s (nxt i))) + u2 * (c2 - (Cc s i - Cc s (prv i))) + u0 * Cc s i ≤ u0 * 6)
    (e1 : pot (x, y, s) i - pot (x, y, s) (nxt i) = c1) (e2 : pot (x, y, s) i - pot (x, y, s) (prv i) = c2)
    (hF : 6 < pot (x, y, s) i) : False := by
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

/-- Beyond F = 6 every vertex has a neighbor where F is one less. -/
theorem far_step (s : Fin 16) (i : Fin 8) (x y : ℤ) (h : F (x, y, s) = pot (x, y, s) i)
    (hF : 6 < F (x, y, s)) : ∃ w, G.Adj (x, y, s) w ∧ F w + 1 = F (x, y, s) := by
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
  · -- a corner point within F ≤ 6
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

theorem far_desc (v : V) (hF : 6 < F v) : ∃ w, G.Adj v w ∧ F w + 1 = F v := by
  obtain ⟨x, y, s⟩ := v
  obtain ⟨i, hi⟩ := exists_F (x, y, s)
  exact far_step s i x y hi hF

/-- Three bounds pot a_k ≤ t and one linear fact px x + py y + q ≤ 0 at (x, y, s), with
multipliers whose x and y parts cancel and whose constants add up to a positive number, cannot
hold together. -/
theorem farkas_ub (x y : ℤ) (s : Fin 16) (a1 a2 a3 : Fin 8) (t l1 l2 l3 px py q lq : ℤ)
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

theorem box_c0 : ∀ s : Fin 16, 0 < 6 * (Cc s 0 - 6) + 6 * (Cc s 7 - 6) + 0 * (Cc s 0 - 6) + 24 * 4 := by
  decide +kernel

theorem box_c1 : ∀ s : Fin 16, 0 < 10 * (Cc s 3 - 6) + 6 * (Cc s 5 - 6) + 0 * (Cc s 0 - 6) + 26 * 4 := by
  decide +kernel

theorem box_c2 : ∀ s : Fin 16, 0 < 2 * (Cc s 1 - 6) + 1 * (Cc s 3 - 6) + 0 * (Cc s 0 - 6) + 26 * 2 := by
  decide +kernel

theorem box_c3 : ∀ s : Fin 16, 0 < 2 * (Cc s 5 - 6) + 1 * (Cc s 7 - 6) + 0 * (Cc s 0 - 6) + 26 * 2 := by
  decide +kernel

theorem box_c4 : ∀ s : Fin 16, 0 < 2 * (Cc s 3 - (-1)) + 2 * (Cc s 7 - (-1)) + 0 * (Cc s 0 - (-1)) + 0 * 0 := by
  decide +kernel

/-- Every vertex with F at most 6 lies in the cells |x| ≤ 3, |y| ≤ 1 (one certificate per
direction for all classes). -/
theorem near_box (x y : ℤ) (s : Fin 16) (hF : F (x, y, s) ≤ 6) :
    -3 ≤ x ∧ x ≤ 3 ∧ -1 ≤ y ∧ y ≤ 1 := by
  have u := fun k => (le_F (x, y, s) k).trans hF
  refine ⟨?_, ?_, ?_, ?_⟩ <;> by_contra hc
  · exact farkas_ub x y s 0 7 0 6 6 6 0 1 0 4 24 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, box_c0 s⟩ (u _) (u _) (u _) (by omega)
  · exact farkas_ub x y s 3 5 0 6 10 6 0 (-1) 0 4 26 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, box_c1 s⟩ (u _) (u _) (u _) (by omega)
  · exact farkas_ub x y s 1 3 0 6 2 1 0 0 1 2 26 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, box_c2 s⟩ (u _) (u _) (u _) (by omega)
  · exact farkas_ub x y s 5 7 0 6 2 1 0 0 (-1) 2 26 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, box_c3 s⟩ (u _) (u _) (u _) (by omega)

theorem F_nonneg (v : V) : 0 ≤ F v := by
  obtain ⟨x, y, s⟩ := v
  by_contra hc
  have u := fun k => (le_F (x, y, s) k).trans (show F (x, y, s) ≤ -1 by omega)
  exact farkas_ub x y s 3 7 0 (-1) 2 2 0 0 0 0 0 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, box_c4 s⟩ (u _) (u _) (u _) (by norm_num)

/-- For the cell (a - 3, b - 1) and class s of the box, the position in E of an edge along which
F descends (0 where none is needed). -/
def hint (a b s : ℕ) : ℕ := 27029079891001660856634942355800309596579874357156646552523307068102278837500511101331052835041946599294647124582522897070114621944034832428987066008530214223732179730285527245058593334794854369979320327528057569424412628230751772910138552294928102810031368696901212172384572697898352422384140511605314823062599427103986193295555937209643141527931062224919150003036565310671735519892321652306392747294698117840985793902603560328538994913542577397056068906955851362033262218387984383874612351535887527415860898303941156919102122341942922879098854332851582664704 >>> (6 * ((a * 3 + b) * 16 + s)) % 2 ^ 6

/-- The near box in natural numbers: at the cell (a - 3, b - 1) and class s, potential i plus
14 + 2 a + 10 b, with non-negative coefficients. -/
def fnt (a b s : ℕ) (i : Fin 8) : ℕ :=
  tgetN 1178733600 5 i.val * a + tgetN 571918647300 5 i.val * b + tgetN 2478121409028739751993563548805743959222531287495677981037698391170189181822077529317819382280802055519913067871960772901688693664051073604565674371606090479792056344070341394800273424643480475 5 (s * 8 + i.val)

def FN (a b s : ℕ) : ℕ := max (max (max (max (max (max (max (fnt a b s 0) (fnt a b s 1)) (fnt a b s 2)) (fnt a b s 3)) (fnt a b s 4)) (fnt a b s 5)) (fnt a b s 6)) (fnt a b s 7)

theorem fnt_tab : ∀ s : Fin 16, ∀ i : Fin 8, (tgetN 1178733600 5 i.val : ℤ) = Ac i + 2 ∧
    (tgetN 571918647300 5 i.val : ℤ) = Bc i + 10 ∧
    (tgetN 2478121409028739751993563548805743959222531287495677981037698391170189181822077529317819382280802055519913067871960772901688693664051073604565674371606090479792056344070341394800273424643480475 5 (s.val * 8 + i.val) : ℤ) = Cc s i - Ac i * 3 - Bc i * 1 + 14 := by
  decide +kernel

theorem fnt_eq (a b : ℕ) (s : Fin 16) (i : Fin 8) :
    (fnt a b s.val i : ℤ) = pot ((a : ℤ) - 3, (b : ℤ) - 1, s) i + (14 + 2 * a + 10 * b) := by
  obtain ⟨h1, h2, h3⟩ := fnt_tab s i
  simp only [fnt, pot]
  push_cast
  rw [h1, h2, h3]
  ring

theorem FN_eq (a b : ℕ) (s : Fin 16) :
    (FN a b s.val : ℤ) = F ((a : ℤ) - 3, (b : ℤ) - 1, s) + (14 + 2 * a + 10 * b) := by
  simp only [FN, F, Nat.cast_max, fnt_eq, max_add_add_right]

/-- Every vertex of the box with F at most 6, other than v0, has a neighbor where F is one less:
the edge at position hint (FN of the neighbor + 1 + (2 + 10) 1 = FN + 2 dx' + 10 dy', with
dx' = dx + 1 and dy' = dy + 1). -/
def nearOK : Bool :=
  (List.range 7).all fun a => (List.range 3).all fun b => (List.range 16).all fun s =>
    Nat.blt (20 + 2 * a + 10 * b) (FN a b s) || (a == 3 && b == 1 && s == 1) ||
      (Nat.blt (hint a b s) 64 && srcv (hint a b s) == s && Nat.ble 1 (a + dxv (hint a b s)) &&
        Nat.ble 1 (b + dyv (hint a b s)) &&
        FN (a + dxv (hint a b s) - 1) (b + dyv (hint a b s) - 1) (dstv (hint a b s)) + 1 + 12 ==
          FN a b s + 2 * dxv (hint a b s) + 10 * dyv (hint a b s))

theorem nearOK_eq : nearOK = true := by
  decide +kernel

theorem near_desc (v : V) (hF : F v ≤ 6) (hv : v ≠ v0) : ∃ w, G.Adj v w ∧ F w + 1 = F v := by
  obtain ⟨x, y, s⟩ := v
  obtain ⟨hx1, hx2, hy1, hy2⟩ := near_box x y s hF
  have h := nearOK_eq
  unfold nearOK at h
  simp only [List.all_eq_true, List.mem_range] at h
  have h' := h (x + 3).toNat (by omega) (y + 1).toNat (by omega) s.val s.isLt
  have ex : (((x + 3).toNat : ℕ) : ℤ) - 3 = x := by omega
  have ey : (((y + 1).toNat : ℕ) : ℤ) - 1 = y := by omega
  generalize (x + 3).toNat = a at h' ex
  generalize (y + 1).toNat = b at h' ey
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
    have hs0 : s = 1 := Fin.ext (by rw [h3]; rfl)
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
    have cw1 : (((a + dxv (hint a b s.val) - 1 : ℕ) : ℤ)) - 3 = x + dx := by omega
    have cw2 : (((b + dyv (hint a b s.val) - 1 : ℕ) : ℤ)) - 1 = y + dy := by omega
    rw [cw1, cw2] at fw
    have cf := congrArg (Nat.cast : ℕ → ℤ) hfe
    push_cast at cf
    omega

theorem desc (v : V) (hv : v ≠ v0) : ∃ w, G.Adj v w ∧ F w + 1 = F v := by
  by_cases hF : F v ≤ 6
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
from below, and for n ≥ 4 the other facets lie below by Farkas certificates (`certG_ok`,
`certC_ok`). So each piece is an interval of integers (`piece_eq`), the sphere size is a sum of floor
quotients (`cnt_eq_S`), and shifting n by 70 moves every quotient by an integer (`inner_shift`,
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
def AW (i : ℕ) : ℕ := tgetN 497732371950 5 i

def BW (i : ℕ) : ℕ := tgetN 784727349450 5 i

def CW (s i : ℕ) : ℕ := tgetN (CcT s) 5 i

theorem A_W (i : Fin 8) : Ac i = (AW i.val : ℤ) - 16 := rfl

theorem B_W (i : Fin 8) : Bc i = (BW i.val : ℤ) - 16 := rfl

theorem C_W (s : Fin 16) (i : Fin 8) : Cc s i = (CW s.val i.val : ℤ) - 16 := rfl

def gcV (k : ℕ) : ℕ := ctabN 38550 2 k

def gcN (k : ℕ) : ℤ := (gcV k : ℤ)

def gc (i : Fin 8) : ℤ := gcN i.val

def ApV (k : ℕ) : ℕ := ctabN 2720 2 k

def ApN (k : ℕ) : ℤ := (ApV k : ℤ) - 1

def Ap (i : Fin 8) : ℤ := ApN i.val

def BpV (k : ℕ) : ℕ := ctabN 468836384775 5 k

def BpN (k : ℕ) : ℤ := (BpV k : ℤ) - 10

def Bp (i : Fin 8) : ℤ := BpN i.val

def alV (k : ℕ) : ℕ := ctabN 2720 2 k

def alN (k : ℕ) : ℤ := (alV k : ℤ) - 1

def al (i : Fin 8) : ℤ := alN i.val

def beV (k : ℕ) : ℕ := ctabN 0 1 k

def beN (k : ℕ) : ℤ := (beV k : ℤ)

def be (i : Fin 8) : ℤ := beN i.val

def primK : PLift (∀ i : Fin 8, Ac i = gc i * Ap i ∧ Bc i = gc i * Bp i ∧ 0 < gc i ∧ al i * Ap i + be i * Bp i = 1) :=
  ⟨by decide +kernel⟩

theorem prim : ∀ i : Fin 8, Ac i = gc i * Ap i ∧ Bc i = gc i * Bp i ∧ 0 < gc i ∧ al i * Ap i + be i * Bp i = 1 := primK.down

/-- Potential j changes by Dm i j along the line of facet i, per lattice step. -/
def Dm (i j : Fin 8) : ℤ := Ac j * Bp i - Bc j * Ap i

def ka (i j : Fin 8) : ℤ := Ac j * al i + Bc j * be i

def orientK : PLift (∀ i : Fin 8, 0 < Dm i (i - 1) ∧ Dm i (i + 1) < 0) :=
  ⟨by decide +kernel⟩

theorem orient : ∀ i : Fin 8, 0 < Dm i (i - 1) ∧ Dm i (i + 1) < 0 := orientK.down

/-- The point with parameter u on the line Ap i x + Bp i y = c, in class s. -/
def par (s : Fin 16) (i : Fin 8) (c u : ℤ) : V :=
  (al i * c + Bp i * u, be i * c - Ap i * u, s)

theorem pot_par (s : Fin 16) (i j : Fin 8) (c u : ℤ) :
    pot (par s i c u) j = ka i j * c + Dm i j * u + Cc s j := by
  simp only [pot, par, ka, Dm]
  ring

theorem par_inv (v : V) (i : Fin 8) :
    v = par v.2.2 i (Ap i * v.1 + Bp i * v.2.1) (be i * v.1 - al i * v.2.1) := by
  obtain ⟨x, y, s⟩ := v
  have hb := (prim i).2.2.2
  simp only [par, Prod.mk.injEq, and_true]
  constructor
  · linear_combination (-x) * hb
  · linear_combination (-y) * hb

theorem pot_lev (v : V) (i : Fin 8) : pot v i = gc i * (Ap i * v.1 + Bp i * v.2.1) + Cc v.2.2 i := by
  obtain ⟨h1, h2, -, -⟩ := prim i
  simp only [pot]
  rw [h1, h2]
  ring

theorem par_inj (s : Fin 16) (i : Fin 8) (c : ℤ) : Function.Injective (par s i c) := by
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
theorem F_attained (v : V) : ∃ k : Fin 8, pot v k = F v := by
  by_contra hne
  have h : ∀ k, pot v k ≤ F v - 1 := fun k => by
    have h1 := le_F v k
    have h2 : pot v k ≠ F v := fun e => hne ⟨k, e⟩
    omega
  have := F_le v (F v - 1) (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7)
  omega

/-- The first facet attaining the maximum. -/
noncomputable def fi (v : V) : Fin 8 := Fin.find (fun k => pot v k = F v) (F_attained v)

theorem fi_spec (v : V) : pot v (fi v) = F v ∧ ∀ j, j < fi v → pot v j < F v :=
  ⟨Fin.find_spec (F_attained v), fun j hj =>
    lt_of_le_of_ne (le_F v j) (Fin.find_min (F_attained v) hj)⟩

theorem fi_iff (v : V) (i : Fin 8) : fi v = i ↔ pot v i = F v ∧ ∀ j, j < i → pot v j < F v := by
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
theorem piece_iff (v : V) (i : Fin 8) (n : ℤ) :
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
def prevF (i : ℕ) : ℕ := Nat.mod (Nat.add i 7) 8

def nextF (i : ℕ) : ℕ := Nat.mod (Nat.add i 1) 8

def ehV (k : ℕ) : ℕ := ctabN 254 1 k

def ekV (k : ℕ) : ℕ := ctabN 128 1 k

def fin_prevK : PLift (∀ i : Fin 8, (i - 1).val = prevF i.val ∧ (if i - 1 < i then (1 : ℤ) else 0) = (ehV i.val : ℤ)) :=
  ⟨by decide +kernel⟩

theorem fin_prev : ∀ i : Fin 8, (i - 1).val = prevF i.val ∧ (if i - 1 < i then (1 : ℤ) else 0) = (ehV i.val : ℤ) := fin_prevK.down

def fin_nextK : PLift (∀ i : Fin 8, (i + 1).val = nextF i.val ∧ (if i + 1 < i then (1 : ℤ) else 0) = (ekV i.val : ℤ)) :=
  ⟨by decide +kernel⟩

theorem fin_next : ∀ i : Fin 8, (i + 1).val = nextF i.val ∧ (if i + 1 < i then (1 : ℤ) else 0) = (ekV i.val : ℤ) := fin_nextK.down

/-! The Farkas multipliers (cf1, cf2, cf3, cf0) of the facet pair (i, j): cf1 times
(pot_(i-1) ≤ pot_i - [i-1 < i]) plus cf2 times (pot_(i+1) ≤ pot_i - [i+1 < i]) plus cf3 times
(pot_i ≤ pot_j) plus cf0 times (4 ≤ pot_i) is a contradiction, for every class. -/

def cf1V (k : ℕ) : ℕ := ctabN 277016687199587368318192576606325776490014679887619971329610642930852167680 4 k

def cf2V (k : ℕ) : ℕ := ctabN 64429958943657471972466777070473931600670556574656122689338766965557218560 4 k

def cf3V (k : ℕ) : ℕ := ctabN 90462483445290178447221786019675411114002752517159914032174571311231760128 4 k

def cf0V (k : ℕ) : ℕ := ctabN 3754550127964830452479765261740623939922232124173561308513172498778689536 5 k

def cf1 (i j : Fin 8) : ℤ := (cf1V (j.val + 8 * i.val) : ℤ)

def cf2 (i j : Fin 8) : ℤ := (cf2V (j.val + 8 * i.val) : ℤ)

def cf3 (i j : Fin 8) : ℤ := (cf3V (j.val + 8 * i.val) : ℤ)

def cf0 (i j : Fin 8) : ℤ := (cf0V (j.val + 8 * i.val) : ℤ)

/-- The class-independent part of the certificate of (i, j): nonnegative multipliers whose
combination of the gradients vanishes. -/
def certG (i j : Fin 8) : Prop :=
  let h := i - 1
  let k := i + 1
  0 ≤ cf1 i j ∧ 0 ≤ cf2 i j ∧ 0 ≤ cf3 i j ∧ 0 ≤ cf0 i j ∧
    cf1 i j * (Ac h - Ac i) + cf2 i j * (Ac k - Ac i) + cf3 i j * (Ac i - Ac j) - cf0 i j * Ac i = 0 ∧
    cf1 i j * (Bc h - Bc i) + cf2 i j * (Bc k - Bc i) + cf3 i j * (Bc i - Bc j) - cf0 i j * Bc i = 0

/-- The part of the certificate of (i, j) for class s: the combination of the constants is positive. -/
def certC (s : Fin 16) (i j : Fin 8) : Prop :=
  let h := i - 1
  let k := i + 1
  0 < cf1 i j * (Cc s h - Cc s i + (if h < i then 1 else 0)) +
    cf2 i j * (Cc s k - Cc s i + (if k < i then 1 else 0)) + cf3 i j * (Cc s i - Cc s j) +
    cf0 i j * (4 - Cc s i)

/-- j is i or a neighbour of i around the growth polygon. -/
def nearB (i j : ℕ) : Bool := Nat.beq j i || Nat.beq j (nextF i) || Nat.beq j (prevF i)

/-- certG in natural numbers: Ac = AW - 16, Bc = BW - 16, the negative terms moved across. -/
def certGN (i j : ℕ) : Bool :=
  Nat.beq (Nat.add (Nat.add (Nat.add (Nat.mul (cf1V (Nat.add j (Nat.mul 8 i))) (AW (prevF i))) (Nat.mul (cf2V (Nat.add j (Nat.mul 8 i))) (AW (nextF i)))) (Nat.mul (cf3V (Nat.add j (Nat.mul 8 i))) (AW i))) (Nat.mul (cf0V (Nat.add j (Nat.mul 8 i))) 16))
      (Nat.add (Nat.mul (Nat.add (Nat.add (cf1V (Nat.add j (Nat.mul 8 i))) (cf2V (Nat.add j (Nat.mul 8 i)))) (cf0V (Nat.add j (Nat.mul 8 i)))) (AW i)) (Nat.mul (cf3V (Nat.add j (Nat.mul 8 i))) (AW j))) &&
    Nat.beq (Nat.add (Nat.add (Nat.add (Nat.mul (cf1V (Nat.add j (Nat.mul 8 i))) (BW (prevF i))) (Nat.mul (cf2V (Nat.add j (Nat.mul 8 i))) (BW (nextF i)))) (Nat.mul (cf3V (Nat.add j (Nat.mul 8 i))) (BW i))) (Nat.mul (cf0V (Nat.add j (Nat.mul 8 i))) 16))
      (Nat.add (Nat.mul (Nat.add (Nat.add (cf1V (Nat.add j (Nat.mul 8 i))) (cf2V (Nat.add j (Nat.mul 8 i)))) (cf0V (Nat.add j (Nat.mul 8 i)))) (BW i)) (Nat.mul (cf3V (Nat.add j (Nat.mul 8 i))) (BW j)))

/-- certC in natural numbers: Cc = CW - 16, the negative terms moved across. -/
def certCN (s i j : ℕ) : Bool :=
  Nat.blt (Nat.add (Nat.mul (Nat.add (Nat.add (cf1V (Nat.add j (Nat.mul 8 i))) (cf2V (Nat.add j (Nat.mul 8 i)))) (cf0V (Nat.add j (Nat.mul 8 i)))) (CW s i)) (Nat.mul (cf3V (Nat.add j (Nat.mul 8 i))) (CW s j)))
    (Nat.add (Nat.add (Nat.add (Nat.mul (cf1V (Nat.add j (Nat.mul 8 i))) (Nat.add (CW s (prevF i)) (ehV i))) (Nat.mul (cf2V (Nat.add j (Nat.mul 8 i))) (Nat.add (CW s (nextF i)) (ekV i)))) (Nat.mul (cf3V (Nat.add j (Nat.mul 8 i))) (CW s i))) (Nat.mul (cf0V (Nat.add j (Nat.mul 8 i))) 20))

def certGK : PLift ((allR 8 fun i => allR 8 fun j => nearB i j || certGN i j) = true) :=
  ⟨by decide +kernel⟩

/-- The constant parts of the certificates for class s. -/
noncomputable def certS (s : ℕ) : Bool := allR 8 fun i => allR 8 fun j => nearB i j || certCN s i j

/-! The constant parts, checked by the kernel in pieces of consecutive classes. -/

def certCK0 : PLift (allI 0 16 certS = true) :=
  ⟨by decide +kernel⟩

theorem cert_ok (s : ℕ) (hs : s < 16) : certS s = true := by
  exact allI_get _ _ _ certCK0.down s (by omega) (by omega)

theorem beq_ff (x y : ℕ) (h : x ≠ y) : Nat.beq x y = false := by
  cases hb : Nat.beq x y
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true hb) h

theorem near_false (i j : Fin 8) (e1 : j ≠ i - 1) (e2 : j ≠ i) (e3 : j ≠ i + 1) :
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
theorem certG_ok (i j : Fin 8) (e1 : j ≠ i - 1) (e2 : j ≠ i) (e3 : j ≠ i + 1) : certG i j := by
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
theorem certC_ok (s : Fin 16) (i j : Fin 8) (e1 : j ≠ i - 1) (e2 : j ≠ i) (e3 : j ≠ i + 1) :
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

theorem farkas4 (v : V) (h i k j : Fin 8) (e1 e2 r l1 l2 l3 l0 : ℤ)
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
def lev (s : Fin 16) (i : Fin 8) (n : ℤ) : ℤ := (n - Cc s i) / gc i

theorem lev_mul (s : Fin 16) (i : Fin 8) (n : ℤ) (hd : (n - Cc s i) % gc i = 0) :
    gc i * lev s i n = n - Cc s i :=
  Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hd)

/-- The bound R in Dm i j * u ≤ R that says pot_j ≤ n - [j < i] on the piece (s, i). -/
def Rb (s : Fin 16) (i j : Fin 8) (n : ℤ) : ℤ :=
  n - (if j < i then 1 else 0) - ka i j * lev s i n - Cc s j

def hi (s : Fin 16) (i : Fin 8) (n : ℤ) : ℤ := Rb s i (i - 1) n / Dm i (i - 1)

def lo (s : Fin 16) (i : Fin 8) (n : ℤ) : ℤ := -(Rb s i (i + 1) n / (-Dm i (i + 1)))

theorem pot_le_iff (s : Fin 16) (i j : Fin 8) (n u : ℤ) :
    pot (par s i (lev s i n) u) j ≤ n - (if j < i then 1 else 0) ↔ Dm i j * u ≤ Rb s i j n := by
  rw [pot_par, Rb]
  constructor <;> intro h <;> linarith

theorem le_hi_iff (s : Fin 16) (i : Fin 8) (n u : ℤ) :
    u ≤ hi s i n ↔ Dm i (i - 1) * u ≤ Rb s i (i - 1) n := by
  rw [hi, Int.le_ediv_iff_mul_le (orient i).1, mul_comm]

theorem lo_le_iff (s : Fin 16) (i : Fin 8) (n u : ℤ) :
    lo s i n ≤ u ↔ Dm i (i + 1) * u ≤ Rb s i (i + 1) n := by
  have hd : 0 < -Dm i (i + 1) := by linarith [(orient i).2]
  rw [lo, neg_le, Int.le_ediv_iff_mul_le hd]
  constructor <;> intro h <;> linarith

theorem ka_self (i : Fin 8) : ka i i = gc i := by
  obtain ⟨h1, h2, -, hb⟩ := prim i
  rw [ka, h1, h2]
  linear_combination (gc i) * hb

theorem Dm_self (i : Fin 8) : Dm i i = 0 := by
  obtain ⟨h1, h2, -, -⟩ := prim i
  rw [Dm, h1, h2]
  ring

theorem pot_par_self (s : Fin 16) (i : Fin 8) (n u : ℤ) (hd : (n - Cc s i) % gc i = 0) :
    pot (par s i (lev s i n) u) i = n := by
  rw [pot_par, ka_self, Dm_self, lev_mul s i n hd]
  ring

/-- From n = 4 on, the points of the interval [lo, hi] are the piece. -/
theorem par_piece (s : Fin 16) (i : Fin 8) (n u : ℤ) (hn : 4 ≤ n)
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

/-- The class constants lie in [-9, 9]: a natural-number check. -/
def cbK : PLift ((allR 16 fun s => allR 8 fun i => Nat.ble (CW s i) 25 && Nat.ble 16 (Nat.add (CW s i) 9)) = true) :=
  ⟨by decide +kernel⟩

theorem Cbound (s : Fin 16) (j : Fin 8) : -9 ≤ Cc s j ∧ Cc s j ≤ 9 := by
  have h := (allR_iff _ _).1 ((allR_iff _ _).1 cbK.down s.val s.isLt) j.val j.isLt
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.add_eq] at h
  rw [C_W]
  omega

/-- The box that holds the sphere F = n. -/
noncomputable def Bx (n : ℤ) : Finset V :=
  Finset.Icc (-(1 * n + 9)) (1 * n + 9) ×ˢ
    (Finset.Icc (-(1 * n + 9)) (1 * n + 9) ×ˢ Finset.univ)

/-! Weighted pairs of facets whose gradients add up to a multiple of an axis direction. -/

def box_pairsK : PLift (1 * Ac 3 + 1 * Ac 4 = 4 ∧ 1 * Bc 3 + 1 * Bc 4 = 0 ∧
    1 * Ac 0 + 1 * Ac 7 = (-4) ∧ 1 * Bc 0 + 1 * Bc 7 = 0 ∧
    1 * Ac 5 + 1 * Ac 6 = 0 ∧ 1 * Bc 5 + 1 * Bc 6 = 20 ∧
    1 * Ac 1 + 1 * Ac 2 = 0 ∧ 1 * Bc 1 + 1 * Bc 2 = (-20)) :=
  ⟨by decide +kernel⟩

theorem box_pairs : 1 * Ac 3 + 1 * Ac 4 = 4 ∧ 1 * Bc 3 + 1 * Bc 4 = 0 ∧
    1 * Ac 0 + 1 * Ac 7 = (-4) ∧ 1 * Bc 0 + 1 * Bc 7 = 0 ∧
    1 * Ac 5 + 1 * Ac 6 = 0 ∧ 1 * Bc 5 + 1 * Bc 6 = 20 ∧
    1 * Ac 1 + 1 * Ac 2 = 0 ∧ 1 * Bc 1 + 1 * Bc 2 = (-20) := box_pairsK.down

/-- Each weighted pair of facets bounds one coordinate by F. -/
theorem coord_le (x y : ℤ) (s : Fin 16) :
    4 * x ≤ 2 * F (x, y, s) + 18 ∧
    4 * (-x) ≤ 2 * F (x, y, s) + 18 ∧
    20 * y ≤ 2 * F (x, y, s) + 18 ∧
    20 * (-y) ≤ 2 * F (x, y, s) + 18 := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩ := box_pairs
  have e0 : 1 * pot (x, y, s) 3 + 1 * pot (x, y, s) 4 =
      4 * x + 1 * Cc s 3 + 1 * Cc s 4 := by
    simp only [pot]; linear_combination x * p1 + y * p2
  have q0 := le_F (x, y, s) 3
  have r0 := le_F (x, y, s) 4
  have k0 := Cbound s 3
  have l0 := Cbound s 4
  have e1 : 1 * pot (x, y, s) 0 + 1 * pot (x, y, s) 7 =
      4 * (-x) + 1 * Cc s 0 + 1 * Cc s 7 := by
    simp only [pot]; linear_combination x * p3 + y * p4
  have q1 := le_F (x, y, s) 0
  have r1 := le_F (x, y, s) 7
  have k1 := Cbound s 0
  have l1 := Cbound s 7
  have e2 : 1 * pot (x, y, s) 5 + 1 * pot (x, y, s) 6 =
      20 * y + 1 * Cc s 5 + 1 * Cc s 6 := by
    simp only [pot]; linear_combination x * p5 + y * p6
  have q2 := le_F (x, y, s) 5
  have r2 := le_F (x, y, s) 6
  have k2 := Cbound s 5
  have l2 := Cbound s 6
  have e3 : 1 * pot (x, y, s) 1 + 1 * pot (x, y, s) 2 =
      20 * (-y) + 1 * Cc s 1 + 1 * Cc s 2 := by
    simp only [pot]; linear_combination x * p7 + y * p8
  have q3 := le_F (x, y, s) 1
  have r3 := le_F (x, y, s) 2
  have k3 := Cbound s 1
  have l3 := Cbound s 2
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem mem_Bx (v : V) (n : ℤ) (h : F v ≤ n) : v ∈ Bx n := by
  obtain ⟨x, y, s⟩ := v
  obtain ⟨b1, b2, b3, b4⟩ := coord_le x y s
  have h0 := F_nonneg (x, y, s)
  simp only [Bx, Finset.mem_product, Finset.mem_Icc, Finset.mem_univ, and_true]
  omega

/-- The piece of the sphere F = n with class s and first maximal facet i. -/
noncomputable def PF (s : Fin 16) (i : Fin 8) (n : ℤ) : Finset V :=
  (Bx n).filter (fun v => v.2.2 = s ∧ F v = n ∧ fi v = i)

theorem piece_eq (s : Fin 16) (i : Fin 8) (n : ℤ) (hn : 4 ≤ n) :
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
def inner (s : Fin 16) (i : Fin 8) (n : ℤ) : ℤ :=
  if (n - Cc s i) % gc i = 0 then hi s i n + 1 - lo s i n else 0

theorem card_piece (s : Fin 16) (i : Fin 8) (n : ℤ) (hn : 4 ≤ n) :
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

theorem cnt_eq_sum (n : ℤ) : cnt n = ∑ p : Fin 16 × Fin 8, (PF p.1 p.2 n).card := by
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
def S (n : ℤ) : ℤ := ∑ p : Fin 16 × Fin 8, inner p.1 p.2 n

/-! Shifting n by 70 = gc i * Lq i moves each quotient of a piece length by an integer. -/

def LqV (k : ℕ) : ℕ := ctabN 20013526277006115 7 k

def LqN (k : ℕ) : ℤ := (LqV k : ℤ)

def Lq (i : Fin 8) : ℤ := LqN i.val

def mhV (k : ℕ) : ℕ := ctabN 2886052869 4 k

def mhN (k : ℕ) : ℤ := (mhV k : ℤ) - 5

def mh (i : Fin 8) : ℤ := mhN i.val

def mkV (k : ℕ) : ℕ := ctabN 1355436234 4 k

def mkN (k : ℕ) : ℤ := (mkV k : ℤ) - 5

def mk (i : Fin 8) : ℤ := mkN i.val

def shift_okK : PLift (∀ i : Fin 8, (70 : ℤ) = gc i * Lq i ∧ 70 - ka i (i - 1) * Lq i = Dm i (i - 1) * mh i ∧ 70 - ka i (i + 1) * Lq i = (-Dm i (i + 1)) * mk i) :=
  ⟨by decide +kernel⟩

theorem shift_ok : ∀ i : Fin 8, (70 : ℤ) = gc i * Lq i ∧ 70 - ka i (i - 1) * Lq i = Dm i (i - 1) * mh i ∧ 70 - ka i (i + 1) * Lq i = (-Dm i (i + 1)) * mk i := shift_okK.down

theorem inner_shift (s : Fin 16) (i : Fin 8) (n : ℤ) :
    inner s i (n + 70) = inner s i n + (if (n - Cc s i) % gc i = 0 then mh i + mk i else 0) := by
  obtain ⟨e0, e1, e2⟩ := shift_ok i
  have hg := (prim i).2.2.1
  have hx : n + 70 - Cc s i = (n - Cc s i) + gc i * Lq i := by linear_combination e0
  have hm : (n + 70 - Cc s i) % gc i = (n - Cc s i) % gc i := by
    rw [hx, Int.add_mul_emod_self_left]
  have hl : lev s i (n + 70) = lev s i n + Lq i := by
    rw [lev, lev, hx, Int.add_mul_ediv_left _ _ (ne_of_gt hg)]
  have r1 : Rb s i (i - 1) (n + 70) = Rb s i (i - 1) n + Dm i (i - 1) * mh i := by
    rw [← e1]; simp only [Rb, hl]; ring
  have r2 : Rb s i (i + 1) (n + 70) = Rb s i (i + 1) n + (-Dm i (i + 1)) * mk i := by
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
  ∑ q : Fin 16 × Fin 8, (if (n - Cc q.1 q.2) % gc q.2 = 0 then mh q.2 + mk q.2 else 0)

theorem S_shift (n : ℤ) : S (n + 70) = S n + Gs n := by
  simp only [S, Gs, inner_shift, Finset.sum_add_distrib]

theorem Gs_periodic (x q : ℤ) : Gs (x + 70 * q) = Gs x := by
  simp only [Gs]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  have e : x + 70 * q - Cc r.1 r.2 = (x - Cc r.1 r.2) + gc r.2 * (Lq r.2 * q) := by
    linear_combination q * (shift_ok r.2).1
  rw [e, Int.add_mul_emod_self_left]

/-! ## The period in natural numbers

On the line of facet i a piece length is (uh i c + vh)/dh i + (uk i c + vk)/dk i + 1 at level c. From
the window start, n = 4 + r with r < 70: the level is QQ - 5 + tauN with tauN = (PP + r) / gc i, on
the levels with gc i ∣ PP + r, and the two numerators plus dh i WH, dk i WK are the natural numbers
numH, numK (`piece_facts`, `inner_nat`). -/

def uhPV (k : ℕ) : ℕ := ctabN 24672 2 k

def uhMV (k : ℕ) : ℕ := ctabN 34 1 k

def ukPV (k : ℕ) : ℕ := ctabN 2313 2 k

def ukMV (k : ℕ) : ℕ := ctabN 68 1 k

def dhV (k : ℕ) : ℕ := ctabN 262475600332 5 k

def dkV (k : ℕ) : ℕ := ctabN 428028082823 5 k

def mhkV (k : ℕ) : ℕ := ctabN 11098773 3 k

def uh (i : Fin 8) : ℤ := (uhPV i.val : ℤ) - uhMV i.val

def uk (i : Fin 8) : ℤ := (ukPV i.val : ℤ) - ukMV i.val

def dh (i : Fin 8) : ℤ := dhV i.val

def dk (i : Fin 8) : ℤ := dkV i.val

def tab_facetK : PLift (∀ i : Fin 8, uh i = gc i - ka i (i - 1) ∧ dh i = Dm i (i - 1) ∧ uk i = gc i - ka i (i + 1) ∧ dk i = -Dm i (i + 1) ∧ (mhkV i.val : ℤ) = mh i + mk i) :=
  ⟨by decide +kernel⟩

theorem tab_facet : ∀ i : Fin 8, uh i = gc i - ka i (i - 1) ∧ dh i = Dm i (i - 1) ∧ uk i = gc i - ka i (i + 1) ∧ dk i = -Dm i (i + 1) ∧ (mhkV i.val : ℤ) = mh i + mk i := tab_facetK.down

def PP (s i : ℕ) : ℕ := ctabN 203372240277984809876451846974078517265 1 (Nat.add i (Nat.mul 8 s))

def QQ (s i : ℕ) : ℕ := ctabN 731283223281238591972793263604032662552355278606299182263860121846199636322476502790305209768664611894666913794823373912378567814669784793222511254105529849842538456028525446774251048790106374 5 (Nat.add i (Nat.mul 8 s))

def AH (s i : ℕ) : ℕ := ctabN 646349561368186977376252921037432298670553270221493710749520606175959790047682440254192710521114488334178268215194746672246841885261037391616095053455561776316964455806357993014815284915082561 5 (Nat.add i (Nat.mul 8 s))

def AK (s i : ℕ) : ℕ := ctabN 728776681633191163395220707089465656722775196881907127832448209128675891546598090596135869624634865040753467783439307130989763259269281102459977058393992459294414937705901502485675495676489921 5 (Nat.add i (Nat.mul 8 s))

def WH (s i : ℕ) : ℕ := ctabN 5925807769921861526554573556760217008067158156191533189087561429739075905008122688584795430856424367914971593642032 3 (Nat.add i (Nat.mul 8 s))

def WK (s i : ℕ) : ℕ := ctabN 3166962890784556753202111708522604166864606569478599424206208084049876553329049898798277829032861652190486670606720 3 (Nat.add i (Nat.mul 8 s))

/-- The constants of every piece at the window start, a natural-number check. -/
noncomputable def pieceOK : Bool :=
  allR 16 fun s => allR 8 fun i =>
    Nat.blt (PP s i) (gcV i) &&
    Nat.beq (Nat.add 20 (Nat.mul (gcV i) 5)) (Nat.add (Nat.add (Nat.mul (gcV i) (QQ s i)) (PP s i)) (CW s i)) &&
    Nat.beq (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (AH s i) (Nat.mul (uhMV i) (QQ s i))) (Nat.mul (uhPV i) 5)) (CW s (prevF i))) (ehV i)) (Nat.mul (uhMV i) (LqV i)))
      (Nat.add (Nat.add (Nat.add (Nat.mul (uhPV i) (QQ s i)) (Nat.mul (uhMV i) 5)) (CW s i)) (Nat.mul (dhV i) (WH s i))) &&
    Nat.beq (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (AK s i) (Nat.mul (ukMV i) (QQ s i))) (Nat.mul (ukPV i) 5)) (CW s (nextF i))) (ekV i)) (Nat.mul (ukMV i) (LqV i)))
      (Nat.add (Nat.add (Nat.add (Nat.mul (ukPV i) (QQ s i)) (Nat.mul (ukMV i) 5)) (CW s i)) (Nat.mul (dkV i) (WK s i)))

def pieceOK_eqK : PLift (pieceOK = true) :=
  ⟨by decide +kernel⟩

theorem pieceOK_eq : pieceOK = true := pieceOK_eqK.down

theorem piece_facts (s : Fin 16) (i : Fin 8) :
    PP s.val i.val < gcV i.val ∧
    (4 : ℤ) - Cc s i = gc i * ((QQ s.val i.val : ℤ) - 5) + PP s.val i.val ∧
    (AH s.val i.val : ℤ) = uh i * ((QQ s.val i.val : ℤ) - 5) +
      (Cc s i - Cc s (i - 1) - (if i - 1 < i then 1 else 0)) + dh i * WH s.val i.val -
      (uhMV i.val : ℤ) * LqV i.val ∧
    (AK s.val i.val : ℤ) = uk i * ((QQ s.val i.val : ℤ) - 5) +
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

theorem div_nat (s : Fin 16) (i : Fin 8) (r : ℕ) :
    ((4 : ℤ) + r - Cc s i) % gc i = 0 ↔ divN s.val i.val r = true := by
  obtain ⟨-, hQ, -, -⟩ := piece_facts s i
  rw [show (4 : ℤ) + r - Cc s i = ((PP s.val i.val + r : ℕ) : ℤ) + gc i * ((QQ s.val i.val : ℤ) - 5) by
    push_cast; linear_combination hQ, Int.add_mul_emod_self_left]
  simp only [divN, Nat.beq_eq, Nat.add_eq, nmod]
  rw [show gc i = ((gcV i.val : ℕ) : ℤ) from rfl, ← Int.natCast_emod, Nat.cast_eq_zero]

theorem inner_nat (s : Fin 16) (i : Fin 8) (r : ℕ) (hr : r < 70) :
    inner s i ((4 : ℤ) + r) = innerZ s.val i.val r := by
  obtain ⟨hP, hQ, hAh, hAk⟩ := piece_facts s i
  obtain ⟨f1, f2, f3, f4, -⟩ := tab_facet i
  obtain ⟨o1, o2⟩ := orient i
  have hL : (70 : ℤ) = gc i * Lq i := (shift_ok i).1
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
      have h2 : 70 = gcV i.val * LqV i.val := by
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
    have hl : lev s i ((4 : ℤ) + r) = ((QQ s.val i.val : ℤ) - 5) + tauN s.val i.val r := by
      rw [lev, show (4 : ℤ) + r - Cc s i = gc i * (((QQ s.val i.val : ℤ) - 5) + tauN s.val i.val r) by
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

def dtabV (k : ℕ) : ℕ := ctabN 2511128030736286507324519597070855058955421756680347319912716038471959179603601790518176082549923104085603032421865806372076708811911628056768221127537911429443979456289284769492775668433184 9 k

def tblV (k : ℕ) : ℕ := ctabN 2511059778659307865648918560989552060112028749642194011869539839835551481062087915557470598877203939130970685534395587375952533312055282929857757538974506200614636155085098809357523521638404 9 k

def initV (k : ℕ) : ℕ := ctabN 1 1 k

/-- The step of the closed form at residue t mod 70. -/
def dv (t : ℕ) : ℕ := dtabV (t % 70)

/-- The sequence in closed form: b(n + 70) = b(n) + dv (n - 1) for n ≥ 1. -/
def b (n : ℕ) : ℕ :=
  if n < 1 then initV n else dv (n - 1) * ((n - 1) / 70) + tblV ((n - 1) % 70)

theorem b_step (n : ℕ) (hn : 1 ≤ n) : b (n + 70) = b n + dv (n - 1) := by
  rw [b, b, if_neg (show ¬ (n + 70 < 1) by omega), if_neg (show ¬ (n < 1) by omega),
    show n + 70 - 1 = n - 1 + 70 by omega, dv, dv, Nat.add_mod_right,
    Nat.add_div_right _ (by norm_num : 0 < 70)]
  ring

theorem b_shift (n : ℕ) (hn : 1 ≤ n) : b (n + 70) = b n + 1 * dv (n - 1) := by
  rw [b, b, if_neg (show ¬ (n + 70 < 1) by omega), if_neg (show ¬ (n < 1) by omega),
    show n + 70 - 1 = n - 1 + 70 * 1 by omega, dv, dv, Nat.add_mul_mod_self_left,
    Nat.add_mul_div_left _ _ (by norm_num : 0 < 70)]
  ring

/-- b on the residue class of 1 + j mod 70. -/
theorem b_res (k j : ℕ) (hj : j < 70) : b (70 * k + (1 + j)) = dv j * k + tblV j := by
  rw [b, if_neg (show ¬ (70 * k + (1 + j) < 1) by omega),
    show 70 * k + (1 + j) - 1 = j + 70 * k by omega, dv, dv, Nat.add_mul_mod_self_left,
    Nat.add_mul_div_left _ _ (by norm_num : 0 < 70), Nat.mod_eq_of_lt hj, Nat.div_eq_of_lt hj]
  ring

/-- The window at n = 4 + r: every piece length is nonnegative, the closed form agrees with b, and
the growth over 70 terms agrees with the steps. -/
noncomputable def periodR (r : ℕ) : Bool :=
  (allR 16 fun s => allR 8 fun i => !divN s i r || Nat.ble (wN s i) (lenN s i r)) &&
    Nat.beq (sumR 16 fun s => sumR 8 fun i => cond (divN s i r) (Nat.sub (lenN s i r) (wN s i)) 0)
      (b (Nat.add 4 r)) &&
    Nat.beq (sumR 16 fun s => sumR 8 fun i => cond (divN s i r) (mhkV i) 0)
      (Nat.mul 1 (dv (Nat.add 3 r)))

/-! The window n = 4, ..., 73, checked by the kernel in pieces of consecutive levels. -/

def periodK0 : PLift (allI 0 11 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK1 : PLift (allI 11 11 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK2 : PLift (allI 22 11 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK3 : PLift (allI 33 11 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK4 : PLift (allI 44 11 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK5 : PLift (allI 55 11 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK6 : PLift (allI 66 4 periodR = true) :=
  ⟨by decide +kernel⟩

theorem period_facts (r : ℕ) (hr : r < 70) :
    (∀ s, s < 16 → ∀ i, i < 8 → divN s i r = true → wN s i ≤ lenN s i r) ∧
    (sumR 16 fun s => sumR 8 fun i => cond (divN s i r) (lenN s i r - wN s i) 0) = b (4 + r) ∧
    (sumR 16 fun s => sumR 8 fun i => cond (divN s i r) (mhkV i) 0) = 1 * dv (3 + r) := by
  have h : periodR r = true := by
    rcases (show r < 11 ∨ (11 ≤ r ∧ r < 22) ∨ (22 ≤ r ∧ r < 33) ∨ (33 ≤ r ∧ r < 44) ∨ (44 ≤ r ∧ r < 55) ∨ (55 ≤ r ∧ r < 66) ∨ 66 ≤ r by omega) with h | h | h | h | h | h | h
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

theorem innerZ_eq (s i r : ℕ) (hs : s < 16) (hi : i < 8) (hr : r < 70) :
    innerZ s i r = ((cond (divN s i r) (lenN s i r - wN s i) 0 : ℕ) : ℤ) := by
  rw [innerZ]
  cases hd : divN s i r
  · simp
  · rw [if_pos rfl, cond_true, Nat.cast_sub ((period_facts r hr).1 s hs i hi hd)]

theorem sumR2 (f : ℕ → ℕ → ℕ) :
    ((sumR 16 fun s => sumR 8 fun i => f s i : ℕ) : ℤ) = ∑ q : Fin 16 × Fin 8, (f q.1.val q.2.val : ℤ) := by
  rw [Fintype.sum_prod_type, sumR_eq, Nat.cast_sum,
    ← Fin.sum_univ_eq_sum_range (fun s => ((sumR 8 fun i => f s i : ℕ) : ℤ)) 16]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [sumR_eq, Nat.cast_sum, ← Fin.sum_univ_eq_sum_range (fun i => (f s.val i : ℤ)) 8]

theorem S_window (r : ℕ) (hr : r < 70) : S ((4 : ℤ) + r) = b (4 + r) := by
  have h := congrArg (Nat.cast : ℕ → ℤ) (period_facts r hr).2.1
  rw [sumR2] at h
  rw [← h, S]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  rw [inner_nat q.1 q.2 r hr, innerZ_eq _ _ _ q.1.isLt q.2.isLt hr]

theorem Gs_window (r : ℕ) (hr : r < 70) : Gs ((4 : ℤ) + r) = ((1 * dv (3 + r) : ℕ) : ℤ) := by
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
theorem inner_nonneg (s : Fin 16) (i : Fin 8) (n : ℤ) (hn : 4 ≤ n) : 0 ≤ inner s i n := by
  obtain ⟨t, rfl⟩ : ∃ t : ℕ, n = 4 + t := ⟨(n - 4).toNat, by omega⟩
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    by_cases ht : t < 70
    · rw [inner_nat s i t ht, innerZ_eq _ _ _ s.isLt i.isLt ht]
      exact Nat.cast_nonneg _
    · have := ih (t - 70) (by omega) (by omega)
      have e : (4 : ℤ) + t = (4 + (t - 70 : ℕ)) + 70 := by
        push_cast [Nat.cast_sub (by omega : 70 ≤ t)]; ring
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

/-- The growth of b over 70 terms is that of S, from the window by periodicity. -/
theorem grow (n : ℕ) (hn : 4 ≤ n) : (1 : ℤ) * (dv (n - 1) : ℤ) = Gs n := by
  have hr : (n - 4) % 70 < 70 := Nat.mod_lt _ (by norm_num)
  have e1 : (n : ℤ) = ((4 : ℤ) + (((n - 4) % 70 : ℕ) : ℤ)) + 70 * (((n - 4) / 70 : ℕ) : ℤ) := by
    omega
  have e2 : dv (n - 1) = dv (3 + (n - 4) % 70) := by
    simp only [dv]
    congr 1
    omega
  rw [e1, Gs_periodic, Gs_window _ hr, e2]
  push_cast
  ring

theorem S_eq_b (n : ℕ) (hn : 4 ≤ n) : S n = b n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n < 74
    · obtain ⟨r, rfl⟩ : ∃ r, n = 4 + r := ⟨n - 4, by omega⟩
      push_cast
      exact S_window r (by omega)
    · have h1 := ih (n - 70) (by omega) (by omega)
      have h2 := S_shift ((n - 70 : ℕ) : ℤ)
      have h3 := b_shift (n - 70) (by omega)
      have h4 := grow (n - 70) (by omega)
      rw [show n - 70 + 70 = n by omega] at h3
      rw [show ((n - 70 : ℕ) : ℤ) + 70 = n by omega] at h2
      rw [h2, h1, h3]
      push_cast
      linarith

/-! ## The small spheres

The points with F ≤ 3 lie in the box -6 ≤ x ≤ 6, -1 ≤ y ≤ 1 (`small_box`). In natural-number
coordinates a = x + 6, b = y + 1 every potential is PtN - NtN (`pot_box`), so F is their largest
difference FN (`F_FN`), and the kernel counts the box points on each level (`smallOK`). -/

theorem small_box (x y : ℤ) (s : Fin 16) (h : F (x, y, s) ≤ 3) :
    -6 ≤ x ∧ x ≤ 6 ∧ -1 ≤ y ∧ y ≤ 1 := by
  obtain ⟨b1, b2, b3, b4⟩ := coord_le x y s
  omega

/-- Potential i at the box point ((a : ℤ) - 6, (b : ℤ) - 1, s) is PtN i a b s - NtN i a b. -/
def PtN (i a b s : ℕ) : ℕ := Nat.add (Nat.add (Nat.add (Nat.mul (AW i) a) 112) (Nat.mul (BW i) b)) (CW s i)

def NtN (i a b : ℕ) : ℕ := Nat.add (Nat.add (Nat.add (Nat.mul (AW i) 6) (BW i)) 16) (Nat.add (Nat.mul 16 a) (Nat.mul 16 b))

theorem pot_box (a b : ℕ) (s : Fin 16) (i : Fin 8) :
    pot ((a : ℤ) - 6, (b : ℤ) - 1, s) i = (PtN i.val a b s.val : ℤ) - NtN i.val a b := by
  simp only [pot, PtN, NtN, A_W, B_W, C_W, Nat.add_eq, Nat.mul_eq]
  push_cast
  ring

/-- F at the box point (a, b, s), in natural numbers. -/
noncomputable def FN (a b s : ℕ) : ℕ := maxR 8 fun i => Nat.sub (PtN i a b s) (NtN i a b)

theorem F_FN (a b : ℕ) (s : Fin 16) : F ((a : ℤ) - 6, (b : ℤ) - 1, s) = (FN a b s.val : ℤ) := by
  have h0 := F_nonneg ((a : ℤ) - 6, (b : ℤ) - 1, s)
  simp only [FN, Nat.sub_eq]
  apply le_antisymm
  · obtain ⟨k, hk⟩ := F_attained ((a : ℤ) - 6, (b : ℤ) - 1, s)
    have h1 := pot_box a b s k
    have h2 := le_maxR 8 (fun i => PtN i a b s.val - NtN i a b) k.val k.isLt
    omega
  · have h3 : (maxR 8 fun i => PtN i a b s.val - NtN i a b) ≤
        (F ((a : ℤ) - 6, (b : ℤ) - 1, s)).toNat := by
      apply maxR_le
      intro k hk
      have h1 : pot ((a : ℤ) - 6, (b : ℤ) - 1, s) ⟨k, hk⟩ = (PtN k a b s.val : ℤ) - NtN k a b :=
        pot_box a b s ⟨k, hk⟩
      have h2 := le_F ((a : ℤ) - 6, (b : ℤ) - 1, s) ⟨k, hk⟩
      omega
    omega

/-- The number of box points with FN = f. -/
noncomputable def cntB (f : ℕ) : ℕ :=
  sumR 13 fun a => sumR 3 fun b => sumR 16 fun s => cond (Nat.beq (FN a b s) f) 1 0

/-- The small sphere f agrees with b. -/
noncomputable def smallR (f : ℕ) : Bool := Nat.beq (cntB f) (b f)

/-! The small spheres 0 .. 3, checked by the kernel in pieces of consecutive levels. -/

def smallK0 : PLift (allI 0 4 smallR = true) :=
  ⟨by decide +kernel⟩

theorem small_eq (n : ℕ) (h1 : 0 ≤ n) (h2 : n < 4) : cntB n = b n := by
  have h : smallR n = true := by
    exact allI_get _ _ _ smallK0.down n (by omega) (by omega)
  simpa only [smallR, Nat.beq_eq] using h

/-- The box points by natural-number coordinates. -/
def ib (q : ℕ × ℕ × Fin 16) : V := ((q.1 : ℤ) - 6, (q.2.1 : ℤ) - 1, q.2.2)

theorem ib_inj : Function.Injective ib := by
  rintro ⟨a, b, s⟩ ⟨a', b', s'⟩ h
  simp only [ib, Prod.mk.injEq] at h
  obtain ⟨h1, h2, rfl⟩ := h
  have e1 : a = a' := by omega
  have e2 : b = b' := by omega
  rw [e1, e2]

theorem cnt_small (f : ℕ) (hf : f ≤ 3) : cnt f = cntB f := by
  have hs : {v : V | F v = (f : ℤ)} = ↑(((Finset.range 13 ×ˢ (Finset.range 3 ×ˢ Finset.univ)).filter
      (fun q : ℕ × ℕ × Fin 16 => FN q.1 q.2.1 q.2.2.val = f)).image ib) := by
    ext ⟨x, y, s⟩
    simp only [Set.mem_ofPred_eq, Finset.coe_image, Finset.coe_filter, Set.mem_image, Finset.mem_product,
      Finset.mem_range, Finset.mem_univ, and_true, Prod.exists]
    constructor
    · intro h
      obtain ⟨hx1, hx2, hy1, hy2⟩ := small_box x y s (by omega)
      refine ⟨(x + 6).toNat, (y + 1).toNat, s, ⟨⟨by omega, by omega⟩, ?_⟩, ?_⟩
      · have e := F_FN (x + 6).toNat (y + 1).toNat s
        rw [show (((x + 6).toNat : ℕ) : ℤ) - 6 = x by omega,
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
  rw [sumR_eq, ← Fin.sum_univ_eq_sum_range (fun s => cond (Nat.beq (FN a b s) f) 1 0) 16]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  dsimp only
  cases h : Nat.beq (FN a b s.val) f
  · rw [if_neg (Nat.ne_of_beq_eq_false h)]
    rfl
  · rw [if_pos (Nat.eq_of_beq_eq_true h)]
    rfl

/-! ## The coordination sequence

`a n` counts the level set F = n (`a_eq_cnt`, from `dist_eq`). The terms below 4 are counted in the
box, those from 4 on are S(n), and both agree with the closed form b (`a_eq_b`). The step from n to
n + 70, the closed form per residue (`a_closed`), the controls, the recurrence and the g.f. follow,
their base cases checked by the kernel on b. -/

/-- The sphere of radius n in the graph is the level set F = n. -/
theorem a_eq_cnt (n : ℕ) : a n = cnt n := by
  rw [a, cnt]
  congr 1
  ext v
  simp only [Set.mem_ofPred_eq, dist_eq]
  have := F_nonneg v
  omega

theorem a_eq_S (n : ℕ) (hn : 4 ≤ n) : (a n : ℤ) = S n := by
  rw [a_eq_cnt]
  exact cnt_eq_S n (by exact_mod_cast hn)

/-- The coordination sequence in closed form. -/
theorem a_eq_b (n : ℕ) : a n = b n := by
  rcases (show n < 4 ∨ 4 ≤ n by omega) with h | h
  · rw [a_eq_cnt, cnt_small _ (by omega)]
    exact small_eq n (by omega) h
  · have h1 := a_eq_S n h
    rw [S_eq_b n h] at h1
    exact_mod_cast h1

def dconst_baseK : PLift (∀ r : ℕ, r < 70 → dtabV r = 288) :=
  ⟨by decide +kernel⟩

theorem dconst_base : ∀ r : ℕ, r < 70 → dtabV r = 288 := dconst_baseK.down

theorem dv_const : ∀ t : ℕ, dv t = 288 := by
  intro t
  rw [dv]
  exact dconst_base _ (Nat.mod_lt _ (by norm_num))

/-- The step a(n + 70) = a(n) + 288 for n ≥ 1. -/
theorem a_step (n : ℕ) (hn : 1 ≤ n) : a (n + 70) = a n + 288 := by
  rw [a_eq_b, a_eq_b, b_step n hn, dv_const]

/-! The steps and the values on one period, by the kernel in pieces of 8 residues, and the closed form
per residue on each piece. -/

def closedK0 : PLift (dv 0 = 288 ∧ tblV 0 = 4 ∧ dv 1 = 288 ∧ tblV 1 = 8 ∧ dv 2 = 288 ∧ tblV 2 = 13 ∧ dv 3 = 288 ∧ tblV 3 = 16 ∧ dv 4 = 288 ∧ tblV 4 = 21 ∧ dv 5 = 288 ∧ tblV 5 = 26 ∧ dv 6 = 288 ∧ tblV 6 = 29 ∧ dv 7 = 288 ∧ tblV 7 = 33) :=
  ⟨by decide +kernel⟩

def closedK1 : PLift (dv 8 = 288 ∧ tblV 8 = 37 ∧ dv 9 = 288 ∧ tblV 9 = 41 ∧ dv 10 = 288 ∧ tblV 10 = 44 ∧ dv 11 = 288 ∧ tblV 11 = 48 ∧ dv 12 = 288 ∧ tblV 12 = 53 ∧ dv 13 = 288 ∧ tblV 13 = 57 ∧ dv 14 = 288 ∧ tblV 14 = 62 ∧ dv 15 = 288 ∧ tblV 15 = 67) :=
  ⟨by decide +kernel⟩

def closedK2 : PLift (dv 16 = 288 ∧ tblV 16 = 71 ∧ dv 17 = 288 ∧ tblV 17 = 75 ∧ dv 18 = 288 ∧ tblV 18 = 79 ∧ dv 19 = 288 ∧ tblV 19 = 83 ∧ dv 20 = 288 ∧ tblV 20 = 86 ∧ dv 21 = 288 ∧ tblV 21 = 89 ∧ dv 22 = 288 ∧ tblV 22 = 94 ∧ dv 23 = 288 ∧ tblV 23 = 98) :=
  ⟨by decide +kernel⟩

def closedK3 : PLift (dv 24 = 288 ∧ tblV 24 = 102 ∧ dv 25 = 288 ∧ tblV 25 = 107 ∧ dv 26 = 288 ∧ tblV 26 = 111 ∧ dv 27 = 288 ∧ tblV 27 = 116 ∧ dv 28 = 288 ∧ tblV 28 = 120 ∧ dv 29 = 288 ∧ tblV 29 = 124 ∧ dv 30 = 288 ∧ tblV 30 = 128 ∧ dv 31 = 288 ∧ tblV 31 = 131) :=
  ⟨by decide +kernel⟩

def closedK4 : PLift (dv 32 = 288 ∧ tblV 32 = 136 ∧ dv 33 = 288 ∧ tblV 33 = 140 ∧ dv 34 = 288 ∧ tblV 34 = 144 ∧ dv 35 = 288 ∧ tblV 35 = 148 ∧ dv 36 = 288 ∧ tblV 36 = 152 ∧ dv 37 = 288 ∧ tblV 37 = 157 ∧ dv 38 = 288 ∧ tblV 38 = 160 ∧ dv 39 = 288 ∧ tblV 39 = 164) :=
  ⟨by decide +kernel⟩

def closedK5 : PLift (dv 40 = 288 ∧ tblV 40 = 168 ∧ dv 41 = 288 ∧ tblV 41 = 172 ∧ dv 42 = 288 ∧ tblV 42 = 177 ∧ dv 43 = 288 ∧ tblV 43 = 181 ∧ dv 44 = 288 ∧ tblV 44 = 186 ∧ dv 45 = 288 ∧ tblV 45 = 190 ∧ dv 46 = 288 ∧ tblV 46 = 194 ∧ dv 47 = 288 ∧ tblV 47 = 199) :=
  ⟨by decide +kernel⟩

def closedK6 : PLift (dv 48 = 288 ∧ tblV 48 = 202 ∧ dv 49 = 288 ∧ tblV 49 = 205 ∧ dv 50 = 288 ∧ tblV 50 = 209 ∧ dv 51 = 288 ∧ tblV 51 = 213 ∧ dv 52 = 288 ∧ tblV 52 = 217 ∧ dv 53 = 288 ∧ tblV 53 = 221 ∧ dv 54 = 288 ∧ tblV 54 = 226 ∧ dv 55 = 288 ∧ tblV 55 = 231) :=
  ⟨by decide +kernel⟩

def closedK7 : PLift (dv 56 = 288 ∧ tblV 56 = 235 ∧ dv 57 = 288 ∧ tblV 57 = 240 ∧ dv 58 = 288 ∧ tblV 58 = 244 ∧ dv 59 = 288 ∧ tblV 59 = 247 ∧ dv 60 = 288 ∧ tblV 60 = 251 ∧ dv 61 = 288 ∧ tblV 61 = 255 ∧ dv 62 = 288 ∧ tblV 62 = 259 ∧ dv 63 = 288 ∧ tblV 63 = 262) :=
  ⟨by decide +kernel⟩

def closedK8 : PLift (dv 64 = 288 ∧ tblV 64 = 267 ∧ dv 65 = 288 ∧ tblV 65 = 272 ∧ dv 66 = 288 ∧ tblV 66 = 275 ∧ dv 67 = 288 ∧ tblV 67 = 280 ∧ dv 68 = 288 ∧ tblV 68 = 284 ∧ dv 69 = 288 ∧ tblV 69 = 288) :=
  ⟨by decide +kernel⟩

theorem a_closed0 (k : ℕ) :
    a (70 * k + 1) = 288 * k + 4 ∧
    a (70 * k + 2) = 288 * k + 8 ∧
    a (70 * k + 3) = 288 * k + 13 ∧
    a (70 * k + 4) = 288 * k + 16 ∧
    a (70 * k + 5) = 288 * k + 21 ∧
    a (70 * k + 6) = 288 * k + 26 ∧
    a (70 * k + 7) = 288 * k + 29 ∧
    a (70 * k + 8) = 288 * k + 33 := by
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15⟩ := closedK0.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 70 * k + 1 = 70 * k + (1 + 0) from rfl, b_res k 0 (by decide), c0, c1]
  · rw [show 70 * k + 2 = 70 * k + (1 + 1) from rfl, b_res k 1 (by decide), c2, c3]
  · rw [show 70 * k + 3 = 70 * k + (1 + 2) from rfl, b_res k 2 (by decide), c4, c5]
  · rw [show 70 * k + 4 = 70 * k + (1 + 3) from rfl, b_res k 3 (by decide), c6, c7]
  · rw [show 70 * k + 5 = 70 * k + (1 + 4) from rfl, b_res k 4 (by decide), c8, c9]
  · rw [show 70 * k + 6 = 70 * k + (1 + 5) from rfl, b_res k 5 (by decide), c10, c11]
  · rw [show 70 * k + 7 = 70 * k + (1 + 6) from rfl, b_res k 6 (by decide), c12, c13]
  · rw [show 70 * k + 8 = 70 * k + (1 + 7) from rfl, b_res k 7 (by decide), c14, c15]

theorem a_closed1 (k : ℕ) :
    a (70 * k + 9) = 288 * k + 37 ∧
    a (70 * k + 10) = 288 * k + 41 ∧
    a (70 * k + 11) = 288 * k + 44 ∧
    a (70 * k + 12) = 288 * k + 48 ∧
    a (70 * k + 13) = 288 * k + 53 ∧
    a (70 * k + 14) = 288 * k + 57 ∧
    a (70 * k + 15) = 288 * k + 62 ∧
    a (70 * k + 16) = 288 * k + 67 := by
  obtain ⟨c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30, c31⟩ := closedK1.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 70 * k + 9 = 70 * k + (1 + 8) from rfl, b_res k 8 (by decide), c16, c17]
  · rw [show 70 * k + 10 = 70 * k + (1 + 9) from rfl, b_res k 9 (by decide), c18, c19]
  · rw [show 70 * k + 11 = 70 * k + (1 + 10) from rfl, b_res k 10 (by decide), c20, c21]
  · rw [show 70 * k + 12 = 70 * k + (1 + 11) from rfl, b_res k 11 (by decide), c22, c23]
  · rw [show 70 * k + 13 = 70 * k + (1 + 12) from rfl, b_res k 12 (by decide), c24, c25]
  · rw [show 70 * k + 14 = 70 * k + (1 + 13) from rfl, b_res k 13 (by decide), c26, c27]
  · rw [show 70 * k + 15 = 70 * k + (1 + 14) from rfl, b_res k 14 (by decide), c28, c29]
  · rw [show 70 * k + 16 = 70 * k + (1 + 15) from rfl, b_res k 15 (by decide), c30, c31]

theorem a_closed2 (k : ℕ) :
    a (70 * k + 17) = 288 * k + 71 ∧
    a (70 * k + 18) = 288 * k + 75 ∧
    a (70 * k + 19) = 288 * k + 79 ∧
    a (70 * k + 20) = 288 * k + 83 ∧
    a (70 * k + 21) = 288 * k + 86 ∧
    a (70 * k + 22) = 288 * k + 89 ∧
    a (70 * k + 23) = 288 * k + 94 ∧
    a (70 * k + 24) = 288 * k + 98 := by
  obtain ⟨c32, c33, c34, c35, c36, c37, c38, c39, c40, c41, c42, c43, c44, c45, c46, c47⟩ := closedK2.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 70 * k + 17 = 70 * k + (1 + 16) from rfl, b_res k 16 (by decide), c32, c33]
  · rw [show 70 * k + 18 = 70 * k + (1 + 17) from rfl, b_res k 17 (by decide), c34, c35]
  · rw [show 70 * k + 19 = 70 * k + (1 + 18) from rfl, b_res k 18 (by decide), c36, c37]
  · rw [show 70 * k + 20 = 70 * k + (1 + 19) from rfl, b_res k 19 (by decide), c38, c39]
  · rw [show 70 * k + 21 = 70 * k + (1 + 20) from rfl, b_res k 20 (by decide), c40, c41]
  · rw [show 70 * k + 22 = 70 * k + (1 + 21) from rfl, b_res k 21 (by decide), c42, c43]
  · rw [show 70 * k + 23 = 70 * k + (1 + 22) from rfl, b_res k 22 (by decide), c44, c45]
  · rw [show 70 * k + 24 = 70 * k + (1 + 23) from rfl, b_res k 23 (by decide), c46, c47]

theorem a_closed3 (k : ℕ) :
    a (70 * k + 25) = 288 * k + 102 ∧
    a (70 * k + 26) = 288 * k + 107 ∧
    a (70 * k + 27) = 288 * k + 111 ∧
    a (70 * k + 28) = 288 * k + 116 ∧
    a (70 * k + 29) = 288 * k + 120 ∧
    a (70 * k + 30) = 288 * k + 124 ∧
    a (70 * k + 31) = 288 * k + 128 ∧
    a (70 * k + 32) = 288 * k + 131 := by
  obtain ⟨c48, c49, c50, c51, c52, c53, c54, c55, c56, c57, c58, c59, c60, c61, c62, c63⟩ := closedK3.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 70 * k + 25 = 70 * k + (1 + 24) from rfl, b_res k 24 (by decide), c48, c49]
  · rw [show 70 * k + 26 = 70 * k + (1 + 25) from rfl, b_res k 25 (by decide), c50, c51]
  · rw [show 70 * k + 27 = 70 * k + (1 + 26) from rfl, b_res k 26 (by decide), c52, c53]
  · rw [show 70 * k + 28 = 70 * k + (1 + 27) from rfl, b_res k 27 (by decide), c54, c55]
  · rw [show 70 * k + 29 = 70 * k + (1 + 28) from rfl, b_res k 28 (by decide), c56, c57]
  · rw [show 70 * k + 30 = 70 * k + (1 + 29) from rfl, b_res k 29 (by decide), c58, c59]
  · rw [show 70 * k + 31 = 70 * k + (1 + 30) from rfl, b_res k 30 (by decide), c60, c61]
  · rw [show 70 * k + 32 = 70 * k + (1 + 31) from rfl, b_res k 31 (by decide), c62, c63]

theorem a_closed4 (k : ℕ) :
    a (70 * k + 33) = 288 * k + 136 ∧
    a (70 * k + 34) = 288 * k + 140 ∧
    a (70 * k + 35) = 288 * k + 144 ∧
    a (70 * k + 36) = 288 * k + 148 ∧
    a (70 * k + 37) = 288 * k + 152 ∧
    a (70 * k + 38) = 288 * k + 157 ∧
    a (70 * k + 39) = 288 * k + 160 ∧
    a (70 * k + 40) = 288 * k + 164 := by
  obtain ⟨c64, c65, c66, c67, c68, c69, c70, c71, c72, c73, c74, c75, c76, c77, c78, c79⟩ := closedK4.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 70 * k + 33 = 70 * k + (1 + 32) from rfl, b_res k 32 (by decide), c64, c65]
  · rw [show 70 * k + 34 = 70 * k + (1 + 33) from rfl, b_res k 33 (by decide), c66, c67]
  · rw [show 70 * k + 35 = 70 * k + (1 + 34) from rfl, b_res k 34 (by decide), c68, c69]
  · rw [show 70 * k + 36 = 70 * k + (1 + 35) from rfl, b_res k 35 (by decide), c70, c71]
  · rw [show 70 * k + 37 = 70 * k + (1 + 36) from rfl, b_res k 36 (by decide), c72, c73]
  · rw [show 70 * k + 38 = 70 * k + (1 + 37) from rfl, b_res k 37 (by decide), c74, c75]
  · rw [show 70 * k + 39 = 70 * k + (1 + 38) from rfl, b_res k 38 (by decide), c76, c77]
  · rw [show 70 * k + 40 = 70 * k + (1 + 39) from rfl, b_res k 39 (by decide), c78, c79]

theorem a_closed5 (k : ℕ) :
    a (70 * k + 41) = 288 * k + 168 ∧
    a (70 * k + 42) = 288 * k + 172 ∧
    a (70 * k + 43) = 288 * k + 177 ∧
    a (70 * k + 44) = 288 * k + 181 ∧
    a (70 * k + 45) = 288 * k + 186 ∧
    a (70 * k + 46) = 288 * k + 190 ∧
    a (70 * k + 47) = 288 * k + 194 ∧
    a (70 * k + 48) = 288 * k + 199 := by
  obtain ⟨c80, c81, c82, c83, c84, c85, c86, c87, c88, c89, c90, c91, c92, c93, c94, c95⟩ := closedK5.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 70 * k + 41 = 70 * k + (1 + 40) from rfl, b_res k 40 (by decide), c80, c81]
  · rw [show 70 * k + 42 = 70 * k + (1 + 41) from rfl, b_res k 41 (by decide), c82, c83]
  · rw [show 70 * k + 43 = 70 * k + (1 + 42) from rfl, b_res k 42 (by decide), c84, c85]
  · rw [show 70 * k + 44 = 70 * k + (1 + 43) from rfl, b_res k 43 (by decide), c86, c87]
  · rw [show 70 * k + 45 = 70 * k + (1 + 44) from rfl, b_res k 44 (by decide), c88, c89]
  · rw [show 70 * k + 46 = 70 * k + (1 + 45) from rfl, b_res k 45 (by decide), c90, c91]
  · rw [show 70 * k + 47 = 70 * k + (1 + 46) from rfl, b_res k 46 (by decide), c92, c93]
  · rw [show 70 * k + 48 = 70 * k + (1 + 47) from rfl, b_res k 47 (by decide), c94, c95]

theorem a_closed6 (k : ℕ) :
    a (70 * k + 49) = 288 * k + 202 ∧
    a (70 * k + 50) = 288 * k + 205 ∧
    a (70 * k + 51) = 288 * k + 209 ∧
    a (70 * k + 52) = 288 * k + 213 ∧
    a (70 * k + 53) = 288 * k + 217 ∧
    a (70 * k + 54) = 288 * k + 221 ∧
    a (70 * k + 55) = 288 * k + 226 ∧
    a (70 * k + 56) = 288 * k + 231 := by
  obtain ⟨c96, c97, c98, c99, c100, c101, c102, c103, c104, c105, c106, c107, c108, c109, c110, c111⟩ := closedK6.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 70 * k + 49 = 70 * k + (1 + 48) from rfl, b_res k 48 (by decide), c96, c97]
  · rw [show 70 * k + 50 = 70 * k + (1 + 49) from rfl, b_res k 49 (by decide), c98, c99]
  · rw [show 70 * k + 51 = 70 * k + (1 + 50) from rfl, b_res k 50 (by decide), c100, c101]
  · rw [show 70 * k + 52 = 70 * k + (1 + 51) from rfl, b_res k 51 (by decide), c102, c103]
  · rw [show 70 * k + 53 = 70 * k + (1 + 52) from rfl, b_res k 52 (by decide), c104, c105]
  · rw [show 70 * k + 54 = 70 * k + (1 + 53) from rfl, b_res k 53 (by decide), c106, c107]
  · rw [show 70 * k + 55 = 70 * k + (1 + 54) from rfl, b_res k 54 (by decide), c108, c109]
  · rw [show 70 * k + 56 = 70 * k + (1 + 55) from rfl, b_res k 55 (by decide), c110, c111]

theorem a_closed7 (k : ℕ) :
    a (70 * k + 57) = 288 * k + 235 ∧
    a (70 * k + 58) = 288 * k + 240 ∧
    a (70 * k + 59) = 288 * k + 244 ∧
    a (70 * k + 60) = 288 * k + 247 ∧
    a (70 * k + 61) = 288 * k + 251 ∧
    a (70 * k + 62) = 288 * k + 255 ∧
    a (70 * k + 63) = 288 * k + 259 ∧
    a (70 * k + 64) = 288 * k + 262 := by
  obtain ⟨c112, c113, c114, c115, c116, c117, c118, c119, c120, c121, c122, c123, c124, c125, c126, c127⟩ := closedK7.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 70 * k + 57 = 70 * k + (1 + 56) from rfl, b_res k 56 (by decide), c112, c113]
  · rw [show 70 * k + 58 = 70 * k + (1 + 57) from rfl, b_res k 57 (by decide), c114, c115]
  · rw [show 70 * k + 59 = 70 * k + (1 + 58) from rfl, b_res k 58 (by decide), c116, c117]
  · rw [show 70 * k + 60 = 70 * k + (1 + 59) from rfl, b_res k 59 (by decide), c118, c119]
  · rw [show 70 * k + 61 = 70 * k + (1 + 60) from rfl, b_res k 60 (by decide), c120, c121]
  · rw [show 70 * k + 62 = 70 * k + (1 + 61) from rfl, b_res k 61 (by decide), c122, c123]
  · rw [show 70 * k + 63 = 70 * k + (1 + 62) from rfl, b_res k 62 (by decide), c124, c125]
  · rw [show 70 * k + 64 = 70 * k + (1 + 63) from rfl, b_res k 63 (by decide), c126, c127]

theorem a_closed8 (k : ℕ) :
    a (70 * k + 65) = 288 * k + 267 ∧
    a (70 * k + 66) = 288 * k + 272 ∧
    a (70 * k + 67) = 288 * k + 275 ∧
    a (70 * k + 68) = 288 * k + 280 ∧
    a (70 * k + 69) = 288 * k + 284 ∧
    a (70 * k + 70) = 288 * k + 288 := by
  obtain ⟨c128, c129, c130, c131, c132, c133, c134, c135, c136, c137, c138, c139⟩ := closedK8.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 70 * k + 65 = 70 * k + (1 + 64) from rfl, b_res k 64 (by decide), c128, c129]
  · rw [show 70 * k + 66 = 70 * k + (1 + 65) from rfl, b_res k 65 (by decide), c130, c131]
  · rw [show 70 * k + 67 = 70 * k + (1 + 66) from rfl, b_res k 66 (by decide), c132, c133]
  · rw [show 70 * k + 68 = 70 * k + (1 + 67) from rfl, b_res k 67 (by decide), c134, c135]
  · rw [show 70 * k + 69 = 70 * k + (1 + 68) from rfl, b_res k 68 (by decide), c136, c137]
  · rw [show 70 * k + 70 = 70 * k + (1 + 69) from rfl, b_res k 69 (by decide), c138, c139]


def controlsK : PLift ((List.range 50).map b = [1, 4, 8, 13, 16, 21, 26, 29, 33, 37, 41, 44, 48, 53, 57, 62, 67, 71, 75, 79, 83, 86, 89, 94, 98, 102, 107, 111, 116, 120, 124, 128, 131, 136, 140, 144, 148, 152, 157, 160, 164, 168, 172, 177, 181, 186, 190, 194, 199, 202]) :=
  ⟨by decide +kernel⟩

/-- Controls: the entry's data a(0..49). -/
theorem controls : (List.range 50).map a =
    [1, 4, 8, 13, 16, 21, 26, 29, 33, 37, 41, 44, 48, 53, 57, 62, 67, 71, 75, 79, 83, 86, 89, 94, 98, 102, 107, 111, 116, 120, 124, 128, 131, 136, 140, 144, 148, 152, 157, 160, 164, 168, 172, 177, 181, 186, 190, 194, 199, 202] := by
  rw [show a = b from funext a_eq_b]
  exact controlsK.down

/-! The steps satisfy the recurrence, on one period of the residues (negative terms moved across). -/

def drec_baseK : PLift (∀ t : ℕ, t < 70 → dv (t + 22) + 3 * dv (t + 20) + 5 * dv (t + 18) + 7 * dv (t + 16) + 9 * dv (t + 14) + 10 * dv (t + 12) + 10 * dv (t + 10) + 9 * dv (t + 8) + 7 * dv (t + 6) + 5 * dv (t + 4) + 3 * dv (t + 2) + dv (t + 0) = 2 * dv (t + 21) + 4 * dv (t + 19) + 6 * dv (t + 17) + 8 * dv (t + 15) + 10 * dv (t + 13) + 10 * dv (t + 11) + 10 * dv (t + 9) + 8 * dv (t + 7) + 6 * dv (t + 5) + 4 * dv (t + 3) + 2 * dv (t + 1)) :=
  ⟨by decide +kernel⟩

theorem drec_base : ∀ t : ℕ, t < 70 → dv (t + 22) + 3 * dv (t + 20) + 5 * dv (t + 18) + 7 * dv (t + 16) + 9 * dv (t + 14) + 10 * dv (t + 12) + 10 * dv (t + 10) + 9 * dv (t + 8) + 7 * dv (t + 6) + 5 * dv (t + 4) + 3 * dv (t + 2) + dv (t + 0) = 2 * dv (t + 21) + 4 * dv (t + 19) + 6 * dv (t + 17) + 8 * dv (t + 15) + 10 * dv (t + 13) + 10 * dv (t + 11) + 10 * dv (t + 9) + 8 * dv (t + 7) + 6 * dv (t + 5) + 4 * dv (t + 3) + 2 * dv (t + 1) := drec_baseK.down

theorem drec (t : ℕ) : (dv (t + 22) : ℤ) = 2 * (dv (t + 21) : ℤ) - 3 * (dv (t + 20) : ℤ) + 4 * (dv (t + 19) : ℤ) - 5 * (dv (t + 18) : ℤ) + 6 * (dv (t + 17) : ℤ) - 7 * (dv (t + 16) : ℤ) + 8 * (dv (t + 15) : ℤ) - 9 * (dv (t + 14) : ℤ) + 10 * (dv (t + 13) : ℤ) - 10 * (dv (t + 12) : ℤ) + 10 * (dv (t + 11) : ℤ) - 10 * (dv (t + 10) : ℤ) + 10 * (dv (t + 9) : ℤ) - 9 * (dv (t + 8) : ℤ) + 8 * (dv (t + 7) : ℤ) - 7 * (dv (t + 6) : ℤ) + 6 * (dv (t + 5) : ℤ) - 5 * (dv (t + 4) : ℤ) + 4 * (dv (t + 3) : ℤ) - 3 * (dv (t + 2) : ℤ) + 2 * (dv (t + 1) : ℤ) - (dv (t + 0) : ℤ) := by
  have e : ∀ o : ℕ, dv (t + o) = dv (t % 70 + o) := fun o => by
    rw [dv, dv, Nat.mod_add_mod]
  rw [e 0, e 1, e 2, e 3, e 4, e 5, e 6, e 7, e 8, e 9, e 10, e 11, e 12, e 13, e 14, e 15, e 16, e 17, e 18, e 19, e 20, e 21, e 22]
  have h := congrArg (Nat.cast : ℕ → ℤ) (drec_base (t % 70) (Nat.mod_lt _ (by norm_num)))
  push_cast at h
  linarith

/-! The recurrence on its first 70 terms, by the kernel (negative terms moved across). -/

def recur_baseK : PLift (∀ q : ℕ, q < 70 → b (q + 23) + 3 * b (q + 21) + 5 * b (q + 19) + 7 * b (q + 17) + 9 * b (q + 15) + 10 * b (q + 13) + 10 * b (q + 11) + 9 * b (q + 9) + 7 * b (q + 7) + 5 * b (q + 5) + 3 * b (q + 3) + b (q + 1) = 2 * b (q + 22) + 4 * b (q + 20) + 6 * b (q + 18) + 8 * b (q + 16) + 10 * b (q + 14) + 10 * b (q + 12) + 10 * b (q + 10) + 8 * b (q + 8) + 6 * b (q + 6) + 4 * b (q + 4) + 2 * b (q + 2)) :=
  ⟨by decide +kernel⟩

theorem recur_base : ∀ q : ℕ, q < 70 → b (q + 23) + 3 * b (q + 21) + 5 * b (q + 19) + 7 * b (q + 17) + 9 * b (q + 15) + 10 * b (q + 13) + 10 * b (q + 11) + 9 * b (q + 9) + 7 * b (q + 7) + 5 * b (q + 5) + 3 * b (q + 3) + b (q + 1) = 2 * b (q + 22) + 4 * b (q + 20) + 6 * b (q + 18) + 8 * b (q + 16) + 10 * b (q + 14) + 10 * b (q + 12) + 10 * b (q + 10) + 8 * b (q + 8) + 6 * b (q + 6) + 4 * b (q + 4) + 2 * b (q + 2) := recur_baseK.down

theorem b_recur (q : ℕ) : (b (q + 23) : ℤ) = 2 * b (q + 22) - 3 * b (q + 21) + 4 * b (q + 20) - 5 * b (q + 19) + 6 * b (q + 18) - 7 * b (q + 17) + 8 * b (q + 16) - 9 * b (q + 15) + 10 * b (q + 14) - 10 * b (q + 13) + 10 * b (q + 12) - 10 * b (q + 11) + 10 * b (q + 10) - 9 * b (q + 9) + 8 * b (q + 8) - 7 * b (q + 7) + 6 * b (q + 6) - 5 * b (q + 5) + 4 * b (q + 4) - 3 * b (q + 3) + 2 * b (q + 2) - b (q + 1) := by
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    rcases (show q < 70 ∨ 70 ≤ q by omega) with hq | hq
    · have h := congrArg (Nat.cast : ℕ → ℤ) (recur_base q hq)
      push_cast at h
      linarith
    · obtain ⟨v, rfl⟩ : ∃ v, q = v + 70 := ⟨q - 70, by omega⟩
      have h0 : (b (v + 23) : ℤ) = 2 * b (v + 22) - 3 * b (v + 21) + 4 * b (v + 20) - 5 * b (v + 19) + 6 * b (v + 18) - 7 * b (v + 17) + 8 * b (v + 16) - 9 * b (v + 15) + 10 * b (v + 14) - 10 * b (v + 13) + 10 * b (v + 12) - 10 * b (v + 11) + 10 * b (v + 10) - 9 * b (v + 9) + 8 * b (v + 8) - 7 * b (v + 7) + 6 * b (v + 6) - 5 * b (v + 5) + 4 * b (v + 4) - 3 * b (v + 3) + 2 * b (v + 2) - b (v + 1) := ih (v + 0) (by omega)
      have hd := drec v
      have s1 : (b (v + 71) : ℤ) = b (v + 1) + dv (v + 0) := by
        have h := b_step (v + 1) (le_trans (by decide : 1 ≤ 1) (Nat.le_add_left _ v))
        rw [show v + 1 + 70 = v + 71 from Nat.add_assoc _ _ _,
          show v + 1 - 1 = v + 0 from Nat.add_sub_assoc (by decide : 1 ≤ 1) v] at h
        exact_mod_cast h
      have s2 : (b (v + 72) : ℤ) = b (v + 2) + dv (v + 1) := by
        have h := b_step (v + 2) (le_trans (by decide : 1 ≤ 2) (Nat.le_add_left _ v))
        rw [show v + 2 + 70 = v + 72 from Nat.add_assoc _ _ _,
          show v + 2 - 1 = v + 1 from Nat.add_sub_assoc (by decide : 1 ≤ 2) v] at h
        exact_mod_cast h
      have s3 : (b (v + 73) : ℤ) = b (v + 3) + dv (v + 2) := by
        have h := b_step (v + 3) (le_trans (by decide : 1 ≤ 3) (Nat.le_add_left _ v))
        rw [show v + 3 + 70 = v + 73 from Nat.add_assoc _ _ _,
          show v + 3 - 1 = v + 2 from Nat.add_sub_assoc (by decide : 1 ≤ 3) v] at h
        exact_mod_cast h
      have s4 : (b (v + 74) : ℤ) = b (v + 4) + dv (v + 3) := by
        have h := b_step (v + 4) (le_trans (by decide : 1 ≤ 4) (Nat.le_add_left _ v))
        rw [show v + 4 + 70 = v + 74 from Nat.add_assoc _ _ _,
          show v + 4 - 1 = v + 3 from Nat.add_sub_assoc (by decide : 1 ≤ 4) v] at h
        exact_mod_cast h
      have s5 : (b (v + 75) : ℤ) = b (v + 5) + dv (v + 4) := by
        have h := b_step (v + 5) (le_trans (by decide : 1 ≤ 5) (Nat.le_add_left _ v))
        rw [show v + 5 + 70 = v + 75 from Nat.add_assoc _ _ _,
          show v + 5 - 1 = v + 4 from Nat.add_sub_assoc (by decide : 1 ≤ 5) v] at h
        exact_mod_cast h
      have s6 : (b (v + 76) : ℤ) = b (v + 6) + dv (v + 5) := by
        have h := b_step (v + 6) (le_trans (by decide : 1 ≤ 6) (Nat.le_add_left _ v))
        rw [show v + 6 + 70 = v + 76 from Nat.add_assoc _ _ _,
          show v + 6 - 1 = v + 5 from Nat.add_sub_assoc (by decide : 1 ≤ 6) v] at h
        exact_mod_cast h
      have s7 : (b (v + 77) : ℤ) = b (v + 7) + dv (v + 6) := by
        have h := b_step (v + 7) (le_trans (by decide : 1 ≤ 7) (Nat.le_add_left _ v))
        rw [show v + 7 + 70 = v + 77 from Nat.add_assoc _ _ _,
          show v + 7 - 1 = v + 6 from Nat.add_sub_assoc (by decide : 1 ≤ 7) v] at h
        exact_mod_cast h
      have s8 : (b (v + 78) : ℤ) = b (v + 8) + dv (v + 7) := by
        have h := b_step (v + 8) (le_trans (by decide : 1 ≤ 8) (Nat.le_add_left _ v))
        rw [show v + 8 + 70 = v + 78 from Nat.add_assoc _ _ _,
          show v + 8 - 1 = v + 7 from Nat.add_sub_assoc (by decide : 1 ≤ 8) v] at h
        exact_mod_cast h
      have s9 : (b (v + 79) : ℤ) = b (v + 9) + dv (v + 8) := by
        have h := b_step (v + 9) (le_trans (by decide : 1 ≤ 9) (Nat.le_add_left _ v))
        rw [show v + 9 + 70 = v + 79 from Nat.add_assoc _ _ _,
          show v + 9 - 1 = v + 8 from Nat.add_sub_assoc (by decide : 1 ≤ 9) v] at h
        exact_mod_cast h
      have s10 : (b (v + 80) : ℤ) = b (v + 10) + dv (v + 9) := by
        have h := b_step (v + 10) (le_trans (by decide : 1 ≤ 10) (Nat.le_add_left _ v))
        rw [show v + 10 + 70 = v + 80 from Nat.add_assoc _ _ _,
          show v + 10 - 1 = v + 9 from Nat.add_sub_assoc (by decide : 1 ≤ 10) v] at h
        exact_mod_cast h
      have s11 : (b (v + 81) : ℤ) = b (v + 11) + dv (v + 10) := by
        have h := b_step (v + 11) (le_trans (by decide : 1 ≤ 11) (Nat.le_add_left _ v))
        rw [show v + 11 + 70 = v + 81 from Nat.add_assoc _ _ _,
          show v + 11 - 1 = v + 10 from Nat.add_sub_assoc (by decide : 1 ≤ 11) v] at h
        exact_mod_cast h
      have s12 : (b (v + 82) : ℤ) = b (v + 12) + dv (v + 11) := by
        have h := b_step (v + 12) (le_trans (by decide : 1 ≤ 12) (Nat.le_add_left _ v))
        rw [show v + 12 + 70 = v + 82 from Nat.add_assoc _ _ _,
          show v + 12 - 1 = v + 11 from Nat.add_sub_assoc (by decide : 1 ≤ 12) v] at h
        exact_mod_cast h
      have s13 : (b (v + 83) : ℤ) = b (v + 13) + dv (v + 12) := by
        have h := b_step (v + 13) (le_trans (by decide : 1 ≤ 13) (Nat.le_add_left _ v))
        rw [show v + 13 + 70 = v + 83 from Nat.add_assoc _ _ _,
          show v + 13 - 1 = v + 12 from Nat.add_sub_assoc (by decide : 1 ≤ 13) v] at h
        exact_mod_cast h
      have s14 : (b (v + 84) : ℤ) = b (v + 14) + dv (v + 13) := by
        have h := b_step (v + 14) (le_trans (by decide : 1 ≤ 14) (Nat.le_add_left _ v))
        rw [show v + 14 + 70 = v + 84 from Nat.add_assoc _ _ _,
          show v + 14 - 1 = v + 13 from Nat.add_sub_assoc (by decide : 1 ≤ 14) v] at h
        exact_mod_cast h
      have s15 : (b (v + 85) : ℤ) = b (v + 15) + dv (v + 14) := by
        have h := b_step (v + 15) (le_trans (by decide : 1 ≤ 15) (Nat.le_add_left _ v))
        rw [show v + 15 + 70 = v + 85 from Nat.add_assoc _ _ _,
          show v + 15 - 1 = v + 14 from Nat.add_sub_assoc (by decide : 1 ≤ 15) v] at h
        exact_mod_cast h
      have s16 : (b (v + 86) : ℤ) = b (v + 16) + dv (v + 15) := by
        have h := b_step (v + 16) (le_trans (by decide : 1 ≤ 16) (Nat.le_add_left _ v))
        rw [show v + 16 + 70 = v + 86 from Nat.add_assoc _ _ _,
          show v + 16 - 1 = v + 15 from Nat.add_sub_assoc (by decide : 1 ≤ 16) v] at h
        exact_mod_cast h
      have s17 : (b (v + 87) : ℤ) = b (v + 17) + dv (v + 16) := by
        have h := b_step (v + 17) (le_trans (by decide : 1 ≤ 17) (Nat.le_add_left _ v))
        rw [show v + 17 + 70 = v + 87 from Nat.add_assoc _ _ _,
          show v + 17 - 1 = v + 16 from Nat.add_sub_assoc (by decide : 1 ≤ 17) v] at h
        exact_mod_cast h
      have s18 : (b (v + 88) : ℤ) = b (v + 18) + dv (v + 17) := by
        have h := b_step (v + 18) (le_trans (by decide : 1 ≤ 18) (Nat.le_add_left _ v))
        rw [show v + 18 + 70 = v + 88 from Nat.add_assoc _ _ _,
          show v + 18 - 1 = v + 17 from Nat.add_sub_assoc (by decide : 1 ≤ 18) v] at h
        exact_mod_cast h
      have s19 : (b (v + 89) : ℤ) = b (v + 19) + dv (v + 18) := by
        have h := b_step (v + 19) (le_trans (by decide : 1 ≤ 19) (Nat.le_add_left _ v))
        rw [show v + 19 + 70 = v + 89 from Nat.add_assoc _ _ _,
          show v + 19 - 1 = v + 18 from Nat.add_sub_assoc (by decide : 1 ≤ 19) v] at h
        exact_mod_cast h
      have s20 : (b (v + 90) : ℤ) = b (v + 20) + dv (v + 19) := by
        have h := b_step (v + 20) (le_trans (by decide : 1 ≤ 20) (Nat.le_add_left _ v))
        rw [show v + 20 + 70 = v + 90 from Nat.add_assoc _ _ _,
          show v + 20 - 1 = v + 19 from Nat.add_sub_assoc (by decide : 1 ≤ 20) v] at h
        exact_mod_cast h
      have s21 : (b (v + 91) : ℤ) = b (v + 21) + dv (v + 20) := by
        have h := b_step (v + 21) (le_trans (by decide : 1 ≤ 21) (Nat.le_add_left _ v))
        rw [show v + 21 + 70 = v + 91 from Nat.add_assoc _ _ _,
          show v + 21 - 1 = v + 20 from Nat.add_sub_assoc (by decide : 1 ≤ 21) v] at h
        exact_mod_cast h
      have s22 : (b (v + 92) : ℤ) = b (v + 22) + dv (v + 21) := by
        have h := b_step (v + 22) (le_trans (by decide : 1 ≤ 22) (Nat.le_add_left _ v))
        rw [show v + 22 + 70 = v + 92 from Nat.add_assoc _ _ _,
          show v + 22 - 1 = v + 21 from Nat.add_sub_assoc (by decide : 1 ≤ 22) v] at h
        exact_mod_cast h
      have s23 : (b (v + 93) : ℤ) = b (v + 23) + dv (v + 22) := by
        have h := b_step (v + 23) (le_trans (by decide : 1 ≤ 23) (Nat.le_add_left _ v))
        rw [show v + 23 + 70 = v + 93 from Nat.add_assoc _ _ _,
          show v + 23 - 1 = v + 22 from Nat.add_sub_assoc (by decide : 1 ≤ 23) v] at h
        exact_mod_cast h
      show (b (v + 93) : ℤ) = 2 * b (v + 92) - 3 * b (v + 91) + 4 * b (v + 90) - 5 * b (v + 89) + 6 * b (v + 88) - 7 * b (v + 87) + 8 * b (v + 86) - 9 * b (v + 85) + 10 * b (v + 84) - 10 * b (v + 83) + 10 * b (v + 82) - 10 * b (v + 81) + 10 * b (v + 80) - 9 * b (v + 79) + 8 * b (v + 78) - 7 * b (v + 77) + 6 * b (v + 76) - 5 * b (v + 75) + 4 * b (v + 74) - 3 * b (v + 73) + 2 * b (v + 72) - b (v + 71)
      linear_combination s23 - (2) * s22 - (-3) * s21 - (4) * s20 - (-5) * s19 - (6) * s18 - (-7) * s17 - (8) * s16 - (-9) * s15 - (10) * s14 - (-10) * s13 - (10) * s12 - (-10) * s11 - (10) * s10 - (-9) * s9 - (8) * s8 - (-7) * s7 - (6) * s6 - (-5) * s5 - (4) * s4 - (-3) * s3 - (2) * s2 - (-1) * s1 + h0 + hd

/-- The recurrence. -/
theorem recur : ∀ n : ℕ, 22 < n → (a n : ℤ) = 2 * a (n - 1) - 3 * a (n - 2) + 4 * a (n - 3) - 5 * a (n - 4) + 6 * a (n - 5) - 7 * a (n - 6) + 8 * a (n - 7) - 9 * a (n - 8) + 10 * a (n - 9) - 10 * a (n - 10) + 10 * a (n - 11) - 10 * a (n - 12) + 10 * a (n - 13) - 9 * a (n - 14) + 8 * a (n - 15) - 7 * a (n - 16) + 6 * a (n - 17) - 5 * a (n - 18) + 4 * a (n - 19) - 3 * a (n - 20) + 2 * a (n - 21) - a (n - 22) := by
  intro n hn
  obtain ⟨q, rfl⟩ : ∃ q, n = q + 23 := ⟨n - 23, by omega⟩
  rw [show q + 23 - 1 = q + 22 from Nat.add_sub_assoc (by decide : 1 ≤ 23) q, show q + 23 - 2 = q + 21 from Nat.add_sub_assoc (by decide : 2 ≤ 23) q, show q + 23 - 3 = q + 20 from Nat.add_sub_assoc (by decide : 3 ≤ 23) q, show q + 23 - 4 = q + 19 from Nat.add_sub_assoc (by decide : 4 ≤ 23) q, show q + 23 - 5 = q + 18 from Nat.add_sub_assoc (by decide : 5 ≤ 23) q, show q + 23 - 6 = q + 17 from Nat.add_sub_assoc (by decide : 6 ≤ 23) q, show q + 23 - 7 = q + 16 from Nat.add_sub_assoc (by decide : 7 ≤ 23) q, show q + 23 - 8 = q + 15 from Nat.add_sub_assoc (by decide : 8 ≤ 23) q, show q + 23 - 9 = q + 14 from Nat.add_sub_assoc (by decide : 9 ≤ 23) q, show q + 23 - 10 = q + 13 from Nat.add_sub_assoc (by decide : 10 ≤ 23) q, show q + 23 - 11 = q + 12 from Nat.add_sub_assoc (by decide : 11 ≤ 23) q, show q + 23 - 12 = q + 11 from Nat.add_sub_assoc (by decide : 12 ≤ 23) q, show q + 23 - 13 = q + 10 from Nat.add_sub_assoc (by decide : 13 ≤ 23) q, show q + 23 - 14 = q + 9 from Nat.add_sub_assoc (by decide : 14 ≤ 23) q, show q + 23 - 15 = q + 8 from Nat.add_sub_assoc (by decide : 15 ≤ 23) q, show q + 23 - 16 = q + 7 from Nat.add_sub_assoc (by decide : 16 ≤ 23) q, show q + 23 - 17 = q + 6 from Nat.add_sub_assoc (by decide : 17 ≤ 23) q, show q + 23 - 18 = q + 5 from Nat.add_sub_assoc (by decide : 18 ≤ 23) q, show q + 23 - 19 = q + 4 from Nat.add_sub_assoc (by decide : 19 ≤ 23) q, show q + 23 - 20 = q + 3 from Nat.add_sub_assoc (by decide : 20 ≤ 23) q, show q + 23 - 21 = q + 2 from Nat.add_sub_assoc (by decide : 21 ≤ 23) q, show q + 23 - 22 = q + 1 from Nat.add_sub_assoc (by decide : 22 ≤ 23) q]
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
def gfL (n : ℕ) : ℕ := Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (b n) (Nat.mul 3 (bk n 2))) (Nat.mul 5 (bk n 4))) (Nat.mul 7 (bk n 6))) (Nat.mul 9 (bk n 8))) (Nat.mul 10 (bk n 10))) (Nat.mul 10 (bk n 12))) (Nat.mul 9 (bk n 14))) (Nat.mul 7 (bk n 16))) (Nat.mul 5 (bk n 18))) (Nat.mul 3 (bk n 20))) (bk n 22)

def gfR (n : ℕ) : ℕ := Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul 2 (bk n 1)) (Nat.mul 4 (bk n 3))) (Nat.mul 6 (bk n 5))) (Nat.mul 8 (bk n 7))) (Nat.mul 10 (bk n 9))) (Nat.mul 10 (bk n 11))) (Nat.mul 10 (bk n 13))) (Nat.mul 8 (bk n 15))) (Nat.mul 6 (bk n 17))) (Nat.mul 4 (bk n 19))) (Nat.mul 2 (bk n 21))) (ind n 0)) (Nat.mul 2 (ind n 1))) (Nat.mul 3 (ind n 2))) (Nat.mul 5 (ind n 3))) (Nat.mul 3 (ind n 4))) (Nat.mul 10 (ind n 5))) (Nat.mul 3 (ind n 6))) (Nat.mul 13 (ind n 7))) (Nat.mul 4 (ind n 8))) (Nat.mul 16 (ind n 9))) (Nat.mul 4 (ind n 10))) (Nat.mul 16 (ind n 11))) (Nat.mul 4 (ind n 12))) (Nat.mul 16 (ind n 13))) (Nat.mul 4 (ind n 14))) (Nat.mul 13 (ind n 15))) (Nat.mul 3 (ind n 16))) (Nat.mul 10 (ind n 17))) (Nat.mul 3 (ind n 18))) (Nat.mul 5 (ind n 19))) (Nat.mul 3 (ind n 20))) (Nat.mul 2 (ind n 21))) (ind n 22)

def gfK : PLift ((allR 23 fun n => Nat.beq (gfL n) (gfR n)) = true) :=
  ⟨by decide +kernel⟩

/-- The coefficient identity of the g.f. below 23, from the kernel check. -/
theorem gf_low (n : ℕ) (hn : n < 23) :
    1 * (b (n) : ℚ) - 2 * (if 1 ≤ n then (b (n - 1) : ℚ) else 0) + 3 * (if 2 ≤ n then (b (n - 2) : ℚ) else 0) - 4 * (if 3 ≤ n then (b (n - 3) : ℚ) else 0) + 5 * (if 4 ≤ n then (b (n - 4) : ℚ) else 0) - 6 * (if 5 ≤ n then (b (n - 5) : ℚ) else 0) + 7 * (if 6 ≤ n then (b (n - 6) : ℚ) else 0) - 8 * (if 7 ≤ n then (b (n - 7) : ℚ) else 0) + 9 * (if 8 ≤ n then (b (n - 8) : ℚ) else 0) - 10 * (if 9 ≤ n then (b (n - 9) : ℚ) else 0) + 10 * (if 10 ≤ n then (b (n - 10) : ℚ) else 0) - 10 * (if 11 ≤ n then (b (n - 11) : ℚ) else 0) + 10 * (if 12 ≤ n then (b (n - 12) : ℚ) else 0) - 10 * (if 13 ≤ n then (b (n - 13) : ℚ) else 0) + 9 * (if 14 ≤ n then (b (n - 14) : ℚ) else 0) - 8 * (if 15 ≤ n then (b (n - 15) : ℚ) else 0) + 7 * (if 16 ≤ n then (b (n - 16) : ℚ) else 0) - 6 * (if 17 ≤ n then (b (n - 17) : ℚ) else 0) + 5 * (if 18 ≤ n then (b (n - 18) : ℚ) else 0) - 4 * (if 19 ≤ n then (b (n - 19) : ℚ) else 0) + 3 * (if 20 ≤ n then (b (n - 20) : ℚ) else 0) - 2 * (if 21 ≤ n then (b (n - 21) : ℚ) else 0) + 1 * (if 22 ≤ n then (b (n - 22) : ℚ) else 0) =
      (if n = 0 then (1 : ℚ) else 0) * 1 + (if n = 1 then (1 : ℚ) else 0) * 2 + (if n = 2 then (1 : ℚ) else 0) * 3 + (if n = 3 then (1 : ℚ) else 0) * 5 + (if n = 4 then (1 : ℚ) else 0) * 3 + (if n = 5 then (1 : ℚ) else 0) * 10 + (if n = 6 then (1 : ℚ) else 0) * 3 + (if n = 7 then (1 : ℚ) else 0) * 13 + (if n = 8 then (1 : ℚ) else 0) * 4 + (if n = 9 then (1 : ℚ) else 0) * 16 + (if n = 10 then (1 : ℚ) else 0) * 4 + (if n = 11 then (1 : ℚ) else 0) * 16 + (if n = 12 then (1 : ℚ) else 0) * 4 + (if n = 13 then (1 : ℚ) else 0) * 16 + (if n = 14 then (1 : ℚ) else 0) * 4 + (if n = 15 then (1 : ℚ) else 0) * 13 + (if n = 16 then (1 : ℚ) else 0) * 3 + (if n = 17 then (1 : ℚ) else 0) * 10 + (if n = 18 then (1 : ℚ) else 0) * 3 + (if n = 19 then (1 : ℚ) else 0) * 5 + (if n = 20 then (1 : ℚ) else 0) * 3 + (if n = 21 then (1 : ℚ) else 0) * 2 + (if n = 22 then (1 : ℚ) else 0) * 1 := by
  have h := (allR_iff _ _).1 gfK.down n hn
  rw [Nat.beq_eq] at h
  have hq := congrArg (Nat.cast : ℕ → ℚ) h
  simp only [gfL, gfR, Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
    Nat.cast_zero, cast_bk, cast_ind] at hq
  linarith

/-- The coefficient identity of the g.f. from 23 on, from the recurrence. -/
theorem gf_high (q : ℕ) :
    1 * (b (q + 23) : ℚ) - 2 * (if 1 ≤ q + 23 then (b (q + 23 - 1) : ℚ) else 0) + 3 * (if 2 ≤ q + 23 then (b (q + 23 - 2) : ℚ) else 0) - 4 * (if 3 ≤ q + 23 then (b (q + 23 - 3) : ℚ) else 0) + 5 * (if 4 ≤ q + 23 then (b (q + 23 - 4) : ℚ) else 0) - 6 * (if 5 ≤ q + 23 then (b (q + 23 - 5) : ℚ) else 0) + 7 * (if 6 ≤ q + 23 then (b (q + 23 - 6) : ℚ) else 0) - 8 * (if 7 ≤ q + 23 then (b (q + 23 - 7) : ℚ) else 0) + 9 * (if 8 ≤ q + 23 then (b (q + 23 - 8) : ℚ) else 0) - 10 * (if 9 ≤ q + 23 then (b (q + 23 - 9) : ℚ) else 0) + 10 * (if 10 ≤ q + 23 then (b (q + 23 - 10) : ℚ) else 0) - 10 * (if 11 ≤ q + 23 then (b (q + 23 - 11) : ℚ) else 0) + 10 * (if 12 ≤ q + 23 then (b (q + 23 - 12) : ℚ) else 0) - 10 * (if 13 ≤ q + 23 then (b (q + 23 - 13) : ℚ) else 0) + 9 * (if 14 ≤ q + 23 then (b (q + 23 - 14) : ℚ) else 0) - 8 * (if 15 ≤ q + 23 then (b (q + 23 - 15) : ℚ) else 0) + 7 * (if 16 ≤ q + 23 then (b (q + 23 - 16) : ℚ) else 0) - 6 * (if 17 ≤ q + 23 then (b (q + 23 - 17) : ℚ) else 0) + 5 * (if 18 ≤ q + 23 then (b (q + 23 - 18) : ℚ) else 0) - 4 * (if 19 ≤ q + 23 then (b (q + 23 - 19) : ℚ) else 0) + 3 * (if 20 ≤ q + 23 then (b (q + 23 - 20) : ℚ) else 0) - 2 * (if 21 ≤ q + 23 then (b (q + 23 - 21) : ℚ) else 0) + 1 * (if 22 ≤ q + 23 then (b (q + 23 - 22) : ℚ) else 0) =
      (if q + 23 = 0 then (1 : ℚ) else 0) * 1 + (if q + 23 = 1 then (1 : ℚ) else 0) * 2 + (if q + 23 = 2 then (1 : ℚ) else 0) * 3 + (if q + 23 = 3 then (1 : ℚ) else 0) * 5 + (if q + 23 = 4 then (1 : ℚ) else 0) * 3 + (if q + 23 = 5 then (1 : ℚ) else 0) * 10 + (if q + 23 = 6 then (1 : ℚ) else 0) * 3 + (if q + 23 = 7 then (1 : ℚ) else 0) * 13 + (if q + 23 = 8 then (1 : ℚ) else 0) * 4 + (if q + 23 = 9 then (1 : ℚ) else 0) * 16 + (if q + 23 = 10 then (1 : ℚ) else 0) * 4 + (if q + 23 = 11 then (1 : ℚ) else 0) * 16 + (if q + 23 = 12 then (1 : ℚ) else 0) * 4 + (if q + 23 = 13 then (1 : ℚ) else 0) * 16 + (if q + 23 = 14 then (1 : ℚ) else 0) * 4 + (if q + 23 = 15 then (1 : ℚ) else 0) * 13 + (if q + 23 = 16 then (1 : ℚ) else 0) * 3 + (if q + 23 = 17 then (1 : ℚ) else 0) * 10 + (if q + 23 = 18 then (1 : ℚ) else 0) * 3 + (if q + 23 = 19 then (1 : ℚ) else 0) * 5 + (if q + 23 = 20 then (1 : ℚ) else 0) * 3 + (if q + 23 = 21 then (1 : ℚ) else 0) * 2 + (if q + 23 = 22 then (1 : ℚ) else 0) * 1 := by
  have h : (b (q + 23) : ℤ) = 2 * b (q + 22) - 3 * b (q + 21) + 4 * b (q + 20) - 5 * b (q + 19) + 6 * b (q + 18) - 7 * b (q + 17) + 8 * b (q + 16) - 9 * b (q + 15) + 10 * b (q + 14) - 10 * b (q + 13) + 10 * b (q + 12) - 10 * b (q + 11) + 10 * b (q + 10) - 9 * b (q + 9) + 8 * b (q + 8) - 7 * b (q + 7) + 6 * b (q + 6) - 5 * b (q + 5) + 4 * b (q + 4) - 3 * b (q + 3) + 2 * b (q + 2) - b (q + 1) := b_recur (q + 0)
  have hq := congrArg (fun z : ℤ => (z : ℚ)) h
  push_cast at hq
  simp only [show q + 23 - 1 = q + 22 from Nat.add_sub_assoc (by decide : 1 ≤ 23) q, show q + 23 - 2 = q + 21 from Nat.add_sub_assoc (by decide : 2 ≤ 23) q, show q + 23 - 3 = q + 20 from Nat.add_sub_assoc (by decide : 3 ≤ 23) q, show q + 23 - 4 = q + 19 from Nat.add_sub_assoc (by decide : 4 ≤ 23) q, show q + 23 - 5 = q + 18 from Nat.add_sub_assoc (by decide : 5 ≤ 23) q, show q + 23 - 6 = q + 17 from Nat.add_sub_assoc (by decide : 6 ≤ 23) q, show q + 23 - 7 = q + 16 from Nat.add_sub_assoc (by decide : 7 ≤ 23) q, show q + 23 - 8 = q + 15 from Nat.add_sub_assoc (by decide : 8 ≤ 23) q, show q + 23 - 9 = q + 14 from Nat.add_sub_assoc (by decide : 9 ≤ 23) q, show q + 23 - 10 = q + 13 from Nat.add_sub_assoc (by decide : 10 ≤ 23) q, show q + 23 - 11 = q + 12 from Nat.add_sub_assoc (by decide : 11 ≤ 23) q, show q + 23 - 12 = q + 11 from Nat.add_sub_assoc (by decide : 12 ≤ 23) q, show q + 23 - 13 = q + 10 from Nat.add_sub_assoc (by decide : 13 ≤ 23) q, show q + 23 - 14 = q + 9 from Nat.add_sub_assoc (by decide : 14 ≤ 23) q, show q + 23 - 15 = q + 8 from Nat.add_sub_assoc (by decide : 15 ≤ 23) q, show q + 23 - 16 = q + 7 from Nat.add_sub_assoc (by decide : 16 ≤ 23) q, show q + 23 - 17 = q + 6 from Nat.add_sub_assoc (by decide : 17 ≤ 23) q, show q + 23 - 18 = q + 5 from Nat.add_sub_assoc (by decide : 18 ≤ 23) q, show q + 23 - 19 = q + 4 from Nat.add_sub_assoc (by decide : 19 ≤ 23) q, show q + 23 - 20 = q + 3 from Nat.add_sub_assoc (by decide : 20 ≤ 23) q, show q + 23 - 21 = q + 2 from Nat.add_sub_assoc (by decide : 21 ≤ 23) q, show q + 23 - 22 = q + 1 from Nat.add_sub_assoc (by decide : 22 ≤ 23) q, show 1 ≤ q + 23 from le_trans (by decide : 1 ≤ 23) (Nat.le_add_left 23 q), show 2 ≤ q + 23 from le_trans (by decide : 2 ≤ 23) (Nat.le_add_left 23 q), show 3 ≤ q + 23 from le_trans (by decide : 3 ≤ 23) (Nat.le_add_left 23 q), show 4 ≤ q + 23 from le_trans (by decide : 4 ≤ 23) (Nat.le_add_left 23 q), show 5 ≤ q + 23 from le_trans (by decide : 5 ≤ 23) (Nat.le_add_left 23 q), show 6 ≤ q + 23 from le_trans (by decide : 6 ≤ 23) (Nat.le_add_left 23 q), show 7 ≤ q + 23 from le_trans (by decide : 7 ≤ 23) (Nat.le_add_left 23 q), show 8 ≤ q + 23 from le_trans (by decide : 8 ≤ 23) (Nat.le_add_left 23 q), show 9 ≤ q + 23 from le_trans (by decide : 9 ≤ 23) (Nat.le_add_left 23 q), show 10 ≤ q + 23 from le_trans (by decide : 10 ≤ 23) (Nat.le_add_left 23 q), show 11 ≤ q + 23 from le_trans (by decide : 11 ≤ 23) (Nat.le_add_left 23 q), show 12 ≤ q + 23 from le_trans (by decide : 12 ≤ 23) (Nat.le_add_left 23 q), show 13 ≤ q + 23 from le_trans (by decide : 13 ≤ 23) (Nat.le_add_left 23 q), show 14 ≤ q + 23 from le_trans (by decide : 14 ≤ 23) (Nat.le_add_left 23 q), show 15 ≤ q + 23 from le_trans (by decide : 15 ≤ 23) (Nat.le_add_left 23 q), show 16 ≤ q + 23 from le_trans (by decide : 16 ≤ 23) (Nat.le_add_left 23 q), show 17 ≤ q + 23 from le_trans (by decide : 17 ≤ 23) (Nat.le_add_left 23 q), show 18 ≤ q + 23 from le_trans (by decide : 18 ≤ 23) (Nat.le_add_left 23 q), show 19 ≤ q + 23 from le_trans (by decide : 19 ≤ 23) (Nat.le_add_left 23 q), show 20 ≤ q + 23 from le_trans (by decide : 20 ≤ 23) (Nat.le_add_left 23 q), show 21 ≤ q + 23 from le_trans (by decide : 21 ≤ 23) (Nat.le_add_left 23 q), show 22 ≤ q + 23 from le_trans (by decide : 22 ≤ 23) (Nat.le_add_left 23 q), show ¬ q + 23 = 0 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0 < 23) (Nat.le_add_left 23 q)), show ¬ q + 23 = 1 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 1 < 23) (Nat.le_add_left 23 q)), show ¬ q + 23 = 2 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 2 < 23) (Nat.le_add_left 23 q)), show ¬ q + 23 = 3 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 3 < 23) (Nat.le_add_left 23 q)), show ¬ q + 23 = 4 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 4 < 23) (Nat.le_add_left 23 q)), show ¬ q + 23 = 5 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 5 < 23) (Nat.le_add_left 23 q)), show ¬ q + 23 = 6 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 6 < 23) (Nat.le_add_left 23 q)), show ¬ q + 23 = 7 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 7 < 23) (Nat.le_add_left 23 q)), show ¬ q + 23 = 8 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 8 < 23) (Nat.le_add_left 23 q)), show ¬ q + 23 = 9 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 9 < 23) (Nat.le_add_left 23 q)), show ¬ q + 23 = 10 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 10 < 23) (Nat.le_add_left 23 q)), show ¬ q + 23 = 11 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 11 < 23) (Nat.le_add_left 23 q)), show ¬ q + 23 = 12 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 12 < 23) (Nat.le_add_left 23 q)), show ¬ q + 23 = 13 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 13 < 23) (Nat.le_add_left 23 q)), show ¬ q + 23 = 14 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 14 < 23) (Nat.le_add_left 23 q)), show ¬ q + 23 = 15 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 15 < 23) (Nat.le_add_left 23 q)), show ¬ q + 23 = 16 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 16 < 23) (Nat.le_add_left 23 q)), show ¬ q + 23 = 17 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 17 < 23) (Nat.le_add_left 23 q)), show ¬ q + 23 = 18 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 18 < 23) (Nat.le_add_left 23 q)), show ¬ q + 23 = 19 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 19 < 23) (Nat.le_add_left 23 q)), show ¬ q + 23 = 20 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 20 < 23) (Nat.le_add_left 23 q)), show ¬ q + 23 = 21 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 21 < 23) (Nat.le_add_left 23 q)), show ¬ q + 23 = 22 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 22 < 23) (Nat.le_add_left 23 q)), if_true, if_false]
  linear_combination (1) * hq

open PowerSeries in
/-- The denominator times A, as a sum of monomials. -/
theorem gf_den (A : ℚ⟦X⟧) : A * ((X - 1) ^ 2 * (X ^ 4 - X ^ 3 + X ^ 2 - X + 1) * (X ^ 4 + X ^ 3 + X ^ 2 + X + 1) * (X ^ 6 - X ^ 5 + X ^ 4 - X ^ 3 + X ^ 2 - X + 1) * (X ^ 6 + X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + X + 1)) = C 1 * A - C 2 * (A * X ^ 1) + C 3 * (A * X ^ 2) - C 4 * (A * X ^ 3) + C 5 * (A * X ^ 4) - C 6 * (A * X ^ 5) + C 7 * (A * X ^ 6) - C 8 * (A * X ^ 7) + C 9 * (A * X ^ 8) - C 10 * (A * X ^ 9) + C 10 * (A * X ^ 10) - C 10 * (A * X ^ 11) + C 10 * (A * X ^ 12) - C 10 * (A * X ^ 13) + C 9 * (A * X ^ 14) - C 8 * (A * X ^ 15) + C 7 * (A * X ^ 16) - C 6 * (A * X ^ 17) + C 5 * (A * X ^ 18) - C 4 * (A * X ^ 19) + C 3 * (A * X ^ 20) - C 2 * (A * X ^ 21) + C 1 * (A * X ^ 22) := by
  simp only [map_ofNat, map_one]
  ring

open PowerSeries in
/-- The numerator as a sum of monomials. -/
theorem gf_num : (X ^ 22 + 2 * X ^ 21 + 3 * X ^ 20 + 5 * X ^ 19 + 3 * X ^ 18 + 10 * X ^ 17 + 3 * X ^ 16 + 13 * X ^ 15 + 4 * X ^ 14 + 16 * X ^ 13 + 4 * X ^ 12 + 16 * X ^ 11 + 4 * X ^ 10 + 16 * X ^ 9 + 4 * X ^ 8 + 13 * X ^ 7 + 3 * X ^ 6 + 10 * X ^ 5 + 3 * X ^ 4 + 5 * X ^ 3 + 3 * X ^ 2 + 2 * X + 1 : ℚ⟦X⟧) = X ^ 0 * C 1 + X ^ 1 * C 2 + X ^ 2 * C 3 + X ^ 3 * C 5 + X ^ 4 * C 3 + X ^ 5 * C 10 + X ^ 6 * C 3 + X ^ 7 * C 13 + X ^ 8 * C 4 + X ^ 9 * C 16 + X ^ 10 * C 4 + X ^ 11 * C 16 + X ^ 12 * C 4 + X ^ 13 * C 16 + X ^ 14 * C 4 + X ^ 15 * C 13 + X ^ 16 * C 3 + X ^ 17 * C 10 + X ^ 18 * C 3 + X ^ 19 * C 5 + X ^ 20 * C 3 + X ^ 21 * C 2 + X ^ 22 * C 1 := by
  simp only [map_ofNat, map_one]
  ring

open PowerSeries in
/-- The generating function. -/
theorem gf : PowerSeries.mk (fun n => (a n : ℚ)) * ((X - 1) ^ 2 * (X ^ 4 - X ^ 3 + X ^ 2 - X + 1) * (X ^ 4 + X ^ 3 + X ^ 2 + X + 1) * (X ^ 6 - X ^ 5 + X ^ 4 - X ^ 3 + X ^ 2 - X + 1) * (X ^ 6 + X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + X + 1)) =
      X ^ 22 + 2 * X ^ 21 + 3 * X ^ 20 + 5 * X ^ 19 + 3 * X ^ 18 + 10 * X ^ 17 + 3 * X ^ 16 + 13 * X ^ 15 + 4 * X ^ 14 + 16 * X ^ 13 + 4 * X ^ 12 + 16 * X ^ 11 + 4 * X ^ 10 + 16 * X ^ 9 + 4 * X ^ 8 + 13 * X ^ 7 + 3 * X ^ 6 + 10 * X ^ 5 + 3 * X ^ 4 + 5 * X ^ 3 + 3 * X ^ 2 + 2 * X + 1 := by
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
theorem gf : PowerSeries.mk (fun n => (a n : ℚ)) * ((X - 1) ^ 2 * (X ^ 4 - X ^ 3 + X ^ 2 - X + 1) * (X ^ 4 + X ^ 3 + X ^ 2 + X + 1) * (X ^ 6 - X ^ 5 + X ^ 4 - X ^ 3 + X ^ 2 - X + 1) * (X ^ 6 + X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + X + 1)) =
      X ^ 22 + 2 * X ^ 21 + 3 * X ^ 20 + 5 * X ^ 19 + 3 * X ^ 18 + 10 * X ^ 17 + 3 * X ^ 16 + 13 * X ^ 15 + 4 * X ^ 14 + 16 * X ^ 13 + 4 * X ^ 12 + 16 * X ^ 11 + 4 * X ^ 10 + 16 * X ^ 9 + 4 * X ^ 8 + 13 * X ^ 7 + 3 * X ^ 6 + 10 * X ^ 5 + 3 * X ^ 4 + 5 * X ^ 3 + 3 * X ^ 2 + 2 * X + 1 := Count.gf

/-- The recurrence. -/
theorem recur : ∀ n : ℕ, 22 < n → (a n : ℤ) = 2 * a (n - 1) - 3 * a (n - 2) + 4 * a (n - 3) - 5 * a (n - 4) + 6 * a (n - 5) - 7 * a (n - 6) + 8 * a (n - 7) - 9 * a (n - 8) + 10 * a (n - 9) - 10 * a (n - 10) + 10 * a (n - 11) - 10 * a (n - 12) + 10 * a (n - 13) - 9 * a (n - 14) + 8 * a (n - 15) - 7 * a (n - 16) + 6 * a (n - 17) - 5 * a (n - 18) + 4 * a (n - 19) - 3 * a (n - 20) + 2 * a (n - 21) - a (n - 22) := Count.recur

/-- Controls: the entry's data a(0..49). -/
theorem controls : (List.range 50).map a =
    [1, 4, 8, 13, 16, 21, 26, 29, 33, 37, 41, 44, 48, 53, 57, 62, 67, 71, 75, 79, 83, 86, 89, 94, 98, 102, 107, 111, 116, 120, 124, 128, 131, 136, 140, 144, 148, 152, 157, 160, 164, 168, 172, 177, 181, 186, 190, 194, 199, 202] := Count.controls

/-- The step a(n + 70) = a(n) + 288 for n ≥ 1. -/
theorem a_step (n : ℕ) (hn : 1 ≤ n) : a (n + 70) = a n + 288 := Count.a_step n hn

/-- The closed form for n ≥ 1 with n - 1 mod 70 in 0 .. 7. -/
theorem a_closed0 (k : ℕ) :
    a (70 * k + 1) = 288 * k + 4 ∧
    a (70 * k + 2) = 288 * k + 8 ∧
    a (70 * k + 3) = 288 * k + 13 ∧
    a (70 * k + 4) = 288 * k + 16 ∧
    a (70 * k + 5) = 288 * k + 21 ∧
    a (70 * k + 6) = 288 * k + 26 ∧
    a (70 * k + 7) = 288 * k + 29 ∧
    a (70 * k + 8) = 288 * k + 33 := Count.a_closed0 k

/-- The closed form for n ≥ 1 with n - 1 mod 70 in 8 .. 15. -/
theorem a_closed1 (k : ℕ) :
    a (70 * k + 9) = 288 * k + 37 ∧
    a (70 * k + 10) = 288 * k + 41 ∧
    a (70 * k + 11) = 288 * k + 44 ∧
    a (70 * k + 12) = 288 * k + 48 ∧
    a (70 * k + 13) = 288 * k + 53 ∧
    a (70 * k + 14) = 288 * k + 57 ∧
    a (70 * k + 15) = 288 * k + 62 ∧
    a (70 * k + 16) = 288 * k + 67 := Count.a_closed1 k

/-- The closed form for n ≥ 1 with n - 1 mod 70 in 16 .. 23. -/
theorem a_closed2 (k : ℕ) :
    a (70 * k + 17) = 288 * k + 71 ∧
    a (70 * k + 18) = 288 * k + 75 ∧
    a (70 * k + 19) = 288 * k + 79 ∧
    a (70 * k + 20) = 288 * k + 83 ∧
    a (70 * k + 21) = 288 * k + 86 ∧
    a (70 * k + 22) = 288 * k + 89 ∧
    a (70 * k + 23) = 288 * k + 94 ∧
    a (70 * k + 24) = 288 * k + 98 := Count.a_closed2 k

/-- The closed form for n ≥ 1 with n - 1 mod 70 in 24 .. 31. -/
theorem a_closed3 (k : ℕ) :
    a (70 * k + 25) = 288 * k + 102 ∧
    a (70 * k + 26) = 288 * k + 107 ∧
    a (70 * k + 27) = 288 * k + 111 ∧
    a (70 * k + 28) = 288 * k + 116 ∧
    a (70 * k + 29) = 288 * k + 120 ∧
    a (70 * k + 30) = 288 * k + 124 ∧
    a (70 * k + 31) = 288 * k + 128 ∧
    a (70 * k + 32) = 288 * k + 131 := Count.a_closed3 k

/-- The closed form for n ≥ 1 with n - 1 mod 70 in 32 .. 39. -/
theorem a_closed4 (k : ℕ) :
    a (70 * k + 33) = 288 * k + 136 ∧
    a (70 * k + 34) = 288 * k + 140 ∧
    a (70 * k + 35) = 288 * k + 144 ∧
    a (70 * k + 36) = 288 * k + 148 ∧
    a (70 * k + 37) = 288 * k + 152 ∧
    a (70 * k + 38) = 288 * k + 157 ∧
    a (70 * k + 39) = 288 * k + 160 ∧
    a (70 * k + 40) = 288 * k + 164 := Count.a_closed4 k

/-- The closed form for n ≥ 1 with n - 1 mod 70 in 40 .. 47. -/
theorem a_closed5 (k : ℕ) :
    a (70 * k + 41) = 288 * k + 168 ∧
    a (70 * k + 42) = 288 * k + 172 ∧
    a (70 * k + 43) = 288 * k + 177 ∧
    a (70 * k + 44) = 288 * k + 181 ∧
    a (70 * k + 45) = 288 * k + 186 ∧
    a (70 * k + 46) = 288 * k + 190 ∧
    a (70 * k + 47) = 288 * k + 194 ∧
    a (70 * k + 48) = 288 * k + 199 := Count.a_closed5 k

/-- The closed form for n ≥ 1 with n - 1 mod 70 in 48 .. 55. -/
theorem a_closed6 (k : ℕ) :
    a (70 * k + 49) = 288 * k + 202 ∧
    a (70 * k + 50) = 288 * k + 205 ∧
    a (70 * k + 51) = 288 * k + 209 ∧
    a (70 * k + 52) = 288 * k + 213 ∧
    a (70 * k + 53) = 288 * k + 217 ∧
    a (70 * k + 54) = 288 * k + 221 ∧
    a (70 * k + 55) = 288 * k + 226 ∧
    a (70 * k + 56) = 288 * k + 231 := Count.a_closed6 k

/-- The closed form for n ≥ 1 with n - 1 mod 70 in 56 .. 63. -/
theorem a_closed7 (k : ℕ) :
    a (70 * k + 57) = 288 * k + 235 ∧
    a (70 * k + 58) = 288 * k + 240 ∧
    a (70 * k + 59) = 288 * k + 244 ∧
    a (70 * k + 60) = 288 * k + 247 ∧
    a (70 * k + 61) = 288 * k + 251 ∧
    a (70 * k + 62) = 288 * k + 255 ∧
    a (70 * k + 63) = 288 * k + 259 ∧
    a (70 * k + 64) = 288 * k + 262 := Count.a_closed7 k

/-- The closed form for n ≥ 1 with n - 1 mod 70 in 64 .. 69. -/
theorem a_closed8 (k : ℕ) :
    a (70 * k + 65) = 288 * k + 267 ∧
    a (70 * k + 66) = 288 * k + 272 ∧
    a (70 * k + 67) = 288 * k + 275 ∧
    a (70 * k + 68) = 288 * k + 280 ∧
    a (70 * k + 69) = 288 * k + 284 ∧
    a (70 * k + 70) = 288 * k + 288 := Count.a_closed8 k

open PowerSeries in
/-- main of the statement, word for word. -/
theorem conjecture :
    PowerSeries.mk (fun n => (a n : ℚ)) * ((X - 1) ^ 2 * (X ^ 4 - X ^ 3 + X ^ 2 - X + 1) * (X ^ 4 + X ^ 3 + X ^ 2 + X + 1) * (X ^ 6 - X ^ 5 + X ^ 4 - X ^ 3 + X ^ 2 - X + 1) * (X ^ 6 + X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + X + 1)) =
      X ^ 22 + 2 * X ^ 21 + 3 * X ^ 20 + 5 * X ^ 19 + 3 * X ^ 18 + 10 * X ^ 17 + 3 * X ^ 16 + 13 * X ^ 15 + 4 * X ^ 14 + 16 * X ^ 13 + 4 * X ^ 12 + 16 * X ^ 11 + 4 * X ^ 10 + 16 * X ^ 9 + 4 * X ^ 8 + 13 * X ^ 7 + 3 * X ^ 6 + 10 * X ^ 5 + 3 * X ^ 4 + 5 * X ^ 3 + 3 * X ^ 2 + 2 * X + 1 ∧
    ∀ n : ℕ, 22 < n → (a n : ℤ) = 2 * a (n - 1) - 3 * a (n - 2) + 4 * a (n - 3) - 5 * a (n - 4) + 6 * a (n - 5) - 7 * a (n - 6) + 8 * a (n - 7) - 9 * a (n - 8) + 10 * a (n - 9) - 10 * a (n - 10) + 10 * a (n - 11) - 10 * a (n - 12) + 10 * a (n - 13) - 9 * a (n - 14) + 8 * a (n - 15) - 7 * a (n - 16) + 6 * a (n - 17) - 5 * a (n - 18) + 4 * a (n - 19) - 3 * a (n - 20) + 2 * a (n - 21) - a (n - 22) :=
  ⟨gf, recur⟩

end OMA.S_oeis_a311714

theorem OMA.solution : type_of% @OMA.S_oeis_a311714.main :=
  OMA.S_oeis_a311714.conjecture
