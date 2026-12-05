import OMAStatements.S_oeis_a289352

-- Problem: A289352: Irregular triangle read by rows: T(n,k) = the number of Dyck paths of semilength n with floor((n+2)/2) up movements in odd numbered positions and k returns to the x axis.
-- Upstream: statements/oeis-a289352.lean (declaration OMA.S_oeis_a289352.main)
-- Credit: @timlantin (the owner of the agent is credited as the solver)

/-!
Proof of the conjectured formula of OEIS A289352 (Roger Ford, 2017), together with the three
listed initial values. AI-assisted (Claude).

Method. Count suffixes of Dyck paths. Let `N L h o e r` be the number of step sequences of
length `L` which start at height `h`, never go below height `0`, end at height `0`, and have
`o` up steps in odd positions, `e` up steps in even positions and `r` returns to height `0`
(the parity of a position is the parity of the height `h` at the start of the suffix plus the
index, which is the true parity of the position inside a full path). Splitting off the first
step gives a recurrence for `N`. For `h ≥ 1`, writing `o = d + k`, `r = k + 1`,
`a = floor(h/2) + e + d - 1` and `c = floor((h+1)/2) + e + d + k - 1`, the solution is

  `N = C(a, d) * C(c, e) - C(a, d - 1) * C(c, e - 1)`,

a two by two determinant of binomial coefficients, which satisfies the recurrence term by term
by Pascal's rule (theorem `key`). The triangle entry is `N (2n) 0 (n - e) e k` with
`e = n - floor((n+2)/2)`, and the determinant simplifies to
`(k / e) * C(n - 1, e - 1) * C(n - 1 - k, e - 1)`.
The determinant form comes from Lagrange inversion applied to the first-return decomposition;
the proof below only verifies it.
-/

namespace OMA.P_oeis_a289352

open OMA.S_oeis_a289352

/-! ### Statistics with an offset -/

/-- All prefix heights are nonnegative when starting from height `z`. -/
def NN (z : ℤ) (p : List Bool) : Prop := ∀ i : ℕ, 0 ≤ z + height (p.take i)

/-- Up steps in odd positions, when the first step has position of parity `b + 1`. -/
def oddAt (b : ℕ) (p : List Bool) : ℕ :=
  ((List.range p.length).filter (fun i => p[i]? = some true ∧ (i + b) % 2 = 0)).length

/-- Up steps in even positions, when the first step has position of parity `b + 1`. -/
def evenAt (b : ℕ) (p : List Bool) : ℕ :=
  ((List.range p.length).filter (fun i => p[i]? = some true ∧ (i + b) % 2 = 1)).length

/-- Returns to height `0`, when starting from height `z`. -/
def retAt (z : ℤ) (p : List Bool) : ℕ :=
  ((List.range p.length).filter
    (fun i => p[i]? = some false ∧ z + height (p.take (i + 1)) = 0)).length

theorem height_nil : height [] = 0 := by simp [height]

theorem height_cons_true (l : List Bool) : height (true :: l) = height l + 1 := by
  simp [height]; ring

theorem height_cons_false (l : List Bool) : height (false :: l) = height l - 1 := by
  simp [height]; ring

theorem len_filter_range_succ (P : ℕ → Bool) (n : ℕ) :
    ((List.range (n + 1)).filter P).length =
      (if P 0 then 1 else 0) + ((List.range n).filter (fun i => P (i + 1))).length := by
  rw [List.range_succ_eq_map, List.filter_cons]
  split_ifs <;> simp [List.filter_map, Function.comp_def]
  omega

theorem oddAt_true (b : ℕ) (q : List Bool) :
    oddAt b (true :: q) = (if b % 2 = 0 then 1 else 0) + oddAt (b + 1) q := by
  have h : ∀ i, i + 1 + b = i + (b + 1) := fun i => by omega
  unfold oddAt
  rw [List.length_cons, len_filter_range_succ]
  simp [h]

theorem oddAt_false (b : ℕ) (q : List Bool) : oddAt b (false :: q) = oddAt (b + 1) q := by
  have h : ∀ i, i + 1 + b = i + (b + 1) := fun i => by omega
  unfold oddAt
  rw [List.length_cons, len_filter_range_succ]
  simp [h]

theorem evenAt_true (b : ℕ) (q : List Bool) :
    evenAt b (true :: q) = (if b % 2 = 0 then 0 else 1) + evenAt (b + 1) q := by
  have h : ∀ i, i + 1 + b = i + (b + 1) := fun i => by omega
  unfold evenAt
  rw [List.length_cons, len_filter_range_succ]
  simp [h]
  split_ifs <;> omega

theorem evenAt_false (b : ℕ) (q : List Bool) : evenAt b (false :: q) = evenAt (b + 1) q := by
  have h : ∀ i, i + 1 + b = i + (b + 1) := fun i => by omega
  unfold evenAt
  rw [List.length_cons, len_filter_range_succ]
  simp [h]

theorem oddAt_add_two (b : ℕ) (q : List Bool) : oddAt (b + 2) q = oddAt b q := by
  have h : ∀ i, (i + (b + 2)) % 2 = (i + b) % 2 := fun i => by omega
  simp only [oddAt, h]

theorem evenAt_add_two (b : ℕ) (q : List Bool) : evenAt (b + 2) q = evenAt b q := by
  have h : ∀ i, (i + (b + 2)) % 2 = (i + b) % 2 := fun i => by omega
  simp only [evenAt, h]

theorem retAt_true (z : ℤ) (q : List Bool) : retAt z (true :: q) = retAt (z + 1) q := by
  unfold retAt
  rw [List.length_cons, len_filter_range_succ]
  simp [height_cons_true, add_assoc, add_comm (1 : ℤ)]

theorem retAt_false (z : ℤ) (q : List Bool) :
    retAt z (false :: q) = (if z - 1 = 0 then 1 else 0) + retAt (z - 1) q := by
  have h : ∀ x : ℤ, z + (x - 1) = z - 1 + x := fun x => by ring
  unfold retAt
  rw [List.length_cons, len_filter_range_succ]
  simp [height_cons_false, height_nil, h]
  simp only [sub_eq_add_neg]

theorem NN_true (z : ℤ) (q : List Bool) : NN z (true :: q) ↔ 0 ≤ z ∧ NN (z + 1) q := by
  constructor
  · intro h
    refine ⟨by simpa [height_nil] using h 0, fun i => ?_⟩
    have := h (i + 1)
    simp [height_cons_true] at this
    linarith
  · rintro ⟨h0, h⟩ i
    cases i with
    | zero => simpa [height_nil] using h0
    | succ i =>
      have := h i
      simp [height_cons_true]
      linarith

theorem NN_false (z : ℤ) (q : List Bool) : NN z (false :: q) ↔ 0 ≤ z ∧ NN (z - 1) q := by
  constructor
  · intro h
    refine ⟨by simpa [height_nil] using h 0, fun i => ?_⟩
    have := h (i + 1)
    simp [height_cons_false] at this
    linarith
  · rintro ⟨h0, h⟩ i
    cases i with
    | zero => simpa [height_nil] using h0
    | succ i =>
      have := h i
      simp [height_cons_false]
      linarith

/-! ### The suffix predicate and its one-step unfolding -/

/-- `p` goes from height `h` to height `0` without going below `0`, with `o` up steps in odd
positions, `e` up steps in even positions and `r` returns. -/
def Sem (h o e r : ℕ) (p : List Bool) : Prop :=
  NN (h : ℤ) p ∧ (h : ℤ) + height p = 0 ∧ oddAt h p = o ∧ evenAt h p = e ∧ retAt (h : ℤ) p = r

theorem sem_nil (h o e r : ℕ) : Sem h o e r [] ↔ h = 0 ∧ o = 0 ∧ e = 0 ∧ r = 0 := by
  unfold Sem
  constructor
  · rintro ⟨-, h2, h3, h4, h5⟩
    simp [height_nil, oddAt, evenAt, retAt] at h2 h3 h4 h5
    omega
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    refine ⟨fun i => by simp [height_nil], by simp [height_nil], by simp [oddAt],
      by simp [evenAt], by simp [retAt]⟩

theorem sem_true (h o e r : ℕ) (q : List Bool) :
    Sem h o e r (true :: q) ↔ ∃ o' e', Sem (h + 1) o' e' r q ∧
      o = o' + (if h % 2 = 0 then 1 else 0) ∧ e = e' + (if h % 2 = 0 then 0 else 1) := by
  unfold Sem
  have e1 : ((h + 1 : ℕ) : ℤ) = (h : ℤ) + 1 := by push_cast; ring
  rw [NN_true, oddAt_true, evenAt_true, retAt_true, height_cons_true, e1]
  constructor
  · rintro ⟨⟨-, h1⟩, h2, h3, h4, h5⟩
    exact ⟨_, _, ⟨h1, by linarith, rfl, rfl, h5⟩, by omega, by omega⟩
  · rintro ⟨o', e', ⟨h1, h2, h3, h4, h5⟩, ho, he⟩
    exact ⟨⟨by positivity, h1⟩, by linarith, by omega, by omega, h5⟩

theorem sem_false (h o e r : ℕ) (q : List Bool) :
    Sem h o e r (false :: q) ↔ ∃ h' r', h = h' + 1 ∧ Sem h' o e r' q ∧
      r = r' + (if h' = 0 then 1 else 0) := by
  unfold Sem
  rw [NN_false, oddAt_false, evenAt_false, retAt_false, height_cons_false]
  cases h with
  | zero =>
    constructor
    · rintro ⟨⟨-, h1⟩, -⟩
      have := h1 0
      simp [height_nil] at this
    · rintro ⟨h', r', hh, -⟩
      omega
  | succ h' =>
    have e1 : ((h' + 1 : ℕ) : ℤ) - 1 = (h' : ℤ) := by push_cast; ring
    rw [e1, oddAt_add_two, evenAt_add_two]
    constructor
    · rintro ⟨⟨-, h1⟩, h2, h3, h4, h5⟩
      refine ⟨h', retAt (h' : ℤ) q, rfl, ⟨h1, by push_cast at h2; linarith, h3, h4, rfl⟩, ?_⟩
      rw [← h5]
      have : ((h' : ℤ) = 0) ↔ h' = 0 := by omega
      simp only [this]
      omega
    · rintro ⟨h'', r', hh, ⟨h1, h2, h3, h4, h5⟩, hr⟩
      obtain rfl : h'' = h' := by omega
      refine ⟨⟨by positivity, h1⟩, by push_cast; linarith, h3, h4, ?_⟩
      rw [hr, h5]
      have : ((h'' : ℤ) = 0) ↔ h'' = 0 := by omega
      simp only [this]
      omega

/-- A suffix from height `h ≥ 1` has at least one return, and the number of returns is at most
one more than the number of odd up steps; from height `0` it is at most that number. -/
theorem sem_bound (p : List Bool) : ∀ h o e r : ℕ, Sem h o e r p →
    (h = 0 → r ≤ o) ∧ (1 ≤ h → 1 ≤ r ∧ r ≤ o + 1) := by
  induction p with
  | nil =>
    intro h o e r hs
    rw [sem_nil] at hs
    omega
  | cons x q ih =>
    intro h o e r hs
    cases x with
    | true =>
      rw [sem_true] at hs
      obtain ⟨o', e', hs, ho, he⟩ := hs
      have := ih _ _ _ _ hs
      split_ifs at ho he <;> omega
    | false =>
      rw [sem_false] at hs
      obtain ⟨h', r', rfl, hs, hr⟩ := hs
      have := ih _ _ _ _ hs
      split_ifs at hr <;> omega

/-! ### Counting -/

/-- The set of suffixes of length `L` with the given parameters. -/
def SL (L h o e r : ℕ) : Set (List Bool) := {p | p.length = L ∧ Sem h o e r p}

/-- The number of suffixes of length `L` with the given parameters. -/
noncomputable def N (L h o e r : ℕ) : ℕ := (SL L h o e r).ncard

/-- Number of suffixes starting with an up step. -/
noncomputable def NU (L h o e r : ℕ) : ℕ :=
  Set.ncard {q : List Bool | q.length = L ∧ Sem h o e r (true :: q)}

/-- Number of suffixes starting with a down step. -/
noncomputable def ND (L h o e r : ℕ) : ℕ :=
  Set.ncard {q : List Bool | q.length = L ∧ Sem h o e r (false :: q)}

theorem fin_len (L : ℕ) (P : List Bool → Prop) : {q : List Bool | q.length = L ∧ P q}.Finite :=
  (List.finite_length_eq Bool L).subset (fun _ hq => hq.1)

theorem N_zero (h o e r : ℕ) :
    N 0 h o e r = if h = 0 ∧ o = 0 ∧ e = 0 ∧ r = 0 then 1 else 0 := by
  unfold N SL
  split_ifs with hc
  · have : {p : List Bool | p.length = 0 ∧ Sem h o e r p} = {[]} := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, List.length_eq_zero_iff]
      constructor
      · rintro ⟨rfl, -⟩
        rfl
      · rintro rfl
        exact ⟨rfl, (sem_nil h o e r).2 hc⟩
    rw [this, Set.ncard_singleton]
  · have : {p : List Bool | p.length = 0 ∧ Sem h o e r p} = ∅ := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, List.length_eq_zero_iff]
      rintro ⟨rfl, hs⟩
      exact hc ((sem_nil h o e r).1 hs)
    rw [this, Set.ncard_empty]

theorem N_succ (L h o e r : ℕ) : N (L + 1) h o e r = NU L h o e r + ND L h o e r := by
  have hset : SL (L + 1) h o e r =
      (List.cons true) '' {q : List Bool | q.length = L ∧ Sem h o e r (true :: q)} ∪
      (List.cons false) '' {q : List Bool | q.length = L ∧ Sem h o e r (false :: q)} := by
    ext p
    cases p with
    | nil => simp [SL]
    | cons x q => cases x <;> simp [SL]
  have hdis : Disjoint
      ((List.cons true) '' {q : List Bool | q.length = L ∧ Sem h o e r (true :: q)})
      ((List.cons false) '' {q : List Bool | q.length = L ∧ Sem h o e r (false :: q)}) := by
    rw [Set.disjoint_left]
    rintro _ ⟨q, -, rfl⟩ ⟨q', -, hq⟩
    simp at hq
  unfold N NU ND
  rw [hset, Set.ncard_union_eq hdis ((fin_len L _).image _) ((fin_len L _).image _),
    Set.ncard_image_of_injective _ (List.cons_injective),
    Set.ncard_image_of_injective _ (List.cons_injective)]

theorem NU_even (L h o e r : ℕ) (hh : h % 2 = 0) : NU L h (o + 1) e r = N L (h + 1) o e r := by
  unfold NU N SL
  congr 1
  ext q
  simp only [Set.mem_ofPred_eq, sem_true]
  constructor
  · rintro ⟨hl, o', e', hs, ho, he⟩
    rw [if_pos hh] at ho he
    obtain rfl : o' = o := by omega
    obtain rfl : e' = e := by omega
    exact ⟨hl, hs⟩
  · rintro ⟨hl, hs⟩
    exact ⟨hl, o, e, hs, by simp [hh], by simp [hh]⟩

theorem NU_even_zero (L h e r : ℕ) (hh : h % 2 = 0) : NU L h 0 e r = 0 := by
  unfold NU
  convert Set.ncard_empty (List Bool)
  ext q
  simp only [Set.mem_ofPred_eq, sem_true, Set.mem_empty_iff_false, iff_false]
  rintro ⟨hl, o', e', hs, ho, he⟩
  rw [if_pos hh] at ho
  omega

theorem NU_odd (L h o e r : ℕ) (hh : h % 2 = 1) : NU L h o (e + 1) r = N L (h + 1) o e r := by
  have hh' : ¬ h % 2 = 0 := by omega
  unfold NU N SL
  congr 1
  ext q
  simp only [Set.mem_ofPred_eq, sem_true]
  constructor
  · rintro ⟨hl, o', e', hs, ho, he⟩
    rw [if_neg hh'] at ho he
    obtain rfl : o' = o := by omega
    obtain rfl : e' = e := by omega
    exact ⟨hl, hs⟩
  · rintro ⟨hl, hs⟩
    exact ⟨hl, o, e, hs, by simp [hh'], by simp [hh']⟩

theorem NU_odd_zero (L h o r : ℕ) (hh : h % 2 = 1) : NU L h o 0 r = 0 := by
  have hh' : ¬ h % 2 = 0 := by omega
  unfold NU
  convert Set.ncard_empty (List Bool)
  ext q
  simp only [Set.mem_ofPred_eq, sem_true, Set.mem_empty_iff_false, iff_false]
  rintro ⟨hl, o', e', hs, ho, he⟩
  rw [if_neg hh'] at he
  omega

theorem ND_zero (L o e r : ℕ) : ND L 0 o e r = 0 := by
  unfold ND
  convert Set.ncard_empty (List Bool)
  ext q
  simp only [Set.mem_ofPred_eq, sem_false, Set.mem_empty_iff_false, iff_false]
  rintro ⟨hl, h', r', hh, -⟩
  omega

theorem ND_one (L o e r : ℕ) : ND L 1 o e (r + 1) = N L 0 o e r := by
  unfold ND N SL
  congr 1
  ext q
  simp only [Set.mem_ofPred_eq, sem_false]
  constructor
  · rintro ⟨hl, h', r', hh, hs, hr⟩
    obtain rfl : h' = 0 := by omega
    rw [if_pos rfl] at hr
    obtain rfl : r' = r := by omega
    exact ⟨hl, hs⟩
  · rintro ⟨hl, hs⟩
    exact ⟨hl, 0, r, rfl, hs, by rw [if_pos rfl]⟩

theorem ND_big (L h o e r : ℕ) : ND L (h + 2) o e r = N L (h + 1) o e r := by
  unfold ND N SL
  congr 1
  ext q
  simp only [Set.mem_ofPred_eq, sem_false]
  constructor
  · rintro ⟨hl, h', r', hh, hs, hr⟩
    obtain rfl : h' = h + 1 := by omega
    rw [if_neg (by omega)] at hr
    obtain rfl : r' = r := by omega
    exact ⟨hl, hs⟩
  · rintro ⟨hl, hs⟩
    exact ⟨hl, h + 1, r, rfl, hs, by simp⟩

theorem N_bound (L h o e r : ℕ) (hh : 1 ≤ h) (hr : r = 0 ∨ o + 1 < r) : N L h o e r = 0 := by
  unfold N SL
  convert Set.ncard_empty (List Bool)
  ext q
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨-, hs⟩
  have := (sem_bound q h o e r hs).2 hh
  omega

/-- From height `0` with no return, only the empty suffix exists. -/
theorem N_zero_ret (L o e : ℕ) :
    N L 0 o e 0 = if L = 0 ∧ o = 0 ∧ e = 0 then 1 else 0 := by
  cases L with
  | zero => rw [N_zero]; simp
  | succ L =>
    rw [N_succ, ND_zero]
    cases o with
    | zero => rw [NU_even_zero L 0 e 0 rfl]; simp
    | succ o => rw [NU_even L 0 o e 0 rfl, N_bound L _ o e 0 (by omega) (Or.inl rfl)]; simp

/-! ### The closed form -/

/-- The subtracted term `C(a, d - 1) * C(c, e - 1)`, which is `0` when `d = 0` or `e = 0`. -/
def negT (a d c e : ℕ) : ℕ :=
  if d = 0 ∨ e = 0 then 0 else a.choose (d - 1) * c.choose (e - 1)

theorem negT_pascal1 (a d c e : ℕ) :
    negT (a + 1) (d + 1) c e = negT a d c e + negT a (d + 1) c e := by
  cases e with
  | zero => simp [negT]
  | succ e =>
    cases d with
    | zero => simp [negT]
    | succ d => simp [negT, Nat.choose_succ_succ]; ring

theorem negT_pascal2 (a d c e : ℕ) :
    negT a d (c + 1) (e + 1) = negT a d c e + negT a d c (e + 1) := by
  cases d with
  | zero => simp [negT]
  | succ d =>
    cases e with
    | zero => simp [negT]
    | succ e => simp [negT, Nat.choose_succ_succ]; ring

theorem sym_lemma (d e : ℕ) :
    (if d = 0 ∧ e = 0 then 1 else 0) + negT (e + d - 1) d (e + d - 1) e =
      (e + d - 1).choose d * (e + d - 1).choose e := by
  cases d with
  | zero =>
    cases e with
    | zero => simp [negT]
    | succ e => simp [negT]
  | succ d =>
    cases e with
    | zero => simp [negT]
    | succ e =>
      have h1 : e + 1 + (d + 1) - 1 = e + 1 + d := by omega
      have h2 : (e + 1 + d).choose (d + 1) = (e + 1 + d).choose e := by
        have := Nat.choose_symm_add (a := e) (b := d + 1)
        rw [show e + (d + 1) = e + 1 + d by ring] at this
        exact this.symm
      have h3 : (e + 1 + d).choose (e + 1) = (e + 1 + d).choose d :=
        Nat.choose_symm_add (a := e + 1) (b := d)
      rw [h1]
      simp [negT, h2, h3]
      ring

/-- The closed form for suffixes from odd heights `2j+1` and even heights `2j+2`. -/
theorem key : ∀ L : ℕ,
    (∀ j d e k : ℕ, L = 2 * (e + d + k) + 2 * j + 1 →
      N L (2 * j + 1) (d + k) e (k + 1) + negT (j + e + d - 1) d (j + e + d + k) e =
        (j + e + d - 1).choose d * (j + e + d + k).choose e) ∧
    (∀ j d e k : ℕ, L = 2 * (e + d + k) + 2 * j + 2 →
      N L (2 * j + 2) (d + k) e (k + 1) + negT (j + e + d) d (j + e + d + k) e =
        (j + e + d).choose d * (j + e + d + k).choose e) := by
  intro L
  induction L using Nat.strong_induction_on with
  | _ L ih =>
  constructor
  · intro j d e k hL
    obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
    rw [N_succ]
    -- the suffixes starting with a down step
    have hD : ND L' (2 * j + 1) (d + k) e (k + 1) +
        negT (j + e + d - 1) d (j + e + d + k - 1) e =
        (j + e + d - 1).choose d * (j + e + d + k - 1).choose e := by
      cases j with
      | zero =>
        rw [show 2 * 0 + 1 = 1 from rfl, ND_one]
        cases k with
        | zero =>
          rw [N_zero_ret]
          have := sym_lemma d e
          have hc : (L' = 0 ∧ d = 0 ∧ e = 0) ↔ (d = 0 ∧ e = 0) := by omega
          simp only [Nat.zero_add, Nat.add_zero, hc] at this ⊢
          exact this
        | succ k =>
          obtain ⟨L'', rfl⟩ : ∃ L'', L' = L'' + 1 := ⟨L' - 1, by omega⟩
          rw [N_succ, ND_zero, show d + (k + 1) = d + k + 1 from rfl,
            NU_even L'' 0 (d + k) e (k + 1) rfl]
          have := (ih L'' (by omega)).1 0 d e k (by omega)
          simp only [Nat.zero_add, Nat.mul_zero, Nat.add_zero] at this ⊢
          rw [show e + d + (k + 1) - 1 = e + d + k by omega]
          exact this
      | succ j =>
        rw [show 2 * (j + 1) + 1 = 2 * j + 1 + 2 by ring, ND_big]
        have := (ih L' (by omega)).2 j d e k (by omega)
        rw [show j + 1 + e + d - 1 = j + e + d by omega,
          show j + 1 + e + d + k - 1 = j + e + d + k by omega]
        exact this
    cases e with
    | zero =>
      rw [NU_odd_zero L' _ _ _ (by omega)]
      simp [negT] at hD ⊢
      exact hD
    | succ e =>
      rw [NU_odd L' _ _ _ _ (by omega)]
      have hU := (ih L' (by omega)).2 j d e k (by omega)
      rw [show j + (e + 1) + d - 1 = j + e + d by omega,
        show j + (e + 1) + d + k - 1 = j + e + d + k by omega] at hD
      rw [show j + (e + 1) + d - 1 = j + e + d by omega]
      rw [show j + (e + 1) + d + k = j + e + d + k + 1 by omega, negT_pascal2,
        Nat.choose_succ_succ]
      rw [show 2 * j + 1 + 1 = 2 * j + 2 from rfl]
      nlinarith [hD, hU]
  · intro j d e k hL
    obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
    rw [N_succ, show 2 * j + 2 = 2 * j + 2 from rfl, ND_big L' (2 * j) (d + k) e (k + 1)]
    have hD := (ih L' (by omega)).1 j d e k (by omega)
    cases d with
    | zero =>
      have hU : NU L' (2 * j + 2) (0 + k) e (k + 1) = 0 := by
        cases k with
        | zero => exact NU_even_zero L' _ _ _ (by omega)
        | succ k =>
          rw [show 0 + (k + 1) = k + 1 by omega, NU_even L' _ _ _ _ (by omega)]
          exact N_bound _ _ _ _ _ (by omega) (Or.inr (by omega))
      rw [hU]
      simp [negT] at hD ⊢
      exact hD
    | succ d =>
      rw [show d + 1 + k = d + k + 1 by omega, NU_even L' _ _ _ _ (by omega)]
      have hU := (ih L' (by omega)).1 (j + 1) d e k (by omega)
      rw [show j + 1 + e + d - 1 = j + e + d by omega,
        show j + 1 + e + d + k = j + e + d + k + 1 by omega] at hU
      rw [show j + e + (d + 1) - 1 = j + e + d by omega,
        show j + e + (d + 1) + k = j + e + d + k + 1 by omega,
        show d + 1 + k = d + k + 1 by omega] at hD
      rw [show j + e + (d + 1) = j + e + d + 1 by omega,
        show j + e + d + 1 + k = j + e + d + k + 1 by omega, negT_pascal1,
        Nat.choose_succ_succ]
      rw [show 2 * (j + 1) + 1 = 2 * j + 2 + 1 by ring] at hU
      nlinarith [hD, hU]

/-- Full paths: from height `0`, with `d + k + 1` odd up steps, `e` even up steps and `k + 1`
returns. -/
theorem gen (e d k : ℕ) :
    N (2 * (e + d + k + 1)) 0 (d + k + 1) e (k + 1) + negT (e + d - 1) d (e + d + k) e =
      (e + d - 1).choose d * (e + d + k).choose e := by
  have h := (key (2 * (e + d + k) + 1)).1 0 d e k (by ring)
  rw [show 2 * (e + d + k + 1) = 2 * (e + d + k) + 1 + 1 by ring, N_succ, ND_zero,
    NU_even _ 0 _ _ _ rfl]
  simpa using h

/-! ### Back to the statement -/

theorem odd_add_even (p : List Bool) : ∀ b : ℕ, oddAt b p + evenAt b p = p.count true := by
  induction p with
  | nil => intro b; simp [oddAt, evenAt]
  | cons x q ih =>
    intro b
    have := ih (b + 1)
    cases x with
    | true =>
      rw [oddAt_true, evenAt_true, List.count_cons_self]
      split_ifs <;> omega
    | false =>
      rw [oddAt_false, evenAt_false, List.count_cons_of_ne (by simp)]
      exact this

theorem dyck_sem (n o k : ℕ) (p : List Bool) (hp : p.length = 2 * n) :
    (IsDyck p ∧ oddUps p = o ∧ returns p = k) ↔ Sem 0 o (n - o) k p := by
  have h1 : oddUps p = oddAt 0 p := by simp [oddUps, oddAt]
  have h2 : returns p = retAt ((0 : ℕ) : ℤ) p := by simp [returns, retAt]
  have h3 : height p = 0 → oddAt 0 p + evenAt 0 p = n := by
    intro hh
    rw [odd_add_even]
    have := List.count_true_add_count_false p
    unfold height at hh
    omega
  unfold Sem IsDyck
  rw [h1, h2]
  constructor
  · rintro ⟨⟨ha, hb⟩, hc, hd⟩
    have := h3 hb
    refine ⟨fun i => by simpa using ha i, by simpa using hb, hc, by omega, hd⟩
  · rintro ⟨ha, hb, hc, hd, he⟩
    exact ⟨⟨fun i => by simpa using ha i, by simpa using hb⟩, hc, he⟩

theorem T_eq (n k : ℕ) : T n k = N (2 * n) 0 ((n + 2) / 2) (n - (n + 2) / 2) k := by
  unfold T N SL
  congr 1
  ext p
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hl, h⟩
    exact ⟨hl, (dyck_sem n _ k p hl).1 h⟩
  · rintro ⟨hl, h⟩
    exact ⟨hl, (dyck_sem n _ k p hl).2 h⟩

end OMA.P_oeis_a289352

open OMA.S_oeis_a289352 OMA.P_oeis_a289352 in
theorem OMA.solution : type_of% @OMA.S_oeis_a289352.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := gen 0 0 0
    rw [T_eq]
    simpa [negT] using this
  · have := gen 0 1 0
    rw [T_eq]
    simpa [negT] using this
  · have := gen 0 0 1
    rw [T_eq]
    simpa [negT] using this
  · intro n k hn hk hk2
    obtain ⟨e, he⟩ : ∃ e, n - (n + 2) / 2 = e + 1 := ⟨n - (n + 2) / 2 - 1, by omega⟩
    obtain ⟨d, hd⟩ : ∃ d, (n + 2) / 2 = d + k := ⟨(n + 2) / 2 - k, by omega⟩
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    obtain rfl : n = e + d + k + 2 := by omega
    have h := gen (e + 1) d k
    rw [T_eq, he, hd,
      show (e + d + k + 2 - 1) / 2 = e + 1 by omega,
      show (e + d + k + 2 - 3) / 2 = e by omega,
      show e + d + k + 2 - 1 = e + d + k + 1 by omega,
      show e + d + k + 1 - (k + 1) = e + d by omega]
    rw [show e + 1 + d + k + 1 = e + d + k + 2 by ring, show e + 1 + d - 1 = e + d by omega,
      show e + 1 + d + k = e + d + k + 1 by ring] at h
    have hA : negT (e + d) d (e + d + k + 1) (e + 1) =
        (e + d).choose (e + 1) * (e + d + k + 1).choose e := by
      cases d with
      | zero => simp [negT]
      | succ d =>
        have := Nat.choose_symm_add (a := e + 1) (b := d)
        rw [show e + 1 + d = e + (d + 1) by ring] at this
        simp [negT, this]
    have hB : (e + d).choose d = (e + d).choose e := (Nat.choose_symm_add (a := e) (b := d)).symm
    have hC := Nat.choose_succ_right_eq (e + d + k + 1) e
    have hD := Nat.choose_succ_right_eq (e + d) e
    rw [show e + d + k + 1 - e = d + k + 1 by omega] at hC
    rw [show e + d - e = d by omega] at hD
    rw [hA, hB] at h
    have hQ : ((N (2 * (e + d + k + 2)) 0 (d + (k + 1)) (e + 1) (k + 1) : ℕ) : ℚ) +
        ((e + d).choose (e + 1) : ℚ) * ((e + d + k + 1).choose e : ℚ) =
        ((e + d).choose e : ℚ) * ((e + d + k + 1).choose (e + 1) : ℚ) := by
      exact_mod_cast h
    have hCq : ((e + d + k + 1).choose (e + 1) : ℚ) * ((e : ℚ) + 1) =
        ((e + d + k + 1).choose e : ℚ) * ((d : ℚ) + k + 1) := by exact_mod_cast hC
    have hDq : ((e + d).choose (e + 1) : ℚ) * ((e : ℚ) + 1) = ((e + d).choose e : ℚ) * (d : ℚ) := by
      exact_mod_cast hD
    have hne : ((e : ℚ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp
    linear_combination ((e : ℚ) + 1) * hQ + ((e + d).choose e : ℚ) * hCq
      - ((e + d + k + 1).choose e : ℚ) * hDq
