import OMAStatements.S_mo_186923

-- Problem: Large subsets of the hypercube with no right angle (MathOverflow 186923)
-- Upstream: formal-conjectures statements/mo-186923.lean (declaration OMA.S_mo_186923.main)
-- Disproof: the statement fails for n = 7. A right-angle-free subset of {0,1}^7 has at most
-- 9 < 2^(7/2) = 11.31... points. After a translation (0 in C) and a permutation of coordinates
-- (a nonzero point of least weight w becomes 1^w 0^(7-w)) an exhaustive search over the
-- remaining points (bit codes below 128) shows that no 10 points exist.

namespace OMA.P186923

/-- `x - z` and `y - z` have a common nonzero coordinate (bit codes). -/
def ip (a b c : ℕ) : Bool := ((a ^^^ c) &&& (b ^^^ c)) != 0

/-- No right angle at any of the three points. -/
def okp (a b c : ℕ) : Bool := ip a b c && ip c b a && ip c a b

def compat (cur : List ℕ) (v c : ℕ) : Bool := cur.all (fun a => okp a v c)

def loop (f : List ℕ → List ℕ → Bool) (cur : List ℕ) : List ℕ → Bool
  | [] => true
  | v :: rest => f (v :: cur) (rest.filter (compat cur v)) && loop f cur rest

/-- `go k cur cands = true` certifies that `cur` has no extension by `k` elements of `cands`. -/
def go : ℕ → List ℕ → List ℕ → Bool
  | 0 => fun _ _ => false
  | k + 1 => fun cur cands => decide (cands.length ≤ k) || loop (go k) cur cands

def wt (c : ℕ) : ℕ := ((List.range 7).filter (fun i => c.testBit i)).length

def cands (w : ℕ) : List ℕ :=
  ((List.range 128).filter (fun v => decide (w ≤ wt v) && (v != 0) && (v != 2 ^ w - 1))).filter
    (compat [0] (2 ^ w - 1))

theorem loop_sound (U : ℕ → Prop)
    (hU : ∀ a b c, U a → U b → U c → a ≠ c → b ≠ c → ip a b c = true)
    (f : List ℕ → List ℕ → Bool) (k : ℕ)
    (hf : ∀ cur cands e, f cur cands = true → e.length = k → e.Sublist cands →
      (cur ++ e).Nodup → (∀ x ∈ cur ++ e, U x) → False) :
    ∀ cands cur e, loop f cur cands = true → e.length = k + 1 → e.Sublist cands →
      (cur ++ e).Nodup → (∀ x ∈ cur ++ e, U x) → False := by
  intro cands
  induction cands with
  | nil =>
    intro cur e _ hlen hsub _ _
    have : e = [] := List.sublist_nil.mp hsub
    subst this
    simp at hlen
  | cons v rest ih =>
    intro cur e hl hlen hsub hnd hmem
    simp only [loop, Bool.and_eq_true] at hl
    obtain ⟨h1, h2⟩ := hl
    cases hsub with
    | cons _ hs => exact ih cur e h2 hlen hs hnd hmem
    | cons_cons _ hs =>
      rename_i e'
      have hperm : (cur ++ v :: e').Perm ((v :: cur) ++ e') := by
        exact List.perm_middle
      have hnd' : ((v :: cur) ++ e').Nodup := hperm.nodup_iff.mp hnd
      have hmem' : ∀ x ∈ (v :: cur) ++ e', U x := fun x hx => hmem x (hperm.mem_iff.mpr hx)
      have hvU : U v := hmem v (by simp)
      have hpred : ∀ c ∈ e', compat cur v c = true := by
        intro c hc
        simp only [compat, List.all_eq_true]
        intro a ha
        have haU : U a := hmem a (by simp [ha])
        have hcU : U c := hmem c (by simp [hc])
        have hnd2 := hnd
        rw [List.nodup_append] at hnd2
        obtain ⟨_, hnd3, hdis⟩ := hnd2
        have hav : a ≠ v := hdis a ha v (by simp)
        have hac : a ≠ c := hdis a ha c (by simp [hc])
        have hvc : v ≠ c := by
          rw [List.nodup_cons] at hnd3
          intro h
          exact hnd3.1 (h ▸ hc)
        simp only [okp, Bool.and_eq_true]
        exact ⟨⟨hU a v c haU hvU hcU hac hvc, hU c v a hcU hvU haU hac.symm hav.symm⟩,
          hU c a v hcU haU hvU hvc.symm hav⟩
      have hs' : e'.Sublist (rest.filter (compat cur v)) := by
        have := hs.filter (compat cur v)
        rwa [List.filter_eq_self.mpr hpred] at this
      have hlen' : e'.length = k := by simpa using hlen
      exact hf (v :: cur) _ e' h1 hlen' hs' hnd' hmem'

theorem go_sound (U : ℕ → Prop)
    (hU : ∀ a b c, U a → U b → U c → a ≠ c → b ≠ c → ip a b c = true) :
    ∀ k cur cands e, go k cur cands = true → e.length = k → e.Sublist cands →
      (cur ++ e).Nodup → (∀ x ∈ cur ++ e, U x) → False := by
  intro k
  induction k with
  | zero =>
    intro cur cands e h
    simp [go] at h
  | succ k ih =>
    intro cur cands e h hlen hsub hnd hmem
    simp only [go, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · have := hsub.length_le
      omega
    · exact loop_sound U hU (go k) k ih cands cur e h hlen hsub hnd hmem

def loopPre (f : List ℕ → List ℕ → Bool) (cur : List ℕ) : List ℕ → List ℕ → Bool
  | [], _ => true
  | v :: r, l2 => f (v :: cur) ((r ++ l2).filter (compat cur v)) && loopPre f cur r l2

theorem loop_append (f : List ℕ → List ℕ → Bool) (cur : List ℕ) :
    ∀ l1 l2 : List ℕ, loop f cur (l1 ++ l2) = (loopPre f cur l1 l2 && loop f cur l2) := by
  intro l1
  induction l1 with
  | nil => intro l2; simp [loopPre]
  | cons v r ih => intro l2; simp [loopPre, loop, ih, Bool.and_assoc]

theorem split (f : List ℕ → List ℕ → Bool) (cur l : List ℕ) (a d : ℕ)
    (h1 : loopPre f cur ((l.drop a).take d) (l.drop (a + d)) = true)
    (h2 : loop f cur (l.drop (a + d)) = true) : loop f cur (l.drop a) = true := by
  have e : l.drop a = (l.drop a).take d ++ l.drop (a + d) := by
    rw [← List.drop_drop, List.take_append_drop]
  rw [e, loop_append, Bool.and_eq_true]
  exact ⟨h1, h2⟩

theorem go_succ (k : ℕ) (cur cands : List ℕ) :
    go (k + 1) cur cands = (decide (cands.length ≤ k) || loop (go k) cur cands) := rfl

theorem of_loop (cur cands : List ℕ) (h : loop (go 7) cur (cands.drop 0) = true) :
    go 8 cur cands = true := by
  have h' : loop (go 7) cur cands = true := by simpa using h
  rw [show (8 : ℕ) = 7 + 1 from rfl, go_succ, h', Bool.or_true]


set_option maxHeartbeats 0 in
theorem s1 : go 8 [2 ^ 1 - 1, 0] (cands 1) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem s2 : go 8 [2 ^ 2 - 1, 0] (cands 2) = true := by
  apply of_loop
  iterate 48
    refine split _ _ _ _ 1 ?_ ?_
    · as_aux_lemma => decide +kernel
  decide +kernel

set_option maxHeartbeats 0 in
theorem s3 : go 8 [2 ^ 3 - 1, 0] (cands 3) = true := by
  apply of_loop
  iterate 58
    refine split _ _ _ _ 1 ?_ ?_
    · as_aux_lemma => decide +kernel
  decide +kernel

set_option maxHeartbeats 0 in
theorem s4 : go 8 [2 ^ 4 - 1, 0] (cands 4) = true := by
  apply of_loop
  iterate 37
    refine split _ _ _ _ 1 ?_ ?_
    · as_aux_lemma => decide +kernel
  decide +kernel

set_option maxHeartbeats 0 in
theorem s5 : go 8 [2 ^ 5 - 1, 0] (cands 5) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem s6 : go 8 [2 ^ 6 - 1, 0] (cands 6) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem s7 : go 8 [2 ^ 7 - 1, 0] (cands 7) = true := by
  decide +kernel

theorem search : ∀ w : ℕ, 1 ≤ w → w ≤ 7 → go 8 [2 ^ w - 1, 0] (cands w) = true := by
  intro w h1 h7
  interval_cases w
  · exact s1
  · exact s2
  · exact s3
  · exact s4
  · exact s5
  · exact s6
  · exact s7

/-- The code-level statement. -/
theorem core (S : Finset ℕ) (w : ℕ) (h1 : 1 ≤ w) (h7 : w ≤ 7) (h0 : 0 ∈ S)
    (hy : 2 ^ w - 1 ∈ S) (hlt : ∀ c ∈ S, c < 128) (hw : ∀ c ∈ S, c ≠ 0 → w ≤ wt c)
    (hU : ∀ a b c, a ∈ S → b ∈ S → c ∈ S → a ≠ c → b ≠ c → ip a b c = true)
    (hcard : 10 ≤ S.card) : False := by
  have hy0 : 2 ^ w - 1 ≠ 0 := by
    have : 2 ^ 1 ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) h1
    omega
  set R : Finset ℕ := (S.erase 0).erase (2 ^ w - 1) with hR
  have hRcard : 8 ≤ R.card := by
    have e1 : (S.erase 0).card = S.card - 1 := Finset.card_erase_of_mem h0
    have e2 : R.card = (S.erase 0).card - 1 :=
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hy0, hy⟩)
    omega
  have hRmem : ∀ c, c ∈ R ↔ c ≠ 2 ^ w - 1 ∧ c ≠ 0 ∧ c ∈ S := by
    intro c
    simp [hR, Finset.mem_erase]
  have hRc : ∀ c ∈ R, c ∈ cands w := by
    intro c hc
    obtain ⟨c1, c2, c3⟩ := (hRmem c).mp hc
    simp only [cands, List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
      bne_iff_ne, ne_eq, compat, List.all_cons, List.all_nil, Bool.and_true, okp]
    refine ⟨⟨hlt c c3, ⟨hw c c3 c2, c2⟩, c1⟩, ⟨hU 0 _ c h0 hy c3 (Ne.symm c2) (Ne.symm c1),
      hU c _ 0 c3 hy h0 c2 hy0⟩, hU c 0 _ c3 h0 hy c1 (Ne.symm hy0)⟩
  have hnd : (cands w).Nodup := (List.nodup_range.filter _).filter _
  set e : List ℕ := (cands w).filter (fun c => decide (c ∈ R)) with he
  have hend : e.Nodup := hnd.filter _
  have hefin : e.toFinset = R := by
    ext c
    simp only [he, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨hRc c h, h⟩⟩
  have helen : 8 ≤ e.length := by
    rw [← List.toFinset_card_of_nodup hend, hefin]
    exact hRcard
  have hemem : ∀ c ∈ e, c ≠ 2 ^ w - 1 ∧ c ≠ 0 ∧ c ∈ S := by
    intro c hc
    have : c ∈ e.toFinset := List.mem_toFinset.mpr hc
    rw [hefin] at this
    exact (hRmem c).mp this
  have hsub : (e.take 8).Sublist (cands w) :=
    (List.take_sublist 8 e).trans List.filter_sublist
  have hlen : (e.take 8).length = 8 := by
    rw [List.length_take]
    omega
  have htmem : ∀ c ∈ e.take 8, c ≠ 2 ^ w - 1 ∧ c ≠ 0 ∧ c ∈ S :=
    fun c hc => hemem c (List.mem_of_mem_take hc)
  have hnd2 : ([2 ^ w - 1, 0] ++ e.take 8).Nodup := by
    rw [List.nodup_append]
    refine ⟨by simp [hy0], (List.take_sublist 8 e).nodup hend, ?_⟩
    intro a ha b hb hab
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    obtain ⟨b1, b2, _⟩ := htmem b hb
    rcases ha with ha | ha
    · exact b1 (hab ▸ ha)
    · exact b2 (hab ▸ ha)
  have hmem2 : ∀ x ∈ [2 ^ w - 1, 0] ++ e.take 8, x ∈ S := by
    intro x hx
    simp only [List.cons_append, List.nil_append, List.mem_cons] at hx
    rcases hx with hx | hx | hx
    · exact hx ▸ hy
    · exact hx ▸ h0
    · exact (htmem x hx).2.2
  exact go_sound (fun c => c ∈ S) hU 8 [2 ^ w - 1, 0] (cands w) (e.take 8) (search w h1 h7)
    hlen hsub hnd2 hmem2

/-! ### Encoding of binary vectors -/

def encB (b : Fin 7 → Bool) : ℕ := ∑ i : Fin 7, if b i then 2 ^ (i : ℕ) else 0

theorem encB_spec : ∀ b : Fin 7 → Bool,
    (∀ i : Fin 7, (encB b).testBit i = b i) ∧ encB b < 128 ∧
      wt (encB b) = (Finset.univ.filter (fun i => b i = true)).card := by
  decide +kernel

theorem encB_lt : ∀ w : Fin 8, encB (fun i => decide ((i : ℕ) < (w : ℕ))) = 2 ^ (w : ℕ) - 1 := by
  decide +kernel

abbrev V := Fin 7 → ℤ

def enc (x : V) : ℕ := encB (fun i => decide (x i = 1))

def wv (x : V) : ℕ := (Finset.univ.filter (fun i => x i = 1)).card

def Bin (x : V) : Prop := ∀ i, x i = 0 ∨ x i = 1

def Good (C : Finset V) : Prop :=
  (∀ x ∈ C, Bin x) ∧ ∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C, x ≠ z → y ≠ z →
    ∑ i, (x i - z i) * (y i - z i) ≠ 0

/-- Nine explicit binary vectors attain the upper bound. -/
def sample (a : Fin 9) (i : Fin 7) : ℤ :=
  if ((![0, 3, 122, 102, 85, 73, 49, 45, 30] a : ℕ).testBit i) then 1 else 0

theorem attained : ∃ C : Finset V, C.card = 9 ∧ Good C := by
  refine ⟨Finset.univ.image sample, by decide +kernel, ?_, ?_⟩
  · simp only [Finset.forall_mem_image, Finset.mem_univ, true_implies]
    intro a i
    simp [sample]
  · simp only [Finset.forall_mem_image, Finset.mem_univ, true_implies]
    decide +kernel

theorem wt_enc (x : V) : wt (enc x) = wv x := by
  rw [enc, (encB_spec _).2.2, wv]
  congr 1
  ext i
  simp

theorem enc_inj {x y : V} (hx : Bin x) (hy : Bin y) (h : enc x = enc y) : x = y := by
  funext i
  have h1 := (encB_spec (fun i => decide (x i = 1))).1 i
  have h2 := (encB_spec (fun i => decide (y i = 1))).1 i
  rw [enc] at h
  rw [enc] at h
  rw [h, h2] at h1
  have h3 : (y i = 1) ↔ (x i = 1) := by simpa using h1
  rcases hx i with a | a <;> rcases hy i with b | b
  · rw [a, b]
  · exact absurd (h3.mp b) (by rw [a]; norm_num)
  · exact absurd (h3.mpr a) (by rw [b]; norm_num)
  · rw [a, b]

theorem ip_enc {x y z : V} (hx : Bin x) (hy : Bin y) (hz : Bin z)
    (h : ∑ i, (x i - z i) * (y i - z i) ≠ 0) : ip (enc x) (enc y) (enc z) = true := by
  by_contra hc
  apply h
  have h0 : (enc x ^^^ enc z) &&& (enc y ^^^ enc z) = 0 := by
    simpa [ip] using hc
  apply Finset.sum_eq_zero
  intro i _
  have hb := congrArg (fun m => m.testBit (i : ℕ)) h0
  simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at hb
  have ex := (encB_spec (fun i => decide (x i = 1))).1 i
  have ey := (encB_spec (fun i => decide (y i = 1))).1 i
  have ez := (encB_spec (fun i => decide (z i = 1))).1 i
  rw [enc, enc, enc, ex, ey, ez] at hb
  rcases hx i with a | a <;> rcases hy i with b | b <;> rcases hz i with c | c <;>
    simp [a, b, c] at hb ⊢

theorem transport (C : Finset V) (g : V → V) (hinj : Function.Injective g)
    (hbin : ∀ x, Bin x → Bin (g x))
    (hsum : ∀ x y z : V, ∑ i, (g x i - g z i) * (g y i - g z i) = ∑ i, (x i - z i) * (y i - z i))
    (hC : Good C) : Good (C.image g) ∧ (C.image g).card = C.card := by
  refine ⟨⟨?_, ?_⟩, Finset.card_image_of_injective C hinj⟩
  · intro x hx
    obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hx
    exact hbin x' (hC.1 x' hx')
  · intro x hx y hy z hz hxz hyz
    obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨z', hz', rfl⟩ := Finset.mem_image.mp hz
    rw [hsum]
    exact hC.2 x' hx' y' hy' z' hz' (fun h => hxz (h ▸ rfl)) (fun h => hyz (h ▸ rfl))

/-- Translation by a binary vector. -/
def tr (z0 : V) (x : V) : V := fun i => if z0 i = 0 then x i else 1 - x i

theorem exists_perm (y : V) : ∃ σ : Equiv.Perm (Fin 7), ∀ i, (y (σ i) = 1 ↔ (i : ℕ) < wv y) := by
  have hcard : Fintype.card {i : Fin 7 // (i : ℕ) < wv y} = Fintype.card {i : Fin 7 // y i = 1} := by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    have hle : wv y ≤ 7 := by
      have := Finset.card_le_univ (Finset.univ.filter (fun i : Fin 7 => y i = 1))
      simpa [wv] using this
    have key : ∀ w : Fin 8, (Finset.univ.filter (fun i : Fin 7 => (i : ℕ) < (w : ℕ))).card = w := by
      decide
    have := key ⟨wv y, by omega⟩
    simpa [wv] using this
  let e := Fintype.equivOfCardEq hcard
  refine ⟨e.extendSubtype, fun i => ?_⟩
  constructor
  · intro h
    by_contra hn
    exact e.extendSubtype_not_mem i hn h
  · intro h
    exact e.extendSubtype_mem i h

theorem no10 (C : Finset V) (hC : Good C) (hcard : 10 ≤ C.card) : False := by
  -- translation
  have hne : C.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨z0, hz0⟩ := hne
  have hz0b : Bin z0 := hC.1 z0 hz0
  have htinv : ∀ x, tr z0 (tr z0 x) = x := by
    intro x
    funext i
    simp only [tr]
    split_ifs <;> ring
  obtain ⟨hC1, hcard1⟩ := transport C (tr z0) (Function.LeftInverse.injective htinv)
    (by
      intro x hx i
      simp only [tr]
      split_ifs
      · exact hx i
      · rcases hx i with a | a <;> simp [a])
    (by
      intro x y z
      apply Finset.sum_congr rfl
      intro i _
      simp only [tr]
      split_ifs <;> ring) hC
  set C1 := C.image (tr z0) with hC1def
  have h01 : (0 : V) ∈ C1 := by
    refine Finset.mem_image.mpr ⟨z0, hz0, ?_⟩
    funext i
    simp only [tr, Pi.zero_apply]
    rcases hz0b i with a | a <;> simp [a]
  -- least weight
  have hne1 : (C1.erase 0).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_erase_of_mem h01]
    omega
  obtain ⟨y, hy, hymin⟩ := Finset.exists_min_image (C1.erase 0) wv hne1
  obtain ⟨hy0, hy1⟩ := Finset.mem_erase.mp hy
  obtain ⟨σ, hσ⟩ := exists_perm y
  -- permutation
  obtain ⟨hC2, hcard2⟩ := transport C1 (fun x => x ∘ σ)
    (by
      intro a b hab
      funext i
      have := congrFun hab (σ.symm i)
      simpa using this)
    (by
      intro x hx i
      exact hx (σ i))
    (by
      intro x y z
      exact Equiv.sum_comp σ (fun i => (x i - z i) * (y i - z i))) hC1
  set C2 := C1.image (fun x => x ∘ σ) with hC2def
  have hwv : ∀ x : V, wv (x ∘ σ) = wv x := by
    intro x
    simp only [wv, Finset.card_filter, Function.comp_apply]
    exact Equiv.sum_comp σ (fun i => if x i = 1 then 1 else 0)
  have hwle : wv y ≤ 7 := by
    have := Finset.card_le_univ (Finset.univ.filter (fun i : Fin 7 => y i = 1))
    simpa [wv] using this
  have hwpos : 1 ≤ wv y := by
    by_contra hn
    apply hy0
    funext i
    have : wv y = 0 := by omega
    have hi : y i ≠ 1 := by
      intro h1
      have hmem : i ∈ Finset.univ.filter (fun i : Fin 7 => y i = 1) := by simp [h1]
      have : 0 < wv y := Finset.card_pos.mpr ⟨i, hmem⟩
      omega
    rcases hC1.1 y hy1 i with a | a
    · simpa using a
    · exact absurd a hi
  have hency : enc (y ∘ σ) = 2 ^ (wv y) - 1 := by
    have := encB_lt ⟨wv y, by omega⟩
    simp only at this
    rw [← this, enc]
    congr 1
    funext i
    simp only [Function.comp_apply]
    exact decide_eq_decide.mpr (hσ i)
  have henc0 : enc (0 : V) = 0 := by
    simp [enc, encB]
  -- codes
  have hinjOn : Set.InjOn enc (C2 : Set V) := by
    intro a ha b hb hab
    exact enc_inj (hC2.1 a ha) (hC2.1 b hb) hab
  refine core (C2.image enc) (wv y) hwpos hwle ?_ ?_ ?_ ?_ ?_ ?_
  · exact Finset.mem_image.mpr ⟨0, Finset.mem_image.mpr ⟨0, h01, rfl⟩, henc0⟩
  · exact Finset.mem_image.mpr ⟨y ∘ σ, Finset.mem_image.mpr ⟨y, hy1, rfl⟩, hency⟩
  · intro c hc
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hc
    exact (encB_spec _).2.1
  · intro c hc hc0
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨x1, hx1, rfl⟩ := Finset.mem_image.mp hx
    rw [wt_enc]
    show wv y ≤ wv (x1 ∘ σ)
    rw [hwv]
    apply hymin
    refine Finset.mem_erase.mpr ⟨?_, hx1⟩
    rintro rfl
    exact hc0 henc0
  · intro a b c ha hb hc hac hbc
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hc
    exact ip_enc (hC2.1 x hx) (hC2.1 y' hy') (hC2.1 z hz)
      (hC2.2 x hx y' hy' z hz (fun h => hac (h ▸ rfl)) (fun h => hbc (h ▸ rfl)))
  · rw [Finset.card_image_of_injOn hinjOn, hcard2, hcard1]
    exact hcard

end OMA.P186923

open OMA.P186923 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_186923.main) := by
  intro h
  obtain ⟨C, hbin, hcard, hval⟩ := h 7 (by norm_num)
  have hgood : Good C := ⟨hbin, hval⟩
  have h10 : 10 ≤ C.card := by
    by_contra hn
    have hle : (C.card : ℝ) ≤ 9 := by
      have : C.card ≤ 9 := by omega
      exact_mod_cast this
    have h2 : (2 : ℝ) ^ (((7 : ℕ) : ℝ) / 2) ≤ 9 := hcard.trans hle
    have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (((7 : ℕ) : ℝ) / 2) := by positivity
    have hsq : ((2 : ℝ) ^ (((7 : ℕ) : ℝ) / 2)) ^ 2 = 128 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    nlinarith
  exact no10 C hgood h10
