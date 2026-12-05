import OMAStatements.S_oeis_a233257
abbrev f6 := Fin 6
abbrev p6 := f6 × f6
abbrev a6 (n : ℕ) := Fin n → Fin 2 → f6

-- Problem: A233257: Number of 2 X n 0..5 arrays with no element x(i,j) adjacent to itself or value 5-x(i,j) horizontally or antidiagonally, top left element zero, and 1 appearing before 2 3 and 4, and 2 appearing before 3 in row major order (unlabelled 6-colorings with no clashing color pairs).
-- Upstream: formal-conjectures statements/oeis-a233257.lean:0 (declaration OMA.S_oeis_a233257.main)
-- Credit: @agchua (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
-- Proof idea: the order conditions say that the first of 1..4 to occur is 1 and the first of 2, 3
-- is 2; equivalently C1 (the first of 1..4 lies in {1,4}), C2 (every 4 has a 1 before it) and C3
-- (every 3 has a 2 before it). Each of the value maps (1 2)(4 3), (2 3), (1 4) keeps the clash
-- condition, and an involution argument (exactly one of x and its image satisfies the condition
-- unless the values concerned are absent) gives 2N(C1) = T + Z, 2N(C1 C3) = N(C1) + U and
-- 2N(C1 C3 C2) = N(C1 C3) + Z, so 8a = T + 2U + 5Z, where T, U, Z count the arrays without order
-- conditions with values in 0..5, in {0,1,4,5}, in {0,5}. Each is a transfer over columns split
-- by whether the two entries of the last column clash: T = 64*12^k, U = 8*4^k, Z = 0 at k+2
-- columns. Hence a(k+2) = 8*12^k + 2*4^k and a(1) = 3; the g.f. follows by comparing coefficients.

open OMA.S_oeis_a233257

theorem bef_lt (n : ℕ) (i i' : Fin 2) (j j' : Fin n)
    (h : i'.val < i.val ∨ (i'.val = i.val ∧ j'.val < j.val)) :
    i'.val * n + j'.val < i.val * n + j.val := by
  have hi : i.val < 2 := i.isLt
  have hj' : j'.val < n := j'.isLt
  rcases h with h | ⟨h1, h2⟩
  · have e1 : i'.val = 0 := by omega
    have e2 : i.val = 1 := by omega
    rw [e1, e2, Nat.zero_mul, Nat.one_mul, Nat.zero_add]
    exact Nat.lt_of_lt_of_le hj' (Nat.le_add_right n _)
  · rw [h1]
    exact Nat.add_lt_add_left h2 _

/-- The array with the map τ applied to every entry. -/
def mapA (n : ℕ) (τ : f6 → f6) (x : a6 n) : a6 n :=
  fun j i => τ (x j i)

theorem mapA_inv (n : ℕ) (τ : f6 → f6) (hτ : ∀ v, τ (τ v) = v)
    (x : a6 n) : mapA n τ (mapA n τ x) = x := by
  funext j i
  exact hτ (x j i)

/-- Every entry with V2 has an entry with V1 before it in row major order. -/
def FOq (n : ℕ) (V1 V2 : f6 → Bool) (x : a6 n) : Prop :=
  ∀ j : Fin n, ∀ i : Fin 2, V2 (x j i) = true →
    ∃ j' : Fin n, ∃ i' : Fin 2, (i'.val < i.val ∨ (i'.val = i.val ∧ j'.val < j.val)) ∧
      V1 (x j' i') = true

instance (n : ℕ) (V1 V2 : f6 → Bool) (x : a6 n) :
    Decidable (FOq n V1 V2 x) := by
  unfold FOq
  infer_instance

/-- No entry has V1 or V2. -/
def NoV (n : ℕ) (V1 V2 : f6 → Bool) (x : a6 n) : Prop :=
  ∀ j : Fin n, ∀ i : Fin 2, V1 (x j i) = false ∧ V2 (x j i) = false

instance (n : ℕ) (V1 V2 : f6 → Bool) (x : a6 n) :
    Decidable (NoV n V1 V2 x) := by
  unfold NoV
  infer_instance

theorem FO_or (n : ℕ) (V1 V2 : f6 → Bool) (τ : f6 → f6)
    (h12 : ∀ v, V1 (τ v) = V2 v) (h21 : ∀ v, V2 (τ v) = V1 v)
    (hdisj : ∀ v, V1 v = true → V2 v = true → False)
    (x : a6 n) : FOq n V1 V2 x ∨ FOq n V1 V2 (mapA n τ x) := by
  by_contra hc
  have h1 : ¬ FOq n V1 V2 x := fun h => hc (Or.inl h)
  have h2 : ¬ FOq n V1 V2 (mapA n τ x) := fun h => hc (Or.inr h)
  have e1 : ∃ j : Fin n, ∃ i : Fin 2, V2 (x j i) = true ∧ ∀ j' : Fin n, ∀ i' : Fin 2,
      (i'.val < i.val ∨ (i'.val = i.val ∧ j'.val < j.val)) → V1 (x j' i') = true → False := by
    by_contra hh
    apply h1
    intro j i hx
    by_contra hne
    exact hh ⟨j, i, hx, fun j' i' hb hx' => hne ⟨j', i', hb, hx'⟩⟩
  have e2 : ∃ j : Fin n, ∃ i : Fin 2, V1 (x j i) = true ∧ ∀ j' : Fin n, ∀ i' : Fin 2,
      (i'.val < i.val ∨ (i'.val = i.val ∧ j'.val < j.val)) → V2 (x j' i') = true → False := by
    by_contra hh
    apply h2
    intro j i hx
    by_contra hne
    exact hh ⟨j, i, (h21 (x j i)).symm.trans hx,
      fun j' i' hb hx' => hne ⟨j', i', hb, (h12 (x j' i')).trans hx'⟩⟩
  obtain ⟨j, i, hx, hb⟩ := e1
  obtain ⟨j2, i2, hx2, hb2⟩ := e2
  rcases lt_trichotomy i.val i2.val with hlt | heq | hgt
  · exact hb2 j i (Or.inl hlt) hx
  · rcases lt_trichotomy j.val j2.val with hlt' | heq' | hgt'
    · exact hb2 j i (Or.inr ⟨heq, hlt'⟩) hx
    · have ei : i = i2 := Fin.ext heq
      have ej : j = j2 := Fin.ext heq'
      subst ei ej
      exact hdisj _ hx2 hx
    · exact hb j2 i2 (Or.inr ⟨heq.symm, hgt'⟩) hx2
  · exact hb j2 i2 (Or.inl hgt) hx2

theorem FO_both (n : ℕ) (V1 V2 : f6 → Bool) (τ : f6 → f6)
    (h12 : ∀ v, V1 (τ v) = V2 v) (h21 : ∀ v, V2 (τ v) = V1 v)
    (x : a6 n) (h1 : FOq n V1 V2 x) (h2 : FOq n V1 V2 (mapA n τ x)) :
    NoV n V1 V2 x := by
  have key : ∀ m : ℕ, ∀ j : Fin n, ∀ i : Fin 2, i.val * n + j.val < m →
      V1 (x j i) = false ∧ V2 (x j i) = false := by
    intro m
    induction m with
    | zero =>
      intro j i h
      exact absurd h (Nat.not_lt_zero _)
    | succ m ih =>
      intro j i hm
      constructor
      · rw [Bool.eq_false_iff]
        intro hx
        obtain ⟨j', i', hb, hx'⟩ := h2 j i ((h21 (x j i)).trans hx)
        have hv : V2 (x j' i') = true := (h12 (x j' i')).symm.trans hx'
        exact Bool.false_ne_true ((ih j' i'
          (Nat.lt_of_lt_of_le (bef_lt n i i' j j' hb) (Nat.le_of_lt_succ hm))).2.symm.trans hv)
      · rw [Bool.eq_false_iff]
        intro hx
        obtain ⟨j', i', hb, hx'⟩ := h1 j i hx
        exact Bool.false_ne_true ((ih j' i'
          (Nat.lt_of_lt_of_le (bef_lt n i i' j j' hb) (Nat.le_of_lt_succ hm))).1.symm.trans hx')
  intro j i
  exact key _ j i (Nat.lt_succ_self _)

theorem FO_map (n : ℕ) (V1 V2 : f6 → Bool) (τ : f6 → f6)
    (hp1 : ∀ v, V1 (τ v) = V1 v) (hp2 : ∀ v, V2 (τ v) = V2 v) (x : a6 n) :
    FOq n V1 V2 (mapA n τ x) ↔ FOq n V1 V2 x := by
  constructor
  · intro h j i hx
    obtain ⟨j', i', hb, hx'⟩ := h j i ((hp2 (x j i)).trans hx)
    exact ⟨j', i', hb, (hp1 (x j' i')).symm.trans hx'⟩
  · intro h j i hx
    obtain ⟨j', i', hb, hx'⟩ := h j i ((hp2 (x j i)).symm.trans hx)
    exact ⟨j', i', hb, (hp1 (x j' i')).trans hx'⟩

/-- The involution argument: 2 N(FO) = |S| + N(no V1, V2). -/
theorem twiceFO (n : ℕ) (V1 V2 : f6 → Bool) (τ : f6 → f6) (hτ : ∀ v, τ (τ v) = v)
    (h12 : ∀ v, V1 (τ v) = V2 v) (h21 : ∀ v, V2 (τ v) = V1 v)
    (hdisj : ∀ v, V1 v = true → V2 v = true → False)
    (hfix : ∀ v, V1 v = false → V2 v = false → τ v = v)
    (S : Finset (a6 n)) (hS : ∀ x, x ∈ S → mapA n τ x ∈ S) :
    2 * (S.filter (FOq n V1 V2)).card = S.card + (S.filter (NoV n V1 V2)).card := by
  have hinj : Function.Injective (mapA n τ) := by
    intro x y hxy
    rw [← mapA_inv n τ hτ x, hxy, mapA_inv n τ hτ y]
  have hI : ((S.filter (FOq n V1 V2)).image (mapA n τ)).card = (S.filter (FOq n V1 V2)).card :=
    Finset.card_image_of_injective _ hinj
  have memI : ∀ y, y ∈ (S.filter (FOq n V1 V2)).image (mapA n τ) ↔
      y ∈ S ∧ FOq n V1 V2 (mapA n τ y) := by
    intro y
    rw [Finset.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [Finset.mem_filter] at hx
      rw [mapA_inv n τ hτ]
      exact ⟨hS x hx.1, hx.2⟩
    · rintro ⟨hy, hf⟩
      exact ⟨mapA n τ y, Finset.mem_filter.2 ⟨hS y hy, hf⟩, mapA_inv n τ hτ y⟩
  have hU : S.filter (FOq n V1 V2) ∪ (S.filter (FOq n V1 V2)).image (mapA n τ) = S := by
    ext y
    rw [Finset.mem_union, memI, Finset.mem_filter]
    constructor
    · rintro (⟨hy, -⟩ | ⟨hy, -⟩)
      · exact hy
      · exact hy
    · intro hy
      rcases FO_or n V1 V2 τ h12 h21 hdisj y with h | h
      · exact Or.inl ⟨hy, h⟩
      · exact Or.inr ⟨hy, h⟩
  have hN : S.filter (FOq n V1 V2) ∩ (S.filter (FOq n V1 V2)).image (mapA n τ) =
      S.filter (NoV n V1 V2) := by
    ext y
    rw [Finset.mem_inter, memI, Finset.mem_filter, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hy, h1⟩, -, h2⟩
      exact ⟨hy, FO_both n V1 V2 τ h12 h21 y h1 h2⟩
    · rintro ⟨hy, hz⟩
      have hf : FOq n V1 V2 y := fun j i hx => (Bool.false_ne_true ((hz j i).2.symm.trans hx)).elim
      have hs : mapA n τ y = y := by
        funext j i
        exact hfix (y j i) (hz j i).1 (hz j i).2
      refine ⟨⟨hy, hf⟩, hy, ?_⟩
      rw [hs]
      exact hf
  have hc := Finset.card_union_add_card_inter (S.filter (FOq n V1 V2))
    ((S.filter (FOq n V1 V2)).image (mapA n τ))
  rw [hU, hN, hI] at hc
  omega

theorem noClash_map (n : ℕ) (τ : f6 → f6) (hcl : ∀ u v, clash (τ u) (τ v) ↔ clash u v)
    (x : a6 n) : noClash n (mapA n τ x) ↔ noClash n x := by
  constructor
  · intro h j k hk
    obtain ⟨h1, h2⟩ := h j k hk
    exact ⟨fun i hc => h1 i ((hcl (x j i) (x k i)).2 hc), fun hc => h2 ((hcl (x j 1) (x k 0)).2 hc)⟩
  · intro h j k hk
    obtain ⟨h1, h2⟩ := h j k hk
    exact ⟨fun i hc => h1 i ((hcl (x j i) (x k i)).1 hc), fun hc => h2 ((hcl (x j 1) (x k 0)).1 hc)⟩

theorem tl_map (n : ℕ) (τ : f6 → f6) (h0 : ∀ v, τ v = 0 ↔ v = 0)
    (x : a6 n) : topLeftZero n (mapA n τ x) ↔ topLeftZero n x := by
  constructor
  · intro h j hj
    exact (h0 (x j 0)).1 (h j hj)
  · intro h j hj
    exact (h0 (x j 0)).2 (h j hj)

/-- The value sets and maps of the three involution steps. -/
def p1 (v : f6) : Bool := decide (v = 1)
def p4 (v : f6) : Bool := decide (v = 4)
def p2 (v : f6) : Bool := decide (v = 2)
def p3 (v : f6) : Bool := decide (v = 3)
def p14 (v : f6) : Bool := decide (v = 1 ∨ v = 4)
def p23 (v : f6) : Bool := decide (v = 2 ∨ v = 3)
def tA (v : f6) : f6 := if v = 1 then 4 else if v = 4 then 1 else v
def tB (v : f6) : f6 := if v = 2 then 3 else if v = 3 then 2 else v
def tC (v : f6) : f6 :=
  if v = 1 then 2 else if v = 2 then 1 else if v = 3 then 4 else if v = 4 then 3 else v

theorem tA_inv : ∀ v, tA (tA v) = v := by decide
theorem tB_inv : ∀ v, tB (tB v) = v := by decide
theorem tC_inv : ∀ v, tC (tC v) = v := by decide
theorem tA_cl : ∀ u v, clash (tA u) (tA v) ↔ clash u v := by decide
theorem tB_cl : ∀ u v, clash (tB u) (tB v) ↔ clash u v := by decide
theorem tC_cl : ∀ u v, clash (tC u) (tC v) ↔ clash u v := by decide
theorem tA_0 : ∀ v, tA v = 0 ↔ v = 0 := by decide
theorem tB_0 : ∀ v, tB v = 0 ↔ v = 0 := by decide
theorem tC_0 : ∀ v, tC v = 0 ↔ v = 0 := by decide
theorem tA_12 : ∀ v, p1 (tA v) = p4 v := by decide
theorem tA_21 : ∀ v, p4 (tA v) = p1 v := by decide
theorem tB_12 : ∀ v, p2 (tB v) = p3 v := by decide
theorem tB_21 : ∀ v, p3 (tB v) = p2 v := by decide
theorem tC_12 : ∀ v, p14 (tC v) = p23 v := by decide
theorem tC_21 : ∀ v, p23 (tC v) = p14 v := by decide
theorem dA : ∀ v, p1 v = true → p4 v = true → False := by decide
theorem dB : ∀ v, p2 v = true → p3 v = true → False := by decide
theorem dC : ∀ v, p14 v = true → p23 v = true → False := by decide
theorem fA : ∀ v, p1 v = false → p4 v = false → tA v = v := by decide
theorem fB : ∀ v, p2 v = false → p3 v = false → tB v = v := by decide
theorem fC : ∀ v, p14 v = false → p23 v = false → tC v = v := by decide
theorem tA_p14 : ∀ v, p14 (tA v) = p14 v := by decide
theorem tA_p23 : ∀ v, p23 (tA v) = p23 v := by decide
theorem tA_p2 : ∀ v, p2 (tA v) = p2 v := by decide
theorem tA_p3 : ∀ v, p3 (tA v) = p3 v := by decide
theorem tB_p14 : ∀ v, p14 (tB v) = p14 v := by decide
theorem tB_p23 : ∀ v, p23 (tB v) = p23 v := by decide
theorem oU : ∀ v, p2 v = false → p3 v = false → p23 v = false := by decide
theorem oZ1 : ∀ v, p1 v = false → p4 v = false → p14 v = false := by decide
theorem oZ2 : ∀ v, p23 v = false → p3 v = false := by decide
theorem oZ3 : ∀ v, p14 v = false → p1 v = false := by decide
theorem oZ4 : ∀ v, p14 v = false → p4 v = false := by decide

/-- The arrays without the order conditions. -/
def Tq (n : ℕ) : Finset (a6 n) :=
  Finset.univ.filter (fun x => noClash n x ∧ topLeftZero n x)

def N1 (n : ℕ) : Finset (a6 n) := (Tq n).filter (FOq n p14 p23)

def N13 (n : ℕ) : Finset (a6 n) := (N1 n).filter (FOq n p2 p3)

/-- Those with values in {0, 1, 4, 5}. -/
def Uq (n : ℕ) : Finset (a6 n) := (Tq n).filter (NoV n p2 p3)

/-- Those with values in {0, 5}. -/
def Zq (n : ℕ) : Finset (a6 n) := (Tq n).filter (NoV n p14 p23)

theorem memT (n : ℕ) (x : a6 n) :
    x ∈ Tq n ↔ noClash n x ∧ topLeftZero n x := by
  unfold Tq
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

theorem memN1 (n : ℕ) (x : a6 n) :
    x ∈ N1 n ↔ x ∈ Tq n ∧ FOq n p14 p23 x := by
  unfold N1
  exact Finset.mem_filter

theorem memN13 (n : ℕ) (x : a6 n) :
    x ∈ N13 n ↔ x ∈ N1 n ∧ FOq n p2 p3 x := by
  unfold N13
  exact Finset.mem_filter

theorem mapT (n : ℕ) (τ : f6 → f6) (hcl : ∀ u v, clash (τ u) (τ v) ↔ clash u v)
    (h0 : ∀ v, τ v = 0 ↔ v = 0) (x : a6 n) (hx : x ∈ Tq n) :
    mapA n τ x ∈ Tq n := by
  rw [memT] at hx ⊢
  exact ⟨(noClash_map n τ hcl x).2 hx.1, (tl_map n τ h0 x).2 hx.2⟩

theorem twoB_iff (n : ℕ) (x : a6 n) :
    twoBeforeThree n x ↔ FOq n p2 p3 x := by
  constructor
  · intro h j i hx
    obtain ⟨j', i', hb, hx'⟩ := h j i (of_decide_eq_true hx)
    exact ⟨j', i', hb, decide_eq_true hx'⟩
  · intro h j i hx
    obtain ⟨j', i', hb, hx'⟩ := h j i (decide_eq_true hx)
    exact ⟨j', i', hb, of_decide_eq_true hx'⟩

theorem oneFirst_iff (n : ℕ) (x : a6 n) :
    oneFirst n x ↔ FOq n p14 p23 x ∧ FOq n p1 p4 x := by
  constructor
  · intro h
    refine ⟨fun j i hx => ?_, fun j i hx => ?_⟩
    · have hv : x j i = 2 ∨ x j i = 3 := of_decide_eq_true hx
      obtain ⟨j', i', hb, hx'⟩ := h j i (hv.elim Or.inl (fun h3 => Or.inr (Or.inl h3)))
      exact ⟨j', i', hb, decide_eq_true (Or.inl hx')⟩
    · have hv : x j i = 4 := of_decide_eq_true hx
      obtain ⟨j', i', hb, hx'⟩ := h j i (Or.inr (Or.inr hv))
      exact ⟨j', i', hb, decide_eq_true hx'⟩
  · rintro ⟨h1, h2⟩ j i hx
    have step : x j i = 2 ∨ x j i = 3 → ∃ j' : Fin n, ∃ i' : Fin 2,
        (i'.val < i.val ∨ (i'.val = i.val ∧ j'.val < j.val)) ∧ x j' i' = 1 := by
      intro h23
      obtain ⟨j', i', hb, hx'⟩ := h1 j i (decide_eq_true h23)
      have hv : x j' i' = 1 ∨ x j' i' = 4 := of_decide_eq_true hx'
      rcases hv with hv | hv
      · exact ⟨j', i', hb, hv⟩
      · obtain ⟨j'', i'', hb', hx''⟩ := h2 j' i' (decide_eq_true hv)
        exact ⟨j'', i'', by omega, of_decide_eq_true hx''⟩
    rcases hx with hx | hx | hx
    · exact step (Or.inl hx)
    · exact step (Or.inr hx)
    · obtain ⟨j', i', hb, hx'⟩ := h2 j i (decide_eq_true hx)
      exact ⟨j', i', hb, of_decide_eq_true hx'⟩

theorem a_eq (n : ℕ) : a n = ((N13 n).filter (FOq n p1 p4)).card := by
  have hA : a n = ((Finset.univ : Finset (a6 n)).filter
      (fun x => noClash n x ∧ topLeftZero n x ∧ oneFirst n x ∧ twoBeforeThree n x)).card := rfl
  have e : (Finset.univ : Finset (a6 n)).filter
      (fun x => noClash n x ∧ topLeftZero n x ∧ oneFirst n x ∧ twoBeforeThree n x) =
      (N13 n).filter (FOq n p1 p4) := by
    ext x
    rw [Finset.mem_filter, Finset.mem_filter, memN13, memN1, memT, oneFirst_iff,
      twoB_iff]
    constructor
    · rintro ⟨-, h1, h2, ⟨h3, h4⟩, h5⟩
      exact ⟨⟨⟨⟨h1, h2⟩, h3⟩, h5⟩, h4⟩
    · rintro ⟨⟨⟨⟨h1, h2⟩, h3⟩, h5⟩, h4⟩
      exact ⟨Finset.mem_univ _, h1, h2, ⟨h3, h4⟩, h5⟩
  rw [hA, e]

theorem countq (n : ℕ) : 8 * a n = (Tq n).card + 2 * (Uq n).card + 5 * (Zq n).card := by
  have hA := a_eq n
  have hStA : 2 * ((N13 n).filter (FOq n p1 p4)).card =
      (N13 n).card + ((N13 n).filter (NoV n p1 p4)).card := by
    refine twiceFO n p1 p4 tA tA_inv tA_12 tA_21 dA fA (N13 n) ?_
    intro x hx
    rw [memN13, memN1] at hx ⊢
    exact ⟨⟨mapT n tA tA_cl tA_0 x hx.1.1,
      (FO_map n p14 p23 tA tA_p14 tA_p23 x).2 hx.1.2⟩,
      (FO_map n p2 p3 tA tA_p2 tA_p3 x).2 hx.2⟩
  have hStB : 2 * (N13 n).card = (N1 n).card + ((N1 n).filter (NoV n p2 p3)).card := by
    refine twiceFO n p2 p3 tB tB_inv tB_12 tB_21 dB fB (N1 n) ?_
    intro x hx
    rw [memN1] at hx ⊢
    exact ⟨mapT n tB tB_cl tB_0 x hx.1,
      (FO_map n p14 p23 tB tB_p14 tB_p23 x).2 hx.2⟩
  have hStC : 2 * (N1 n).card = (Tq n).card + (Zq n).card :=
    twiceFO n p14 p23 tC tC_inv tC_12 tC_21 dC fC (Tq n)
      (fun x hx => mapT n tC tC_cl tC_0 x hx)
  have eU : (N1 n).filter (NoV n p2 p3) = Uq n := by
    ext x
    unfold Uq
    rw [Finset.mem_filter, Finset.mem_filter, memN1]
    constructor
    · rintro ⟨⟨hT, -⟩, hN⟩
      exact ⟨hT, hN⟩
    · rintro ⟨hT, hN⟩
      refine ⟨⟨hT, fun j i hv => ?_⟩, hN⟩
      exact (Bool.false_ne_true ((oU _ (hN j i).1 (hN j i).2).symm.trans hv)).elim
  have eZ : (N13 n).filter (NoV n p1 p4) = Zq n := by
    ext x
    unfold Zq
    rw [Finset.mem_filter, Finset.mem_filter, memN13, memN1]
    constructor
    · rintro ⟨⟨⟨hT, hC⟩, -⟩, hN⟩
      refine ⟨hT, fun j i => ⟨oZ1 _ (hN j i).1 (hN j i).2, ?_⟩⟩
      rw [Bool.eq_false_iff]
      intro hv
      obtain ⟨j', i', -, hv'⟩ := hC j i hv
      exact Bool.false_ne_true ((oZ1 _ (hN j' i').1 (hN j' i').2).symm.trans hv')
    · rintro ⟨hT, hN⟩
      refine ⟨⟨⟨hT, fun j i hv => ?_⟩, fun j i hv => ?_⟩, fun j i => ⟨?_, ?_⟩⟩
      · exact (Bool.false_ne_true ((hN j i).2.symm.trans hv)).elim
      · exact (Bool.false_ne_true ((oZ2 _ (hN j i).2).symm.trans hv)).elim
      · exact oZ3 _ (hN j i).1
      · exact oZ4 _ (hN j i).1
  rw [eU] at hStB
  rw [eZ] at hStA
  omega

/-- Arrays of m+1 columns (each column a pair: top, bottom) whose first column satisfies F,
whose columns all satisfy K, and whose consecutive columns satisfy R. -/
def W (R : p6 → p6 → Bool) (F K : p6 → Bool) (m : ℕ) :
    Finset (Fin (m + 1) → p6) :=
  Finset.univ.filter (fun y => F (y ⟨0, Nat.succ_pos m⟩) = true ∧ (∀ j, K (y j) = true) ∧
    ∀ j : Fin m, R (y j.castSucc) (y j.succ) = true)

theorem memW (R : p6 → p6 → Bool) (F K : p6 → Bool) (m : ℕ)
    (y : Fin (m + 1) → p6) :
    y ∈ W R F K m ↔ F (y ⟨0, Nat.succ_pos m⟩) = true ∧ (∀ j, K (y j) = true) ∧
      ∀ j : Fin m, R (y j.castSucc) (y j.succ) = true := by
  unfold W
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

theorem memW_snoc (R : p6 → p6 → Bool) (F K : p6 → Bool)
    (m : ℕ) (t : Fin (m + 1) → p6) (c : p6) :
    (Fin.snoc t c : Fin (m + 1 + 1) → p6) ∈ W R F K (m + 1) ↔
      t ∈ W R F K m ∧ K c = true ∧ R (t (Fin.last m)) c = true := by
  rw [memW, memW]
  have e : (⟨0, Nat.succ_pos (m + 1)⟩ : Fin (m + 1 + 1)) =
      Fin.castSucc (⟨0, Nat.succ_pos m⟩ : Fin (m + 1)) := Fin.ext rfl
  rw [e, Fin.snoc_castSucc]
  constructor
  · rintro ⟨hF, hK, hR⟩
    refine ⟨⟨hF, fun j => ?_, fun j => ?_⟩, ?_, ?_⟩
    · have h := hK j.castSucc
      rw [Fin.snoc_castSucc] at h
      exact h
    · have h := hR j.castSucc
      rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc] at h
      exact h
    · have h := hK (Fin.last (m + 1))
      rw [Fin.snoc_last] at h
      exact h
    · have h := hR (Fin.last m)
      rw [show (Fin.last m).succ = Fin.last (m + 1) from Fin.succ_last m, Fin.snoc_last,
        Fin.snoc_castSucc] at h
      exact h
  · rintro ⟨⟨hF, hK, hR⟩, hc, hl⟩
    refine ⟨hF, fun j => ?_, fun j => ?_⟩
    · rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
      · rw [Fin.snoc_castSucc]
        exact hK j'
      · rw [Fin.snoc_last]
        exact hc
    · rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
      · rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact hR j'
      · rw [show (Fin.last m).succ = Fin.last (m + 1) from Fin.succ_last m, Fin.snoc_last,
          Fin.snoc_castSucc]
        exact hl

/-- One transfer step: remove the last column. -/
theorem stepW (R : p6 → p6 → Bool) (F K P : p6 → Bool)
    (m : ℕ) :
    ((W R F K (m + 1)).filter (fun y => P (y (Fin.last (m + 1))) = true)).card =
      ∑ t ∈ W R F K m, (Finset.univ.filter (fun c : p6 =>
        K c = true ∧ R (t (Fin.last m)) c = true ∧ P c = true)).card := by
  have H : (((W R F K (m + 1)).filter (fun y => P (y (Fin.last (m + 1))) = true) :
      Finset (Fin (m + 1 + 1) → p6)) : Set (Fin (m + 1 + 1) → p6)).MapsTo
      (fun y : Fin (m + 1 + 1) → p6 => Fin.init y)
      ((W R F K m : Finset (Fin (m + 1) → p6)) :
        Set (Fin (m + 1) → p6)) := by
    intro y hy
    have hy1 := (Finset.mem_filter.1 (Finset.mem_coe.1 hy)).1
    have e : y = (Fin.snoc (Fin.init y) (y (Fin.last (m + 1))) :
        Fin (m + 1 + 1) → p6) := (Fin.snoc_init_self y).symm
    rw [e, memW_snoc] at hy1
    exact Finset.mem_coe.2 hy1.1
  rw [Finset.card_eq_sum_card_fiberwise H]
  apply Finset.sum_congr rfl
  intro t ht
  apply Finset.card_nbij' (fun y : Fin (m + 1 + 1) → p6 => y (Fin.last (m + 1)))
    (fun c : p6 => (Fin.snoc t c : Fin (m + 1 + 1) → p6))
  · intro y hy
    have hy' := Finset.mem_filter.1 (Finset.mem_coe.1 hy)
    have hyW := (Finset.mem_filter.1 hy'.1).1
    have hP := (Finset.mem_filter.1 hy'.1).2
    have hyt : Fin.init y = t := hy'.2
    have e : y = (Fin.snoc (Fin.init y) (y (Fin.last (m + 1))) :
        Fin (m + 1 + 1) → p6) := (Fin.snoc_init_self y).symm
    rw [e, memW_snoc] at hyW
    obtain ⟨-, hK, hR⟩ := hyW
    rw [hyt] at hR
    exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hK, hR, hP⟩)
  · intro c hc
    obtain ⟨hK, hR, hP⟩ := (Finset.mem_filter.1 (Finset.mem_coe.1 hc)).2
    have hW := (memW_snoc R F K m t c).2 ⟨ht, hK, hR⟩
    have hP' : P ((Fin.snoc t c : Fin (m + 1 + 1) → p6) (Fin.last (m + 1))) = true := by
      rw [Fin.snoc_last]
      exact hP
    exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hW, hP'⟩, Fin.init_snoc _ _⟩)
  · intro y hy
    have hyt : Fin.init y = t := (Finset.mem_filter.1 (Finset.mem_coe.1 hy)).2
    show (Fin.snoc t (y (Fin.last (m + 1))) : Fin (m + 1 + 1) → p6) = y
    rw [← hyt]
    exact Fin.snoc_init_self y
  · intro c _
    show (Fin.snoc t c : Fin (m + 1 + 1) → p6) (Fin.last (m + 1)) = c
    rw [Fin.snoc_last]

/-- The arrays with one column. -/
theorem baseW (R : p6 → p6 → Bool) (F K P : p6 → Bool) :
    ((W R F K 0).filter (fun y => P (y (Fin.last 0)) = true)).card =
      (Finset.univ.filter (fun c : p6 => F c = true ∧ K c = true ∧ P c = true)).card := by
  apply Finset.card_nbij' (fun y : Fin (0 + 1) → p6 => y (Fin.last 0))
    (fun c : p6 => fun _ : Fin (0 + 1) => c)
  · intro y hy
    have hy' := Finset.mem_filter.1 (Finset.mem_coe.1 hy)
    obtain ⟨hF, hK, -⟩ := (memW R F K 0 y).1 hy'.1
    exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hF, hK _, hy'.2⟩)
  · intro c hc
    obtain ⟨hF, hK, hP⟩ := (Finset.mem_filter.1 (Finset.mem_coe.1 hc)).2
    exact Finset.mem_coe.2 (Finset.mem_filter.2
      ⟨(memW R F K 0 _).2 ⟨hF, fun _ => hK, fun j => j.elim0⟩, hP⟩)
  · intro y _
    funext j
    show y (Fin.last 0) = y j
    have hj : j = Fin.last 0 := Fin.ext (by have := j.isLt; rw [Fin.val_last]; omega)
    rw [hj]
  · intro c _
    rfl

/-- The transfer step when the weights depend only on whether Q holds at the last column. -/
theorem classStep (R : p6 → p6 → Bool) (F K P Q : p6 → Bool)
    (wa wb m : ℕ)
    (hw : ∀ d : p6, K d = true →
      (Finset.univ.filter (fun c : p6 => K c = true ∧ R d c = true ∧ P c = true)).card =
        if Q d = true then wa else wb) :
    ((W R F K (m + 1)).filter (fun y => P (y (Fin.last (m + 1))) = true)).card =
      ((W R F K m).filter (fun y => Q (y (Fin.last m)) = true)).card * wa +
        ((W R F K m).filter (fun y => ¬ (Q (y (Fin.last m)) = true))).card * wb := by
  rw [stepW]
  have e : ∀ t ∈ W R F K m,
      (Finset.univ.filter (fun c : p6 =>
        K c = true ∧ R (t (Fin.last m)) c = true ∧ P c = true)).card =
        if Q (t (Fin.last m)) = true then wa else wb :=
    fun t ht => hw (t (Fin.last m)) (((memW R F K m t).1 ht).2.1 (Fin.last m))
  rw [Finset.sum_congr rfl e, Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul,
    smul_eq_mul]

/-- The columns of an array, as pairs (top, bottom). -/
def toP (n : ℕ) (x : a6 n) : Fin n → p6 := fun j => (x j 0, x j 1)

theorem card_toP (n : ℕ) (S : Finset (Fin n → p6)) :
    (Finset.univ.filter (fun x : a6 n => toP n x ∈ S)).card = S.card := by
  apply Finset.card_nbij' (toP n)
    (fun y : Fin n → p6 => fun j i => if i = 0 then (y j).1 else (y j).2)
  · intro x hx
    exact Finset.mem_coe.2 (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).2
  · intro y hy
    have e : toP n (fun j i => if i = 0 then (y j).1 else (y j).2) = y := by
      funext j
      show ((if (0 : Fin 2) = 0 then (y j).1 else (y j).2),
        (if (1 : Fin 2) = 0 then (y j).1 else (y j).2)) = y j
      have e0 : (if (0 : Fin 2) = 0 then (y j).1 else (y j).2) = (y j).1 := if_pos rfl
      have e1 : (if (1 : Fin 2) = 0 then (y j).1 else (y j).2) = (y j).2 :=
        if_neg (show ¬ ((1 : Fin 2) = 0) by decide)
      exact (congrArg₂ Prod.mk e0 e1).trans Prod.mk.eta
    refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
    show toP n (fun j i => if i = 0 then (y j).1 else (y j).2) ∈ S
    rw [e]
    exact Finset.mem_coe.1 hy
  · intro x _
    funext j i
    show (if i = 0 then x j 0 else x j 1) = x j i
    have hj : ∀ i : Fin 2, (if i = 0 then x j 0 else x j 1) = x j i :=
      Fin.forall_fin_two.2 ⟨if_pos rfl, if_neg (show ¬ ((1 : Fin 2) = 0) by decide)⟩
    exact hj i
  · intro y _
    funext j
    show ((if (0 : Fin 2) = 0 then (y j).1 else (y j).2),
      (if (1 : Fin 2) = 0 then (y j).1 else (y j).2)) = y j
    have e0 : (if (0 : Fin 2) = 0 then (y j).1 else (y j).2) = (y j).1 := if_pos rfl
    have e1 : (if (1 : Fin 2) = 0 then (y j).1 else (y j).2) = (y j).2 :=
      if_neg (show ¬ ((1 : Fin 2) = 0) by decide)
    exact (congrArg₂ Prod.mk e0 e1).trans Prod.mk.eta

/-- The clash relation between consecutive columns d, c (as pairs). -/
def Rq (d c : p6) : Bool :=
  decide (¬ clash d.1 c.1 ∧ ¬ clash d.2 c.2 ∧ ¬ clash d.2 c.1)

/-- The first column has top element zero. -/
def Fq (c : p6) : Bool := decide (c.1 = 0)

/-- No condition on the columns. -/
def KT (_c : p6) : Bool := true

/-- The column has no entry 2 or 3. -/
def KU (c : p6) : Bool :=
  decide ((p2 c.1 = false ∧ p3 c.1 = false) ∧ (p2 c.2 = false ∧ p3 c.2 = false))

/-- The column has entries in {0, 5} only. -/
def KZ (c : p6) : Bool :=
  decide ((p14 c.1 = false ∧ p23 c.1 = false) ∧ (p14 c.2 = false ∧ p23 c.2 = false))

/-- The two entries of the column clash (lie in the same pair). -/
def QS (c : p6) : Bool := decide (clash c.1 c.2)

/-- They do not. -/
def QN (c : p6) : Bool := decide (¬ clash c.1 c.2)

theorem nc_iff (m : ℕ) (x : a6 (m + 1)) :
    noClash (m + 1) x ↔
      ∀ j : Fin m, Rq (toP (m + 1) x j.castSucc) (toP (m + 1) x j.succ) = true := by
  constructor
  · intro h j
    obtain ⟨h1, h2⟩ := h j.castSucc j.succ rfl
    unfold Rq
    exact decide_eq_true ⟨h1 0, h1 1, h2⟩
  · intro h j k hk
    have hj : j.val < m := by
      have := k.isLt
      omega
    have e1 : (⟨j.val, hj⟩ : Fin m).castSucc = j := Fin.ext rfl
    have e2 : (⟨j.val, hj⟩ : Fin m).succ = k := Fin.ext (by rw [Fin.val_succ]; exact hk.symm)
    have h' := of_decide_eq_true (h ⟨j.val, hj⟩)
    rw [e1, e2] at h'
    obtain ⟨h1, h2, h3⟩ := h'
    exact ⟨Fin.forall_fin_two.2 ⟨h1, h2⟩, h3⟩

theorem tl_iff (m : ℕ) (x : a6 (m + 1)) :
    topLeftZero (m + 1) x ↔ Fq (toP (m + 1) x ⟨0, Nat.succ_pos m⟩) = true := by
  constructor
  · intro h
    unfold Fq
    exact decide_eq_true (h ⟨0, Nat.succ_pos m⟩ rfl)
  · intro h j hj
    have e : j = ⟨0, Nat.succ_pos m⟩ := Fin.ext hj
    rw [e]
    exact of_decide_eq_true h

theorem kp (K : p6 → Bool) (P : f6 → Prop)
    (hK : ∀ p q : f6, K (p, q) = true ↔ (P p ∧ P q)) (m : ℕ)
    (x : a6 (m + 1)) :
    (∀ j : Fin (m + 1), ∀ i : Fin 2, P (x j i)) ↔ ∀ j, K (toP (m + 1) x j) = true := by
  constructor
  · intro h j
    exact (hK (x j 0) (x j 1)).2 ⟨h j 0, h j 1⟩
  · intro h j
    exact Fin.forall_fin_two.2 ((hK (x j 0) (x j 1)).1 (h j))

theorem hKU : ∀ p q : f6, KU (p, q) = true ↔
    ((p2 p = false ∧ p3 p = false) ∧ (p2 q = false ∧ p3 q = false)) := by
  intro p q
  unfold KU
  exact ⟨of_decide_eq_true, decide_eq_true⟩

theorem hKZ : ∀ p q : f6, KZ (p, q) = true ↔
    ((p14 p = false ∧ p23 p = false) ∧ (p14 q = false ∧ p23 q = false)) := by
  intro p q
  unfold KZ
  exact ⟨of_decide_eq_true, decide_eq_true⟩

theorem cardT (m : ℕ) : (Tq (m + 1)).card = (W Rq Fq KT m).card := by
  have e : Tq (m + 1) = Finset.univ.filter
      (fun x : a6 (m + 1) => toP (m + 1) x ∈ W Rq Fq KT m) := by
    ext x
    rw [memT, Finset.mem_filter, memW, nc_iff, tl_iff]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨Finset.mem_univ _, h2, fun _ => rfl, h1⟩
    · rintro ⟨-, h2, -, h1⟩
      exact ⟨h1, h2⟩
  rw [e, card_toP]

theorem cardU (m : ℕ) : (Uq (m + 1)).card = (W Rq Fq KU m).card := by
  have e : Uq (m + 1) = Finset.univ.filter
      (fun x : a6 (m + 1) => toP (m + 1) x ∈ W Rq Fq KU m) := by
    ext x
    unfold Uq
    rw [Finset.mem_filter, Finset.mem_filter, memT, memW, nc_iff, tl_iff]
    have hk := kp KU (fun v => p2 v = false ∧ p3 v = false) hKU m x
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨Finset.mem_univ _, h2, hk.1 h3, h1⟩
    · rintro ⟨-, h2, h3, h1⟩
      exact ⟨⟨h1, h2⟩, hk.2 h3⟩
  rw [e, card_toP]

theorem cardZ (m : ℕ) : (Zq (m + 1)).card = (W Rq Fq KZ m).card := by
  have e : Zq (m + 1) = Finset.univ.filter
      (fun x : a6 (m + 1) => toP (m + 1) x ∈ W Rq Fq KZ m) := by
    ext x
    unfold Zq
    rw [Finset.mem_filter, Finset.mem_filter, memT, memW, nc_iff, tl_iff]
    have hk := kp KZ (fun v => p14 v = false ∧ p23 v = false) hKZ m x
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨Finset.mem_univ _, h2, hk.1 h3, h1⟩
    · rintro ⟨-, h2, h3, h1⟩
      exact ⟨⟨h1, h2⟩, hk.2 h3⟩
  rw [e, card_toP]

theorem wTs : ∀ d : p6, KT d = true →
    (Finset.univ.filter (fun c : p6 =>
      KT c = true ∧ Rq d c = true ∧ QS c = true)).card = if QS d = true then 8 else 4 := by
  decide +kernel

theorem wTn : ∀ d : p6, KT d = true →
    (Finset.univ.filter (fun c : p6 =>
      KT c = true ∧ Rq d c = true ∧ QN c = true)).card = if QS d = true then 8 else 4 := by
  decide +kernel

theorem wUs : ∀ d : p6, KU d = true →
    (Finset.univ.filter (fun c : p6 =>
      KU c = true ∧ Rq d c = true ∧ QS c = true)).card = if QS d = true then 4 else 0 := by
  decide +kernel

theorem wUn : ∀ d : p6, KU d = true →
    (Finset.univ.filter (fun c : p6 =>
      KU c = true ∧ Rq d c = true ∧ QN c = true)).card = if QS d = true then 0 else 0 := by
  decide +kernel

theorem wZs : ∀ d : p6, KZ d = true →
    (Finset.univ.filter (fun c : p6 =>
      KZ c = true ∧ Rq d c = true ∧ QS c = true)).card = if QS d = true then 0 else 0 := by
  decide +kernel

theorem wZn : ∀ d : p6, KZ d = true →
    (Finset.univ.filter (fun c : p6 =>
      KZ c = true ∧ Rq d c = true ∧ QN c = true)).card = if QS d = true then 0 else 0 := by
  decide +kernel

theorem bases :
    (Finset.univ.filter (fun c : p6 =>
      Fq c = true ∧ KT c = true ∧ QS c = true)).card = 2 ∧
    (Finset.univ.filter (fun c : p6 =>
      Fq c = true ∧ KT c = true ∧ QN c = true)).card = 4 ∧
    (Finset.univ.filter (fun c : p6 =>
      Fq c = true ∧ KU c = true ∧ QS c = true)).card = 2 ∧
    (Finset.univ.filter (fun c : p6 =>
      Fq c = true ∧ KU c = true ∧ QN c = true)).card = 2 ∧
    (Finset.univ.filter (fun c : p6 =>
      Fq c = true ∧ KZ c = true ∧ QS c = true)).card = 2 ∧
    (Finset.univ.filter (fun c : p6 =>
      Fq c = true ∧ KZ c = true ∧ QN c = true)).card = 0 := by
  decide +kernel

theorem qn : ∀ c : p6, QN c = true ↔ ¬ (QS c = true) := by
  decide

theorem filtNeg (K : p6 → Bool) (m : ℕ) :
    (W Rq Fq K m).filter (fun y => ¬ (QS (y (Fin.last m)) = true)) =
      (W Rq Fq K m).filter (fun y => QN (y (Fin.last m)) = true) :=
  Finset.filter_congr (fun y _ => (qn (y (Fin.last m))).symm)

theorem stepsq (K : p6 → Bool) (m : ℕ) (e1 e2 n1 n2 : ℕ)
    (hwe : ∀ d : p6, K d = true →
      (Finset.univ.filter (fun c : p6 =>
        K c = true ∧ Rq d c = true ∧ QS c = true)).card = if QS d = true then e1 else e2)
    (hwn : ∀ d : p6, K d = true →
      (Finset.univ.filter (fun c : p6 =>
        K c = true ∧ Rq d c = true ∧ QN c = true)).card = if QS d = true then n1 else n2) :
    ((W Rq Fq K (m + 1)).filter (fun y => QS (y (Fin.last (m + 1))) = true)).card =
      ((W Rq Fq K m).filter (fun y => QS (y (Fin.last m)) = true)).card * e1 +
        ((W Rq Fq K m).filter (fun y => ¬ (QS (y (Fin.last m)) = true))).card * e2 ∧
    ((W Rq Fq K (m + 1)).filter (fun y => ¬ (QS (y (Fin.last (m + 1))) = true))).card =
      ((W Rq Fq K m).filter (fun y => QS (y (Fin.last m)) = true)).card * n1 +
        ((W Rq Fq K m).filter (fun y => ¬ (QS (y (Fin.last m)) = true))).card * n2 := by
  refine ⟨classStep Rq Fq K QS QS e1 e2 m hwe, ?_⟩
  rw [filtNeg K (m + 1)]
  exact classStep Rq Fq K QN QS n1 n2 m hwn

theorem OMA.solution : type_of% @OMA.S_oeis_a233257.main := by
  obtain ⟨ce, hce⟩ : ∃ f : ℕ → ℕ, ∀ m, f m =
      ((W Rq Fq KT m).filter (fun y => QS (y (Fin.last m)) = true)).card :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨cn, hcn⟩ : ∃ f : ℕ → ℕ, ∀ m, f m =
      ((W Rq Fq KT m).filter (fun y => ¬ (QS (y (Fin.last m)) = true))).card :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨ue, hue⟩ : ∃ f : ℕ → ℕ, ∀ m, f m =
      ((W Rq Fq KU m).filter (fun y => QS (y (Fin.last m)) = true)).card :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨un, hun⟩ : ∃ f : ℕ → ℕ, ∀ m, f m =
      ((W Rq Fq KU m).filter (fun y => ¬ (QS (y (Fin.last m)) = true))).card :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨ze, hze⟩ : ∃ f : ℕ → ℕ, ∀ m, f m =
      ((W Rq Fq KZ m).filter (fun y => QS (y (Fin.last m)) = true)).card :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨zn, hzn⟩ : ∃ f : ℕ → ℕ, ∀ m, f m =
      ((W Rq Fq KZ m).filter (fun y => ¬ (QS (y (Fin.last m)) = true))).card :=
    ⟨_, fun _ => rfl⟩
  have rT : ∀ m, ce (m + 1) = ce m * 8 + cn m * 4 ∧ cn (m + 1) = ce m * 8 + cn m * 4 := by
    intro m
    rw [hce (m + 1), hcn (m + 1), hce m, hcn m]
    exact stepsq KT m 8 4 8 4 wTs wTn
  have rU : ∀ m, ue (m + 1) = ue m * 4 + un m * 0 ∧ un (m + 1) = ue m * 0 + un m * 0 := by
    intro m
    rw [hue (m + 1), hun (m + 1), hue m, hun m]
    exact stepsq KU m 4 0 0 0 wUs wUn
  have rZ : ∀ m, ze (m + 1) = ze m * 0 + zn m * 0 ∧ zn (m + 1) = ze m * 0 + zn m * 0 := by
    intro m
    rw [hze (m + 1), hzn (m + 1), hze m, hzn m]
    exact stepsq KZ m 0 0 0 0 wZs wZn
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := bases
  have ce0 : ce 0 = 2 := by
    rw [hce 0, baseW Rq Fq KT QS]
    exact b1
  have cn0 : cn 0 = 4 := by
    rw [hcn 0, filtNeg KT 0, baseW Rq Fq KT QN]
    exact b2
  have ue0 : ue 0 = 2 := by
    rw [hue 0, baseW Rq Fq KU QS]
    exact b3
  have un0 : un 0 = 2 := by
    rw [hun 0, filtNeg KU 0, baseW Rq Fq KU QN]
    exact b4
  have ze0 : ze 0 = 2 := by
    rw [hze 0, baseW Rq Fq KZ QS]
    exact b5
  have zn0 : zn 0 = 0 := by
    rw [hzn 0, filtNeg KZ 0, baseW Rq Fq KZ QN]
    exact b6
  have hT : ∀ k, ce (k + 1) = 32 * 12 ^ k ∧ cn (k + 1) = 32 * 12 ^ k := by
    intro k
    induction k with
    | zero =>
      obtain ⟨r1, r2⟩ := rT 0
      rw [pow_zero]
      omega
    | succ k ih =>
      obtain ⟨r1, r2⟩ := rT (k + 1)
      obtain ⟨i1, i2⟩ := ih
      rw [pow_succ]
      omega
  have hU : ∀ k, ue (k + 1) = 8 * 4 ^ k ∧ un (k + 1) = 0 := by
    intro k
    induction k with
    | zero =>
      obtain ⟨r1, r2⟩ := rU 0
      rw [pow_zero]
      omega
    | succ k ih =>
      obtain ⟨r1, r2⟩ := rU (k + 1)
      obtain ⟨i1, i2⟩ := ih
      rw [pow_succ]
      omega
  have hZ : ∀ k, ze (k + 1) = 0 ∧ zn (k + 1) = 0 := by
    intro k
    obtain ⟨r1, r2⟩ := rZ k
    omega
  have htot : ∀ m, 8 * a (m + 1) =
      ce m + cn m + 2 * (ue m + un m) + 5 * (ze m + zn m) := by
    intro m
    have h1 := countq (m + 1)
    have h2 := Finset.card_filter_add_card_filter_not (s := W Rq Fq KT m)
      (fun y => QS (y (Fin.last m)) = true)
    have h3 := Finset.card_filter_add_card_filter_not (s := W Rq Fq KU m)
      (fun y => QS (y (Fin.last m)) = true)
    have h4 := Finset.card_filter_add_card_filter_not (s := W Rq Fq KZ m)
      (fun y => QS (y (Fin.last m)) = true)
    rw [cardT m, cardU m, cardZ m, ← h2, ← h3, ← h4] at h1
    rw [hce m, hcn m, hue m, hun m, hze m, hzn m]
    omega
  obtain ⟨b, hb⟩ : ∃ b : ℕ → ℕ, ∀ n, a n = b n := ⟨a, fun _ => rfl⟩
  have htotb : ∀ m, 8 * b (m + 1) =
      ce m + cn m + 2 * (ue m + un m) + 5 * (ze m + zn m) := by
    intro m
    rw [← hb]
    exact htot m
  have v1 : b 1 = 3 := by
    have h := htotb 0
    rw [show (0 : ℕ) + 1 = 1 from rfl] at h
    omega
  have hk : ∀ k, b (k + 2) = 8 * 12 ^ k + 2 * 4 ^ k := by
    intro k
    have h := htotb (k + 1)
    rw [show k + 1 + 1 = k + 2 by omega] at h
    obtain ⟨t1, t2⟩ := hT k
    obtain ⟨u1, u2⟩ := hU k
    obtain ⟨z1, z2⟩ := hZ k
    omega
  have hq : ∀ k, (b (k + 2) : ℚ) = 8 * 12 ^ k + 2 * 4 ^ k := by
    intro k
    exact_mod_cast hk k
  have v2 : b 2 = 10 := by
    have h := hk 0
    rw [show (0 : ℕ) + 2 = 2 from rfl] at h
    rw [h]
    norm_num
  have v3 : b 3 = 104 := by
    have h := hk 1
    rw [show (1 : ℕ) + 2 = 3 from rfl] at h
    rw [h]
    norm_num
  refine ⟨?_, ?_⟩
  · obtain ⟨f, hf⟩ : ∃ f : ℕ → ℚ, ∀ n, f n = if n = 0 then (0 : ℚ) else (a n : ℚ) :=
      ⟨_, fun _ => rfl⟩
    have hfun : (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) = f :=
      funext fun n => (hf n).symm
    have f0 : f 0 = 0 := by rw [hf, if_pos (rfl : (0 : ℕ) = 0)]
    have f1 : f 1 = 3 := by
      rw [hf, if_neg (show ¬ ((1 : ℕ) = 0) by norm_num), hb]
      exact_mod_cast v1
    have f2 : f 2 = 10 := by
      rw [hf, if_neg (show ¬ ((2 : ℕ) = 0) by norm_num), hb]
      exact_mod_cast v2
    have f3 : f 3 = 104 := by
      rw [hf, if_neg (show ¬ ((3 : ℕ) = 0) by norm_num), hb]
      exact_mod_cast v3
    have frec : ∀ k, f (k + 4) = 16 * f (k + 3) - 48 * f (k + 2) := by
      intro k
      rw [hf, hf, hf, if_neg (show ¬ (k + 4 = 0) by omega), if_neg (show ¬ (k + 3 = 0) by omega),
        if_neg (show ¬ (k + 2 = 0) by omega)]
      simp only [hb]
      have q4 := hq (k + 2)
      have q3 := hq (k + 1)
      have q2 := hq k
      rw [show k + 2 + 2 = k + 4 by omega] at q4
      rw [show k + 1 + 2 = k + 3 by omega] at q3
      linear_combination q4 - 16 * q3 + 48 * q2
    rw [show PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) = PowerSeries.mk f
      from congrArg PowerSeries.mk hfun]
    have e : PowerSeries.mk f * ((1 - 4 * PowerSeries.X) * (1 - 12 * PowerSeries.X)) =
        PowerSeries.mk f
          - (PowerSeries.C : ℚ →+* PowerSeries ℚ) 16 * (PowerSeries.mk f * PowerSeries.X ^ 1)
          + (PowerSeries.C : ℚ →+* PowerSeries ℚ) 48 * (PowerSeries.mk f * PowerSeries.X ^ 2) := by
      rw [map_ofNat (PowerSeries.C : ℚ →+* PowerSeries ℚ) 16,
        map_ofNat (PowerSeries.C : ℚ →+* PowerSeries ℚ) 48]
      ring
    have e2 : (PowerSeries.X * (3 - 38 * PowerSeries.X + 88 * PowerSeries.X ^ 2) :
        PowerSeries ℚ) =
        PowerSeries.X ^ 1 * (PowerSeries.C : ℚ →+* PowerSeries ℚ) 3
          - PowerSeries.X ^ 2 * (PowerSeries.C : ℚ →+* PowerSeries ℚ) 38
          + PowerSeries.X ^ 3 * (PowerSeries.C : ℚ →+* PowerSeries ℚ) 88 := by
      rw [map_ofNat (PowerSeries.C : ℚ →+* PowerSeries ℚ) 3,
        map_ofNat (PowerSeries.C : ℚ →+* PowerSeries ℚ) 38,
        map_ofNat (PowerSeries.C : ℚ →+* PowerSeries ℚ) 88]
      ring
    rw [e, e2]
    ext n
    simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow',
      PowerSeries.coeff_mk, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_C]
    rcases Nat.lt_or_ge n 4 with hn | hn
    · interval_cases n
      · norm_num [f0]
      · norm_num [f0, f1]
      · norm_num [f0, f1, f2]
      · norm_num [f1, f2, f3]
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
      rw [if_pos (show 1 ≤ k + 4 by omega), if_pos (show 2 ≤ k + 4 by omega),
        if_pos (show 1 ≤ k + 4 by omega), if_pos (show 2 ≤ k + 4 by omega),
        if_pos (show 3 ≤ k + 4 by omega),
        if_neg (show ¬ (k + 4 - 1 = 0) by omega), if_neg (show ¬ (k + 4 - 2 = 0) by omega),
        if_neg (show ¬ (k + 4 - 3 = 0) by omega),
        show k + 4 - 1 = k + 3 by omega, show k + 4 - 2 = k + 2 by omega, frec k]
      ring
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    have h := hq k
    have e12 : (12 : ℚ) ^ k = (2 ^ k) ^ 2 * 3 ^ k := by
      rw [sq, ← mul_pow, ← mul_pow]
      norm_num
    have e4 : (4 : ℚ) ^ k = (2 ^ k) ^ 2 := by
      rw [sq, ← mul_pow]
      norm_num
    have e2 : (2 : ℚ) ^ (2 * k + 1) = 2 * (2 ^ k) ^ 2 := by
      rw [pow_succ (2 : ℚ) (2 * k), pow_mul' (2 : ℚ) 2 k]
      ring
    rw [e12, e4] at h
    rw [hb, show 2 * (k + 2) - 3 = 2 * k + 1 by omega, e2, eq_div_iff (by norm_num)]
    linear_combination 9 * h
