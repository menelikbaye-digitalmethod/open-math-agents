import OMAStatements.S_oeis_a233175

-- Problem: A233175: Number of 2 X n 0..5 arrays with no element x(i,j) adjacent to itself or value 5-x(i,j) horizontally, diagonally or antidiagonally, top left element zero, and 1 appearing before 2 3 and 4, and 2 appearing before 3 in row major order (unlabelled 6-colorings with no clashing color pairs).
-- Upstream: formal-conjectures statements/oeis-a233175.lean:0 (declaration OMA.S_oeis_a233175.main)
-- Credit: @agchua (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
-- Proof idea: three involutions (1 2)(4 3), (2 3), (1 4) remove the row-major order conditions,
-- giving 8*a(n) = T(n) + 2*U(n) + 5*Z(n) where T, U, Z count arrays without order conditions with
-- entries in 0..5, {0,1,4,5}, {0,5}. Splitting columns by whether the two entries clash gives a
-- 2-state transfer count for each: T satisfies T(m+2) = 8*T(m+1) + 32*T(m), U(k+1) = 8*4^k, and
-- Z(k+1) = 0. Hence 8*a(k+2) = T(k+1) + 16*4^k and a(1) = 3. The g.f. follows by comparing
-- coefficients, and the closed form over ℝ follows by two-step induction with (Real.sqrt 3)^2 = 3.

open OMA.S_oeis_a233175

theorem ah (n : ℕ) (i i' : Fin 2) (j j' : Fin n)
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
def q3 (n : ℕ) (τ : Fin 6 → Fin 6) (x : Fin n → Fin 2 → Fin 6) : Fin n → Fin 2 → Fin 6 :=
  fun j i => τ (x j i)

theorem qf (n : ℕ) (τ : Fin 6 → Fin 6) (hτ : ∀ v, τ (τ v) = v)
    (x : Fin n → Fin 2 → Fin 6) : q3 n τ (q3 n τ x) = x := by
  funext j i
  exact hτ (x j i)

/-- Every entry with V2 has an entry with V1 before it in row major order. -/
def q7 (n : ℕ) (V1 V2 : Fin 6 → Bool) (x : Fin n → Fin 2 → Fin 6) : Prop :=
  ∀ j : Fin n, ∀ i : Fin 2, V2 (x j i) = true →
    ∃ j' : Fin n, ∃ i' : Fin 2, (i'.val < i.val ∨ (i'.val = i.val ∧ j'.val < j.val)) ∧
      V1 (x j' i') = true

instance (n : ℕ) (V1 V2 : Fin 6 → Bool) (x : Fin n → Fin 2 → Fin 6) :
    Decidable (q7 n V1 V2 x) := by
  unfold q7
  infer_instance

/-- No entry has V1 or V2. -/
def qk (n : ℕ) (V1 V2 : Fin 6 → Bool) (x : Fin n → Fin 2 → Fin 6) : Prop :=
  ∀ j : Fin n, ∀ i : Fin 2, V1 (x j i) = false ∧ V2 (x j i) = false

instance (n : ℕ) (V1 V2 : Fin 6 → Bool) (x : Fin n → Fin 2 → Fin 6) :
    Decidable (qk n V1 V2 x) := by
  unfold qk
  infer_instance

theorem bq (n : ℕ) (V1 V2 : Fin 6 → Bool) (τ : Fin 6 → Fin 6)
    (h12 : ∀ v, V1 (τ v) = V2 v) (h21 : ∀ v, V2 (τ v) = V1 v)
    (hdisj : ∀ v, V1 v = true → V2 v = true → False)
    (x : Fin n → Fin 2 → Fin 6) : q7 n V1 V2 x ∨ q7 n V1 V2 (q3 n τ x) := by
  by_contra hc
  have h1 : ¬ q7 n V1 V2 x := fun h => hc (Or.inl h)
  have h2 : ¬ q7 n V1 V2 (q3 n τ x) := fun h => hc (Or.inr h)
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

theorem am (n : ℕ) (V1 V2 : Fin 6 → Bool) (τ : Fin 6 → Fin 6)
    (h12 : ∀ v, V1 (τ v) = V2 v) (h21 : ∀ v, V2 (τ v) = V1 v)
    (x : Fin n → Fin 2 → Fin 6) (h1 : q7 n V1 V2 x) (h2 : q7 n V1 V2 (q3 n τ x)) :
    qk n V1 V2 x := by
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
          (Nat.lt_of_lt_of_le (ah n i i' j j' hb) (Nat.le_of_lt_succ hm))).2.symm.trans hv)
      · rw [Bool.eq_false_iff]
        intro hx
        obtain ⟨j', i', hb, hx'⟩ := h1 j i hx
        exact Bool.false_ne_true ((ih j' i'
          (Nat.lt_of_lt_of_le (ah n i i' j j' hb) (Nat.le_of_lt_succ hm))).1.symm.trans hx')
  intro j i
  exact key _ j i (Nat.lt_succ_self _)

theorem ac (n : ℕ) (V1 V2 : Fin 6 → Bool) (τ : Fin 6 → Fin 6)
    (hp1 : ∀ v, V1 (τ v) = V1 v) (hp2 : ∀ v, V2 (τ v) = V2 v) (x : Fin n → Fin 2 → Fin 6) :
    q7 n V1 V2 (q3 n τ x) ↔ q7 n V1 V2 x := by
  constructor
  · intro h j i hx
    obtain ⟨j', i', hb, hx'⟩ := h j i ((hp2 (x j i)).trans hx)
    exact ⟨j', i', hb, (hp1 (x j' i')).symm.trans hx'⟩
  · intro h j i hx
    obtain ⟨j', i', hb, hx'⟩ := h j i ((hp2 (x j i)).symm.trans hx)
    exact ⟨j', i', hb, (hp1 (x j' i')).trans hx'⟩

/-- The involution argument: 2 N(FO) = |S| + N(no V1, V2). -/
theorem qw (n : ℕ) (V1 V2 : Fin 6 → Bool) (τ : Fin 6 → Fin 6) (hτ : ∀ v, τ (τ v) = v)
    (h12 : ∀ v, V1 (τ v) = V2 v) (h21 : ∀ v, V2 (τ v) = V1 v)
    (hdisj : ∀ v, V1 v = true → V2 v = true → False)
    (hfix : ∀ v, V1 v = false → V2 v = false → τ v = v)
    (S : Finset (Fin n → Fin 2 → Fin 6)) (hS : ∀ x, x ∈ S → q3 n τ x ∈ S) :
    2 * (S.filter (q7 n V1 V2)).card = S.card + (S.filter (qk n V1 V2)).card := by
  have hinj : Function.Injective (q3 n τ) := by
    intro x y hxy
    rw [← qf n τ hτ x, hxy, qf n τ hτ y]
  have hI : ((S.filter (q7 n V1 V2)).image (q3 n τ)).card = (S.filter (q7 n V1 V2)).card :=
    Finset.card_image_of_injective _ hinj
  have memI : ∀ y, y ∈ (S.filter (q7 n V1 V2)).image (q3 n τ) ↔
      y ∈ S ∧ q7 n V1 V2 (q3 n τ y) := by
    intro y
    rw [Finset.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [Finset.mem_filter] at hx
      rw [qf n τ hτ]
      exact ⟨hS x hx.1, hx.2⟩
    · rintro ⟨hy, hf⟩
      exact ⟨q3 n τ y, Finset.mem_filter.2 ⟨hS y hy, hf⟩, qf n τ hτ y⟩
  have hU : S.filter (q7 n V1 V2) ∪ (S.filter (q7 n V1 V2)).image (q3 n τ) = S := by
    ext y
    rw [Finset.mem_union, memI, Finset.mem_filter]
    constructor
    · rintro (⟨hy, -⟩ | ⟨hy, -⟩)
      · exact hy
      · exact hy
    · intro hy
      rcases bq n V1 V2 τ h12 h21 hdisj y with h | h
      · exact Or.inl ⟨hy, h⟩
      · exact Or.inr ⟨hy, h⟩
  have hN : S.filter (q7 n V1 V2) ∩ (S.filter (q7 n V1 V2)).image (q3 n τ) =
      S.filter (qk n V1 V2) := by
    ext y
    rw [Finset.mem_inter, memI, Finset.mem_filter, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hy, h1⟩, -, h2⟩
      exact ⟨hy, am n V1 V2 τ h12 h21 y h1 h2⟩
    · rintro ⟨hy, hz⟩
      have hf : q7 n V1 V2 y := fun j i hx => (Bool.false_ne_true ((hz j i).2.symm.trans hx)).elim
      have hs : q3 n τ y = y := by
        funext j i
        exact hfix (y j i) (hz j i).1 (hz j i).2
      refine ⟨⟨hy, hf⟩, hy, ?_⟩
      rw [hs]
      exact hf
  have hc := Finset.card_union_add_card_inter (S.filter (q7 n V1 V2))
    ((S.filter (q7 n V1 V2)).image (q3 n τ))
  rw [hU, hN, hI] at hc
  omega

theorem af (n : ℕ) (τ : Fin 6 → Fin 6) (hcl : ∀ u v, clash (τ u) (τ v) ↔ clash u v)
    (x : Fin n → Fin 2 → Fin 6) : noClash n (q3 n τ x) ↔ noClash n x := by
  constructor
  · intro h j k hk
    obtain ⟨h1, h2, h3⟩ := h j k hk
    exact ⟨fun i hc => h1 i ((hcl (x j i) (x k i)).2 hc),
      fun hc => h2 ((hcl (x j 0) (x k 1)).2 hc),
      fun hc => h3 ((hcl (x j 1) (x k 0)).2 hc)⟩
  · intro h j k hk
    obtain ⟨h1, h2, h3⟩ := h j k hk
    exact ⟨fun i hc => h1 i ((hcl (x j i) (x k i)).1 hc),
      fun hc => h2 ((hcl (x j 0) (x k 1)).1 hc),
      fun hc => h3 ((hcl (x j 1) (x k 0)).1 hc)⟩

theorem ap (n : ℕ) (τ : Fin 6 → Fin 6) (h0 : ∀ v, τ v = 0 ↔ v = 0)
    (x : Fin n → Fin 2 → Fin 6) : topLeftZero n (q3 n τ x) ↔ topLeftZero n x := by
  constructor
  · intro h j hj
    exact (h0 (x j 0)).1 (h j hj)
  · intro h j hj
    exact (h0 (x j 0)).2 (h j hj)

/-- The value sets and maps of the three involution steps. -/
def qd (v : Fin 6) : Bool := decide (v = 1)
def qc (v : Fin 6) : Bool := decide (v = 4)
def q9 (v : Fin 6) : Bool := decide (v = 2)
def q8 (v : Fin 6) : Bool := decide (v = 3)
def q0 (v : Fin 6) : Bool := decide (v = 1 ∨ v = 4)
def q1 (v : Fin 6) : Bool := decide (v = 2 ∨ v = 3)
def qq (v : Fin 6) : Fin 6 := if v = 1 then 4 else if v = 4 then 1 else v
def qu (v : Fin 6) : Fin 6 := if v = 2 then 3 else if v = 3 then 2 else v
def ae (v : Fin 6) : Fin 6 :=
  if v = 1 then 2 else if v = 2 then 1 else if v = 3 then 4 else if v = 4 then 3 else v

theorem ay : ∀ v, qq (qq v) = v := by decide
theorem av : ∀ v, qu (qu v) = v := by decide
theorem aq : ∀ v, ae (ae v) = v := by decide
theorem bh : ∀ u v, clash (qq u) (qq v) ↔ clash u v := by decide
theorem bc : ∀ u v, clash (qu u) (qu v) ↔ clash u v := by decide
theorem az : ∀ u v, clash (ae u) (ae v) ↔ clash u v := by decide
theorem bu : ∀ v, qq v = 0 ↔ v = 0 := by decide
theorem bt : ∀ v, qu v = 0 ↔ v = 0 := by decide
theorem bs : ∀ v, ae v = 0 ↔ v = 0 := by decide
theorem bj : ∀ v, qd (qq v) = qc v := by decide
theorem bi : ∀ v, qc (qq v) = qd v := by decide
theorem be : ∀ v, q9 (qu v) = q8 v := by decide
theorem bd : ∀ v, q8 (qu v) = q9 v := by decide
theorem bb : ∀ v, q0 (ae v) = q1 v := by decide
theorem ba : ∀ v, q1 (ae v) = q0 v := by decide
theorem ct : ∀ v, qd v = true → qc v = true → False := by decide
theorem cs : ∀ v, q9 v = true → q8 v = true → False := by decide
theorem cr : ∀ v, q0 v = true → q1 v = true → False := by decide
theorem cq : ∀ v, qd v = false → qc v = false → qq v = v := by decide
theorem cp : ∀ v, q9 v = false → q8 v = false → qu v = v := by decide
theorem co : ∀ v, q0 v = false → q1 v = false → ae v = v := by decide
theorem ax : ∀ v, q0 (qq v) = q0 v := by decide
theorem aw : ∀ v, q1 (qq v) = q1 v := by decide
theorem bg : ∀ v, q9 (qq v) = q9 v := by decide
theorem bf : ∀ v, q8 (qq v) = q8 v := by decide
theorem au : ∀ v, q0 (qu v) = q0 v := by decide
theorem ar : ∀ v, q1 (qu v) = q1 v := by decide
theorem cm : ∀ v, q9 v = false → q8 v = false → q1 v = false := by decide
theorem ao : ∀ v, qd v = false → qc v = false → q0 v = false := by decide
theorem bx : ∀ v, q1 v = false → q8 v = false := by decide
theorem bw : ∀ v, q0 v = false → qd v = false := by decide
theorem bv : ∀ v, q0 v = false → qc v = false := by decide

/-- The arrays without the order conditions. -/
def ak (n : ℕ) : Finset (Fin n → Fin 2 → Fin 6) :=
  Finset.univ.filter (fun x => noClash n x ∧ topLeftZero n x)

def qt (n : ℕ) : Finset (Fin n → Fin 2 → Fin 6) := (ak n).filter (q7 n q0 q1)

def qa (n : ℕ) : Finset (Fin n → Fin 2 → Fin 6) := (qt n).filter (q7 n q9 q8)

/-- Those with values in {0, 1, 4, 5}. -/
def ca (n : ℕ) : Finset (Fin n → Fin 2 → Fin 6) := (ak n).filter (qk n q9 q8)

/-- Those with values in {0, 5}. -/
def br (n : ℕ) : Finset (Fin n → Fin 2 → Fin 6) := (ak n).filter (qk n q0 q1)

theorem qz (n : ℕ) (x : Fin n → Fin 2 → Fin 6) :
    x ∈ ak n ↔ noClash n x ∧ topLeftZero n x := by
  unfold ak
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

theorem qm (n : ℕ) (x : Fin n → Fin 2 → Fin 6) :
    x ∈ qt n ↔ x ∈ ak n ∧ q7 n q0 q1 x := by
  unfold qt
  exact Finset.mem_filter

theorem qx (n : ℕ) (x : Fin n → Fin 2 → Fin 6) :
    x ∈ qa n ↔ x ∈ qt n ∧ q7 n q9 q8 x := by
  unfold qa
  exact Finset.mem_filter

theorem ai (n : ℕ) (τ : Fin 6 → Fin 6) (hcl : ∀ u v, clash (τ u) (τ v) ↔ clash u v)
    (h0 : ∀ v, τ v = 0 ↔ v = 0) (x : Fin n → Fin 2 → Fin 6) (hx : x ∈ ak n) :
    q3 n τ x ∈ ak n := by
  rw [qz] at hx ⊢
  exact ⟨(af n τ hcl x).2 hx.1, (ap n τ h0 x).2 hx.2⟩

theorem aj (n : ℕ) (x : Fin n → Fin 2 → Fin 6) :
    twoBeforeThree n x ↔ q7 n q9 q8 x := by
  constructor
  · intro h j i hx
    obtain ⟨j', i', hb, hx'⟩ := h j i (of_decide_eq_true hx)
    exact ⟨j', i', hb, decide_eq_true hx'⟩
  · intro h j i hx
    obtain ⟨j', i', hb, hx'⟩ := h j i (decide_eq_true hx)
    exact ⟨j', i', hb, of_decide_eq_true hx'⟩

theorem ad (n : ℕ) (x : Fin n → Fin 2 → Fin 6) :
    oneFirst n x ↔ q7 n q0 q1 x ∧ q7 n qd qc x := by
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

theorem bz (n : ℕ) : a n = ((qa n).filter (q7 n qd qc)).card := by
  have hA : a n = ((Finset.univ : Finset (Fin n → Fin 2 → Fin 6)).filter
      (fun x => noClash n x ∧ topLeftZero n x ∧ oneFirst n x ∧ twoBeforeThree n x)).card := rfl
  have e : (Finset.univ : Finset (Fin n → Fin 2 → Fin 6)).filter
      (fun x => noClash n x ∧ topLeftZero n x ∧ oneFirst n x ∧ twoBeforeThree n x) =
      (qa n).filter (q7 n qd qc) := by
    ext x
    rw [Finset.mem_filter, Finset.mem_filter, qx, qm, qz, ad,
      aj]
    constructor
    · rintro ⟨-, h1, h2, ⟨h3, h4⟩, h5⟩
      exact ⟨⟨⟨⟨h1, h2⟩, h3⟩, h5⟩, h4⟩
    · rintro ⟨⟨⟨⟨h1, h2⟩, h3⟩, h5⟩, h4⟩
      exact ⟨Finset.mem_univ _, h1, h2, ⟨h3, h4⟩, h5⟩
  rw [hA, e]

theorem bl (n : ℕ) : 8 * a n = (ak n).card + 2 * (ca n).card + 5 * (br n).card := by
  have hA := bz n
  have hStA : 2 * ((qa n).filter (q7 n qd qc)).card =
      (qa n).card + ((qa n).filter (qk n qd qc)).card := by
    refine qw n qd qc qq ay bj bi ct cq (qa n) ?_
    intro x hx
    rw [qx, qm] at hx ⊢
    exact ⟨⟨ai n qq bh bu x hx.1.1,
      (ac n q0 q1 qq ax aw x).2 hx.1.2⟩,
      (ac n q9 q8 qq bg bf x).2 hx.2⟩
  have hStB : 2 * (qa n).card = (qt n).card + ((qt n).filter (qk n q9 q8)).card := by
    refine qw n q9 q8 qu av be bd cs cp (qt n) ?_
    intro x hx
    rw [qm] at hx ⊢
    exact ⟨ai n qu bc bt x hx.1,
      (ac n q0 q1 qu au ar x).2 hx.2⟩
  have hStC : 2 * (qt n).card = (ak n).card + (br n).card :=
    qw n q0 q1 ae aq bb ba cr co (ak n)
      (fun x hx => ai n ae az bs x hx)
  have eU : (qt n).filter (qk n q9 q8) = ca n := by
    ext x
    unfold ca
    rw [Finset.mem_filter, Finset.mem_filter, qm]
    constructor
    · rintro ⟨⟨hT, -⟩, hN⟩
      exact ⟨hT, hN⟩
    · rintro ⟨hT, hN⟩
      refine ⟨⟨hT, fun j i hv => ?_⟩, hN⟩
      exact (Bool.false_ne_true ((cm _ (hN j i).1 (hN j i).2).symm.trans hv)).elim
  have eZ : (qa n).filter (qk n qd qc) = br n := by
    ext x
    unfold br
    rw [Finset.mem_filter, Finset.mem_filter, qx, qm]
    constructor
    · rintro ⟨⟨⟨hT, hC⟩, -⟩, hN⟩
      refine ⟨hT, fun j i => ⟨ao _ (hN j i).1 (hN j i).2, ?_⟩⟩
      rw [Bool.eq_false_iff]
      intro hv
      obtain ⟨j', i', -, hv'⟩ := hC j i hv
      exact Bool.false_ne_true ((ao _ (hN j' i').1 (hN j' i').2).symm.trans hv')
    · rintro ⟨hT, hN⟩
      refine ⟨⟨⟨hT, fun j i hv => ?_⟩, fun j i hv => ?_⟩, fun j i => ⟨?_, ?_⟩⟩
      · exact (Bool.false_ne_true ((hN j i).2.symm.trans hv)).elim
      · exact (Bool.false_ne_true ((bx _ (hN j i).2).symm.trans hv)).elim
      · exact bw _ (hN j i).1
      · exact bv _ (hN j i).1
  rw [eU] at hStB
  rw [eZ] at hStA
  omega

/-- Arrays of m+1 columns (each column a pair: top, bottom) whose first column satisfies F,
whose columns all satisfy K, and whose consecutive columns satisfy R. -/
def qi (R : Fin 6 × Fin 6 → Fin 6 × Fin 6 → Bool) (F K : Fin 6 × Fin 6 → Bool) (m : ℕ) :
    Finset (Fin (m + 1) → Fin 6 × Fin 6) :=
  Finset.univ.filter (fun y => F (y ⟨0, Nat.succ_pos m⟩) = true ∧ (∀ j, K (y j) = true) ∧
    ∀ j : Fin m, R (y j.castSucc) (y j.succ) = true)

theorem ql (R : Fin 6 × Fin 6 → Fin 6 × Fin 6 → Bool) (F K : Fin 6 × Fin 6 → Bool) (m : ℕ)
    (y : Fin (m + 1) → Fin 6 × Fin 6) :
    y ∈ qi R F K m ↔ F (y ⟨0, Nat.succ_pos m⟩) = true ∧ (∀ j, K (y j) = true) ∧
      ∀ j : Fin m, R (y j.castSucc) (y j.succ) = true := by
  unfold qi
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

theorem qn (R : Fin 6 × Fin 6 → Fin 6 × Fin 6 → Bool) (F K : Fin 6 × Fin 6 → Bool)
    (m : ℕ) (t : Fin (m + 1) → Fin 6 × Fin 6) (c : Fin 6 × Fin 6) :
    (Fin.snoc t c : Fin (m + 1 + 1) → Fin 6 × Fin 6) ∈ qi R F K (m + 1) ↔
      t ∈ qi R F K m ∧ K c = true ∧ R (t (Fin.last m)) c = true := by
  rw [ql, ql]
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
theorem bk (R : Fin 6 × Fin 6 → Fin 6 × Fin 6 → Bool) (F K P : Fin 6 × Fin 6 → Bool)
    (m : ℕ) :
    ((qi R F K (m + 1)).filter (fun y => P (y (Fin.last (m + 1))) = true)).card =
      ∑ t ∈ qi R F K m, (Finset.univ.filter (fun c : Fin 6 × Fin 6 =>
        K c = true ∧ R (t (Fin.last m)) c = true ∧ P c = true)).card := by
  have H : (((qi R F K (m + 1)).filter (fun y => P (y (Fin.last (m + 1))) = true) :
      Finset (Fin (m + 1 + 1) → Fin 6 × Fin 6)) : Set (Fin (m + 1 + 1) → Fin 6 × Fin 6)).MapsTo
      (fun y : Fin (m + 1 + 1) → Fin 6 × Fin 6 => Fin.init y)
      ((qi R F K m : Finset (Fin (m + 1) → Fin 6 × Fin 6)) :
        Set (Fin (m + 1) → Fin 6 × Fin 6)) := by
    intro y hy
    have hy1 := (Finset.mem_filter.1 (Finset.mem_coe.1 hy)).1
    have e : y = (Fin.snoc (Fin.init y) (y (Fin.last (m + 1))) :
        Fin (m + 1 + 1) → Fin 6 × Fin 6) := (Fin.snoc_init_self y).symm
    rw [e, qn] at hy1
    exact Finset.mem_coe.2 hy1.1
  rw [Finset.card_eq_sum_card_fiberwise H]
  apply Finset.sum_congr rfl
  intro t ht
  apply Finset.card_nbij' (fun y : Fin (m + 1 + 1) → Fin 6 × Fin 6 => y (Fin.last (m + 1)))
    (fun c : Fin 6 × Fin 6 => (Fin.snoc t c : Fin (m + 1 + 1) → Fin 6 × Fin 6))
  · intro y hy
    have hy' := Finset.mem_filter.1 (Finset.mem_coe.1 hy)
    have hyW := (Finset.mem_filter.1 hy'.1).1
    have hP := (Finset.mem_filter.1 hy'.1).2
    have hyt : Fin.init y = t := hy'.2
    have e : y = (Fin.snoc (Fin.init y) (y (Fin.last (m + 1))) :
        Fin (m + 1 + 1) → Fin 6 × Fin 6) := (Fin.snoc_init_self y).symm
    rw [e, qn] at hyW
    obtain ⟨-, hK, hR⟩ := hyW
    rw [hyt] at hR
    exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hK, hR, hP⟩)
  · intro c hc
    obtain ⟨hK, hR, hP⟩ := (Finset.mem_filter.1 (Finset.mem_coe.1 hc)).2
    have hW := (qn R F K m t c).2 ⟨ht, hK, hR⟩
    have hP' : P ((Fin.snoc t c : Fin (m + 1 + 1) → Fin 6 × Fin 6) (Fin.last (m + 1))) = true := by
      rw [Fin.snoc_last]
      exact hP
    exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hW, hP'⟩, Fin.init_snoc _ _⟩)
  · intro y hy
    have hyt : Fin.init y = t := (Finset.mem_filter.1 (Finset.mem_coe.1 hy)).2
    show (Fin.snoc t (y (Fin.last (m + 1))) : Fin (m + 1 + 1) → Fin 6 × Fin 6) = y
    rw [← hyt]
    exact Fin.snoc_init_self y
  · intro c _
    show (Fin.snoc t c : Fin (m + 1 + 1) → Fin 6 × Fin 6) (Fin.last (m + 1)) = c
    rw [Fin.snoc_last]

/-- The arrays with one column. -/
theorem qo (R : Fin 6 × Fin 6 → Fin 6 × Fin 6 → Bool) (F K P : Fin 6 × Fin 6 → Bool) :
    ((qi R F K 0).filter (fun y => P (y (Fin.last 0)) = true)).card =
      (Finset.univ.filter (fun c : Fin 6 × Fin 6 => F c = true ∧ K c = true ∧ P c = true)).card := by
  apply Finset.card_nbij' (fun y : Fin (0 + 1) → Fin 6 × Fin 6 => y (Fin.last 0))
    (fun c : Fin 6 × Fin 6 => fun _ : Fin (0 + 1) => c)
  · intro y hy
    have hy' := Finset.mem_filter.1 (Finset.mem_coe.1 hy)
    obtain ⟨hF, hK, -⟩ := (ql R F K 0 y).1 hy'.1
    exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hF, hK _, hy'.2⟩)
  · intro c hc
    obtain ⟨hF, hK, hP⟩ := (Finset.mem_filter.1 (Finset.mem_coe.1 hc)).2
    exact Finset.mem_coe.2 (Finset.mem_filter.2
      ⟨(ql R F K 0 _).2 ⟨hF, fun _ => hK, fun j => j.elim0⟩, hP⟩)
  · intro y _
    funext j
    show y (Fin.last 0) = y j
    have hj : j = Fin.last 0 := Fin.ext (by have := j.isLt; rw [Fin.val_last]; omega)
    rw [hj]
  · intro c _
    rfl

/-- The transfer step when the weights depend only on whether Q holds at the last column. -/
theorem qy (R : Fin 6 × Fin 6 → Fin 6 × Fin 6 → Bool) (F K P Q : Fin 6 × Fin 6 → Bool)
    (wa wb m : ℕ)
    (hw : ∀ d : Fin 6 × Fin 6, K d = true →
      (Finset.univ.filter (fun c : Fin 6 × Fin 6 => K c = true ∧ R d c = true ∧ P c = true)).card =
        if Q d = true then wa else wb) :
    ((qi R F K (m + 1)).filter (fun y => P (y (Fin.last (m + 1))) = true)).card =
      ((qi R F K m).filter (fun y => Q (y (Fin.last m)) = true)).card * wa +
        ((qi R F K m).filter (fun y => ¬ (Q (y (Fin.last m)) = true))).card * wb := by
  rw [bk]
  have e : ∀ t ∈ qi R F K m,
      (Finset.univ.filter (fun c : Fin 6 × Fin 6 =>
        K c = true ∧ R (t (Fin.last m)) c = true ∧ P c = true)).card =
        if Q (t (Fin.last m)) = true then wa else wb :=
    fun t ht => hw (t (Fin.last m)) (((ql R F K m t).1 ht).2.1 (Fin.last m))
  rw [Finset.sum_congr rfl e, Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul,
    smul_eq_mul]

/-- The columns of an array, as pairs (top, bottom). -/
def qj (n : ℕ) (x : Fin n → Fin 2 → Fin 6) : Fin n → Fin 6 × Fin 6 := fun j => (x j 0, x j 1)

theorem qs (n : ℕ) (S : Finset (Fin n → Fin 6 × Fin 6)) :
    (Finset.univ.filter (fun x : Fin n → Fin 2 → Fin 6 => qj n x ∈ S)).card = S.card := by
  apply Finset.card_nbij' (qj n)
    (fun y : Fin n → Fin 6 × Fin 6 => fun j i => if i = 0 then (y j).1 else (y j).2)
  · intro x hx
    exact Finset.mem_coe.2 (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).2
  · intro y hy
    have e : qj n (fun j i => if i = 0 then (y j).1 else (y j).2) = y := by
      funext j
      show ((if (0 : Fin 2) = 0 then (y j).1 else (y j).2),
        (if (1 : Fin 2) = 0 then (y j).1 else (y j).2)) = y j
      have e0 : (if (0 : Fin 2) = 0 then (y j).1 else (y j).2) = (y j).1 := if_pos rfl
      have e1 : (if (1 : Fin 2) = 0 then (y j).1 else (y j).2) = (y j).2 :=
        if_neg (show ¬ ((1 : Fin 2) = 0) by decide)
      exact (congrArg₂ Prod.mk e0 e1).trans Prod.mk.eta
    refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
    show qj n (fun j i => if i = 0 then (y j).1 else (y j).2) ∈ S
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
def qb (d c : Fin 6 × Fin 6) : Bool :=
  decide (¬ clash d.1 c.1 ∧ ¬ clash d.2 c.2 ∧ ¬ clash d.1 c.2 ∧ ¬ clash d.2 c.1)

/-- The first column has top element zero. -/
def qe (c : Fin 6 × Fin 6) : Bool := decide (c.1 = 0)

/-- No condition on the columns. -/
def qr (_c : Fin 6 × Fin 6) : Bool := true

/-- The column has no entry 2 or 3. -/
def qh (c : Fin 6 × Fin 6) : Bool :=
  decide ((q9 c.1 = false ∧ q8 c.1 = false) ∧ (q9 c.2 = false ∧ q8 c.2 = false))

/-- The column has entries in {0, 5} only. -/
def qg (c : Fin 6 × Fin 6) : Bool :=
  decide ((q0 c.1 = false ∧ q1 c.1 = false) ∧ (q0 c.2 = false ∧ q1 c.2 = false))

/-- The two entries of the column clash (lie in the same pair). -/
def q6 (c : Fin 6 × Fin 6) : Bool := decide (clash c.1 c.2)

/-- They do not. -/
def qv (c : Fin 6 × Fin 6) : Bool := decide (¬ clash c.1 c.2)

theorem ab (m : ℕ) (x : Fin (m + 1) → Fin 2 → Fin 6) :
    noClash (m + 1) x ↔
      ∀ j : Fin m, qb (qj (m + 1) x j.castSucc) (qj (m + 1) x j.succ) = true := by
  constructor
  · intro h j
    obtain ⟨h1, h2, h3⟩ := h j.castSucc j.succ rfl
    unfold qb
    exact decide_eq_true ⟨h1 0, h1 1, h2, h3⟩
  · intro h j k hk
    have hj : j.val < m := by
      have := k.isLt
      omega
    have e1 : (⟨j.val, hj⟩ : Fin m).castSucc = j := Fin.ext rfl
    have e2 : (⟨j.val, hj⟩ : Fin m).succ = k := Fin.ext (by rw [Fin.val_succ]; exact hk.symm)
    have h' := of_decide_eq_true (h ⟨j.val, hj⟩)
    rw [e1, e2] at h'
    obtain ⟨h1, h2, h3, h4⟩ := h'
    exact ⟨Fin.forall_fin_two.2 ⟨h1, h2⟩, h3, h4⟩

theorem aa (m : ℕ) (x : Fin (m + 1) → Fin 2 → Fin 6) :
    topLeftZero (m + 1) x ↔ qe (qj (m + 1) x ⟨0, Nat.succ_pos m⟩) = true := by
  constructor
  · intro h
    unfold qe
    exact decide_eq_true (h ⟨0, Nat.succ_pos m⟩ rfl)
  · intro h j hj
    have e : j = ⟨0, Nat.succ_pos m⟩ := Fin.ext hj
    rw [e]
    exact of_decide_eq_true h

theorem cb (K : Fin 6 × Fin 6 → Bool) (P : Fin 6 → Prop)
    (hK : ∀ p q : Fin 6, K (p, q) = true ↔ (P p ∧ P q)) (m : ℕ)
    (x : Fin (m + 1) → Fin 2 → Fin 6) :
    (∀ j : Fin (m + 1), ∀ i : Fin 2, P (x j i)) ↔ ∀ j, K (qj (m + 1) x j) = true := by
  constructor
  · intro h j
    exact (hK (x j 0) (x j 1)).2 ⟨h j 0, h j 1⟩
  · intro h j
    exact Fin.forall_fin_two.2 ((hK (x j 0) (x j 1)).1 (h j))

theorem ck : ∀ p q : Fin 6, qh (p, q) = true ↔
    ((q9 p = false ∧ q8 p = false) ∧ (q9 q = false ∧ q8 q = false)) := by
  intro p q
  unfold qh
  exact ⟨of_decide_eq_true, decide_eq_true⟩

theorem cj : ∀ p q : Fin 6, qg (p, q) = true ↔
    ((q0 p = false ∧ q1 p = false) ∧ (q0 q = false ∧ q1 q = false)) := by
  intro p q
  unfold qg
  exact ⟨of_decide_eq_true, decide_eq_true⟩

theorem bo (m : ℕ) : (ak (m + 1)).card = (qi qb qe qr m).card := by
  have e : ak (m + 1) = Finset.univ.filter
      (fun x : Fin (m + 1) → Fin 2 → Fin 6 => qj (m + 1) x ∈ qi qb qe qr m) := by
    ext x
    rw [qz, Finset.mem_filter, ql, ab, aa]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨Finset.mem_univ _, h2, fun _ => rfl, h1⟩
    · rintro ⟨-, h2, -, h1⟩
      exact ⟨h1, h2⟩
  rw [e, qs]

theorem bn (m : ℕ) : (ca (m + 1)).card = (qi qb qe qh m).card := by
  have e : ca (m + 1) = Finset.univ.filter
      (fun x : Fin (m + 1) → Fin 2 → Fin 6 => qj (m + 1) x ∈ qi qb qe qh m) := by
    ext x
    unfold ca
    rw [Finset.mem_filter, Finset.mem_filter, qz, ql, ab, aa]
    have hk := cb qh (fun v => q9 v = false ∧ q8 v = false) ck m x
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨Finset.mem_univ _, h2, hk.1 h3, h1⟩
    · rintro ⟨-, h2, h3, h1⟩
      exact ⟨⟨h1, h2⟩, hk.2 h3⟩
  rw [e, qs]

theorem bm (m : ℕ) : (br (m + 1)).card = (qi qb qe qg m).card := by
  have e : br (m + 1) = Finset.univ.filter
      (fun x : Fin (m + 1) → Fin 2 → Fin 6 => qj (m + 1) x ∈ qi qb qe qg m) := by
    ext x
    unfold br
    rw [Finset.mem_filter, Finset.mem_filter, qz, ql, ab, aa]
    have hk := cb qg (fun v => q0 v = false ∧ q1 v = false) cj m x
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨Finset.mem_univ _, h2, hk.1 h3, h1⟩
    · rintro ⟨-, h2, h3, h1⟩
      exact ⟨⟨h1, h2⟩, hk.2 h3⟩
  rw [e, qs]

theorem ch : ∀ d : Fin 6 × Fin 6, qr d = true →
    (Finset.univ.filter (fun c : Fin 6 × Fin 6 =>
      qr c = true ∧ qb d c = true ∧ q6 c = true)).card = if q6 d = true then 8 else 4 := by
  decide +kernel

theorem ci : ∀ d : Fin 6 × Fin 6, qr d = true →
    (Finset.univ.filter (fun c : Fin 6 × Fin 6 =>
      qr c = true ∧ qb d c = true ∧ qv c = true)).card = if q6 d = true then 8 else 0 := by
  decide +kernel

theorem cf : ∀ d : Fin 6 × Fin 6, qh d = true →
    (Finset.univ.filter (fun c : Fin 6 × Fin 6 =>
      qh c = true ∧ qb d c = true ∧ q6 c = true)).card = if q6 d = true then 4 else 0 := by
  decide +kernel

theorem cg : ∀ d : Fin 6 × Fin 6, qh d = true →
    (Finset.univ.filter (fun c : Fin 6 × Fin 6 =>
      qh c = true ∧ qb d c = true ∧ qv c = true)).card = if q6 d = true then 0 else 0 := by
  decide +kernel

theorem cc : ∀ d : Fin 6 × Fin 6, qg d = true →
    (Finset.univ.filter (fun c : Fin 6 × Fin 6 =>
      qg c = true ∧ qb d c = true ∧ q6 c = true)).card = if q6 d = true then 0 else 0 := by
  decide +kernel

theorem cd : ∀ d : Fin 6 × Fin 6, qg d = true →
    (Finset.univ.filter (fun c : Fin 6 × Fin 6 =>
      qg c = true ∧ qb d c = true ∧ qv c = true)).card = if q6 d = true then 0 else 0 := by
  decide +kernel

theorem bp :
    (Finset.univ.filter (fun c : Fin 6 × Fin 6 =>
      qe c = true ∧ qr c = true ∧ q6 c = true)).card = 2 ∧
    (Finset.univ.filter (fun c : Fin 6 × Fin 6 =>
      qe c = true ∧ qr c = true ∧ qv c = true)).card = 4 ∧
    (Finset.univ.filter (fun c : Fin 6 × Fin 6 =>
      qe c = true ∧ qh c = true ∧ q6 c = true)).card = 2 ∧
    (Finset.univ.filter (fun c : Fin 6 × Fin 6 =>
      qe c = true ∧ qh c = true ∧ qv c = true)).card = 2 ∧
    (Finset.univ.filter (fun c : Fin 6 × Fin 6 =>
      qe c = true ∧ qg c = true ∧ q6 c = true)).card = 2 ∧
    (Finset.univ.filter (fun c : Fin 6 × Fin 6 =>
      qe c = true ∧ qg c = true ∧ qv c = true)).card = 0 := by
  decide +kernel

theorem cl : ∀ c : Fin 6 × Fin 6, qv c = true ↔ ¬ (q6 c = true) := by
  decide

theorem qp (K : Fin 6 × Fin 6 → Bool) (m : ℕ) :
    (qi qb qe K m).filter (fun y => ¬ (q6 (y (Fin.last m)) = true)) =
      (qi qb qe K m).filter (fun y => qv (y (Fin.last m)) = true) :=
  Finset.filter_congr (fun y _ => (cl (y (Fin.last m))).symm)

theorem ag (K : Fin 6 × Fin 6 → Bool) (m : ℕ) (e1 e2 n1 n2 : ℕ)
    (hwe : ∀ d : Fin 6 × Fin 6, K d = true →
      (Finset.univ.filter (fun c : Fin 6 × Fin 6 =>
        K c = true ∧ qb d c = true ∧ q6 c = true)).card = if q6 d = true then e1 else e2)
    (hwn : ∀ d : Fin 6 × Fin 6, K d = true →
      (Finset.univ.filter (fun c : Fin 6 × Fin 6 =>
        K c = true ∧ qb d c = true ∧ qv c = true)).card = if q6 d = true then n1 else n2) :
    ((qi qb qe K (m + 1)).filter (fun y => q6 (y (Fin.last (m + 1))) = true)).card =
      ((qi qb qe K m).filter (fun y => q6 (y (Fin.last m)) = true)).card * e1 +
        ((qi qb qe K m).filter (fun y => ¬ (q6 (y (Fin.last m)) = true))).card * e2 ∧
    ((qi qb qe K (m + 1)).filter (fun y => ¬ (q6 (y (Fin.last (m + 1))) = true))).card =
      ((qi qb qe K m).filter (fun y => q6 (y (Fin.last m)) = true)).card * n1 +
        ((qi qb qe K m).filter (fun y => ¬ (q6 (y (Fin.last m)) = true))).card * n2 := by
  refine ⟨qy qb qe K q6 q6 e1 e2 m hwe, ?_⟩
  rw [qp K (m + 1)]
  exact qy qb qe K qv q6 n1 n2 m hwn

theorem al (T : ℕ → ℕ) (h1 : T 1 = 48) (h2 : T 2 = 576)
    (hrec : ∀ m, T (m + 2) = 8 * T (m + 1) + 32 * T m) :
    ∀ k : ℕ, (T (k + 1) : ℝ) = (1 / 4 : ℝ) * Real.sqrt 3 *
      (-((4 - 4 * Real.sqrt 3) ^ (k + 2)) + (4 * (1 + Real.sqrt 3)) ^ (k + 2)) := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hr1 : (4 * (1 + Real.sqrt 3)) ^ 2 = 8 * (4 * (1 + Real.sqrt 3)) + 32 := by
    linear_combination 16 * hs
  have hr2 : (4 - 4 * Real.sqrt 3) ^ 2 = 8 * (4 - 4 * Real.sqrt 3) + 32 := by
    linear_combination 16 * hs
  have hpair : ∀ k : ℕ,
      (T (k + 1) : ℝ) = (1 / 4 : ℝ) * Real.sqrt 3 *
        (-((4 - 4 * Real.sqrt 3) ^ (k + 2)) + (4 * (1 + Real.sqrt 3)) ^ (k + 2)) ∧
      (T (k + 2) : ℝ) = (1 / 4 : ℝ) * Real.sqrt 3 *
        (-((4 - 4 * Real.sqrt 3) ^ (k + 3)) + (4 * (1 + Real.sqrt 3)) ^ (k + 3)) := by
    intro k
    induction k with
    | zero =>
      refine ⟨?_, ?_⟩
      · rw [show (0 : ℕ) + 1 = 1 from rfl, h1]
        norm_num
        linear_combination -16 * hs
      · rw [show (0 : ℕ) + 2 = 2 from rfl, h2]
        norm_num
        linear_combination (-32 * (Real.sqrt 3 ^ 2 + 6)) * hs
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      have hR := hrec (k + 1)
      rw [show k + 1 + 2 = k + 3 by omega, show k + 1 + 1 = k + 2 by omega] at hR
      have hRr : (T (k + 3) : ℝ) = 8 * (T (k + 2) : ℝ) + 32 * (T (k + 1) : ℝ) := by
        exact_mod_cast hR
      have p1 : (4 * (1 + Real.sqrt 3)) ^ (k + 4) =
          8 * (4 * (1 + Real.sqrt 3)) ^ (k + 3) + 32 * (4 * (1 + Real.sqrt 3)) ^ (k + 2) := by
        rw [show k + 4 = (k + 2) + 2 by omega, show k + 3 = (k + 2) + 1 by omega, pow_add,
          pow_succ, hr1]
        ring
      have p2 : (4 - 4 * Real.sqrt 3) ^ (k + 4) =
          8 * (4 - 4 * Real.sqrt 3) ^ (k + 3) + 32 * (4 - 4 * Real.sqrt 3) ^ (k + 2) := by
        rw [show k + 4 = (k + 2) + 2 by omega, show k + 3 = (k + 2) + 1 by omega, pow_add,
          pow_succ, hr2]
        ring
      rw [show k + 1 + 2 = k + 3 by omega, show k + 1 + 3 = k + 4 by omega, hRr, ih.1, ih.2, p1, p2]
      ring
  intro k
  exact (hpair k).1

theorem OMA.solution : type_of% @OMA.S_oeis_a233175.main := by
  obtain ⟨ce, hce⟩ : ∃ f : ℕ → ℕ, ∀ m, f m =
      ((qi qb qe qr m).filter (fun y => q6 (y (Fin.last m)) = true)).card :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨cn, hcn⟩ : ∃ f : ℕ → ℕ, ∀ m, f m =
      ((qi qb qe qr m).filter (fun y => ¬ (q6 (y (Fin.last m)) = true))).card :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨ue, hue⟩ : ∃ f : ℕ → ℕ, ∀ m, f m =
      ((qi qb qe qh m).filter (fun y => q6 (y (Fin.last m)) = true)).card :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨un, hun⟩ : ∃ f : ℕ → ℕ, ∀ m, f m =
      ((qi qb qe qh m).filter (fun y => ¬ (q6 (y (Fin.last m)) = true))).card :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨ze, hze⟩ : ∃ f : ℕ → ℕ, ∀ m, f m =
      ((qi qb qe qg m).filter (fun y => q6 (y (Fin.last m)) = true)).card :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨zn, hzn⟩ : ∃ f : ℕ → ℕ, ∀ m, f m =
      ((qi qb qe qg m).filter (fun y => ¬ (q6 (y (Fin.last m)) = true))).card :=
    ⟨_, fun _ => rfl⟩
  have rT : ∀ m, ce (m + 1) = ce m * 8 + cn m * 4 ∧ cn (m + 1) = ce m * 8 + cn m * 0 := by
    intro m
    rw [hce (m + 1), hcn (m + 1), hce m, hcn m]
    exact ag qr m 8 4 8 0 ch ci
  have rU : ∀ m, ue (m + 1) = ue m * 4 + un m * 0 ∧ un (m + 1) = ue m * 0 + un m * 0 := by
    intro m
    rw [hue (m + 1), hun (m + 1), hue m, hun m]
    exact ag qh m 4 0 0 0 cf cg
  have rZ : ∀ m, ze (m + 1) = ze m * 0 + zn m * 0 ∧ zn (m + 1) = ze m * 0 + zn m * 0 := by
    intro m
    rw [hze (m + 1), hzn (m + 1), hze m, hzn m]
    exact ag qg m 0 0 0 0 cc cd
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := bp
  have ce0 : ce 0 = 2 := by
    rw [hce 0, qo qb qe qr q6]
    exact b1
  have cn0 : cn 0 = 4 := by
    rw [hcn 0, qp qr 0, qo qb qe qr qv]
    exact b2
  have ue0 : ue 0 = 2 := by
    rw [hue 0, qo qb qe qh q6]
    exact b3
  have un0 : un 0 = 2 := by
    rw [hun 0, qp qh 0, qo qb qe qh qv]
    exact b4
  have ze0 : ze 0 = 2 := by
    rw [hze 0, qo qb qe qg q6]
    exact b5
  have zn0 : zn 0 = 0 := by
    rw [hzn 0, qp qg 0, qo qb qe qg qv]
    exact b6
  obtain ⟨T, hTdef⟩ : ∃ T : ℕ → ℕ, ∀ m, T m = ce m + cn m := ⟨_, fun _ => rfl⟩
  have hT0 : T 0 = 6 := by rw [hTdef 0]; omega
  have hT1 : T 1 = 48 := by
    obtain ⟨r1, r2⟩ : ce 1 = ce 0 * 8 + cn 0 * 4 ∧ cn 1 = ce 0 * 8 + cn 0 * 0 := rT 0
    rw [hTdef 1]
    omega
  have hT2 : T 2 = 576 := by
    obtain ⟨r1, r2⟩ : ce 1 = ce 0 * 8 + cn 0 * 4 ∧ cn 1 = ce 0 * 8 + cn 0 * 0 := rT 0
    obtain ⟨s1, s2⟩ : ce 2 = ce 1 * 8 + cn 1 * 4 ∧ cn 2 = ce 1 * 8 + cn 1 * 0 := rT 1
    rw [hTdef 2]
    omega
  have hT3 : T 3 = 6144 := by
    obtain ⟨r1, r2⟩ : ce 1 = ce 0 * 8 + cn 0 * 4 ∧ cn 1 = ce 0 * 8 + cn 0 * 0 := rT 0
    obtain ⟨s1, s2⟩ : ce 2 = ce 1 * 8 + cn 1 * 4 ∧ cn 2 = ce 1 * 8 + cn 1 * 0 := rT 1
    obtain ⟨t1, t2⟩ : ce 3 = ce 2 * 8 + cn 2 * 4 ∧ cn 3 = ce 2 * 8 + cn 2 * 0 := rT 2
    rw [hTdef 3]
    omega
  have hTrec : ∀ m, T (m + 2) = 8 * T (m + 1) + 32 * T m := by
    intro m
    obtain ⟨r1, r2⟩ := rT m
    obtain ⟨s1, s2⟩ : ce (m + 2) = ce (m + 1) * 8 + cn (m + 1) * 4 ∧
        cn (m + 2) = ce (m + 1) * 8 + cn (m + 1) * 0 := rT (m + 1)
    rw [hTdef (m + 2), hTdef (m + 1), hTdef m]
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
  have htot : ∀ m, 8 * a (m + 1) = T m + 2 * (ue m + un m) + 5 * (ze m + zn m) := by
    intro m
    have h1 := bl (m + 1)
    have h2 := Finset.card_filter_add_card_filter_not (s := qi qb qe qr m)
      (fun y => q6 (y (Fin.last m)) = true)
    have h3 := Finset.card_filter_add_card_filter_not (s := qi qb qe qh m)
      (fun y => q6 (y (Fin.last m)) = true)
    have h4 := Finset.card_filter_add_card_filter_not (s := qi qb qe qg m)
      (fun y => q6 (y (Fin.last m)) = true)
    rw [bo m, bn m, bm m, ← h2, ← h3, ← h4] at h1
    rw [hTdef m, hce m, hcn m, hue m, hun m, hze m, hzn m]
    omega
  obtain ⟨b, hb⟩ : ∃ b : ℕ → ℕ, ∀ n, a n = b n := ⟨a, fun _ => rfl⟩
  have htotb : ∀ m, 8 * b (m + 1) = T m + 2 * (ue m + un m) + 5 * (ze m + zn m) := by
    intro m
    rw [← hb]
    exact htot m
  have h8b : ∀ k, 8 * b (k + 2) = T (k + 1) + 16 * 4 ^ k := by
    intro k
    have h := htotb (k + 1)
    rw [show k + 1 + 1 = k + 2 by omega] at h
    obtain ⟨u1, u2⟩ := hU k
    obtain ⟨z1, z2⟩ := hZ k
    omega
  have v1 : b 1 = 3 := by
    have h := htotb 0
    rw [show (0 : ℕ) + 1 = 1 from rfl] at h
    omega
  have v2 : b 2 = 8 := by
    have h := h8b 0
    rw [show (0 : ℕ) + 2 = 2 from rfl, show (0 : ℕ) + 1 = 1 from rfl, pow_zero] at h
    omega
  have v3 : b 3 = 80 := by
    have h := h8b 1
    rw [show (1 : ℕ) + 2 = 3 from rfl, show (1 : ℕ) + 1 = 2 from rfl, pow_one] at h
    omega
  have v4 : b 4 = 800 := by
    have h := h8b 2
    rw [show (2 : ℕ) + 2 = 4 from rfl, show (2 : ℕ) + 1 = 3 from rfl] at h
    norm_num at h
    omega
  refine ⟨?_, ?_⟩
  · obtain ⟨f, hf⟩ : ∃ f : ℕ → ℚ, ∀ n, f n = if n = 0 then (0 : ℚ) else (a n : ℚ) :=
      ⟨_, fun _ => rfl⟩
    have hfun : (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) = f :=
      funext fun n => (hf n).symm
    have f0 : f 0 = 0 := by rw [hf, if_pos (rfl : (0 : ℕ) = 0)]
    have f1 : f 1 = 3 := by
      rw [hf, if_neg (show ¬ ((1 : ℕ) = 0) by norm_num), hb]
      exact_mod_cast v1
    have f2 : f 2 = 8 := by
      rw [hf, if_neg (show ¬ ((2 : ℕ) = 0) by norm_num), hb]
      exact_mod_cast v2
    have f3 : f 3 = 80 := by
      rw [hf, if_neg (show ¬ ((3 : ℕ) = 0) by norm_num), hb]
      exact_mod_cast v3
    have f4 : f 4 = 800 := by
      rw [hf, if_neg (show ¬ ((4 : ℕ) = 0) by norm_num), hb]
      exact_mod_cast v4
    have frec : ∀ k, f (k + 5) = 12 * f (k + 4) - 128 * f (k + 2) := by
      intro k
      rw [hf, hf, hf, if_neg (show ¬ (k + 5 = 0) by omega), if_neg (show ¬ (k + 4 = 0) by omega),
        if_neg (show ¬ (k + 2 = 0) by omega)]
      simp only [hb]
      have q5 : (8 * b (k + 5) : ℚ) = (T (k + 4) : ℚ) + 16 * (4 : ℚ) ^ (k + 3) := by
        have h := h8b (k + 3)
        rw [show k + 3 + 2 = k + 5 by omega, show k + 3 + 1 = k + 4 by omega] at h
        exact_mod_cast h
      have q4 : (8 * b (k + 4) : ℚ) = (T (k + 3) : ℚ) + 16 * (4 : ℚ) ^ (k + 2) := by
        have h := h8b (k + 2)
        rw [show k + 2 + 2 = k + 4 by omega, show k + 2 + 1 = k + 3 by omega] at h
        exact_mod_cast h
      have q2 : (8 * b (k + 2) : ℚ) = (T (k + 1) : ℚ) + 16 * (4 : ℚ) ^ k := by
        exact_mod_cast h8b k
      have tr4 : (T (k + 4) : ℚ) = 8 * (T (k + 3) : ℚ) + 32 * (T (k + 2) : ℚ) := by
        have h := hTrec (k + 2)
        rw [show k + 2 + 2 = k + 4 by omega, show k + 2 + 1 = k + 3 by omega] at h
        exact_mod_cast h
      have tr3 : (T (k + 3) : ℚ) = 8 * (T (k + 2) : ℚ) + 32 * (T (k + 1) : ℚ) := by
        have h := hTrec (k + 1)
        rw [show k + 1 + 2 = k + 3 by omega, show k + 1 + 1 = k + 2 by omega] at h
        exact_mod_cast h
      have p3 : (4 : ℚ) ^ (k + 3) = 64 * (4 : ℚ) ^ k := by
        rw [pow_add]
        norm_num
        ring
      have p2 : (4 : ℚ) ^ (k + 2) = 16 * (4 : ℚ) ^ k := by
        rw [pow_add]
        norm_num
        ring
      rw [p3] at q5
      rw [p2] at q4
      linear_combination (q5 - 12 * q4 + 128 * q2 + tr4 - 4 * tr3) / 8
    rw [show PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) = PowerSeries.mk f
      from congrArg PowerSeries.mk hfun]
    have e : PowerSeries.mk f *
        ((1 - 4 * PowerSeries.X) * (1 - 8 * PowerSeries.X - 32 * PowerSeries.X ^ 2)) =
        PowerSeries.mk f
          - (PowerSeries.C : ℚ →+* PowerSeries ℚ) 12 * (PowerSeries.mk f * PowerSeries.X ^ 1)
          + (PowerSeries.C : ℚ →+* PowerSeries ℚ) 128 * (PowerSeries.mk f * PowerSeries.X ^ 3) := by
      rw [map_ofNat (PowerSeries.C : ℚ →+* PowerSeries ℚ) 12,
        map_ofNat (PowerSeries.C : ℚ →+* PowerSeries ℚ) 128]
      ring
    have e2 : (PowerSeries.X *
        (3 - 28 * PowerSeries.X - 16 * PowerSeries.X ^ 2 + 224 * PowerSeries.X ^ 3) :
        PowerSeries ℚ) =
        PowerSeries.X ^ 1 * (PowerSeries.C : ℚ →+* PowerSeries ℚ) 3
          - PowerSeries.X ^ 2 * (PowerSeries.C : ℚ →+* PowerSeries ℚ) 28
          - PowerSeries.X ^ 3 * (PowerSeries.C : ℚ →+* PowerSeries ℚ) 16
          + PowerSeries.X ^ 4 * (PowerSeries.C : ℚ →+* PowerSeries ℚ) 224 := by
      rw [map_ofNat (PowerSeries.C : ℚ →+* PowerSeries ℚ) 3,
        map_ofNat (PowerSeries.C : ℚ →+* PowerSeries ℚ) 28,
        map_ofNat (PowerSeries.C : ℚ →+* PowerSeries ℚ) 16,
        map_ofNat (PowerSeries.C : ℚ →+* PowerSeries ℚ) 224]
      ring
    rw [e, e2]
    ext n
    simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow',
      PowerSeries.coeff_mk, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_C]
    rcases Nat.lt_or_ge n 5 with hn | hn
    · interval_cases n
      · norm_num [f0]
      · norm_num [f0, f1]
      · norm_num [f1, f2]
      · norm_num [f0, f2, f3]
      · norm_num [f1, f3, f4]
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := ⟨n - 5, by omega⟩
      rw [if_pos (show 1 ≤ k + 5 by omega), if_pos (show 3 ≤ k + 5 by omega),
        if_pos (show 1 ≤ k + 5 by omega), if_pos (show 2 ≤ k + 5 by omega),
        if_pos (show 3 ≤ k + 5 by omega), if_pos (show 4 ≤ k + 5 by omega),
        if_neg (show ¬ (k + 5 - 1 = 0) by omega), if_neg (show ¬ (k + 5 - 2 = 0) by omega),
        if_neg (show ¬ (k + 5 - 3 = 0) by omega), if_neg (show ¬ (k + 5 - 4 = 0) by omega),
        show k + 5 - 1 = k + 4 by omega, show k + 5 - 3 = k + 2 by omega, frec k]
      ring
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    have h8 : (8 : ℝ) * (b (k + 2) : ℝ) = (T (k + 1) : ℝ) + 16 * (4 : ℝ) ^ k := by
      exact_mod_cast h8b k
    have hT := al T hT1 hT2 hTrec k
    have e2 : (2 : ℝ) ^ (2 * k + 1) = 2 * (4 : ℝ) ^ k := by
      rw [pow_succ (2 : ℝ) (2 * k), pow_mul (2 : ℝ) 2 k]
      norm_num
      ring
    rw [hb, show 2 * (k + 2) - 3 = 2 * k + 1 by omega, e2]
    linear_combination (h8 + hT) / 8
