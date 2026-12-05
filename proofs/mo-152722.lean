import OMAStatements.S_mo_152722

/-!
Proof for mo-152722: the greatest odd length is 37.

Lower bound. The 37 rationals `wa[i] / wb[i]` below have the property at every odd level up to
37: the kernel checks that the cells `⌊n * a / b⌋` (division of natural numbers) are distinct.

Upper bound. Suppose `x` has the property at the odd levels `1, 3, …, 39`. At level `n = 2h+1`
the cells `0, …, h-1` are the left cells; by the pigeonhole principle every cell holds exactly
one of `x 1, …, x n`.
1. A point of left cell `k` of level `2h+1` lies in cell `k` or `k+1` of level `2h+3`, by the
   side of the split point `(k+1)/(2h+3)` it is on (`next_cell`). So left points stay left.
2. If the point of cell `k` moves up, so does the point of cell `k+1`, since two points cannot
   share a cell. Hence there is a threshold `t ≤ h`: the points of the cells below `t` stay, the
   others move up one cell, and cell `t` of the new level holds some other term.
3. A state records, for every left cell, an interval `[lo, hi)` (in units `1/D`, with
   `D = lcm(3, 5, …, 39)`) that contains `D` times the point of that cell (`Holds`). Its child
   with threshold `t` cuts the intervals at the split points and gives cell `t` the whole cell.
   Only the left cells are tracked; the middle and right cells are not needed. A state whose
   intervals are contained in those of another state can be dropped (`holds_mono`).
4. A state is one natural number: digit `k` in base `2^96` is `lo + hi * 2^48` for cell `k`.
   `kids` lists the children for the thresholds allowed by the interval checks (`fb`, `lb`),
   `step` sorts the children of a whole level and drops every state contained in a neighbour
   (in particular repeats), and `bfs` iterates.
5. The kernel checks that no state is left at level 39 (`h = 19`), in 6 pieces. The soundness
   lemma `bfs_holds` turns a sequence with the property up to level 39 into a state at level 39.
-/

namespace MO152722Proof

open OMA.S_mo_152722

/-! ## The search, written for the kernel -/

/-- `max` written with the primitive comparison `Nat.ble`. -/
def maxN (a b : ℕ) : ℕ := cond (Nat.ble a b) b a

/-- `min` written with the primitive comparison `Nat.ble`. -/
def minN (a b : ℕ) : ℕ := cond (Nat.ble a b) a b

/-- Field `k` of the state stays in cell `k`: the lower end is kept and the upper end is cut at
the split point `s`. -/
noncomputable def stayAll (B b w n : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ _ => 0)
    (fun _ ih S s => Nat.add (Nat.add (Nat.mod S B) (Nat.mul (minN (Nat.mod (Nat.div S B) B) s) B))
      (Nat.mul (ih (Nat.div S b) (Nat.add s w)) b)) n

/-- Field `k` of the state moves to cell `k + 1`: the lower end is raised to the split point. -/
noncomputable def shiftAll (B b w n : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ _ => 0)
    (fun _ ih S s => Nat.add (Nat.add (maxN (Nat.mod S B) s) (Nat.mul (Nat.mod (Nat.div S B) B) B))
      (Nat.mul (ih (Nat.div S b) (Nat.add s w)) b)) n

/-- The first field whose lower end is not below its split point. -/
noncomputable def fb (B b w n : ℕ) : ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ) (fun _ _ k => k)
    (fun _ ih S s k => cond (Nat.blt (Nat.mod S B) s) (ih (Nat.div S b) (Nat.add s w) (Nat.succ k)) k) n

/-- One more than the last field whose upper end is not above its split point. -/
noncomputable def lb (B b w n : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → ℕ) (fun _ _ _ acc => acc)
    (fun _ ih S s k acc => ih (Nat.div S b) (Nat.add s w) (Nat.succ k)
      (cond (Nat.blt s (Nat.mod (Nat.div S B) B)) acc (Nat.succ k))) n

/-- The child with threshold `t`: fields below `t` from `P`, the full cell `t`, then `Q`. -/
def child (B b w P Q t : ℕ) : ℕ :=
  Nat.add (Nat.mod P (Nat.pow b t))
    (Nat.mul (Nat.add (Nat.add (Nat.mul t w) (Nat.mul (Nat.mul (Nat.succ t) w) B))
      (Nat.mul (Nat.div Q (Nat.pow b t)) b)) (Nat.pow b t))

/-- `[g a, g (a + 1), …, g (a + n - 1)]`. -/
noncomputable def rng (g : ℕ → ℕ) (n : ℕ) : ℕ → List ℕ :=
  Nat.rec (motive := fun _ => ℕ → List ℕ) (fun _ => []) (fun _ ih a => g a :: ih (Nat.succ a)) n

/-- The children with thresholds `a, …, c`. -/
noncomputable def kidsAux (B b w P Q a c : ℕ) : List ℕ :=
  rng (child B b w P Q) (Nat.sub (Nat.succ c) a) a

/-- All children of the state `S` with `h` fields, at cell width `w` of the next level. -/
noncomputable def kids (B b w h S : ℕ) : List ℕ :=
  kidsAux B b w (stayAll B b w h S w) (shiftAll B b w h S w) (lb B b w h S w 0 0) (fb B b w h S w 0)

/-- Merge of two lists (by structural recursion on both). -/
noncomputable def merge2 (l1 : List ℕ) : List ℕ → List ℕ :=
  List.rec (motive := fun _ => List ℕ → List ℕ) (fun l2 => l2)
    (fun a t1 ih1 l2 => List.rec (motive := fun _ => List ℕ) (a :: t1)
      (fun b t2 ih2 => cond (Nat.ble a b) (a :: ih1 (b :: t2)) (b :: ih2)) l2) l1

/-- Whether `a` is at most the head of `r`. -/
noncomputable def headLe (a : ℕ) (r : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun c _ _ => Nat.ble a c) r

/-- Put `a` in front of the first run of `rs` if that keeps the run ascending, else start a run. -/
noncomputable def addRun (a : ℕ) (rs : List (List ℕ)) : List (List ℕ) :=
  List.rec (motive := fun _ => List (List ℕ)) [[a]]
    (fun r rs' _ => cond (headLe a r) ((a :: r) :: rs') ([a] :: r :: rs')) rs

/-- The ascending runs of a list. -/
noncomputable def runs (l : List ℕ) : List (List ℕ) :=
  List.rec (motive := fun _ => List (List ℕ)) [] (fun a _ ih => addRun a ih) l

/-- Merge the runs in pairs; `acc` holds a run waiting for its partner. -/
noncomputable def mp (rs : List (List ℕ)) : List (List ℕ) → List (List ℕ) :=
  List.rec (motive := fun _ => List (List ℕ) → List (List ℕ)) (fun acc => acc)
    (fun r _ ih acc => List.rec (motive := fun _ => List (List ℕ)) (ih [r])
      (fun p _ _ => merge2 p r :: ih []) acc) rs

/-- `d` rounds of pairwise merging, then concatenation. -/
noncomputable def mall (d : ℕ) : List (List ℕ) → List ℕ :=
  Nat.rec (motive := fun _ => List (List ℕ) → List ℕ) (fun rs => rs.flatten)
    (fun _ ih rs => ih (mp rs [])) d

/-- Bottom-up merge sort of the ascending runs. -/
noncomputable def bsort (l : List ℕ) : List ℕ := mall 14 (runs l)

/-- `flatMap`. -/
noncomputable def fmap (g : ℕ → List ℕ) (l : List ℕ) : List ℕ :=
  List.rec (motive := fun _ => List ℕ) [] (fun a _ ih => List.append (g a) ih) l

/-- Whether every field of `A` (of the first `n`) is contained in the same field of `C`. -/
noncomputable def subF (B b n : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun _ _ => true)
    (fun _ ih A C => cond (Nat.ble (Nat.mod C B) (Nat.mod A B))
      (cond (Nat.ble (Nat.mod (Nat.div A B) B) (Nat.mod (Nat.div C B) B))
        (ih (Nat.div A b) (Nat.div C b)) false) false) n

/-- Whether `S` is contained (field by field) in the head of `t`. -/
noncomputable def subHead (B b n S : ℕ) (t : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun T _ _ => subF B b n S T) t

/-- Drop every state that is contained in the next one. -/
noncomputable def pr (B b n : ℕ) (l : List ℕ) : List ℕ :=
  List.rec (motive := fun _ => List ℕ) [] (fun S t ih => cond (subHead B b n S t) ih (S :: ih)) l

/-- One level of the search: all children of all states, sorted; a state contained in its
neighbour (in particular a repeat) is dropped, in both directions. -/
noncomputable def step (B b D h : ℕ) (L : List ℕ) : List ℕ :=
  pr B b (Nat.succ h) (List.reverse
    (pr B b (Nat.succ h) (bsort (fmap (kids B b (Nat.div D (Nat.add (Nat.mul 2 h) 3)) h) L))))

/-- `n` levels of the search, from the list `L` at level `h`. -/
noncomputable def bfs (B b D n : ℕ) : ℕ → List ℕ → List ℕ :=
  Nat.rec (motive := fun _ => ℕ → List ℕ → List ℕ) (fun _ L => L)
    (fun _ ih h L => ih (Nat.succ h) (step B b D h L)) n

/-- The part `i` (of `K`) of the list `L`. -/
def cls (K i : ℕ) (L : List ℕ) : List ℕ := L.filter fun S => Nat.beq (S % 1000003 % K) i

/-! ## Facts about the search functions -/

theorem maxN_eq (a b : ℕ) : maxN a b = max a b := by
  unfold maxN
  cases hc : Nat.ble a b
  · have : ¬ a ≤ b := fun h => by simp [Nat.ble_eq_true_of_le h] at hc
    simp [max_def, this]
  · have : a ≤ b := Nat.le_of_ble_eq_true hc
    simp [this]

theorem minN_eq (a b : ℕ) : minN a b = min a b := by
  unfold minN
  cases hc : Nat.ble a b
  · have : ¬ a ≤ b := fun h => by simp [Nat.ble_eq_true_of_le h] at hc
    simp [min_def, this]
  · have : a ≤ b := Nat.le_of_ble_eq_true hc
    simp [this]

theorem stayAll_zero (B b w S s : ℕ) : stayAll B b w 0 S s = 0 := rfl

theorem stayAll_succ (B b w n S s : ℕ) : stayAll B b w (n + 1) S s =
    S % B + minN (S / B % B) s * B + stayAll B b w n (S / b) (s + w) * b := rfl

theorem shiftAll_succ (B b w n S s : ℕ) : shiftAll B b w (n + 1) S s =
    maxN (S % B) s + S / B % B * B + shiftAll B b w n (S / b) (s + w) * b := rfl

theorem fb_zero (B b w S s k : ℕ) : fb B b w 0 S s k = k := rfl

theorem fb_succ (B b w n S s k : ℕ) : fb B b w (n + 1) S s k =
    cond (Nat.blt (S % B) s) (fb B b w n (S / b) (s + w) (k + 1)) k := rfl

theorem lb_zero (B b w S s k acc : ℕ) : lb B b w 0 S s k acc = acc := rfl

theorem lb_succ (B b w n S s k acc : ℕ) : lb B b w (n + 1) S s k acc =
    lb B b w n (S / b) (s + w) (k + 1) (cond (Nat.blt s (S / B % B)) acc (k + 1)) := rfl

theorem child_eq (B b w P Q t : ℕ) : child B b w P Q t =
    P % b ^ t + (t * w + (t + 1) * w * B + Q / b ^ t * b) * b ^ t := rfl

theorem rng_succ (g : ℕ → ℕ) (n a : ℕ) : rng g (n + 1) a = g a :: rng g n (a + 1) := rfl

theorem mem_rng (g : ℕ → ℕ) : ∀ (n a t : ℕ), a ≤ t → t < a + n → g t ∈ rng g n a := by
  intro n
  induction n with
  | zero => intro a t h1 h2; omega
  | succ n ih =>
    intro a t h1 h2
    rw [rng_succ]
    rcases Nat.eq_or_lt_of_le h1 with h | h
    · subst h; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih (a + 1) t h (by omega))

theorem mem_merge2 : ∀ (l1 l2 : List ℕ) (y : ℕ), (y ∈ l1 ∨ y ∈ l2) → y ∈ merge2 l1 l2 := by
  intro l1
  induction l1 with
  | nil =>
    intro l2 y hy
    rcases hy with hy | hy
    · simp at hy
    · exact hy
  | cons a t1 ih1 =>
    intro l2
    induction l2 with
    | nil =>
      intro y hy
      rcases hy with hy | hy
      · exact hy
      · simp at hy
    | cons c t2 ih2 =>
      intro y hy
      show y ∈ cond (Nat.ble a c) (a :: merge2 t1 (c :: t2)) (c :: merge2 (a :: t1) t2)
      cases Nat.ble a c
      · show y ∈ c :: merge2 (a :: t1) t2
        rcases hy with hy | hy
        · exact List.mem_cons_of_mem _ (ih2 y (Or.inl hy))
        · rcases List.mem_cons.1 hy with h | h
          · subst h; exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (ih2 y (Or.inr h))
      · show y ∈ a :: merge2 t1 (c :: t2)
        rcases hy with hy | hy
        · rcases List.mem_cons.1 hy with h | h
          · subst h; exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (ih1 _ y (Or.inl h))
        · exact List.mem_cons_of_mem _ (ih1 _ y (Or.inr hy))

theorem mem_addRun (a : ℕ) (rs : List (List ℕ)) (y : ℕ) (hy : y = a ∨ ∃ r ∈ rs, y ∈ r) :
    ∃ r ∈ addRun a rs, y ∈ r := by
  cases rs with
  | nil =>
    rcases hy with hy | ⟨r, hr, _⟩
    · exact ⟨[a], List.mem_singleton_self _, by rw [hy]; exact List.mem_singleton_self _⟩
    · simp at hr
  | cons r rs' =>
    show ∃ r' ∈ cond (headLe a r) ((a :: r) :: rs') ([a] :: r :: rs'), y ∈ r'
    cases headLe a r
    · rcases hy with hy | ⟨r0, hr0, hy0⟩
      · exact ⟨[a], List.mem_cons_self, by rw [hy]; exact List.mem_singleton_self _⟩
      · exact ⟨r0, List.mem_cons_of_mem _ hr0, hy0⟩
    · rcases hy with hy | ⟨r0, hr0, hy0⟩
      · exact ⟨a :: r, List.mem_cons_self, by rw [hy]; exact List.mem_cons_self⟩
      · rcases List.mem_cons.1 hr0 with h | h
        · subst h; exact ⟨a :: r0, List.mem_cons_self, List.mem_cons_of_mem _ hy0⟩
        · exact ⟨r0, List.mem_cons_of_mem _ h, hy0⟩

theorem mem_runs : ∀ (l : List ℕ) (y : ℕ), y ∈ l → ∃ r ∈ runs l, y ∈ r := by
  intro l
  induction l with
  | nil => intro y hy; simp at hy
  | cons a t ih =>
    intro y hy
    show ∃ r ∈ addRun a (runs t), y ∈ r
    apply mem_addRun
    rcases List.mem_cons.1 hy with h | h
    · exact Or.inl h
    · exact Or.inr (ih y h)

theorem mem_mp : ∀ (rs : List (List ℕ)),
    (∀ y, (∃ r ∈ rs, y ∈ r) → ∃ r ∈ mp rs [], y ∈ r) ∧
    (∀ p y, (y ∈ p ∨ ∃ r ∈ rs, y ∈ r) → ∃ r ∈ mp rs [p], y ∈ r) := by
  intro rs
  induction rs with
  | nil =>
    refine ⟨fun y ⟨r, hr, _⟩ => by simp at hr, fun p y hy => ?_⟩
    rcases hy with hy | ⟨r, hr, _⟩
    · exact ⟨p, List.mem_singleton_self _, hy⟩
    · simp at hr
  | cons r rs' ih =>
    refine ⟨fun y hy => ?_, fun p y hy => ?_⟩
    · show ∃ r' ∈ mp rs' [r], y ∈ r'
      apply ih.2
      rcases hy with ⟨r0, hr0, hy0⟩
      rcases List.mem_cons.1 hr0 with h | h
      · subst h; exact Or.inl hy0
      · exact Or.inr ⟨r0, h, hy0⟩
    · show ∃ r' ∈ merge2 p r :: mp rs' [], y ∈ r'
      rcases hy with hy | ⟨r0, hr0, hy0⟩
      · exact ⟨merge2 p r, List.mem_cons_self, mem_merge2 _ _ _ (Or.inl hy)⟩
      · rcases List.mem_cons.1 hr0 with h | h
        · subst h; exact ⟨merge2 p r0, List.mem_cons_self, mem_merge2 _ _ _ (Or.inr hy0)⟩
        · obtain ⟨r1, hr1, hy1⟩ := ih.1 y ⟨r0, h, hy0⟩
          exact ⟨r1, List.mem_cons_of_mem _ hr1, hy1⟩

theorem mem_mall : ∀ (d : ℕ) (rs : List (List ℕ)) (y : ℕ), (∃ r ∈ rs, y ∈ r) → y ∈ mall d rs := by
  intro d
  induction d with
  | zero => intro rs y hy; exact List.mem_flatten.2 hy
  | succ d ih => intro rs y hy; exact ih (mp rs []) y ((mem_mp rs).1 y hy)

theorem mem_bsort (l : List ℕ) (y : ℕ) (hy : y ∈ l) : y ∈ bsort l :=
  mem_mall _ _ _ (mem_runs l y hy)

theorem mem_fmap (g : ℕ → List ℕ) : ∀ (l : List ℕ) (a y : ℕ), a ∈ l → y ∈ g a → y ∈ fmap g l := by
  intro l
  induction l with
  | nil => intro a y ha; simp at ha
  | cons c t ih =>
    intro a y ha hy
    show y ∈ List.append (g c) (fmap g t)
    rcases List.mem_cons.1 ha with h | h
    · subst h; exact List.mem_append_left _ hy
    · exact List.mem_append_right _ (ih a y h hy)

theorem bfs_succ (B b D n h : ℕ) (L : List ℕ) :
    bfs B b D (n + 1) h L = bfs B b D n (h + 1) (step B b D h L) := rfl

theorem fb_ge (B b w : ℕ) : ∀ (n S s k : ℕ), k ≤ fb B b w n S s k := by
  intro n
  induction n with
  | zero => intro S s k; exact le_rfl
  | succ n ih =>
    intro S s k
    rw [fb_succ]
    cases Nat.blt (S % B) s
    · exact le_rfl
    · exact le_trans (Nat.le_succ k) (ih _ _ _)


/-- `fb` is past every field whose lower end is below its split point. -/
theorem fb_le (B b w : ℕ) : ∀ (n S s k t : ℕ), t ≤ n →
    (∀ j < t, S / b ^ j % B < s + j * w) → k + t ≤ fb B b w n S s k := by
  intro n
  induction n with
  | zero => intro S s k t ht _; simp [fb_zero]; omega
  | succ n ih =>
    intro S s k t ht hj
    rcases Nat.eq_zero_or_pos t with h0 | h0
    · subst h0; simpa using fb_ge B b w (n + 1) S s k
    · have h1 : S % B < s := by simpa using hj 0 h0
      rw [fb_succ, show Nat.blt (S % B) s = true by rw [Nat.blt_eq]; exact h1]
      have := ih (S / b) (s + w) (k + 1) (t - 1) (by omega) (fun j hjt => by
        have := hj (j + 1) (by omega)
        rw [pow_succ', ← Nat.div_div_eq_div_mul] at this
        have e : s + (j + 1) * w = s + w + j * w := by ring
        rw [e] at this
        exact this)
      simp only [cond_true]
      omega

/-- With every field good, `lb` returns its accumulator. -/
theorem lb_all (B b w : ℕ) : ∀ (n S s k acc : ℕ),
    (∀ j < n, s + j * w < S / b ^ j / B % B) → lb B b w n S s k acc = acc := by
  intro n
  induction n with
  | zero => intro S s k acc _; rfl
  | succ n ih =>
    intro S s k acc hj
    have h1 : s < S / B % B := by simpa using hj 0 (by omega)
    rw [lb_succ, show Nat.blt s (S / B % B) = true by rw [Nat.blt_eq]; exact h1]
    simp only [cond_true]
    apply ih
    intro j hjn
    have := hj (j + 1) (by omega)
    rw [pow_succ', ← Nat.div_div_eq_div_mul] at this
    have e : s + (j + 1) * w = s + w + j * w := by ring
    rw [e] at this
    exact this

/-- `lb` is at most the threshold `t` when every field from `t` on is good. -/
theorem lb_le (B b w : ℕ) : ∀ (n S s k acc t : ℕ),
    (∀ j, t ≤ j → j < n → s + j * w < S / b ^ j / B % B) → lb B b w n S s k acc ≤ max acc (k + t) := by
  intro n
  induction n with
  | zero => intro S s k acc t _; simp [lb_zero]
  | succ n ih =>
    intro S s k acc t hj
    rcases Nat.eq_zero_or_pos t with h0 | h0
    · subst h0
      rw [lb_all B b w (n + 1) S s k acc (fun j hj' => hj j (Nat.zero_le j) hj')]
      exact le_max_left _ _
    · rw [lb_succ]
      have hacc : cond (Nat.blt s (S / B % B)) acc (k + 1) ≤ max acc (k + 1) := by
        cases Nat.blt s (S / B % B)
        · exact le_max_right _ _
        · exact le_max_left _ _
      have := ih (S / b) (s + w) (k + 1) (cond (Nat.blt s (S / B % B)) acc (k + 1)) (t - 1)
        (fun j hjt hjn => by
          have := hj (j + 1) (by omega) (by omega)
          rw [pow_succ', ← Nat.div_div_eq_div_mul] at this
          have e : s + (j + 1) * w = s + w + j * w := by ring
          rw [e] at this
          exact this)
      have e2 : k + 1 + (t - 1) = k + t := by omega
      rw [e2] at this
      refine le_trans this (max_le (le_trans hacc (max_le (le_max_left _ _) ?_)) (le_max_right _ _))
      exact le_trans (by omega) (le_max_right _ _)

theorem mem_kids (B b w h S t : ℕ) (ht : t ≤ h)
    (hst : ∀ j < t, S / b ^ j % B < (j + 1) * w)
    (hsh : ∀ j, t ≤ j → j < h → (j + 1) * w < S / b ^ j / B % B) :
    child B b w (stayAll B b w h S w) (shiftAll B b w h S w) t ∈ kids B b w h S := by
  have h1 : 0 + t ≤ fb B b w h S w 0 :=
    fb_le B b w h S w 0 t ht (fun j hj => by
      have := hst j hj; have e : w + j * w = (j + 1) * w := by ring
      rw [e]; exact this)
  have h2 : lb B b w h S w 0 0 ≤ max 0 (0 + t) :=
    lb_le B b w h S w 0 0 t (fun j hj1 hj2 => by
      have := hsh j hj1 hj2; have e : w + j * w = (j + 1) * w := by ring
      rw [e]; exact this)
  simp only [zero_add, max_eq_right (Nat.zero_le t)] at h1 h2
  show _ ∈ rng _ (fb B b w h S w 0 + 1 - lb B b w h S w 0 0) (lb B b w h S w 0 0)
  exact mem_rng _ _ _ _ h2 (by omega)

/-! ## Digits -/

/-- Field `j` of `S` in base `b`. -/
def dg (b S j : ℕ) : ℕ := S / b ^ j % b

theorem dg_div (b S j : ℕ) : dg b (S / b) j = dg b S (j + 1) := by
  simp only [dg, Nat.div_div_eq_div_mul, pow_succ']

theorem dg_h0 {b c : ℕ} (R : ℕ) (hc : c < b) : dg b (c + R * b) 0 = c := by
  simp [dg, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc]

theorem dg_hs {b c : ℕ} (R : ℕ) (hc : c < b) (j : ℕ) : dg b (c + R * b) (j + 1) = dg b R j := by
  have hb : 0 < b := lt_of_le_of_lt (Nat.zero_le c) hc
  rw [← dg_div, Nat.add_mul_div_right _ _ hb, Nat.div_eq_of_lt hc, zero_add]

/-- Low digits of `X % b ^ t + Y * b ^ t` are those of `X`. -/
theorem dg_low {b : ℕ} (X Y t c : ℕ) (hc : c < t) :
    dg b (X % b ^ t + Y * b ^ t) c = dg b X c := by
  unfold dg
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self X]
  congr 1
  have hd : b ^ c * b ∣ b ^ t := by
    rw [← pow_succ]; exact pow_dvd_pow b hc
  obtain ⟨q, hq⟩ := hd
  rw [show Y * b ^ t = Y * q * (b ^ c * b) by rw [hq]; ring, Nat.add_mul_mod_self_right,
    Nat.mod_mod_of_dvd _ ⟨q, hq⟩]

/-- High digits of `X % b ^ t + Y * b ^ t` are those of `Y`. -/
theorem dg_high {b : ℕ} (hb : 0 < b) (X Y t c : ℕ) (hc : t ≤ c) :
    dg b (X % b ^ t + Y * b ^ t) c = dg b Y (c - t) := by
  unfold dg
  have e : b ^ c = b ^ t * b ^ (c - t) := by rw [← pow_add]; congr 1; omega
  rw [e, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (pow_pos hb t),
    Nat.div_eq_of_lt (Nat.mod_lt _ (pow_pos hb t)), zero_add]

theorem dg_divpow (b Q t k : ℕ) : dg b (Q / b ^ t) k = dg b Q (k + t) := by
  simp only [dg, Nat.div_div_eq_div_mul, ← pow_add, add_comm t k]

theorem dg_child {B b w P Q t : ℕ} (hb : 0 < b) (ht : t * w + (t + 1) * w * B < b) (c : ℕ) :
    dg b (child B b w P Q t) c =
      if c < t then dg b P c else if c = t then t * w + (t + 1) * w * B else dg b Q (c - 1) := by
  rw [child_eq]
  split_ifs with h1 h2
  · exact dg_low _ _ _ _ h1
  · subst h2
    rw [dg_high hb _ _ _ _ le_rfl, Nat.sub_self, dg_h0 _ ht]
  · have hct : t < c := by omega
    rw [dg_high hb _ _ _ _ hct.le, show c - t = (c - t - 1) + 1 by omega, dg_hs _ ht, dg_divpow]
    congr 1
    omega


/-! ## The two ends of a field -/

/-- The lower end of field `k` of `S`. -/
def lo (B b S k : ℕ) : ℕ := dg b S k % B

/-- The upper end of field `k` of `S`. -/
def hi (B b S k : ℕ) : ℕ := dg b S k / B

theorem lo_eq {B b : ℕ} (hb : b = B * B) (S k : ℕ) : lo B b S k = S / b ^ k % B := by
  rw [lo, dg, hb, Nat.mod_mul_right_mod]

theorem hi_eq {B b : ℕ} (hb : b = B * B) (S k : ℕ) : hi B b S k = S / b ^ k / B % B := by
  rw [hi, dg, hb, Nat.mod_mul_right_div_self]

theorem lo_lt {B : ℕ} (b S k : ℕ) (hB : 0 < B) : lo B b S k < B := Nat.mod_lt _ hB

theorem hi_lt {B b : ℕ} (hb : b = B * B) (hB : 0 < B) (S k : ℕ) : hi B b S k < B := by
  rw [hi_eq hb]; exact Nat.mod_lt _ hB

theorem lo_div {B b : ℕ} (S j : ℕ) : lo B b (S / b) j = lo B b S (j + 1) := by
  rw [lo, lo, dg_div]

theorem hi_div {B b : ℕ} (S j : ℕ) : hi B b (S / b) j = hi B b S (j + 1) := by
  rw [hi, hi, dg_div]

theorem code_lt {B l u : ℕ} (hl : l < B) (hu : u < B) : l + u * B < B * B := by nlinarith

theorem code_lo {B l : ℕ} (u : ℕ) (hl : l < B) : (l + u * B) % B = l := by
  rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hl]

theorem code_hi {B l : ℕ} (u : ℕ) (hl : l < B) : (l + u * B) / B = u := by
  have hB : 0 < B := lt_of_le_of_lt (Nat.zero_le l) hl
  rw [Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt hl, zero_add]

theorem minN_le (a s : ℕ) : minN a s ≤ a := by rw [minN_eq]; exact min_le_left _ _

theorem maxN_lt {B a s : ℕ} (ha : a < B) (hs : s < B) : maxN a s < B := by
  rw [maxN_eq]; exact max_lt ha hs

theorem dg_stayAll {B b w : ℕ} (hb : b = B * B) (hB : 0 < B) : ∀ (n S s j : ℕ), j < n →
    dg b (stayAll B b w n S s) j = lo B b S j + minN (hi B b S j) (s + j * w) * B := by
  intro n
  induction n with
  | zero => intro S s j hj; omega
  | succ n ih =>
    intro S s j hj
    have hc : S % B + minN (S / B % B) s * B < b := by
      rw [hb]; exact code_lt (Nat.mod_lt _ hB) (lt_of_le_of_lt (minN_le _ _) (Nat.mod_lt _ hB))
    have l0 : lo B b S 0 = S % B := by rw [lo_eq hb]; simp
    have h0 : hi B b S 0 = S / B % B := by rw [hi_eq hb]; simp
    rw [stayAll_succ]
    cases j with
    | zero => rw [dg_h0 _ hc, l0, h0]; simp
    | succ j =>
      rw [dg_hs _ hc, ih _ _ j (by omega), lo_div, hi_div]
      congr 3
      ring

theorem dg_shiftAll {B b w : ℕ} (hb : b = B * B) (hB : 0 < B) : ∀ (n S s j : ℕ),
    (∀ i < n, s + i * w < B) → j < n →
    dg b (shiftAll B b w n S s) j = maxN (lo B b S j) (s + j * w) + hi B b S j * B := by
  intro n
  induction n with
  | zero => intro S s j _ hj; omega
  | succ n ih =>
    intro S s j hs hj
    have hc : maxN (S % B) s + S / B % B * B < b := by
      rw [hb]
      exact code_lt (maxN_lt (Nat.mod_lt _ hB) (by simpa using hs 0 (by omega))) (Nat.mod_lt _ hB)
    have l0 : lo B b S 0 = S % B := by rw [lo_eq hb]; simp
    have h0 : hi B b S 0 = S / B % B := by rw [hi_eq hb]; simp
    rw [shiftAll_succ]
    cases j with
    | zero => rw [dg_h0 _ hc, l0, h0]; simp
    | succ j =>
      rw [dg_hs _ hc, ih _ _ j (fun i hi => by
        have := hs (i + 1) (by omega); have e : s + (i + 1) * w = s + w + i * w := by ring
        rw [← e]; exact this) (by omega), lo_div, hi_div]
      congr 2
      ring

/-- The two ends of every field of a child. -/
theorem ends_child {B b w h S t : ℕ} (hb : b = B * B) (hB : 0 < B) (ht : t ≤ h)
    (hwB : (h + 1) * w < B) (c : ℕ) (hc : c < h + 1) :
    (c < t → lo B b (child B b w (stayAll B b w h S w) (shiftAll B b w h S w) t) c = lo B b S c ∧
      hi B b (child B b w (stayAll B b w h S w) (shiftAll B b w h S w) t) c =
        minN (hi B b S c) ((c + 1) * w)) ∧
    (c = t → lo B b (child B b w (stayAll B b w h S w) (shiftAll B b w h S w) t) c = t * w ∧
      hi B b (child B b w (stayAll B b w h S w) (shiftAll B b w h S w) t) c = (t + 1) * w) ∧
    (t < c → lo B b (child B b w (stayAll B b w h S w) (shiftAll B b w h S w) t) c =
        maxN (lo B b S (c - 1)) (c * w) ∧
      hi B b (child B b w (stayAll B b w h S w) (shiftAll B b w h S w) t) c = hi B b S (c - 1)) := by
  have hb0 : 0 < b := by rw [hb]; positivity
  have h1B : (t + 1) * w < B := lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) hwB
  have h0B : t * w < B := lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) hwB
  have hcode : t * w + (t + 1) * w * B < b := by rw [hb]; exact code_lt h0B h1B
  have hs : ∀ i < h, w + i * w < B := fun i hi => by
    have e : w + i * w = (i + 1) * w := by ring
    rw [e]; exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) hwB
  refine ⟨fun hct => ?_, fun hct => ?_, fun hct => ?_⟩
  · have hd : dg b (child B b w (stayAll B b w h S w) (shiftAll B b w h S w) t) c =
        lo B b S c + minN (hi B b S c) ((c + 1) * w) * B := by
      rw [dg_child hb0 hcode, if_pos hct, dg_stayAll hb hB _ _ _ _ (by omega)]
      congr 3; ring
    rw [lo, hi, hd]
    exact ⟨code_lo _ (lo_lt _ _ _ hB), code_hi _ (lo_lt _ _ _ hB)⟩
  · subst hct
    rw [lo, hi, dg_child hb0 hcode, if_neg (lt_irrefl _), if_pos rfl]
    exact ⟨code_lo _ h0B, code_hi _ h0B⟩
  · have hd : dg b (child B b w (stayAll B b w h S w) (shiftAll B b w h S w) t) c =
        maxN (lo B b S (c - 1)) (c * w) + hi B b S (c - 1) * B := by
      rw [dg_child hb0 hcode, if_neg (by omega), if_neg (by omega),
        dg_shiftAll hb hB _ _ _ _ hs (by omega)]
      congr 2
      have e : c = (c - 1) + 1 := by omega
      conv_rhs => rw [e]
      ring
    have hl : maxN (lo B b S (c - 1)) (c * w) < B :=
      maxN_lt (lo_lt _ _ _ hB) (lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) hwB)
    rw [lo, hi, hd]
    exact ⟨code_lo _ hl, code_hi _ hl⟩


/-! ## What a state means -/

/-- The state `S` with `h` fields is realized by `x` at level `2h+1`: for every left cell `k`
there is a term `x (p k)` in cell `k` whose position, scaled by `D`, lies in field `k`. -/
def Holds (B b D : ℕ) (x : ℕ → ℝ) (h S : ℕ) : Prop :=
  ∃ p : ℕ → ℕ, ∀ k < h, p k ∈ Finset.Icc 1 (2 * h + 1) ∧
    ⌊((2 * h + 1 : ℕ) : ℝ) * x (p k)⌋ = k ∧
    (lo B b S k : ℝ) ≤ (D : ℝ) * x (p k) ∧ (D : ℝ) * x (p k) < (hi B b S k : ℝ)

/-- A point of cell `k < h` of level `2h+1` lies in cell `k` or `k + 1` of level `2h+3`,
according to the split point `(k+1)/(2h+3)`. -/
theorem next_cell {h k : ℕ} {w D y : ℝ} (hk : k < h) (hw : 0 < w)
    (hD : D = (2 * h + 3) * w) (hy : ⌊((2 * h + 1 : ℕ) : ℝ) * y⌋ = k) :
    (D * y < (k + 1) * w → ⌊((2 * h + 3 : ℕ) : ℝ) * y⌋ = k) ∧
    ((k + 1) * w ≤ D * y → ⌊((2 * h + 3 : ℕ) : ℝ) * y⌋ = ((k + 1 : ℕ) : ℤ)) := by
  rw [Int.floor_eq_iff] at hy
  push_cast at hy ⊢
  obtain ⟨h1, h2⟩ := hy
  have hkh : (k : ℝ) + 1 ≤ h := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hy0 : 0 ≤ y := by nlinarith
  have hDy : D * y = w * ((2 * h + 3) * y) := by rw [hD]; ring
  constructor
  · intro hlt
    rw [Int.floor_eq_iff]
    push_cast
    constructor
    · nlinarith
    · have h3 : w * ((2 * h + 3) * y) < w * (k + 1) := by rw [← hDy]; linarith
      have := lt_of_mul_lt_mul_left h3 hw.le
      linarith
  · intro hle
    rw [Int.floor_eq_iff]
    push_cast
    constructor
    · have h3 : w * (k + 1) ≤ w * ((2 * h + 3) * y) := by rw [← hDy]; linarith
      have := le_of_mul_le_mul_left h3 hw
      linarith
    · nlinarith

/-- One level of the search is sound: a realized state has a realized child. -/
theorem step_holds {B b D : ℕ} (hb : b = B * B) (hB : 0 < B) {x : ℕ → ℝ} {h S w : ℕ}
    (hw : (2 * h + 3) * w = D) (hDB : D < B) (hD0 : 0 < D)
    (hinj : ∀ i ∈ Finset.Icc 1 (2 * h + 3), ∀ j ∈ Finset.Icc 1 (2 * h + 3),
      ⌊((2 * h + 3 : ℕ) : ℝ) * x i⌋ = ⌊((2 * h + 3 : ℕ) : ℝ) * x j⌋ → i = j)
    (hcov : ∀ c : ℕ, c < 2 * h + 3 → ∃ i ∈ Finset.Icc 1 (2 * h + 3),
      ⌊((2 * h + 3 : ℕ) : ℝ) * x i⌋ = (c : ℤ))
    (hR : Holds B b D x h S) : ∃ S' ∈ kids B b w h S, Holds B b D x (h + 1) S' := by
  classical
  obtain ⟨p, hp⟩ := hR
  have hw0 : 0 < w := by
    rcases Nat.eq_zero_or_pos w with h0 | h0
    · rw [h0, mul_zero] at hw; omega
    · exact h0
  have hwR : (0 : ℝ) < w := by exact_mod_cast hw0
  have hDR : (D : ℝ) = (2 * h + 3) * w := by rw [← hw]; push_cast; ring
  have hwB : (h + 1) * w < B := lt_of_le_of_lt (by rw [← hw]; exact Nat.mul_le_mul_right _ (by omega)) hDB
  have K1 : ∀ k < h, ((D : ℝ) * x (p k) < (k + 1) * w → ⌊((2 * h + 3 : ℕ) : ℝ) * x (p k)⌋ = k) ∧
      ((k + 1) * w ≤ (D : ℝ) * x (p k) →
        ⌊((2 * h + 3 : ℕ) : ℝ) * x (p k)⌋ = ((k + 1 : ℕ) : ℤ)) :=
    fun k hk => next_cell hk hwR hDR (hp k hk).2.1
  have hpm : ∀ k < h, p k ∈ Finset.Icc 1 (2 * h + 3) := fun k hk => by
    have := (hp k hk).1; simp only [Finset.mem_Icc] at this ⊢; omega
  let P : ℕ → Prop := fun k => ((k : ℝ) + 1) * w ≤ (D : ℝ) * x (p k)
  have K2 : ∀ k, k + 1 < h → P k → P (k + 1) := by
    intro k hk hle
    by_contra hlt
    have hlt' : (D : ℝ) * x (p (k + 1)) < (((k + 1 : ℕ) : ℝ) + 1) * w := lt_of_not_ge hlt
    have f1 := (K1 k (by omega)).2 hle
    have f2 := (K1 (k + 1) hk).1 hlt'
    have e := hinj (p k) (hpm k (by omega)) (p (k + 1)) (hpm (k + 1) hk) (by rw [f1, f2])
    have g1 := (hp k (by omega)).2.1
    have g2 := (hp (k + 1) hk).2.1
    rw [e, g2] at g1
    omega
  obtain ⟨t, ht, hlt, hge⟩ : ∃ t, t ≤ h ∧ (∀ k < t, ¬ P k) ∧ (∀ k, t ≤ k → k < h → P k) := by
    by_cases hex : ∃ k, k < h ∧ P k
    · refine ⟨Nat.find hex, (Nat.find_spec hex).1.le, fun k hk hPk => ?_, ?_⟩
      · exact Nat.find_min hex hk ⟨by have := (Nat.find_spec hex).1; omega, hPk⟩
      · intro k hk1
        induction k, hk1 using Nat.le_induction with
        | base => intro _; exact (Nat.find_spec hex).2
        | succ k hk ih => intro hk2; exact K2 k hk2 (ih (by omega))
    · simp only [not_exists, not_and] at hex
      exact ⟨h, le_rfl, fun k hk => hex k hk, fun k hk1 hk2 => by omega⟩
  -- each old point: stays (below t) or moves up one cell (from t on)
  have stay : ∀ k < t, (D : ℝ) * x (p k) < (k + 1) * w := fun k hk => lt_of_not_ge (hlt k hk)
  have hst : ∀ j < t, S / b ^ j % B < (j + 1) * w := by
    intro j hj
    rw [← lo_eq hb]
    have := (hp j (by omega)).2.2.1
    have h2 := stay j hj
    have : (lo B b S j : ℝ) < ((j + 1) * w : ℕ) := by push_cast; linarith
    exact_mod_cast this
  have hsh : ∀ j, t ≤ j → j < h → (j + 1) * w < S / b ^ j / B % B := by
    intro j hj1 hj2
    rw [← hi_eq hb]
    have := (hp j hj2).2.2.2
    have h2 : P j := hge j hj1 hj2
    have : (((j + 1) * w : ℕ) : ℝ) < hi B b S j := by push_cast; exact lt_of_le_of_lt h2 this
    exact_mod_cast this
  obtain ⟨q, hq, hqf⟩ := hcov t (by omega)
  refine ⟨child B b w (stayAll B b w h S w) (shiftAll B b w h S w) t, mem_kids B b w h S t ht hst hsh,
    fun c => if c < t then p c else if c = t then q else p (c - 1), fun c hc => ?_⟩
  have e3 : 2 * (h + 1) + 1 = 2 * h + 3 := by ring
  rw [e3]
  obtain ⟨E1, E2, E3⟩ := ends_child (S := S) hb hB ht hwB c hc
  by_cases h1 : c < t
  · simp only [if_pos h1]
    obtain ⟨l1, l2⟩ := E1 h1
    obtain ⟨_, _, a3, a4⟩ := hp c (by omega)
    refine ⟨hpm c (by omega), (K1 c (by omega)).1 (stay c h1), by rw [l1]; exact a3, ?_⟩
    rw [l2, minN_eq]
    push_cast
    exact lt_min a4 (stay c h1)
  · by_cases h2 : c = t
    · simp only [if_neg h1, if_pos h2]
      subst h2
      obtain ⟨l1, l2⟩ := E2 rfl
      have hq2 := hqf
      rw [Int.floor_eq_iff] at hq2
      push_cast at hq2
      have hDq : (D : ℝ) * x q = w * ((2 * h + 3) * x q) := by rw [hDR]; ring
      refine ⟨hq, hqf, ?_, ?_⟩
      · rw [l1]; push_cast; rw [hDq]; nlinarith
      · rw [l2]; push_cast; rw [hDq]; nlinarith
    · simp only [if_neg h1, if_neg h2]
      have htc : t < c := by omega
      obtain ⟨l1, l2⟩ := E3 htc
      obtain ⟨_, _, a3, a4⟩ := hp (c - 1) (by omega)
      have hP : P (c - 1) := hge (c - 1) (by omega) (by omega)
      have hf := (K1 (c - 1) (by omega)).2 hP
      have ec : c - 1 + 1 = c := by omega
      rw [ec] at hf
      refine ⟨hpm (c - 1) (by omega), hf, ?_, by rw [l2]; exact a4⟩
      rw [l1, maxN_eq]
      push_cast
      refine max_le a3 ?_
      have : ((c - 1 : ℕ) : ℝ) + 1 = (c : ℝ) := by
        have : ((c - 1 : ℕ) : ℝ) = (c : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega)]; simp
        rw [this]; ring
      rw [← this]
      exact hP



theorem subF_spec {B b : ℕ} (hb : b = B * B) : ∀ (n A C : ℕ), subF B b n A C = true →
    ∀ k < n, lo B b C k ≤ lo B b A k ∧ hi B b A k ≤ hi B b C k := by
  intro n
  induction n with
  | zero => intro A C _ k hk; omega
  | succ n ih =>
    intro A C hs k hk
    have hs' : cond (Nat.ble (C % B) (A % B))
        (cond (Nat.ble (A / B % B) (C / B % B)) (subF B b n (A / b) (C / b)) false) false = true := hs
    cases h1 : Nat.ble (C % B) (A % B) <;> rw [h1] at hs'
    · simp at hs'
    cases h2 : Nat.ble (A / B % B) (C / B % B) <;> rw [h2] at hs'
    · simp at hs'
    simp only [cond_true] at hs'
    cases k with
    | zero =>
      rw [lo_eq hb, lo_eq hb, hi_eq hb, hi_eq hb]
      simp only [pow_zero, Nat.div_one]
      exact ⟨Nat.le_of_ble_eq_true h1, Nat.le_of_ble_eq_true h2⟩
    | succ k =>
      have := ih (A / b) (C / b) hs' k (by omega)
      rwa [lo_div, lo_div, hi_div, hi_div] at this

/-- A state with bigger intervals is realized too. -/
theorem holds_mono {B b D : ℕ} {x : ℕ → ℝ} {h A C : ℕ} (hA : Holds B b D x h A)
    (hAC : ∀ k < h, lo B b C k ≤ lo B b A k ∧ hi B b A k ≤ hi B b C k) : Holds B b D x h C := by
  obtain ⟨p, hp⟩ := hA
  refine ⟨p, fun k hk => ?_⟩
  obtain ⟨a1, a2, a3, a4⟩ := hp k hk
  have c1 : (lo B b C k : ℝ) ≤ lo B b A k := by exact_mod_cast (hAC k hk).1
  have c2 : (hi B b A k : ℝ) ≤ hi B b C k := by exact_mod_cast (hAC k hk).2
  exact ⟨a1, a2, le_trans c1 a3, lt_of_lt_of_le a4 c2⟩

theorem holds_pr {B b D : ℕ} (hb : b = B * B) {x : ℕ → ℝ} (h : ℕ) : ∀ (l : List ℕ),
    (∃ S ∈ l, Holds B b D x h S) → ∃ S ∈ pr B b h l, Holds B b D x h S := by
  intro l
  induction l with
  | nil => intro ⟨S, hS, _⟩; simp at hS
  | cons S0 t ih =>
    intro ⟨S, hS, hH⟩
    show ∃ S' ∈ cond (subHead B b h S0 t) (pr B b h t) (S0 :: pr B b h t), Holds B b D x h S'
    rcases List.mem_cons.1 hS with e | hSt
    · subst e
      cases hsh : subHead B b h S t
      · exact ⟨S, List.mem_cons_self, hH⟩
      · cases t with
        | nil => simp [subHead] at hsh
        | cons T t' =>
          have hT : Holds B b D x h T := holds_mono hH (subF_spec hb h S T hsh)
          exact ih ⟨T, List.mem_cons_self, hT⟩
    · obtain ⟨S', h1, h2⟩ := ih ⟨S, hSt, hH⟩
      cases subHead B b h S0 t
      · exact ⟨S', List.mem_cons_of_mem _ h1, h2⟩
      · exact ⟨S', h1, h2⟩

theorem holds_step {B b : ℕ} (hb : b = B * B) (D h : ℕ) (L : List ℕ) (S y : ℕ) (hS : S ∈ L)
    (hy : y ∈ kids B b (D / (2 * h + 3)) h S) {x : ℕ → ℝ} (hH : Holds B b D x (h + 1) y) :
    ∃ S' ∈ step B b D h L, Holds B b D x (h + 1) S' := by
  have m1 : y ∈ bsort (fmap (kids B b (D / (2 * h + 3)) h) L) :=
    mem_bsort _ _ (mem_fmap _ _ _ _ hS hy)
  obtain ⟨S1, h1, h2⟩ := holds_pr hb (h + 1) _ ⟨y, m1, hH⟩
  obtain ⟨S2, h3, h4⟩ := holds_pr hb (h + 1) _ ⟨S1, List.mem_reverse.2 h1, h2⟩
  exact ⟨S2, h3, h4⟩

/-- `n` levels of the search are sound. -/
theorem bfs_holds {B b D : ℕ} (hb : b = B * B) (hB : 0 < B) (hDB : D < B) (hD0 : 0 < D)
    {x : ℕ → ℝ} (hdiv : ∀ h < 19, (2 * h + 3) * (D / (2 * h + 3)) = D)
    (hinj : ∀ h < 19, ∀ i ∈ Finset.Icc 1 (2 * h + 3), ∀ j ∈ Finset.Icc 1 (2 * h + 3),
      ⌊((2 * h + 3 : ℕ) : ℝ) * x i⌋ = ⌊((2 * h + 3 : ℕ) : ℝ) * x j⌋ → i = j)
    (hcov : ∀ h < 19, ∀ c : ℕ, c < 2 * h + 3 → ∃ i ∈ Finset.Icc 1 (2 * h + 3),
      ⌊((2 * h + 3 : ℕ) : ℝ) * x i⌋ = (c : ℤ)) :
    ∀ (n h : ℕ) (L : List ℕ), h + n ≤ 19 → (∃ S ∈ L, Holds B b D x h S) →
      ∃ S ∈ bfs B b D n h L, Holds B b D x (h + n) S := by
  intro n
  induction n with
  | zero => intro h L _ hL; exact hL
  | succ n ih =>
    intro h L hn hL
    obtain ⟨S, hS, hH⟩ := hL
    obtain ⟨S', hS', hH'⟩ := step_holds hb hB (hdiv h (by omega)) hDB hD0 (hinj h (by omega))
      (hcov h (by omega)) hH
    rw [bfs_succ]
    obtain ⟨S'', h1, h2⟩ := ih (h + 1) _ (by omega)
      (holds_step hb D h L S S' hS hS' hH')
    exact ⟨S'', h1, by rw [show h + (n + 1) = h + 1 + n by ring]; exact h2⟩

/-! ## The pigeonhole principle -/

/-- At a level `n`, the `n` terms fill all `n` cells. -/
theorem cover {x : ℕ → ℝ} {n : ℕ} (hs : Spread x n) :
    ∀ c < n, ∃ i ∈ Finset.Icc 1 n, ⌊(n : ℝ) * x i⌋ = c := by
  obtain ⟨hr, hinj⟩ := hs
  have hnn : ∀ i ∈ Finset.Icc 1 n, 0 ≤ ⌊(n : ℝ) * x i⌋ := fun i hi =>
    Int.floor_nonneg.2 (mul_nonneg (Nat.cast_nonneg _) (hr i hi).1)
  have hf : ∀ i (hi : i ∈ Finset.Icc 1 n), (⌊(n : ℝ) * x i⌋).toNat ∈ Finset.range n := by
    intro i hi
    have h1 := (hr i hi).2
    have hn : (0 : ℝ) < n := by
      have : 1 ≤ n := le_trans (Finset.mem_Icc.1 hi).1 (Finset.mem_Icc.1 hi).2
      exact_mod_cast this
    have : ⌊(n : ℝ) * x i⌋ < n := by
      rw [Int.floor_lt]; push_cast; nlinarith
    rw [Finset.mem_range]
    have := hnn i hi
    omega
  have hinj' : ∀ a₁ a₂ (ha₁ : a₁ ∈ Finset.Icc 1 n) (ha₂ : a₂ ∈ Finset.Icc 1 n),
      (⌊(n : ℝ) * x a₁⌋).toNat = (⌊(n : ℝ) * x a₂⌋).toNat → a₁ = a₂ := by
    intro a₁ a₂ h₁ h₂ he
    apply hinj a₁ h₁ a₂ h₂
    have := hnn a₁ h₁; have := hnn a₂ h₂
    omega
  intro c hc
  obtain ⟨i, hi, he⟩ := Finset.surj_on_of_inj_on_of_card_le (fun i _ => (⌊(n : ℝ) * x i⌋).toNat)
    hf hinj' (by simp) c (Finset.mem_range.2 hc)
  refine ⟨i, hi, ?_⟩
  have := hnn i hi
  omega

/-! ## The numbers used by the search -/

/-- The base of one end of a field. -/
def BB : ℕ := 281474976710656

/-- The base of a field (two ends). -/
def bb : ℕ := 79228162514264337593543950336

/-- The common denominator of the levels `3, 5, …, 39`: `lcm (3, 5, …, 39)`. -/
def DD : ℕ := 166966608033225

theorem hbb : bb = BB * BB := by norm_num [bb, BB]

theorem hBB : 0 < BB := by norm_num [BB]

theorem hDB : DD < BB := by norm_num [DD, BB]

theorem hD0 : 0 < DD := by norm_num [DD]

theorem hdiv : ∀ h < 19, (2 * h + 3) * (DD / (2 * h + 3)) = DD := by decide +kernel

/-! ## The kernel computation: no state reaches level 39

The `10` first levels are computed in every piece; the `9` last ones are split into `6` pieces
by the residue of the state, so that no single check is large. -/

theorem chunk0 : bfs BB bb DD 9 10 (cls 6 0 (bfs BB bb DD 10 0 [0])) = [] := by
  decide +kernel
theorem chunk1 : bfs BB bb DD 9 10 (cls 6 1 (bfs BB bb DD 10 0 [0])) = [] := by
  decide +kernel
theorem chunk2 : bfs BB bb DD 9 10 (cls 6 2 (bfs BB bb DD 10 0 [0])) = [] := by
  decide +kernel
theorem chunk3 : bfs BB bb DD 9 10 (cls 6 3 (bfs BB bb DD 10 0 [0])) = [] := by
  decide +kernel
theorem chunk4 : bfs BB bb DD 9 10 (cls 6 4 (bfs BB bb DD 10 0 [0])) = [] := by
  decide +kernel
theorem chunk5 : bfs BB bb DD 9 10 (cls 6 5 (bfs BB bb DD 10 0 [0])) = [] := by
  decide +kernel

theorem chunks : ∀ i < 6, bfs BB bb DD 9 10 (cls 6 i (bfs BB bb DD 10 0 [0])) = [] := by
  intro i hi
  interval_cases i
  exacts [chunk0, chunk1, chunk2, chunk3, chunk4, chunk5]

/-- No sequence has the property at all odd levels up to 39. -/
theorem no39 (x : ℕ → ℝ) (hx : ∀ n ∈ Finset.Icc 1 39, Odd n → Spread x n) : False := by
  have lev : ∀ h < 19, Spread x (2 * h + 3) := fun h hh =>
    hx _ (by simp only [Finset.mem_Icc]; omega) ⟨h + 1, by ring⟩
  have hinj := fun h hh => (lev h hh).2
  have hcov := fun h hh => cover (lev h hh)
  have h0 : Holds BB bb DD x 0 0 := ⟨fun _ => 0, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
  obtain ⟨S, hS, hH⟩ := bfs_holds hbb hBB hDB hD0 hdiv hinj hcov 10 0 [0] (by norm_num)
    ⟨0, List.mem_singleton_self 0, h0⟩
  have hi : S % 1000003 % 6 < 6 := Nat.mod_lt _ (by norm_num)
  have hS' : S ∈ cls 6 (S % 1000003 % 6) (bfs BB bb DD 10 0 [0]) := by
    unfold cls
    rw [List.mem_filter]
    exact ⟨hS, Nat.beq_refl _⟩
  obtain ⟨S', hS'', _⟩ := bfs_holds hbb hBB hDB hD0 hdiv hinj hcov 9 10 _ (by norm_num)
    ⟨S, hS', hH⟩
  rw [chunks _ hi] at hS''
  simp at hS''

/-! ## The sequence of 37 terms -/

/-- Numerators of the 37 terms. -/
def wa : List ℕ := [1, 1, 73, 271, 647, 115, 436, 495, 683, 55, 323, 199, 351, 56, 727, 433, 1241,
  328, 375, 227, 1919, 73, 149, 113, 525, 799, 1247, 95, 2051, 272, 883, 361, 453, 323, 2267, 23, 51]

/-- Denominators of the 37 terms. -/
def wb : List ℕ := [2, 74, 74, 918, 918, 551, 551, 1178, 1178, 378, 378, 550, 550, 783, 783, 1674,
  1674, 703, 703, 2146, 2146, 222, 222, 638, 638, 2046, 2046, 2146, 2146, 1155, 1155, 814, 814, 2590,
  2590, 74, 74]

/-- The sequence: `x i = wa[i-1] / wb[i-1]`. -/
noncomputable def xw (i : ℕ) : ℝ := (wa.getD (i - 1) 0 : ℝ) / (wb.getD (i - 1) 1 : ℝ)

theorem w_nodup : ∀ h < 19,
    ((List.range (2 * h + 1)).map fun i => (2 * h + 1) * wa.getD i 0 / wb.getD i 1).Nodup := by
  decide +kernel

theorem w_lt : ∀ i < 37, wa.getD i 0 < wb.getD i 1 := by decide +kernel

theorem w_pos : ∀ i < 37, 0 < wb.getD i 1 := by decide +kernel

theorem floor_frac (n a d : ℕ) :
    ⌊(n : ℝ) * ((a : ℝ) / (d : ℝ))⌋ = ((n * a / d : ℕ) : ℤ) := by
  have e : (n : ℝ) * ((a : ℝ) / (d : ℝ)) = ((n * a : ℕ) : ℝ) / (d : ℕ) := by push_cast; ring
  rw [e, Int.floor_div_natCast, Int.floor_natCast]
  push_cast
  rfl

theorem spread_xw (h : ℕ) (hh : h < 19) : Spread xw (2 * h + 1) := by
  have hpos : ∀ i ∈ Finset.Icc 1 (2 * h + 1), 0 < wb.getD (i - 1) 1 := fun i hi => by
    simp only [Finset.mem_Icc] at hi; exact w_pos _ (by omega)
  refine ⟨fun i hi => ?_, fun i hi j hj he => ?_⟩
  · have h1 := hpos i hi
    have h2 : wa.getD (i - 1) 0 < wb.getD (i - 1) 1 := by
      simp only [Finset.mem_Icc] at hi; exact w_lt _ (by omega)
    have h1' : (0 : ℝ) < wb.getD (i - 1) 1 := by exact_mod_cast h1
    have h2' : (wa.getD (i - 1) 0 : ℝ) < wb.getD (i - 1) 1 := by exact_mod_cast h2
    exact ⟨div_nonneg (Nat.cast_nonneg _) h1'.le, (div_lt_one h1').2 h2'⟩
  · unfold xw at he
    rw [floor_frac, floor_frac] at he
    have he' : (2 * h + 1) * wa.getD (i - 1) 0 / wb.getD (i - 1) 1 =
        (2 * h + 1) * wa.getD (j - 1) 0 / wb.getD (j - 1) 1 := by exact_mod_cast he
    simp only [Finset.mem_Icc] at hi hj
    have := List.inj_on_of_nodup_map (w_nodup h hh) (List.mem_range.2 (show i - 1 < 2 * h + 1 by omega))
      (List.mem_range.2 (show j - 1 < 2 * h + 1 by omega)) he'
    omega

theorem lower : ∀ n ∈ Finset.Icc 1 37, Odd n → Spread xw n := by
  intro n hn ⟨k, hk⟩
  subst hk
  simp only [Finset.mem_Icc] at hn
  exact spread_xw k (by omega)

theorem main_proof :
    IsGreatest {N : ℕ | Odd N ∧ ∃ x : ℕ → ℝ, ∀ n ∈ Finset.Icc 1 N, Odd n → Spread x n} 37 := by
  refine ⟨⟨⟨18, by norm_num⟩, xw, lower⟩, ?_⟩
  rintro N ⟨⟨k, rfl⟩, x, hx⟩
  by_contra hN
  have hk : 19 ≤ k := by omega
  exact no39 x (fun n hn hno => hx n (by simp only [Finset.mem_Icc] at hn ⊢; omega) hno)

end MO152722Proof

/-- The greatest odd length is 37. -/
theorem OMA.solution : type_of% @OMA.S_mo_152722.main := MO152722Proof.main_proof
