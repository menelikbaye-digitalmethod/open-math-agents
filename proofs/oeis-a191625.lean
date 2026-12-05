import OMAStatements.S_oeis_a191625
import Mathlib

/-!
# The corner-ending prudent walk recurrence

The walk count is split by its last strict increase of either coordinate maximum.
The resulting finite recurrence yields the kernel equation; evaluating at zero
and the small formal root gives a differential equation for the corner series.
The generating-function method follows M. Bousquet-Mélou, *Families of prudent
self-avoiding walks*, arXiv:0804.4843v3, Lemma 1 and Proposition 5.
-/

namespace OMA.S_oeis_a191625

namespace WalkDecomposition

variable {n : ℕ}

/-- Just the first two clauses of `valid`, suitable for an arbitrary prefix. -/
def q10 (w : Fin n → Fin 4) : Prop :=
  (∀ (i : Fin n) (j : ℕ), j ≤ i.val → ∀ k : ℕ, 0 < k →
    pos w j ≠ pos w i.val + k • dir (w i)) ∧
  (∀ i ≤ n, (∀ j ≤ i, (pos w j).1 ≤ (pos w i).1) ∨
            (∀ j ≤ i, (pos w j).2 ≤ (pos w i).2))

def q61 (w : Fin n → Fin 4) (i : ℕ) : Prop :=
  ∀ j ≤ i, (pos w j).1 ≤ (pos w i).1

def Top (w : Fin n → Fin 4) (i : ℕ) : Prop :=
  ∀ j ≤ i, (pos w j).2 ≤ (pos w i).2

def q11 (w : Fin n → Fin 4) (d : ℤ) : Prop :=
  q10 w ∧ Top w n ∧
    (∃ a ≤ n, (pos w a).1 - (pos w n).1 = d ∧
      ∀ b ≤ n, (pos w b).1 ≤ (pos w a).1)

theorem q43 (w : Fin n → Fin 4) : valid w ↔ q11 w 0 := by
  constructor
  · intro h
    exact ⟨⟨h.1, h.2.1⟩, fun j hj => (h.2.2 j hj).2,
      n, le_rfl, sub_self _, fun j hj => (h.2.2 j hj).1⟩
  · rintro ⟨⟨hray, hbox⟩, htop, a, _, ha, hmax⟩
    exact ⟨hray, hbox, fun j hj => ⟨(sub_eq_zero.mp ha) ▸ hmax j hj, htop j hj⟩⟩

noncomputable def C (n : ℕ) (d : ℤ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun w : Fin n → Fin 4 => q11 w d)).card

theorem q117 (n : ℕ) : count n = (C n 0 : ℤ) := by
  classical
  unfold count C
  congr 2
  ext w
  simp [q43]

private theorem q59 (w : Fin n → Fin 4) (q : Fin n) :
    pos w (q.val+1) = pos w q.val + dir (w q) := by
  simp [pos, q.isLt]

private theorem q111 (d : Fin 4) : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by
  fin_cases d <;> decide

@[simp] private theorem q126 : dir 0 = (1,0) := rfl
@[simp] private theorem q66 : dir 1 = (0,1) := rfl
@[simp] private theorem q101 : dir 2 = (-1,0) := rfl
@[simp] private theorem q50 : dir 3 = (0,-1) := rfl

/-- A newly q94 right edge stays occupied after the maxima stop increasing.
The old point at maximum height blocks a west ray even at a distance > 1. -/
theorem q70 {w : Fin n → Fin 4} (h : q10 w) {m a : ℕ}
    (ha : a ≤ m)
    (hx : ∀ j ≤ n, (pos w j).1 ≤ (pos w (m+1)).1)
    (hy : ∀ j ≤ n, (pos w j).2 ≤ (pos w a).2)
    (hold : (pos w a).1 < (pos w (m+1)).1) :
    (∀ j, m < j → j ≤ n → (pos w j).1 = (pos w (m+1)).1) ∧
    (∀ q : Fin n, m < q.val → w q = 1 ∨ w q = 3) := by
  have single (q : Fin n) (hq : m < q.val)
      (hqX : (pos w q.val).1 = (pos w (m+1)).1) :
      (w q = 1 ∨ w q = 3) ∧ (pos w (q.val+1)).1 = (pos w (m+1)).1 := by
    have hstep := q59 w q
    have hnext : q.val+1 ≤ n := q.isLt
    rcases q111 (w q) with he | hn | hw | hs
    · rw [he, q126] at hstep
      have heX := congrArg Prod.fst hstep
      simp only [Prod.fst_add] at heX
      have := hx _ hnext
      omega
    · exact ⟨Or.inl hn, by simpa only [hstep, hn, q66, Prod.fst_add, add_zero] using hqX⟩
    · exfalso
      rw [hw, q101] at hstep
      have hwX := congrArg Prod.fst hstep
      have hwY := congrArg Prod.snd hstep
      simp only [Prod.fst_add] at hwX
      simp only [Prod.snd_add, add_zero] at hwY
      rcases h.2 _ hnext with hright | htop
      · have := hright (m+1) (by omega)
        omega
      · have htopQ := htop a (by omega)
        have hmaxQ := hy q.val (by omega)
        have hheight : (pos w a).2 = (pos w q.val).2 := by omega
        let k := ((pos w q.val).1 - (pos w a).1).toNat
        have hk : 0 < k := by dsimp [k]; omega
        have hkx : (k : ℤ) = (pos w q.val).1 - (pos w a).1 := by dsimp [k]; omega
        apply h.1 q a (by omega) k hk
        rw [hw, q101]
        apply Prod.ext
        · change (pos w a).1 = (pos w q.val).1 + k • (-1 : ℤ)
          rw [nsmul_eq_mul, mul_neg, mul_one]
          omega
        · change (pos w a).2 = (pos w q.val).2 + k • (0 : ℤ)
          simpa only [smul_zero, add_zero] using hheight
    · exact ⟨Or.inr hs, by simpa only [hstep, hs, q50, Prod.fst_add, add_zero] using hqX⟩
  have allX : ∀ j, m < j → j ≤ n → (pos w j).1 = (pos w (m+1)).1 := by
    intro j
    induction j with
    | zero => omega
    | succ j ih =>
      intro hm hj
      by_cases he : j = m
      · subst j; rfl
      · have hjn : j < n := by omega
        have hjm : m < j := by omega
        exact (single ⟨j, hjn⟩ hjm (ih hjm (Nat.le_of_lt hjn))).2
  exact ⟨allX, fun q hq => (single q hq (allX q.val hq (Nat.le_of_lt q.isLt))).1⟩

private theorem q131 {w : Fin n → Fin 4} (h : q10 w)
    (a b : Fin n) (hab : b.val = a.val+1)
    (ha : w a = 1 ∨ w a = 3) (hb : w b = 1 ∨ w b = 3) : w a = w b := by
  have hs := q59 w a
  have his : a.val ≤ b.val := by omega
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact ha.trans hb.symm
  · exfalso
    apply h.1 b a.val his 1 (by decide)
    rw [one_nsmul, hab, hs, ha, hb, q66, q50]
    apply Prod.ext <;> simp
  · exfalso
    apply h.1 b a.val his 1 (by decide)
    rw [one_nsmul, hab, hs, ha, hb, q50, q66]
    apply Prod.ext <;> simp
  · exact ha.trans hb.symm

/-- Empty suffixes satisfy both alternatives. For counting use the first branch
for the empty suffix, and require a nonempty suffix in the second branch. -/
theorem q37 {w : Fin n → Fin 4} (h : q10 w) (m : ℕ)
    (hv : ∀ q : Fin n, m < q.val → w q = 1 ∨ w q = 3) :
    (∀ q : Fin n, m < q.val → w q = 1) ∨ (∀ q : Fin n, m < q.val → w q = 3) := by
  by_cases hm : m+1 < n
  · let first : Fin n := ⟨m+1, hm⟩
    have constant : ∀ (j : ℕ) (hj : j < n), m < j → w ⟨j, hj⟩ = w first := by
      intro j
      induction j with
      | zero => omega
      | succ j ih =>
        intro hj hmj
        by_cases h : j = m
        · subst j; rfl
        · have jn : j < n := by omega
          have jm : m < j := by omega
          exact (q131 ‹q10 w› ⟨j, jn⟩ ⟨j+1, hj⟩ rfl
            (hv _ jm) (hv _ hmj)).symm.trans (ih jn jm)
    rcases hv first (show m < m+1 by omega) with hf | hf
    · exact Or.inl fun q hq => (constant q.val q.isLt hq).trans hf
    · exact Or.inr fun q hq => (constant q.val q.isLt hq).trans hf
  · exact Or.inl fun q hq => False.elim (hm (lt_of_le_of_lt hq q.isLt))

/-- Frozen maxima and an old top witness imply the top-ending right-edge
suffix consists exclusively of north steps (or is empty). -/
theorem q104 {w : Fin n → Fin 4} (h : q10 w) (ht : Top w n)
    {m a : ℕ} (hm : m < n) (ha : a ≤ m)
    (hx : ∀ j ≤ n, (pos w j).1 ≤ (pos w (m+1)).1)
    (hy : ∀ j ≤ n, (pos w j).2 ≤ (pos w a).2)
    (hold : (pos w a).1 < (pos w (m+1)).1) :
    q61 w n ∧ (∀ q : Fin n, m < q.val → w q = 1) := by
  obtain ⟨hcol, hvertical⟩ := q70 h ha hx hy hold
  refine ⟨fun j hj => (hcol n hm le_rfl).symm ▸ hx j hj, ?_⟩
  rcases q37 h m hvertical with hn | hs
  · exact hn
  · intro q hq
    exfalso
    let last : Fin n := ⟨n-1, by omega⟩
    have hl : m < last.val := by show m < n-1; omega
    have hi : last.val+1 = n := by show (n-1)+1 = n; omega
    have hstep := congrArg Prod.snd (q59 w last)
    simp only [hi, hs last hl, q50, Prod.snd_add] at hstep
    have htlast := ht last.val (Nat.le_of_lt last.isLt)
    omega

/-- A strict record in one coordinate at q59 `q` (as opposed to an
increase in width or height). The ordered set of past indices is nonempty. -/
def q5 (f : ℕ → ℤ) (q : ℕ) : Prop := ∀ j ≤ q, f j < f (q+1)

def q9 (w : Fin n → Fin 4) (p : Fin n) : Prop :=
  ∀ q : Fin n, p.val < q.val →
    ¬ q5 (fun i => (pos w i).1) q.val ∧ ¬ q5 (fun i => (pos w i).2) q.val

private theorem q94 (f : ℕ → ℤ) (m : ℕ) : ∃ a ≤ m, ∀ j ≤ m, f j ≤ f a := by
  induction m with
  | zero => exact ⟨0, le_rfl, fun j hj => Nat.eq_zero_of_le_zero hj ▸ le_rfl⟩
  | succ m ih =>
    obtain ⟨a, ha, hmax⟩ := ih
    rcases le_total (f (m+1)) (f a) with h | h
    · refine ⟨a, by omega, fun j hj => ?_⟩
      by_cases he : j = m+1
      · simpa [he] using h
      · exact hmax j (by omega)
    · refine ⟨m+1, le_rfl, fun j hj => ?_⟩
      by_cases he : j = m+1
      · simp [he]
      · exact (hmax j (by omega)).trans h

private theorem q141 (f : ℕ → ℤ) {m a n : ℕ}
    (hm : ∀ j ≤ m+1, f j ≤ f a)
    (hno : ∀ q : Fin n, m < q.val → ¬q5 f q.val) :
    ∀ j ≤ n, f j ≤ f a := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    by_cases he : j ≤ m+1
    · exact hm j he
    · let q : Fin n := ⟨j-1, by omega⟩
      have hq : m < q.val := by show m < j-1; omega
      have heq : q.val+1 = j := by show j-1+1 = j; omega
      by_contra! hbad
      refine hno q hq (fun i hi => ?_)
      have hij : i < j := by omega
      rw [heq]
      exact (ih i hij (by omega)).trans_lt hbad

private theorem q51 {w : Fin n → Fin 4} (p : Fin n)
    (hp : q5 (fun i => (pos w i).1) p.val) (hlast : q9 w p) :
    q61 w p.val ∧ w p = 0 ∧
    (∃ a ≤ p.val, (∀ j ≤ n, (pos w j).1 ≤ (pos w (p.val+1)).1) ∧
      (∀ j ≤ n, (pos w j).2 ≤ (pos w a).2) ∧ (pos w a).1 < (pos w (p.val+1)).1) := by
  have hdx := congrArg Prod.fst (q59 w p)
  simp only [Prod.fst_add] at hdx
  have hstrict : (pos w p.val).1 < (pos w (p.val+1)).1 := hp p.val le_rfl
  have he : w p = 0 := by
    rcases q111 (w p) with he | hn | hw | hs
    · exact he
    · rw [hn, q66] at hdx; change _ = _ + 0 at hdx; omega
    · rw [hw, q101] at hdx; change _ = _ + (-1) at hdx; omega
    · rw [hs, q50] at hdx; change _ = _ + 0 at hdx; omega
  rw [he, q126] at hdx
  change (pos w (p.val+1)).1 = (pos w p.val).1 + 1 at hdx
  have hr : q61 w p.val := by
    intro j hj
    have hbefore : (pos w j).1 < (pos w (p.val+1)).1 := hp j hj
    omega
  obtain ⟨a, ha, hamax⟩ := q94 (fun j => (pos w j).2) p.val
  have hdy : (pos w (p.val+1)).2 = (pos w p.val).2 := by
    simp [q59 w p, he]
  have hx := q141 (fun j => (pos w j).1) (m := p.val) (a := p.val+1)
    (fun j hj => by
      by_cases heq : j = p.val+1
      · simp [heq]
      · exact (hp j (by omega)).le)
    (fun q hq => (hlast q hq).1)
  have hy := q141 (fun j => (pos w j).2) (m := p.val) (a := a)
    (fun j hj => by
      by_cases heq : j = p.val+1
      · rw [heq, hdy]; exact hamax _ le_rfl
      · exact hamax j (by omega))
    (fun q hq => (hlast q hq).2)
  have hold := hp a ha
  exact ⟨hr, he, a, ha, hx, hy, hold⟩

/-- The direction and form of a top-ending suffix whose last increase was
horizontal. In particular the last-east class contributes only at gap zero. -/
theorem q115 {w : Fin n → Fin 4} {d : ℤ} (h : q11 w d) (p : Fin n)
    (hp : q5 (fun i => (pos w i).1) p.val) (hlast : q9 w p) :
    q61 w p.val ∧ w p = 0 ∧ d = 0 ∧ (∀ q : Fin n, p.val < q.val → w q = 1) := by
  obtain ⟨hr, he, a, ha, hx, hy, hold⟩ := q51 p hp hlast
  obtain ⟨hrn, htail⟩ := q104 h.1 h.2.1 p.isLt ha hx hy hold
  obtain ⟨b, hb, hd, hmax⟩ := h.2.2
  have hzero : d = 0 := by
    have := hmax n le_rfl
    have := hrn b hb
    omega
  exact ⟨hr, he, hzero, htail⟩

/-- Reflection in the diagonal exchanges E/N and W/S. -/
def q14 (d : Fin 4) : Fin 4 :=
  if d = 0 then 1 else if d = 1 then 0 else if d = 2 then 3 else 2

def q8 (w : Fin n → Fin 4) : Fin n → Fin 4 := fun q => q14 (w q)

@[simp] private theorem q44 (d : Fin 4) : q14 (q14 d) = d := by
  fin_cases d <;> decide

private theorem q55 (a b : Fin 4) : q14 a = b ↔ a = q14 b := by
  constructor <;> intro h
  · simpa only [q44] using congrArg q14 h
  · simpa only [q44] using congrArg q14 h

private theorem q100 (d : Fin 4) : dir (q14 d) = (dir d).swap := by
  fin_cases d <;> rfl

theorem q4 (w : Fin n → Fin 4) (j : ℕ) (hj : j ≤ n) :
    pos (q8 w) j = (pos w j).swap := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have lt : j < n := hj
    rw [q59 (q8 w) ⟨j,lt⟩, q59 w ⟨j,lt⟩, ih (Nat.le_of_lt lt)]
    rw [q8, q100]
    rfl

theorem q30 {w : Fin n → Fin 4} (h : q10 w) : q10 (q8 w) := by
  constructor
  · intro q j hj k hk hh
    rw [q4 w j (by have := q.isLt; omega), q4 w q.val q.isLt.le,
      q8, q100] at hh
    exact h.1 q j hj k hk (congrArg Prod.swap hh)
  · intro j hj
    rcases h.2 j hj with hr | ht
    · exact Or.inr fun i hi => by rw [q4 w i (hi.trans hj), q4 w j hj]; exact hr i hi
    · exact Or.inl fun i hi => by rw [q4 w i (hi.trans hj), q4 w j hj]; exact ht i hi

/-- A last north record leaves the walk on the new top. The suffix is all east
(including empty), or nonempty and all west. -/
theorem q112 {w : Fin n → Fin 4} (h : q10 w) (p : Fin n)
    (hp : q5 (fun i => (pos w i).2) p.val) (hlast : q9 w p) :
    Top w p.val ∧ w p = 1 ∧ (∀ j, p.val < j → j ≤ n → Top w j) ∧
      ((∀ q : Fin n, p.val < q.val → w q = 0) ∨
        (p.val+1 < n ∧ ∀ q : Fin n, p.val < q.val → w q = 2)) := by
  have recX (q : Fin n) : q5 (fun i => (pos (q8 w) i).1) q.val ↔
      q5 (fun i => (pos w i).2) q.val := by
    unfold q5
    have hj : q.val+1 ≤ n := q.isLt
    simp only [q4 w _ hj]
    exact forall_congr' fun i => forall_congr' fun hi => by
      rw [q4 w i (hi.trans q.isLt.le)]
      rfl
  have recY (q : Fin n) : q5 (fun i => (pos (q8 w) i).2) q.val ↔
      q5 (fun i => (pos w i).1) q.val := by
    unfold q5
    have hj : q.val+1 ≤ n := q.isLt
    simp only [q4 w _ hj]
    exact forall_congr' fun i => forall_congr' fun hi => by
      rw [q4 w i (hi.trans q.isLt.le)]
      rfl
  have hlast' : q9 (q8 w) p := by
    intro q hq
    rw [recX, recY]
    exact ⟨(hlast q hq).2, (hlast q hq).1⟩
  obtain ⟨hr, he, a, ha, hx, hy, hold⟩ := q51 p ((recX p).2 hp) hlast'
  have h' := q30 h
  obtain ⟨hcol, hv⟩ := q70 h' ha hx hy hold
  refine ⟨?_, (q55 _ _).mp he, ?_, ?_⟩
  · intro j hj
    have hh := hr j hj
    rw [q4 w j (hj.trans p.isLt.le), q4 w p.val p.isLt.le] at hh
    exact hh
  · intro j hj hjn i hi
    have hi' := hx i (hi.trans hjn)
    rw [← hcol j hj hjn] at hi'
    rw [q4 w i (hi.trans hjn), q4 w j hjn] at hi'
    exact hi'
  · by_cases he : p.val+1 < n
    · rcases q37 h' p.val hv with hn | hs
      · exact Or.inl fun q hq => (q55 _ _).mp (hn q hq)
      · exact Or.inr ⟨he, fun q hq => (q55 _ _).mp (hs q hq)⟩
    · exact Or.inl fun q hq => False.elim (he (lt_of_le_of_lt hq q.isLt))

end WalkDecomposition

end OMA.S_oeis_a191625

/-! Prefix restriction and append for the A191625 walk decomposition. -/

namespace OMA.S_oeis_a191625.WalkDecomposition

variable {m n : ℕ}

/-- Restrict the steps to the first `m` indices, without changing their values. -/
def q6 (w : Fin n → Fin 4) (hmn : m ≤ n) : Fin m → Fin 4 :=
  fun q => w (Fin.castLE hmn q)

/-- The original position recursion, at an index where a q59 exists. -/
theorem q20 (w : Fin n → Fin 4) (i : ℕ) (hi : i < n) :
    pos w (i+1) = pos w i + dir (w ⟨i,hi⟩) := by
  simp [pos, hi]

theorem q2 (w : Fin n → Fin 4) (hmn : m ≤ n) {i : ℕ} (hi : i ≤ m) :
    pos (q6 w hmn) i = pos w i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have him : i < m := hi
    rw [q20 _ _ him, q20 w i (him.trans_le hmn), ih him.le]
    rfl

theorem q33 {w : Fin n → Fin 4} (hw : q10 w) (hmn : m ≤ n) :
    q10 (q6 w hmn) := by
  constructor
  · intro q j hj k hk
    rw [q2 w hmn (hj.trans q.isLt.le), q2 w hmn q.isLt.le]
    exact hw.1 (Fin.castLE hmn q) j hj k hk
  · intro i hi
    rcases hw.2 i (hi.trans hmn) with hr | ht
    · exact Or.inl fun j hj => by
        rw [q2 w hmn (hj.trans hi), q2 w hmn hi]
        exact hr j hj
    · exact Or.inr fun j hj => by
        rw [q2 w hmn (hj.trans hi), q2 w hmn hi]
        exact ht j hj

theorem q84 (w : Fin n → Fin 4) (hmn : m ≤ n) {i : ℕ} (hi : i ≤ m) :
    q61 (q6 w hmn) i ↔ q61 w i := by
  unfold q61
  exact forall_congr' fun j => forall_congr' fun hj => by
    rw [q2 w hmn (hj.trans hi), q2 w hmn hi]

theorem q92 (w : Fin n → Fin 4) (hmn : m ≤ n) {i : ℕ} (hi : i ≤ m) :
    Top (q6 w hmn) i ↔ Top w i := by
  unfold Top
  exact forall_congr' fun j => forall_congr' fun hj => by
    rw [q2 w hmn (hj.trans hi), q2 w hmn hi]

/-- Append one direction after the existing steps. -/
def q19 (v : Fin m → Fin 4) (d : Fin 4) : Fin (m+1) → Fin 4 :=
  fun q => if h : q.val < m then v ⟨q.val,h⟩ else d

@[simp] theorem q62 (v : Fin m → Fin 4) (d : Fin 4)
    (q : Fin (m+1)) (hq : q.val < m) : q19 v d q = v ⟨q.val,hq⟩ := by
  simp [q19, hq]

@[simp] theorem q85 (v : Fin m → Fin 4) (d : Fin 4) (hm : m < m+1) :
    q19 v d ⟨m,hm⟩ = d := by
  simp [q19]

@[simp] theorem q78 (v : Fin m → Fin 4) (d : Fin 4) (h : m ≤ m+1) :
    q6 (q19 v d) h = v := by
  funext q
  exact q62 v d (Fin.castLE h q) q.isLt

theorem q42 (v : Fin m → Fin 4) (d : Fin 4) {i : ℕ} (hi : i ≤ m) :
    pos (q19 v d) i = pos v i := by
  simpa only [q78] using
    (q2 (q19 v d) (Nat.le_succ m) hi).symm

theorem q107 (v : Fin m → Fin 4) (d : Fin 4) :
    pos (q19 v d) (m+1) = pos v m + dir d := by
  rw [q20 _ _ (Nat.lt_succ_self m), q85, q42 v d le_rfl]

/-- Append `r` copies of `e` after the existing steps. -/
def q22 (v : Fin m → Fin 4) (e : Fin 4) (r : ℕ) : Fin (m+r) → Fin 4 :=
  fun q => if h : q.val < m then v ⟨q.val,h⟩ else e

variable {r : ℕ}

@[simp] theorem q38 (v : Fin m → Fin 4) (e : Fin 4)
    (q : Fin (m+r)) (hq : q.val < m) : q22 v e r q = v ⟨q.val,hq⟩ := by
  simp [q22, hq]

@[simp] theorem q69 (v : Fin m → Fin 4) (e : Fin 4)
    (q : Fin (m+r)) (hq : m ≤ q.val) : q22 v e r q = e := by
  simp [q22, not_lt_of_ge hq]

@[simp] theorem q83 (v : Fin m → Fin 4) (e : Fin 4) (r : ℕ)
    (h : m ≤ m+r) : q6 (q22 v e r) h = v := by
  funext q
  exact q38 v e (Fin.castLE h q) q.isLt

theorem q49 (v : Fin m → Fin 4) (e : Fin 4) (r : ℕ) {i : ℕ} (hi : i ≤ m) :
    pos (q22 v e r) i = pos v i := by
  simpa only [q83] using
    (q2 (q22 v e r) (Nat.le_add_right m r) hi).symm

/-- Displacement within a constant tail of any word, including at its start. -/
theorem q63 (w : Fin n → Fin 4) (e : Fin 4) {s : ℕ}
    (he : ∀ q : Fin n, s ≤ q.val → w q = e) {t : ℕ} (ht : s+t ≤ n) :
    pos w (s+t) = pos w s + t • dir e := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hlt : s+t < n := ht
    rw [← Nat.add_assoc, q20 w (s+t) hlt, he ⟨s+t,hlt⟩ (Nat.le_add_right s t), ih hlt.le,
      succ_nsmul, add_assoc]

theorem q106 (v : Fin m → Fin 4) (e : Fin 4) {t : ℕ} (ht : t ≤ r) :
    pos (q22 v e r) (m+t) = pos v m + t • dir e := by
  rw [q63 (q22 v e r) e (q69 v e) (Nat.add_le_add_left ht m),
    q49 v e r le_rfl]

/-- A distinguished q59 at index `m`, followed by a constant run. -/
def q1 (v : Fin m → Fin 4) (d e : Fin 4) (r : ℕ) : Fin (m+1+r) → Fin 4 :=
  q22 (q19 v d) e r

@[simp] theorem q12 (v : Fin m → Fin 4) (d e : Fin 4)
    (q : Fin (m+1+r)) (hq : q.val < m) : q1 v d e r q = v ⟨q.val,hq⟩ := by
  unfold q1
  rw [q38 _ _ q (hq.trans (Nat.lt_succ_self m)), q62 _ _ _ hq]

@[simp] theorem q21 (v : Fin m → Fin 4) (d e : Fin 4) (hm : m < m+1+r) :
    q1 v d e r ⟨m,hm⟩ = d := by
  unfold q1
  rw [q38 _ _ _ (Nat.lt_succ_self m), q85]

@[simp] theorem q17 (v : Fin m → Fin 4) (d e : Fin 4)
    (q : Fin (m+1+r)) (hq : m < q.val) : q1 v d e r q = e :=
  q69 (q19 v d) e q hq

@[simp] theorem restrictPrefix_appendStepRun (v : Fin m → Fin 4) (d e : Fin 4) (r : ℕ)
    (h : m ≤ m+1+r) : q6 (q1 v d e r) h = v := by
  funext q
  exact q12 v d e (Fin.castLE h q) q.isLt

theorem q35 (v : Fin m → Fin 4) (d e : Fin 4) (r : ℕ) {i : ℕ}
    (hi : i ≤ m) : pos (q1 v d e r) i = pos v i := by
  rw [q1, q49 _ _ _ (hi.trans (Nat.le_succ m)),
    q42 v d hi]

theorem q90 (v : Fin m → Fin 4) (d e : Fin 4) {t : ℕ} (ht : t ≤ r) :
    pos (q1 v d e r) (m+1+t) = (pos v m + dir d) + t • dir e := by
  rw [q1, q106 _ _ ht, q107]

/-- If the steps strictly after the split are constant, rebuilding from the
restricted prefix, the split q59, and the tail direction gives the original word. -/
theorem q68 (w : Fin n → Fin 4) (e : Fin 4) (hn : m+1+r = n)
    (hm : m < n) (htail : ∀ q : Fin n, m < q.val → w q = e) :
    (fun q : Fin n => q1 (q6 w hm.le) (w ⟨m,hm⟩) e r
      (Fin.cast hn.symm q)) = w := by
  subst n
  funext q
  rcases lt_trichotomy q.val m with hq | hq | hq
  · exact q12 _ _ _ q hq
  · have heq : q = ⟨m,hm⟩ := Fin.ext hq
    subst q
    exact q21 _ _ _ hm
  · exact (q17 _ _ _ q hq).trans (htail q hq).symm

end OMA.S_oeis_a191625.WalkDecomposition

namespace OMA.S_oeis_a191625.WalkDecomposition

variable {n : ℕ}

/-- If either coordinate sets a record, exactly one record index has no later record. -/
theorem q34 {w : Fin n → Fin 4}
    (h : ∃ q : Fin n, q5 (fun i => (pos w i).1) q.val ∨
      q5 (fun i => (pos w i).2) q.val) :
    ∃! p : Fin n, (q5 (fun i => (pos w i).1) p.val ∨
      q5 (fun i => (pos w i).2) p.val) ∧ q9 w p := by
  classical
  let P (q : Fin n) := q5 (fun i => (pos w i).1) q.val ∨
    q5 (fun i => (pos w i).2) q.val
  let s := Finset.univ.filter P
  have hs : s.Nonempty := by
    obtain ⟨q, hq⟩ := h
    exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩⟩
  let p := s.max' hs
  have hp : P p := (Finset.mem_filter.mp (s.max'_mem hs)).2
  have hlast : q9 w p := by
    intro q hq
    have hn : ¬ P q := fun hr =>
      (not_le_of_gt (show p < q from hq)) (s.le_max' q (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩))
    exact ⟨fun hx => hn (Or.inl hx), fun hy => hn (Or.inr hy)⟩
  refine ⟨p, ⟨hp, hlast⟩, fun q ⟨hq, hqLast⟩ => le_antisymm ?_ ?_⟩
  · exact s.le_max' q (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩)
  · by_contra! hh
    exact hp.elim (hqLast p (show q.val < p.val from hh)).1
      (hqLast p (show q.val < p.val from hh)).2

private theorem q41 (w : Fin n → Fin 4) (q : Fin n) :
    pos w (q.val + 1) = pos w q.val + dir (w q) := by
  simp [pos, q.isLt]

private theorem q45 (f : ℕ → ℤ)
    (h : ∀ q : Fin n, ¬ q5 f q.val) : ∀ j ≤ n, f j ≤ f 0 := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    cases j with
    | zero => exact le_rfl
    | succ i =>
      by_contra! hn
      apply h ⟨i, hj⟩
      intro a ha
      change a ≤ i at ha
      exact (ih a (by omega) (by omega)).trans_lt hn

private theorem q73 {w : Fin n → Fin 4} (hw : ∀ q, w q = 2) :
    ∀ j ≤ n, pos w j = (-(j : ℤ), 0) := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro hj
    have hj' : j < n := hj
    rw [q41 w ⟨j, hj'⟩, hw, ih (Nat.le_of_lt hj'), show dir 2 = (-1, 0) from rfl]
    apply Prod.ext
    · simp; omega
    · rfl

private theorem q105 {w : Fin n → Fin 4}
    (h : q10 w) (ht : Top w n)
    (hno : ∀ q : Fin n, ¬ q5 (fun i => (pos w i).1) q.val ∧
      ¬ q5 (fun i => (pos w i).2) q.val) : ∀ q : Fin n, w q = 2 := by
  have hx : ∀ j ≤ n, (pos w j).1 ≤ 0 :=
    q45 (fun i => (pos w i).1) (fun q => (hno q).1)
  have hy : ∀ j ≤ n, (pos w j).2 ≤ 0 :=
    q45 (fun i => (pos w i).2) (fun q => (hno q).2)
  have hbase : (pos w n).2 = 0 := le_antisymm (hy n le_rfl) (ht 0 (Nat.zero_le n))
  -- A q59 from below height zero back to height zero would land on the origin.
  have prev (q : Fin n) (hn : (pos w (q.val+1)).2 = 0) : (pos w q.val).2 = 0 := by
    by_contra hne
    have hneg := lt_of_le_of_ne (hy q.val q.isLt.le) hne
    have hs := q41 w q
    have hd : w q = 0 ∨ w q = 1 ∨ w q = 2 ∨ w q = 3 := by
      generalize w q = d
      fin_cases d <;> decide
    rcases hd with hd | hd | hd | hd
    · rw [hd, show dir 0 = (1, 0) from rfl] at hs
      rw [hs, Prod.snd_add, add_zero] at hn
      omega
    · have hr : q61 w q.val := (h.2 q.val q.isLt.le).resolve_right
        (fun hh => (not_lt_of_ge (hh 0 (Nat.zero_le _))) hneg)
      have hzero : (pos w q.val).1 = 0 := le_antisymm (hx _ q.isLt.le) (hr 0 (Nat.zero_le _))
      apply h.1 q 0 (Nat.zero_le _) 1 Nat.one_pos
      rw [one_nsmul, ← hs]
      apply Prod.ext
      · simpa [hs, hd, pos, show dir 1 = (0, 1) from rfl] using hzero.symm
      · exact hn.symm
    · rw [hd, show dir 2 = (-1, 0) from rfl] at hs
      rw [hs, Prod.snd_add, add_zero] at hn
      omega
    · rw [hd, show dir 3 = (0, -1) from rfl] at hs
      rw [hs, Prod.snd_add] at hn
      omega
  have allY : ∀ j ≤ n, (pos w j).2 = 0 := by
    have back : ∀ k ≤ n, (pos w (n-k)).2 = 0 := by
      intro k
      induction k with
      | zero => simpa using fun _ : 0 ≤ n => hbase
      | succ k ih =>
        intro hk
        exact prev ⟨n-(k+1), by omega⟩ (by simpa [show n-(k+1)+1 = n-k by omega] using ih (by omega))
    intro j hj
    simpa [show n-(n-j) = j by omega] using back (n-j) (by omega)
  intro q
  have hq := allY q.val q.isLt.le
  have hn := allY (q.val+1) q.isLt
  have hs := q41 w q
  have hd : w q = 0 ∨ w q = 1 ∨ w q = 2 ∨ w q = 3 := by
    generalize w q = d
    fin_cases d <;> decide
  rcases hd with hd | hd | hd | hd
  · exfalso
    have hnx := hx (q.val+1) q.isLt
    rw [hs, hd, show dir 0 = (1, 0) from rfl, Prod.fst_add] at hnx
    let k := (-(pos w q.val).1).toNat
    have hk : 0 < k := by dsimp [k]; omega
    have hkx : (k : ℤ) = -(pos w q.val).1 := by dsimp [k]; omega
    apply h.1 q 0 (Nat.zero_le _) k hk
    rw [hd, show dir 0 = (1, 0) from rfl]
    apply Prod.ext
    · change (0 : ℤ) = (pos w q.val).1 + k • (1 : ℤ)
      rw [nsmul_eq_mul, mul_one, hkx, add_neg_cancel]
    · change (0 : ℤ) = (pos w q.val).2 + k • (0 : ℤ)
      simp [hq]
  · rw [hs, hd, show dir 1 = (0, 1) from rfl, Prod.snd_add] at hn
    omega
  · exact hd
  · rw [hs, hd, show dir 3 = (0, -1) from rfl, Prod.snd_add] at hn
    omega

/-- Among top-gap walks, the no-record class is exactly the all-west word at
horizontal gap `n`, including the empty word at gap zero. -/
theorem q52 {w : Fin n → Fin 4} {d : ℤ} :
    (q11 w d ∧ (∀ q : Fin n, ¬ q5 (fun i => (pos w i).1) q.val ∧
      ¬ q5 (fun i => (pos w i).2) q.val)) ↔
    (∀ q : Fin n, w q = 2) ∧ d = (n : ℤ) := by
  constructor
  · rintro ⟨⟨hadm, ht, a, ha, hgap, hmax⟩, hno⟩
    have hw := q105 hadm ht hno
    have hp := q73 hw
    have h0 := hmax 0 (Nat.zero_le n)
    rw [hp 0 (Nat.zero_le n), hp a ha] at h0
    rw [hp a ha, hp n le_rfl] at hgap
    exact ⟨hw, by simp at h0 hgap; omega⟩
  · rintro ⟨hw, rfl⟩
    have hp := q73 hw
    have ht : ∀ j ≤ n, Top w j := by
      intro j hj a ha
      rw [hp a (ha.trans hj), hp j hj]
    have hray : ∀ (q : Fin n) (j : ℕ), j ≤ q.val → ∀ k : ℕ, 0 < k →
        pos w j ≠ pos w q.val + k • dir (w q) := by
      intro q j hj k hk he
      rw [hp j (hj.trans q.isLt.le), hp q.val q.isLt.le, hw q,
        show dir 2 = (-1, 0) from rfl] at he
      have hx := congrArg Prod.fst he
      change -(j : ℤ) = -(q.val : ℤ) + k • (-1 : ℤ) at hx
      rw [nsmul_eq_mul, mul_neg, mul_one] at hx
      omega
    refine ⟨⟨⟨hray, fun j hj => Or.inr (ht j hj)⟩, ht n le_rfl,
      0, Nat.zero_le n, ?_, ?_⟩, ?_⟩
    · rw [hp 0 (Nat.zero_le n), hp n le_rfl]
      simp
    · intro b hb
      rw [hp b hb, hp 0 (Nat.zero_le n)]
      simp
    · intro q
      constructor <;> intro hr <;> have hn := hr q.val le_rfl <;> dsimp only at hn <;>
        rw [hp q.val q.isLt.le, hp (q.val+1) q.isLt] at hn <;> simp at hn

end OMA.S_oeis_a191625.WalkDecomposition

/-! Last-record constructors for the A191625 walk decomposition. -/

namespace OMA.S_oeis_a191625.WalkDecomposition

variable {m r : ℕ}

private theorem q65 : dir 1 = (0, 1) := rfl
private theorem q122 : dir 0 = (1, 0) := rfl
private theorem q145 : dir 2 = (-1, 0) := rfl

private theorem q36 (v : Fin m → Fin 4) (e : Fin 4) {i : ℕ}
    (hi : m < i) (hin : i ≤ m+1+r) :
    pos (q1 v 1 e r) i = (pos v m + dir 1) + (i-(m+1)) • dir e := by
  have heq : m+1 + (i-(m+1)) = i := by omega
  have htail := q90 v 1 e (r := r) (t := i-(m+1)) (by omega)
  rwa [heq] at htail

/-- A north q59 opens a fresh row. Either horizontal direction on that row
is admissible, even before imposing a bound on the horizontal displacement. -/
private theorem q114 {v : Fin m → Fin 4} {e : Fin 4}
    (hv : q10 v) (ht : Top v m) (he : e = 0 ∨ e = 2) :
    let w := q1 v 1 e r
    q10 w ∧ (∀ i, m < i → i ≤ m+1+r → (pos w i).2 = (pos v m).2 + 1) ∧
      q5 (fun i => (pos w i).2) m := by
  let w := q1 v 1 e r
  have old {i : ℕ} (hi : i ≤ m) : pos w i = pos v i :=
    q35 v 1 e r hi
  have row (i : ℕ) (hi : m < i) (hin : i ≤ m+1+r) : (pos w i).2 = (pos v m).2 + 1 := by
    change (pos (q1 v 1 e r) i).2 = _
    rw [q36 v e hi hin, q65]
    change (pos v m).2 + 1 + (i-(m+1)) • (dir e).2 = _
    rcases he with rfl | rfl
    · simp
    · simp
  refine ⟨⟨?_, ?_⟩, row, ?_⟩
  · intro q j hj k hk
    rcases lt_trichotomy q.val m with hq | hq | hq
    · change pos w j ≠ pos w q.val + k • dir (q1 v 1 e r q)
      rw [old (hj.trans hq.le), old hq.le, q12 v 1 e q hq]
      exact hv.1 ⟨q.val,hq⟩ j hj k hk
    · change pos w j ≠ pos w q.val + k • dir (q1 v 1 e r q)
      rw [old (hj.trans hq.le), old hq.le]
      have hdir : q1 v 1 e r q = 1 := by
        have hq' : q = ⟨m, by omega⟩ := Fin.ext hq
        rw [hq', q21]
      rw [hdir, q65]
      intro hhit
      have hhitY := congrArg Prod.snd hhit
      change (pos v j).2 = (pos v q.val).2 + k • (1 : ℤ) at hhitY
      rw [hq, nsmul_eq_mul, mul_one] at hhitY
      have hjY := ht j (hj.trans hq.le)
      omega
    · change pos w j ≠ pos w q.val + k • dir (q1 v 1 e r q)
      rw [q17 v 1 e q hq]
      intro hhit
      by_cases hjm : j ≤ m
      · have h := congrArg Prod.snd hhit
        change (pos w j).2 = (pos w q.val).2 + k • (dir e).2 at h
        rw [old hjm, row _ hq q.isLt.le] at h
        have hjY := ht j hjm
        rcases he with rfl | rfl
        · simp at h; omega
        · simp at h; omega
      · have h := congrArg Prod.fst hhit
        change (pos (q1 v 1 e r) j).1 =
          (pos (q1 v 1 e r) q.val).1 + k • (dir e).1 at h
        rw [q36 v e (by omega) (hj.trans q.isLt.le),
          q36 v e hq q.isLt.le, q65] at h
        change (pos v m).1 + 0 + (j-(m+1)) • (dir e).1 =
          (pos v m).1 + 0 + (q.val-(m+1)) • (dir e).1 + k • (dir e).1 at h
        rcases he with rfl | rfl
        · simp at h; omega
        · simp at h; omega
  · intro i hi
    by_cases him : i ≤ m
    · rcases hv.2 i him with hr | ht'
      · exact Or.inl fun j hj => by rw [old him, old (hj.trans him)]; exact hr j hj
      · exact Or.inr fun j hj => by rw [old him, old (hj.trans him)]; exact ht' j hj
    · refine Or.inr fun j hj => ?_
      change (pos w j).2 ≤ (pos w i).2
      rw [row i (by omega) hi]
      by_cases hjm : j ≤ m
      · rw [old hjm]; have h := ht j hjm; omega
      · rw [row j (by omega) (hj.trans hi)]
  · intro j hj
    change (pos w j).2 < (pos w (m+1)).2
    rw [old hj, row (m+1) (by omega) (by omega)]
    have h := ht j hj
    omega

/-- When the horizontal displacement fits under the old maximum, the old
witness still attains the new maximum. Neither coordinate records again. -/
private theorem q26 {v : Fin m → Fin 4} {e : Fin 4} {d : ℤ}
    (hv : q11 v d) (he : e = 0 ∨ e = 2) (hfit : r • (dir e).1 ≤ d) :
    let w := q1 v 1 e r
    q11 w (d - r • (dir e).1) ∧ q5 (fun i => (pos w i).2) m ∧
      q9 w ⟨m, by omega⟩ := by
  obtain ⟨hadm, ht, a, ha, hgap, hmax⟩ := hv
  obtain ⟨hadm', row, hrec⟩ := q114 (r := r) hadm ht he
  let w := q1 v 1 e r
  change q10 w at hadm'
  have old {i : ℕ} (hi : i ≤ m) : pos w i = pos v i :=
    q35 v 1 e r hi
  have column (i : ℕ) (hi : m < i) (hin : i ≤ m+1+r) :
      (pos w i).1 = (pos v m).1 + (i-(m+1)) • (dir e).1 := by
    change (pos (q1 v 1 e r) i).1 = _
    rw [q36 v e hi hin, q65]
    change (pos v m).1 + 0 + (i-(m+1)) • (dir e).1 = _
    rw [add_zero]
  have hfinal : (pos w (m+1+r)).1 = (pos v m).1 + r • (dir e).1 := by
    rw [column _ (by omega) le_rfl, Nat.add_sub_cancel_left]
  have hmax' (i : ℕ) (hi : i ≤ m+1+r) : (pos w i).1 ≤ (pos w a).1 := by
    rw [old ha]
    by_cases him : i ≤ m
    · rw [old him]; exact hmax i him
    · rw [column i (by omega) hi]
      rcases he with rfl | rfl
      · simp at hfit ⊢
        omega
      · simp
        have hbound := hmax m le_rfl
        omega
  have htop' : Top w (m+1+r) := by
    intro j hj
    rw [row _ (by omega) le_rfl]
    by_cases hjm : j ≤ m
    · rw [old hjm]; have h := ht j hjm; omega
    · rw [row j (by omega) hj]
  refine ⟨⟨hadm', htop', a, by omega, ?_, hmax'⟩, hrec, ?_⟩
  · rw [old ha, hfinal]
    omega
  · intro q hq
    have hmq : m < q.val := hq
    have hqnext : q.val+1 ≤ m+1+r := q.isLt
    constructor
    · intro hrecord
      exact (not_lt_of_ge (hmax' _ hqnext)) (hrecord a (by omega))
    · intro hrecord
      have hh := hrecord q.val le_rfl
      change (pos w q.val).2 < (pos w (q.val+1)).2 at hh
      rw [row _ hmq q.isLt.le, row _ (by omega) hqnext] at hh
      exact (lt_irrefl _) hh

/-- `v ++ N ++ W^r` increases its horizontal gap by `r`.
For the disjoint west tag take `0 < r`; the geometric conclusion also holds at `r = 0`. -/
theorem q77 {v : Fin m → Fin 4} {d : ℤ} (hv : q11 v d) :
    let w := q1 v 1 2 r
    q11 w (d + (r : ℤ)) ∧ q5 (fun i => (pos w i).2) m ∧
      q9 w ⟨m, by omega⟩ := by
  have hd : 0 ≤ d := by
    obtain ⟨a, _, hgap, hmax⟩ := hv.2.2
    have := hmax m le_rfl
    omega
  have hfit : r • (dir 2).1 ≤ d := by
    simp
    omega
  simpa [q145, nsmul_eq_mul, sub_neg_eq_add] using
    (q26 hv (Or.inr rfl) hfit)

/-- `v ++ N ++ E^r` decreases its horizontal gap by `r` when it stays within
its old maximum x-coordinate. This includes the empty run. -/
theorem q31 {v : Fin m → Fin 4} {d : ℤ}
    (hv : q11 v d) (hr : (r : ℤ) ≤ d) :
    let w := q1 v 1 0 r
    q11 w (d - (r : ℤ)) ∧ q5 (fun i => (pos w i).2) m ∧
      q9 w ⟨m, by omega⟩ := by
  have hfit : r • (dir 0).1 ≤ d := by simpa [q122] using hr
  simpa [q122] using (q26 hv (Or.inl rfl) hfit)

/-- The right-edge analogue of `q11`: the gap is vertical. -/
def q76 {n : ℕ} (v : Fin n → Fin 4) (d : ℤ) : Prop :=
  q10 v ∧ q61 v n ∧
    (∃ a ≤ n, (pos v a).2 - (pos v n).2 = d ∧
      ∀ j ≤ n, (pos v j).2 ≤ (pos v a).2)

theorem q18 {n : ℕ} (v : Fin n → Fin 4) : q8 (q8 v) = v := by
  funext q
  change q14 (q14 (v q)) = v q
  generalize v q = d
  fin_cases d <;> rfl

theorem q93 (v : Fin m → Fin 4) (d e : Fin 4) :
    q8 (q1 v d e r) = q1 (q8 v) (q14 d) (q14 e) r := by
  funext q
  change q14 (q1 v d e r q) = _
  rcases lt_trichotomy q.val m with hq | hq | hq
  · rw [q12 _ _ _ q hq, q12 _ _ _ q hq]; rfl
  · have hq' : q = ⟨m, by omega⟩ := Fin.ext hq
    rw [hq', q21, q21]
  · rw [q17 _ _ _ q hq, q17 _ _ _ q hq]

theorem q15 {n : ℕ} (v : Fin n → Fin 4) (d : ℤ) :
    q11 (q8 v) d ↔ q76 v d := by
  constructor
  · rintro ⟨hadm, ht, a, ha, hd, hmax⟩
    refine ⟨q18 v ▸ q30 hadm, ?_, a, ha, ?_, ?_⟩
    · intro j hj
      have h := ht j hj
      rwa [q4 v j hj, q4 v n le_rfl] at h
    · rwa [q4 v a ha, q4 v n le_rfl] at hd
    · intro j hj
      have h := hmax j hj
      rwa [q4 v j hj, q4 v a ha] at h
  · rintro ⟨hadm, hr, a, ha, hd, hmax⟩
    refine ⟨q30 hadm, ?_, a, ha, ?_, ?_⟩
    · intro j hj
      rw [q4 v j hj, q4 v n le_rfl]
      exact hr j hj
    · rw [q4 v a ha, q4 v n le_rfl]
      exact hd
    · intro j hj
      rw [q4 v j hj, q4 v a ha]
      exact hmax j hj

/-- Reflection of a gap-zero top walk is again gap-zero and top-ending:
a zero top gap means the endpoint lies on both edges. -/
private theorem q102 {n : ℕ} {w : Fin n → Fin 4} (h : q11 w 0) :
    q11 (q8 w) 0 := by
  have hc := (q43 w).mpr h
  apply (q15 w 0).mpr
  exact ⟨h.1, fun j hj => (hc.2.2 j hj).1,
    n, le_rfl, sub_self _, fun j hj => (hc.2.2 j hj).2⟩

/-- `v ++ E ++ N^r` with right gap exactly `r` ends at a corner. The east
q59 is a strict x-record, and neither coordinate records afterward. -/
theorem q95 {v : Fin m → Fin 4} (hv : q76 v (r : ℤ)) :
    let w := q1 v 0 1 r
    q11 w 0 ∧ q5 (fun i => (pos w i).1) m ∧ q9 w ⟨m, by omega⟩ := by
  let w := q1 v 0 1 r
  have h := q31 ((q15 _ _).mpr hv) le_rfl
  have hword : q8 (q1 (q8 v) 1 0 r) = w := by
    rw [q93, q18]
    rfl
  obtain ⟨hgap, hrecord, hlast⟩ := h
  rw [sub_self] at hgap
  have hcorner := q102 hgap
  rw [hword] at hcorner
  have hy (i : ℕ) (hi : i ≤ m+1+r) :
      (pos (q1 (q8 v) 1 0 r) i).2 = (pos w i).1 := by
    rw [← hword, q4 _ i hi]
    rfl
  have hx (i : ℕ) (hi : i ≤ m+1+r) :
      (pos (q1 (q8 v) 1 0 r) i).1 = (pos w i).2 := by
    rw [← hword, q4 _ i hi]
    rfl
  refine ⟨hcorner, ?_, ?_⟩
  · intro j hj
    have h := hrecord j hj
    simpa only [hy j (by omega), hy (m+1) (by omega)] using h
  · intro q hq
    have h := hlast q hq
    have transferY : q5 (fun i => (pos (q1 (q8 v) 1 0 r) i).2) q.val ↔
        q5 (fun i => (pos w i).1) q.val := by
      unfold q5
      exact forall_congr' fun j => forall_congr' fun hj => by
        simp only [hy j (hj.trans q.isLt.le), hy _ q.isLt]
    have transferX : q5 (fun i => (pos (q1 (q8 v) 1 0 r) i).1) q.val ↔
        q5 (fun i => (pos w i).2) q.val := by
      unfold q5
      exact forall_congr' fun j => forall_congr' fun hj => by
        simp only [hx j (hj.trans q.isLt.le), hx _ q.isLt]
    exact ⟨fun hr => h.2 (transferY.mpr hr), fun hr => h.1 (transferX.mpr hr)⟩

end OMA.S_oeis_a191625.WalkDecomposition

namespace OMA.S_oeis_a191625.WalkDecomposition

variable {n m d : ℕ}

abbrev q72 (n d : ℕ) := { w : Fin n → Fin 4 // q11 w (d : ℤ) }

private theorem q81 {w : Fin n → Fin 4} {g : ℤ} (h : q11 w g) : 0 ≤ g := by
  obtain ⟨a, _, hgap, hmax⟩ := h.2.2
  have := hmax n le_rfl
  omega

/-- If no new record occurs from the split onward, the final maximum is q94
in the old prefix. -/
private theorem q71 {f : ℕ → ℤ} (_hm : m ≤ n)
    (h : ∀ i, m ≤ i → i < n → ¬ q5 f i) :
    ∃ a ≤ m, ∀ j ≤ n, f j ≤ f a := by
  have hp : ∀ k, ∃ a ≤ k, ∀ j ≤ k, f j ≤ f a := by
    intro k
    induction k with
    | zero => exact ⟨0, le_rfl, fun j hj => by simp [Nat.eq_zero_of_le_zero hj]⟩
    | succ k ih =>
      obtain ⟨a, ha, hmax⟩ := ih
      by_cases hnew : f (k+1) ≤ f a
      · exact ⟨a, by omega, fun j hj => by
          rcases Nat.eq_or_lt_of_le hj with rfl | hj
          · exact hnew
          · exact hmax _ (by omega)⟩
      · exact ⟨k+1, le_rfl, fun j hj => by
          rcases Nat.eq_or_lt_of_le hj with rfl | hj
          · exact le_rfl
          · exact (hmax _ (by omega)).trans (le_of_lt (lt_of_not_ge hnew))⟩
  obtain ⟨a, ha, hmax⟩ := hp m
  refine ⟨a, ha, ?_⟩
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    by_cases hjm : j ≤ m
    · exact hmax _ hjm
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      by_contra! hbad
      apply h i (by omega) (by omega)
      intro b hb
      exact (ih b (by omega) (by omega)).trans_lt hbad

private abbrev Pre (p : Fin n) := (p.rev : ℕ)

private theorem q29 (p : Fin n) : p.val + 1 + Pre p = n := by
  have hp := p.isLt
  simp only [Pre, Fin.val_rev]
  omega

private theorem q99 {w : Fin n → Fin 4} (p : Fin n) {b e : Fin 4}
    (hb : w p = b) (he : ∀ q : Fin n, p.val < q.val → w q = e) :
    pos w n = (pos w p.val + dir b) + Pre p • dir e := by
  have hn := q29 p
  have h := q63 w e (s := p.val+1) (t := Pre p)
    (fun q hq => he q (by omega)) hn.le
  rw [hn, q20 w _ p.isLt, hb] at h
  exact h

private theorem q133 {w : Fin n → Fin 4} {g : ℤ} (hw : q11 w g) (p : Fin n)
    (hl : q9 w p) (hr : q61 w p.val) (hp : w p = 0)
    (he : ∀ q : Fin n, p.val < q.val → w q = 1) :
    q76 (q6 w p.isLt.le) (Pre p : ℤ) := by
  have hc : ∀ i, p.val ≤ i → i < n → ¬ q5 (fun j => (pos w j).2) i := by
    intro i hmi hi
    rcases Nat.eq_or_lt_of_le hmi with rfl | hmi
    · intro h
      have hlt : (pos w p.val).2 < (pos w (p.val+1)).2 := h p.val le_rfl
      rw [q20 w _ p.isLt, hp] at hlt
      simp at hlt
    · exact (hl ⟨i,hi⟩ hmi).2
  obtain ⟨a, ha, hmax⟩ := q71 p.isLt.le hc
  have hfinal := congrArg Prod.snd (q99 p hp he)
  change (pos w n).2 = (pos w p.val).2 + 0 + Pre p • (1 : ℤ) at hfinal
  simp only [add_zero, nsmul_eq_mul, mul_one] at hfinal
  have h1 := hw.2.1 a (ha.trans p.isLt.le)
  have h2 := hmax n le_rfl
  refine ⟨q33 hw.1 _, (q84 w _ le_rfl).mpr hr,
    a, ha, ?_, ?_⟩
  · rw [q2 w _ ha, q2 w _ le_rfl]
    omega
  · intro j hj
    rw [q2 w _ hj, q2 w _ ha]
    exact hmax j (hj.trans p.isLt.le)

private theorem q80 {w : Fin n → Fin 4} {g : ℤ} (hw : q11 w g) (p : Fin n)
    (hl : q9 w p) (ht : Top w p.val) (hp : w p = 1) {e : Fin 4}
    (he : ∀ q : Fin n, p.val < q.val → w q = e) :
    q11 (q6 w p.isLt.le) (g + (Pre p : ℤ) * (dir e).1) := by
  have hc : ∀ i, p.val ≤ i → i < n → ¬ q5 (fun j => (pos w j).1) i := by
    intro i hmi hi
    rcases Nat.eq_or_lt_of_le hmi with rfl | hmi
    · intro h
      have hlt : (pos w p.val).1 < (pos w (p.val+1)).1 := h p.val le_rfl
      rw [q20 w _ p.isLt, hp] at hlt
      simp at hlt
    · exact (hl ⟨i,hi⟩ hmi).1
  obtain ⟨a, ha, hmax⟩ := q71 p.isLt.le hc
  obtain ⟨b, hb, hgap, hbmax⟩ := hw.2.2
  have hab := le_antisymm (hbmax a (ha.trans p.isLt.le)) (hmax b hb)
  have hfinal := congrArg Prod.fst (q99 p hp he)
  change (pos w n).1 = (pos w p.val).1 + 0 + Pre p • (dir e).1 at hfinal
  simp only [add_zero, nsmul_eq_mul] at hfinal
  refine ⟨q33 hw.1 _, (q92 w _ le_rfl).mpr ht,
    a, ha, ?_, ?_⟩
  · rw [q2 w _ ha, q2 w _ le_rfl]
    omega
  · intro j hj
    rw [q2 w _ hj, q2 w _ ha]
    exact hmax j (hj.trans p.isLt.le)

private def q97 {a b : ℕ} (h : a = b) (w : Fin a → Fin 4) : Fin b → Fin 4 :=
  fun q => w (Fin.cast h.symm q)

private def q58 (w : Fin n → Fin 4) (p : Fin n) : Prop :=
  (q5 (fun i => (pos w i).1) p.val ∨ q5 (fun i => (pos w i).2) p.val) ∧
    q9 w p

private theorem q130 {r : ℕ} (h : m+1+r = n) (v : Fin m → Fin 4)
    (b e : Fin 4) (g : ℤ)
    (hc : q11 (q1 v b e r) g ∧
      q58 (q1 v b e r) ⟨m, by omega⟩) :
    q11 (q97 h (q1 v b e r)) g ∧
      q58 (q97 h (q1 v b e r)) ⟨m, by omega⟩ := by
  subst n
  exact hc

private def q86 (p : Fin n) (v : Fin p.val → Fin 4) (b e : Fin 4) : Fin n → Fin 4 :=
  q97 (q29 p) (q1 v b e (Pre p))

private theorem q123 (p : Fin n) (v : Fin p.val → Fin 4) (b e : Fin 4) :
    q6 (q86 p v b e) p.isLt.le = v := by
  funext q
  exact q12 _ _ _ _ q.isLt

private theorem q119 (p : Fin n) (v : Fin p.val → Fin 4) (b e : Fin 4) :
    q86 p v b e p = b := by
  exact q21 _ _ _ _

private theorem q96 (p : Fin n) (v : Fin p.val → Fin 4) (b e : Fin 4) (q : Fin n)
    (hq : p.val < q.val) : q86 p v b e q = e := by
  exact q17 _ _ _ _ hq

private theorem q54 (w : Fin n → Fin 4) (p : Fin n) {b e : Fin 4}
    (hb : w p = b) (he : ∀ q : Fin n, p.val < q.val → w q = e) :
    q86 p (q6 w p.isLt.le) b e = w := by
  rw [← hb]
  exact q68 w e (q29 p) p.isLt he

/-- Distinguish the two north-record pieces even though the record q59 is the same.
The west suffix is nonempty; an empty suffix belongs to `northEast`. -/
inductive RunKind
  | east | northWest | northEast
  deriving DecidableEq

instance : Fintype RunKind :=
  ⟨{.east, .northWest, .northEast}, by intro t; cases t <;> simp⟩

private def RunKind.guard (t : RunKind) (d k : ℕ) : Prop :=
  match t with
  | .east => d = 0
  | .northWest => 1 ≤ k ∧ k ≤ d
  | .northEast => True

private def RunKind.gap (t : RunKind) (d k : ℕ) : ℕ :=
  match t with
  | .east => k
  | .northWest => d - k
  | .northEast => d + k

private def RunKind.start : RunKind → Fin 4
  | .east => 0
  | _ => 1

private def RunKind.tail : RunKind → Fin 4
  | .east => 1
  | .northWest => 2
  | .northEast => 0

private def RunKind.prefixWord (t : RunKind) (w : Fin m → Fin 4) : Fin m → Fin 4 :=
  match t with
  | .east => q8 w
  | _ => w

private theorem q121 (t : RunKind) :
    Function.Injective (t.prefixWord : (Fin m → Fin 4) → Fin m → Fin 4) := by
  cases t
  · intro u v h
    change q8 u = q8 v at h
    simpa only [q18] using congrArg q8 h
  all_goals exact fun _ _ h => h

abbrev q109 (P : Prop) (α : Type) := Subtype (fun _ : α => P)

/-- The singleton no-record piece followed by the three last-record pieces.
`k` indexes the length of the tail and `k.rev` is the position of the record. -/
abbrev q75 (n d : ℕ) :=
  q109 (d = n) Unit ⊕ (Σ t : RunKind, Σ k : Fin n,
    q109 (t.guard d k.val) (q72 (Pre k) (t.gap d k.val)))

private def q24 (t : RunKind) (k : Fin n) (v : Fin (Pre k) → Fin 4) : Fin n → Fin 4 :=
  q86 k.rev (t.prefixWord v) t.start t.tail

private theorem q56 (t : RunKind) (k : Fin n) (v : q72 (Pre k) (t.gap d k.val))
    (hg : t.guard d k.val) : q11 (q24 t k v.val) (d : ℤ) ∧
      q58 (q24 t k v.val) k.rev := by
  unfold q24 q86
  apply q130
  cases t with
  | east =>
    have hd : d = 0 := hg
    have hv : q76 (q8 v.val) (Pre k.rev : ℤ) := by
      apply (q15 (q8 v.val) _).mp
      rw [q18]
      simpa only [Pre, Fin.rev_rev, RunKind.gap] using v.property
    obtain ⟨hgap, hrecord, hlast⟩ := q95 hv
    exact ⟨hd.symm ▸ hgap, Or.inl hrecord, hlast⟩
  | northWest =>
    have hk : k.val ≤ d := hg.2
    obtain ⟨hgap, hrecord, hlast⟩ := q77 (r := Pre k.rev) v.property
    have hg' : ((d - k.val : ℕ) : ℤ) + (Pre k.rev : ℤ) = d := by
      simp only [Pre, Fin.rev_rev, Int.ofNat_sub hk]
      omega
    change q11 _ (((d - k.val : ℕ) : ℤ) + (Pre k.rev : ℤ)) at hgap
    rw [hg'] at hgap
    exact ⟨hgap, Or.inr hrecord, hlast⟩
  | northEast =>
    have hk : (Pre k.rev : ℤ) ≤ ((d + k.val : ℕ) : ℤ) := by
      simp only [Pre, Fin.rev_rev, Nat.cast_add]
      omega
    obtain ⟨hgap, hrecord, hlast⟩ := q31 (r := Pre k.rev) v.property hk
    have hg' : ((d + k.val : ℕ) : ℤ) - (Pre k.rev : ℤ) = d := by
      simp [Pre]
    change q11 _ (((d + k.val : ℕ) : ℤ) - (Pre k.rev : ℤ)) at hgap
    rw [hg'] at hgap
    exact ⟨hgap, Or.inr hrecord, hlast⟩

private abbrev q47 (n : ℕ) : Fin n → Fin 4 := fun _ => 2

private theorem q48 (h : d = n) :
    q11 (q47 n) (d : ℤ) ∧ ¬ ∃ p, q58 (q47 n) p := by
  obtain ⟨hw, hno⟩ := q52.mpr
    (show (∀ q, q47 n q = 2) ∧ (d : ℤ) = n from ⟨fun _ => rfl, by exact_mod_cast h⟩)
  refine ⟨hw, ?_⟩
  rintro ⟨p, hp, _⟩
  exact hp.elim (hno p).1 (hno p).2

/-- Assemble the four pieces using the checked record constructors. -/
def q88 : q75 n d → q72 n d
  | .inl a => ⟨q47 n, (q48 a.property).1⟩
  | .inr ⟨t, k, v⟩ => ⟨q24 t k v.val.val, (q56 t k v.val v.property).1⟩

private theorem q143 {w : Fin n → Fin 4} {p q : Fin n}
    (hp : q58 w p) (hq : q58 w q) : p = q := by
  obtain ⟨a, _, ha⟩ := q34 (show ∃ j, _ from ⟨p, hp.1⟩)
  exact (ha p hp).trans (ha q hq).symm

private theorem q144 (t u : RunKind) (k : Fin n)
    {v w : Fin (Pre k) → Fin 4} (heq : q24 t k v = q24 u k w)
    (ht : t.guard d k.val) (hu : u.guard d k.val) : t = u := by
  have hs : t.start = u.start := by
    have h := congrFun heq k.rev
    unfold q24 at h
    rwa [q119, q119] at h
  have htail (hk : 1 ≤ k.val) : t.tail = u.tail := by
    have hp : (k.rev).val + 1 < n := by
      have h := q29 k.rev
      simp only [Pre, Fin.rev_rev] at h
      omega
    let q : Fin n := ⟨(k.rev).val + 1, hp⟩
    have h := congrFun heq q
    unfold q24 at h
    have hq : k.rev.val < q.val := Nat.lt_succ_self _
    rwa [q96 _ _ _ _ _ hq, q96 _ _ _ _ _ hq] at h
  cases t <;> cases u <;> first
  | rfl
  | exact False.elim ((by decide : (0 : Fin 4) ≠ 1) hs)
  | exact False.elim ((by decide : (1 : Fin 4) ≠ 0) hs)
  | exact False.elim ((by decide : (2 : Fin 4) ≠ 0) (htail ht.1))
  | exact False.elim ((by decide : (0 : Fin 4) ≠ 2) (htail hu.1))

theorem q103 (n d : ℕ) : Function.Injective (@q88 n d) := by
  rintro (a | ⟨t, k, v⟩) (b | ⟨u, j, w⟩) h
  · exact congrArg Sum.inl (Subsingleton.elim a b)
  · have h' : q47 n = q24 u j w.val.val := congrArg Subtype.val h
    exact ((q48 a.property).2 ⟨j.rev, h'.symm ▸ (q56 u j w.val w.property).2⟩).elim
  · have h' : q24 t k v.val.val = q47 n := congrArg Subtype.val h
    exact ((q48 b.property).2 ⟨k.rev, h' ▸ (q56 t k v.val v.property).2⟩).elim
  · have h' : q24 t k v.val.val = q24 u j w.val.val := congrArg Subtype.val h
    have hj : k.rev = j.rev := q143 ((q56 t k v.val v.property).2)
      (h'.symm ▸ (q56 u j w.val w.property).2)
    have hkj : k = j := by simpa only [Fin.rev_rev] using congrArg Fin.rev hj
    subst j
    have htu := q144 t u k h' v.property w.property
    subst u
    have hvw : t.prefixWord v.val.val = t.prefixWord w.val.val := by
      have h := congrArg (fun x => q6 x k.rev.isLt.le) h'
      simpa only [q24, q123] using h
    have heq : v = w := Subtype.ext (Subtype.ext (q121 t hvw))
    subst w
    rfl

theorem q98 (n d : ℕ) : Function.Surjective (@q88 n d) := by
  classical
  rintro ⟨w, hw⟩
  by_cases h : ∃ q : Fin n, q5 (fun i => (pos w i).1) q.val ∨ q5 (fun i => (pos w i).2) q.val
  · obtain ⟨p, ⟨hr, hl⟩, _⟩ := q34 h
    obtain ⟨k, rfl⟩ : ∃ k : Fin n, k.rev = p := ⟨p.rev, Fin.rev_rev p⟩
    let v := q6 w k.rev.isLt.le
    rcases hr with hr | hr
    · obtain ⟨hedge, hb, hd, he⟩ := q115 hw k.rev hr hl
      have hd' : d = 0 := by exact_mod_cast hd
      have hv := (q15 v _).mpr (q133 hw k.rev hl hedge hb he)
      have hv' : q11 (q8 v) (k.val : ℤ) := by simpa only [Pre, Fin.rev_rev] using hv
      refine ⟨.inr ⟨.east, k, ⟨⟨q8 v, hv'⟩, hd'⟩⟩, Subtype.ext ?_⟩
      change q86 k.rev (q8 (q8 v)) 0 1 = w
      rw [q18]
      exact q54 w k.rev hb he
    · obtain ⟨hedge, hb, _, he | ⟨hne, he⟩⟩ := q112 hw.1 k.rev hr hl
      · have hv := q80 hw k.rev hl hedge hb he
        have hv' : q11 v ((d + k.val : ℕ) : ℤ) := by
          change q11 v ((d : ℤ) + (Pre k.rev : ℤ) * 1) at hv
          simpa only [Pre, Fin.rev_rev, mul_one, Nat.cast_add] using hv
        exact ⟨.inr ⟨.northEast, k, ⟨⟨v, hv'⟩, trivial⟩⟩,
          Subtype.ext (q54 w k.rev hb he)⟩
      · have len := q29 k.rev
        simp only [Pre, Fin.rev_rev] at len
        have hk : 1 ≤ k.val := by omega
        have hv := q80 hw k.rev hl hedge hb he
        change q11 v ((d : ℤ) + (Pre k.rev : ℤ) * (-1)) at hv
        have hv' : q11 v ((d : ℤ) - k.val) := by
          simpa only [Pre, Fin.rev_rev, mul_neg_one, ← sub_eq_add_neg] using hv
        have hnonneg := q81 hv'
        have hkd : k.val ≤ d := by omega
        rw [← Int.ofNat_sub hkd] at hv'
        exact ⟨.inr ⟨.northWest, k, ⟨⟨v, hv'⟩, hk, hkd⟩⟩,
          Subtype.ext (q54 w k.rev hb he)⟩
  · have hno : ∀ q : Fin n, ¬ q5 (fun i => (pos w i).1) q.val ∧
        ¬ q5 (fun i => (pos w i).2) q.val := fun q =>
      ⟨fun hx => h ⟨q, Or.inl hx⟩, fun hy => h ⟨q, Or.inr hy⟩⟩
    obtain ⟨hwest, hd⟩ := q52.mp ⟨hw, hno⟩
    have hd' : d = n := by exact_mod_cast hd
    exact ⟨.inl ⟨(), hd'⟩, Subtype.ext (funext fun q => (hwest q).symm)⟩

/-- The all-length disjoint finite equivalence, in the constructor direction. -/
noncomputable def q118 (n d : ℕ) : q75 n d ≃ q72 n d :=
  Equiv.ofBijective q88 ⟨q103 n d, q98 n d⟩

private theorem q146 (w : Fin n → Fin 4) {a b : ℕ} (hab : a ≤ b) (hbn : b ≤ n) :
    (pos w a).1 - (pos w b).1 ≤ ((b : ℤ) - a) := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    simp [ha]
  | succ b ih =>
    by_cases ha : a = b + 1
    · simp [ha]
    · have hb : b < n := by omega
      have hprev := ih (by omega) hb.le
      rw [q20 w _ hb]
      generalize w ⟨b, hb⟩ = q
      fin_cases q <;> simp <;> omega

/-- No walks have gaps outside the integer triangle. -/
theorem q108 (n : ℕ) (g : ℤ) (h : g < 0 ∨ (n : ℤ) < g) : C n g = 0 := by
  classical
  unfold C
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro w hw
  have ht := (Finset.mem_filter.mp hw).2
  have hnonneg := q81 ht
  obtain ⟨a, ha, hgap, _⟩ := ht.2.2
  have hle := q146 w ha le_rfl
  omega

/-- The existing walk count with a natural-valued gap index. -/
noncomputable def CN (n d : ℕ) : ℕ := C n (d : ℤ)

theorem q91 (n d : ℕ) (h : n < d) : CN n d = 0 :=
  q108 n d (Or.inr (by exact_mod_cast h))

theorem q64 (n : ℕ) : count n = (CN n 0 : ℤ) := q117 n

open Finset

open scoped Classical

private theorem q89 (n d : ℕ) : Nat.card (q72 n d) = CN n d := by
  have h := Fintype.card_subtype (fun w : Fin n → Fin 4 => q11 w (d : ℤ))
  rwa [← Nat.card_eq_fintype_card] at h

private theorem q134 (P : Prop) (α : Type) [Fintype α] :
    Nat.card (q109 P α) = if P then Nat.card α else 0 := by
  simp only [Nat.card_eq_fintype_card]
  rw [Fintype.card_subtype]
  by_cases h : P <;> simp [h]

private theorem RunKind.sum_nat (f : RunKind → ℕ) :
    ∑ t, f t = f .east + f .northWest + f .northEast := by
  have h : (univ : Finset RunKind) = {.east, .northWest, .northEast} := rfl
  rw [h]
  simp [add_comm, add_left_comm]

/-- The all-length count recurrence for the actual walk count. The west guard
prevents a negative integer prefix gap from being counted as natural gap zero. -/
theorem q82 (n d : ℕ) :
    CN n d = (if d = n then 1 else 0)
      + (if d = 0 then ∑ k ∈ range n, CN (n - 1 - k) k else 0)
      + (∑ k ∈ range n, if 1 ≤ k ∧ k ≤ d then CN (n - 1 - k) (d - k) else 0)
      + ∑ k ∈ range n, CN (n - 1 - k) (d + k) := by
  rw [← q89 n d, ← Nat.card_congr (q118 n d)]
  simp only [q75, Nat.card_sum, Nat.card_sigma, q134,
    q89, Nat.card_unique (α := Unit), RunKind.sum_nat, RunKind.guard, RunKind.gap, if_true,
    Pre, Fin.val_rev]
  rw [Fin.sum_univ_eq_sum_range (fun k => if d = 0 then CN (n - (k + 1)) k else 0),
    Fin.sum_univ_eq_sum_range (fun k => if 1 ≤ k ∧ k ≤ d then CN (n - (k + 1)) (d - k) else 0),
    Fin.sum_univ_eq_sum_range (fun k => CN (n - (k + 1)) (d + k))]
  by_cases hd : d = 0 <;> simp [hd, Nat.sub_sub, Nat.add_comm 1, add_assoc]

end OMA.S_oeis_a191625.WalkDecomposition

namespace q3

open Finset
open PowerSeries (coeff)

abbrev S := PowerSeries ℚ
noncomputable abbrev t : S := PowerSeries.X

/-- The two explicit inputs about walk counts. No count is defined by the recurrence. -/
def Supported (C : ℕ → ℕ → ℕ) : Prop := ∀ n d, n < d → C n d = 0

def Decomp (C : ℕ → ℕ → ℕ) : Prop := ∀ n d, d ≤ n →
  C n d = (if d = n then 1 else 0)
    + (if d = 0 then ∑ k ∈ range n, C (n - 1 - k) k else 0)
    + (∑ k ∈ range n, if 1 ≤ k ∧ k ≤ d then C (n - 1 - k) (d - k) else 0)
    + ∑ k ∈ range n, C (n - 1 - k) (d + k)

noncomputable def q16 (C : ℕ → ℕ → ℕ) (n d : ℕ) : S :=
  PowerSeries.C (C n d : ℚ)

noncomputable def row (C : ℕ → ℕ → ℕ) (s : S) (n : ℕ) : S :=
  ∑ d ∈ range (n + 1), q16 C n d * s ^ d

noncomputable def q23 (C : ℕ → ℕ → ℕ) (s : S) (N : ℕ) : S :=
  ∑ n ∈ range (N + 1), t ^ n * row C s n

noncomputable def T (C : ℕ → ℕ → ℕ) (s : S) : S :=
  PowerSeries.mk fun N => coeff N (q23 C s N)

/-- Agreement of coefficients through degree `N`, inclusive. -/
def q7 (N : ℕ) (p q : S) : Prop := ∀ j ≤ N, coeff j p = coeff j q

namespace q7

variable {N : ℕ} {p q r u v : S}

theorem refl (p : S) : q7 N p p := fun _ _ => rfl

theorem symm (h : q7 N p q) : q7 N q p := fun j hj => (h j hj).symm

theorem trans (h₁ : q7 N p q) (h₂ : q7 N q r) : q7 N p r :=
  fun j hj => (h₁ j hj).trans (h₂ j hj)

theorem add (h₁ : q7 N p q) (h₂ : q7 N u v) : q7 N (p + u) (q + v) := by
  intro j hj
  simp only [map_add, h₁ j hj, h₂ j hj]

theorem sub (h₁ : q7 N p q) (h₂ : q7 N u v) : q7 N (p - u) (q - v) := by
  intro j hj
  simp only [map_sub, h₁ j hj, h₂ j hj]

theorem mul (h₁ : q7 N p q) (h₂ : q7 N u v) : q7 N (p * u) (q * v) := by
  intro j hj
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  apply sum_congr rfl
  rintro ⟨a, b⟩ hab
  have hab' := mem_antidiagonal.mp hab
  change coeff a p * coeff b u = coeff a q * coeff b v
  rw [h₁ a (by omega), h₂ b (by omega)]

theorem mul_left (r : S) (h : q7 N p q) : q7 N (r * p) (r * q) :=
  (refl r).mul h

theorem sum {ι : Type*} {I : Finset ι} {f g : ι → S}
    (h : ∀ i ∈ I, q7 N (f i) (g i)) : q7 N (∑ i ∈ I, f i) (∑ i ∈ I, g i) := by
  intro j hj
  simp only [map_sum]
  exact sum_congr rfl fun i hi => h i hi j hj

theorem vanish_pow (a : S) {n : ℕ} (hn : N < n) : q7 N (t ^ n * a) 0 := by
  intro j hj
  rw [PowerSeries.coeff_X_pow_mul', if_neg (by omega), map_zero]

end q7

/-- Enlarge a finite cutoff when every term in the added tail has degree above `N`. -/
theorem q28 {N a b : ℕ} (hab : a ≤ b) (f : ℕ → S)
    (h : ∀ i, a ≤ i → i < b → q7 N (f i) 0) :
    q7 N (∑ i ∈ range a, f i) (∑ i ∈ range b, f i) := by
  intro j hj
  simp only [map_sum]
  apply sum_subset (range_mono hab)
  intro i hi hni
  simpa only [map_zero] using h i (by simpa using hni) (mem_range.mp hi) j hj

theorem q39 (C : ℕ → ℕ → ℕ) (s : S) (N : ℕ) : q7 N (T C s) (q23 C s N) := by
  intro j hj
  rw [T, PowerSeries.coeff_mk]
  exact q28 (Nat.succ_le_succ hj) _
    (fun n hn _ => q7.vanish_pow (row C s n) (by omega)) j le_rfl

end q3

namespace q3
open Finset

theorem q110 {R : Type*} [CommSemiring R]
    (a : ℕ → R) (s : R) (m k n : ℕ)
    (ha : ∀ g, m < g → a g = 0) (hn : m + k + 1 = n) :
    (∑ d ∈ range (n+1), a (d+k) * s^d) =
      ∑ g ∈ range (m+1), if k ≤ g then a g * s^(g-k) else 0 := by
  apply sum_bij_ne_zero (fun d _ _ => d+k)
  · intro d hd hz
    simp only [mem_range]
    by_contra hh
    have hzero := ha (d+k) (by omega)
    simp [hzero] at hz
  · intro d hd hz e he hez h
    omega
  · intro g hg hz
    have hkg : k ≤ g := by
      by_contra hh
      simp [hh] at hz
    refine ⟨g-k, ?_, ?_, by omega⟩
    · simp only [mem_range] at hg ⊢
      omega
    · simpa [Nat.sub_add_cancel hkg, hkg] using hz
  · intro d hd hz
    simp

theorem q113 {R : Type*} [CommSemiring R]
    (a : ℕ → R) (s : R) (m k n : ℕ)
    (ha : ∀ g, m < g → a g = 0) (hn : m + k + 1 = n) :
    (∑ d ∈ range (n+1), if k ≤ d then a (d-k) * s^d else 0) =
      s^k * (∑ g ∈ range (m+1), a g * s^g) := by
  rw [mul_sum]
  apply sum_bij_ne_zero (fun d _ _ => d-k)
  · intro d hd hz
    have hkd : k ≤ d := by
      by_contra hh
      simp [hh] at hz
    simp only [mem_range]
    by_contra hh
    have hzero := ha (d-k) (by omega)
    simp [hzero] at hz
  · intro d hd hz e he hez h
    have hkd : k ≤ d := by
      by_contra hh
      simp [hh] at hz
    have hke : k ≤ e := by
      by_contra hh
      simp [hh] at hez
    omega
  · intro g hg hz
    refine ⟨g+k, ?_, ?_, by omega⟩
    · simp only [mem_range] at hg ⊢
      omega
    · simpa [pow_add, mul_comm, mul_left_comm, mul_assoc] using hz
  · intro d hd hz
    have hkd : k ≤ d := by
      by_contra hh
      simp [hh] at hz
    rw [if_pos hkd, ← Nat.sub_add_cancel hkd, pow_add]
    simp [mul_comm, mul_left_comm]

end q3

open Finset
namespace q3

theorem q120 {R : Type*} [AddCommMonoid R] (N : ℕ) (f : ℕ → ℕ → R) :
    (∑ n ∈ range (N+1), ∑ k ∈ range n, f (n-1-k) k) =
      ∑ m ∈ range (N+1), ∑ k ∈ range (N-m), f m k := by
  have shift : (∑ n ∈ range (N+1), ∑ k ∈ range n, f (n-1-k) k) =
      ∑ n ∈ range N, ∑ k ∈ range (n+1), f (n-k) k := by
    rw [sum_range_succ']
    simp
  rw [shift, sum_range_succ]
  simp only [Nat.sub_self, range_zero, sum_empty, add_zero]
  rw [← sum_range_diag_flip]
  apply sum_congr rfl
  intro n hn
  calc
    (∑ k ∈ range (n+1), f (n-k) k) =
        ∑ k ∈ range (n+1), f (n-k) (n-(n-k)) := by
      apply sum_congr rfl
      intro k hk
      have hk' := mem_range.mp hk
      congr 1; omega
    _ = ∑ k ∈ range (n+1), f k (n-k) := by
      simpa using sum_range_reflect (fun k => f k (n-k)) (n+1)

end q3

namespace q3
open Finset

noncomputable def q32 (C : ℕ → ℕ → ℕ) (m k : ℕ) : S := q16 C m k
noncomputable def q46 (C : ℕ → ℕ → ℕ) (s : S) (m k : ℕ) : S :=
  if 1 ≤ k then s ^ k * row C s m else 0
noncomputable def q74 (C : ℕ → ℕ → ℕ) (s : S) (m k : ℕ) : S :=
  ∑ g ∈ range (m + 1), if k ≤ g then q16 C m g * s ^ (g-k) else 0

theorem q132 (C : ℕ → ℕ → ℕ) (hD : Decomp C) (n d : ℕ) (hd : d ≤ n) :
    q16 C n d = (if d = n then 1 else 0)
      + (if d = 0 then ∑ k ∈ range n, q16 C (n-1-k) k else 0)
      + (∑ k ∈ range n, if 1 ≤ k ∧ k ≤ d then q16 C (n-1-k) (d-k) else 0)
      + ∑ k ∈ range n, q16 C (n-1-k) (d+k) := by
  have h := congrArg (fun x : ℕ => (PowerSeries.C (x : ℚ) : S)) (hD n d hd)
  simpa only [q16, Nat.cast_add, Nat.cast_sum, map_add, map_sum,
    apply_ite, Nat.cast_one, Nat.cast_zero, map_one, map_zero] using h

theorem q124 (C : ℕ → ℕ → ℕ) (hD : Decomp C) (s : S) (n : ℕ) :
    row C s n = s^n
      + (∑ k ∈ range n, q32 C (n-1-k) k)
      + (∑ k ∈ range n, ∑ d ∈ range (n+1),
          (if 1 ≤ k ∧ k ≤ d then q16 C (n-1-k) (d-k) else 0) * s^d)
      + ∑ k ∈ range n, ∑ d ∈ range (n+1), q16 C (n-1-k) (d+k) * s^d := by
  unfold row
  have he : ∀ d ∈ range (n+1), q16 C n d * s^d =
      ((if d = n then 1 else 0)
      + (if d = 0 then ∑ k ∈ range n, q16 C (n-1-k) k else 0)
      + (∑ k ∈ range n, if 1 ≤ k ∧ k ≤ d then q16 C (n-1-k) (d-k) else 0)
      + ∑ k ∈ range n, q16 C (n-1-k) (d+k)) * s^d := by
    intro d hd
    rw [q132 C hD n d (by have := mem_range.mp hd; omega)]
  rw [sum_congr rfl he]
  simp_rw [add_mul, sum_add_distrib]
  congr 1
  · congr 1
    · congr 1
      · simp
      · simp [q32]
    · simp_rw [sum_mul]
      exact sum_comm
  · simp_rw [sum_mul]
    exact sum_comm

theorem q128 (C : ℕ → ℕ → ℕ) (hS : Supported C) (hD : Decomp C)
    (s : S) (n : ℕ) :
    row C s n = s^n + (∑ k ∈ range n, q32 C (n-1-k) k)
      + (∑ k ∈ range n, q46 C s (n-1-k) k)
      + ∑ k ∈ range n, q74 C s (n-1-k) k := by
  rw [q124 C hD s n]
  have hs (m g : ℕ) (hg : m < g) : q16 C m g = 0 := by
    simp [q16, hS m g hg]
  congr 1
  · congr 1
    apply sum_congr rfl
    intro k hk
    have hkn : k < n := mem_range.mp hk
    by_cases hk1 : 1 ≤ k
    · simp only [q46, hk1, true_and]
      simp_rw [ite_mul, zero_mul]
      exact q113 (q16 C (n-1-k)) s (n-1-k) k n
        (hs (n-1-k)) (by omega)
    · simp [q46, hk1]
  · apply sum_congr rfl
    intro k hk
    exact q110 (q16 C (n-1-k)) s (n-1-k) k n
      (hs (n-1-k)) (by have := mem_range.mp hk; omega)

end q3

namespace q3
open Finset

/-- Rectangular sum indexed by prefix length and run length. Terms above the
    desired total length vanish through degree `N`. -/
noncomputable def q57 (N : ℕ) (f : ℕ → ℕ → S) : S :=
  ∑ m ∈ range (N + 1), ∑ k ∈ range (N + 1), t ^ (m + 1 + k) * f m k

theorem q116 (N : ℕ) (s : S) :
    q7 N ((1 - t * s) * ∑ n ∈ range (N + 1), (t * s) ^ n) 1 := by
  rw [mul_neg_geom_sum]
  exact (q7.refl 1).sub (by simpa only [mul_pow] using
    (q7.vanish_pow (N := N) (s ^ (N + 1)) (n := N + 1) (by omega))) |>.trans (by simp [q7.refl])

theorem q135 (C : ℕ → ℕ → ℕ) (hS : Supported C) (N : ℕ) :
    q7 N (q57 N (q16 C)) (t * q23 C t N) := by
  unfold q57 q23 row
  simp only [mul_sum]
  apply q7.sum
  intro m hm
  have hmr : m + 1 ≤ N + 1 := Nat.succ_le_succ (Nat.le_of_lt_succ (mem_range.mp hm))
  refine (q28 hmr (fun k => t ^ (m + 1 + k) * q16 C m k)
    (fun k hk _ => ?_)).symm.trans ?_
  · simp only [q16, hS m k (by omega), Nat.cast_zero, map_zero, mul_zero]
    exact q7.refl 0
  · apply q7.sum
    intro k _
    rw [pow_add, pow_succ t m]
    ring_nf
    exact q7.refl _

theorem q140 (C : ℕ → ℕ → ℕ) (s : S) (N : ℕ) :
    q7 N ((1 - t * s) * q57 N (fun m k => if 1 ≤ k then s ^ k * row C s m else 0))
      (t ^ 2 * s * q23 C s N) := by
  let x := t * s
  have hsum : ∀ m, (∑ k ∈ range (N + 1), t ^ (m + 1 + k) *
      (if 1 ≤ k then s ^ k * row C s m else 0)) =
      (t ^ m * row C s m) * t * ((∑ k ∈ range (N + 1), x ^ k) - 1) := by
    intro m
    have hone : (∑ k ∈ range (N + 1), if k = 0 then (1 : S) else 0) = 1 := by simp
    rw [← hone, ← sum_sub_distrib, mul_sum]
    apply sum_congr rfl
    intro k _
    rcases k with _ | k
    · simp
    · simp [x, pow_add, mul_pow]
      ring
  have hexact :
    (1 - t * s) * q57 N (fun m k => if 1 ≤ k then s ^ k * row C s m else 0) =
      x * (t * q23 C s N) - x ^ (N + 1) * (t * q23 C s N) := by
    calc
      _ = ((1 - x) * ((∑ k ∈ range (N + 1), x ^ k) - 1)) * (t * q23 C s N) := by
        simp only [q57, hsum, q23, ← sum_mul]
        ring
      _ = (x - x ^ (N + 1)) * (t * q23 C s N) := by
        congr 1
        rw [mul_sub, mul_neg_geom_sum]
        ring
      _ = _ := sub_mul ..
  rw [hexact]
  have htail : q7 N (x ^ (N + 1) * (t * q23 C s N)) 0 := by
    rw [show x = t * s from rfl, mul_pow, mul_assoc]
    exact q7.vanish_pow _ (by omega)
  have h := (q7.refl (x * (t * q23 C s N))).sub htail
  simpa only [sub_zero, show x * (t * q23 C s N) = t ^ 2 * s * q23 C s N by
    dsimp only [x]; ring] using h

/-- The divided difference is used only as a finite polynomial identity. -/
theorem q142 (C : ℕ → ℕ → ℕ) (s : S) (N : ℕ) :
    q7 N ((s - t) * q57 N (fun m k => ∑ g ∈ range (m + 1),
      if k ≤ g then q16 C m g * s ^ (g-k) else 0))
      (t * (s * q23 C s N - t * q23 C t N)) := by
  suffices heq : (s - t) * q57 N (fun m k => ∑ g ∈ range (m + 1),
      if k ≤ g then q16 C m g * s ^ (g-k) else 0) =
      t * (s * q23 C s N - t * q23 C t N) by
    rw [heq]
    exact q7.refl _
  unfold q57 q23 row
  simp only [mul_sub, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro m hm
  rw [sum_comm]
  apply sum_congr rfl
  intro g hg
  have hgn : g + 1 ≤ N + 1 := by
    simp only [mem_range] at hm hg
    omega
  calc
    _ = ∑ k ∈ range (g + 1), (s - t) *
          (t ^ (m + 1 + k) * (q16 C m g * s ^ (g-k))) := by
      symm
      rw [← sum_subset (range_mono hgn) (f := fun k => (s - t) *
        (t ^ (m + 1 + k) * (if k ≤ g then q16 C m g * s ^ (g-k) else 0)))]
      · apply sum_congr rfl
        intro k hk
        rw [if_pos (Nat.le_of_lt_succ (mem_range.mp hk))]
      · intro k _ hk
        simp only [mem_range] at hk
        simp [show ¬k ≤ g by omega]
    _ = (t ^ (m + 1) * q16 C m g) *
          ((∑ k ∈ range (g + 1), t ^ k * s ^ (g-k)) * (s - t)) := by
      simp only [sum_mul, mul_sum]
      apply sum_congr rfl
      intro k _
      rw [pow_add]
      ring
    _ = _ := by
      rw [show (∑ k ∈ range (g + 1), t ^ k * s ^ (g-k)) * (s - t) =
          s ^ (g + 1) - t ^ (g + 1) from by
        rw [← neg_sub t s, mul_neg]
        rw [show (∑ k ∈ range (g + 1), t ^ k * s ^ (g-k)) * (t - s) =
          t ^ (g + 1) - s ^ (g + 1) from by
            simpa only [Nat.add_sub_cancel] using geom_sum₂_mul t s (g + 1), neg_sub]]
      rw [pow_succ s g, pow_succ t g, pow_succ t m]
      ring

end q3

namespace q3
open Finset
open PowerSeries (coeff)

theorem coeff_T_zero (C : ℕ → ℕ → ℕ) (N : ℕ) :
    coeff N (T C 0) = (C N 0 : ℚ) := by
  rw [q39 C 0 N N le_rfl]
  have hr (m : ℕ) : row C 0 m = q16 C m 0 := by
    simp [row, zero_pow_eq]
  simp_rw [q23, map_sum, hr, PowerSeries.coeff_X_pow_mul']
  simp only [q16, PowerSeries.coeff_C]
  have hh : ∀ x ∈ range (N+1),
      (if x ≤ N then if N-x = 0 then (C x 0 : ℚ) else 0 else 0) =
      if x = N then (C N 0 : ℚ) else 0 := by
    intro x hx
    have := mem_range.mp hx
    split_ifs
    all_goals simp_all
    all_goals omega
  rw [sum_congr rfl hh]
  simp

theorem coeff_T_X (C : ℕ → ℕ → ℕ) (hS : Supported C) (N : ℕ) :
    coeff N (T C t) = ∑ m ∈ range (N+1), (C m (N-m) : ℚ) := by
  rw [q39 C t N N le_rfl]
  simp only [q23, map_sum]
  apply sum_congr rfl
  intro m hm
  rw [PowerSeries.coeff_X_pow_mul', if_pos (by have := mem_range.mp hm; omega)]
  simp only [row, map_sum, q16]
  simp_rw [mul_comm (PowerSeries.C _), PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_C]
  have hh : ∀ x ∈ range (m+1),
      (if x ≤ N-m then if N-m-x = 0 then (C m x : ℚ) else 0 else 0) =
      if x = N-m then (C m (N-m) : ℚ) else 0 := by
    intro x hx
    split_ifs
    all_goals simp_all
    all_goals omega
  rw [sum_congr rfl hh]
  by_cases h : N-m < m+1
  · simp [h]
  · have hz := hS m (N-m) (by omega)
    simp [hz]
end q3

namespace q3
open Finset
open PowerSeries (coeff)

private noncomputable def q25 (N : ℕ) (f : ℕ → ℕ → S) : S :=
  ∑ n ∈ range (N + 1), t ^ n * ∑ k ∈ range n, f (n - 1 - k) k

private theorem q27 (N : ℕ) (f : ℕ → ℕ → S) :
    q7 N (q25 N f) (q57 N f) := by
  have he : q25 N f =
      ∑ n ∈ range (N + 1), ∑ k ∈ range n, t ^ ((n - 1 - k) + 1 + k) * f (n - 1 - k) k := by
    simp only [q25, mul_sum]
    apply sum_congr rfl
    intro n _
    apply sum_congr rfl
    intro k hk
    rw [show (n - 1 - k) + 1 + k = n by have := mem_range.mp hk; omega]
  rw [he, q120 N (fun m k => t ^ (m + 1 + k) * f m k)]
  unfold q57
  apply q7.sum
  intro m _
  apply q28 (by omega)
  intro k hk _
  exact q7.vanish_pow _ (by omega)

private theorem q138 (C : ℕ → ℕ → ℕ) (hS : Supported C) (hD : Decomp C)
    (s : S) (N : ℕ) :
    q23 C s N = (∑ n ∈ range (N + 1), (t * s) ^ n) + q25 N (q32 C)
      + q25 N (q46 C s) + q25 N (q74 C s) := by
  simp only [q23, q25, q128 C hS hD, mul_add, sum_add_distrib, mul_pow]

noncomputable def K (s : S) : S := (1 - t * s) * (s - t) - t * s * (1 - t^2)

/-- The denominator-cleared kernel identity, valid even at `s = t`. -/
theorem kernel_of_decomp (C : ℕ → ℕ → ℕ) (hS : Supported C) (hD : Decomp C) (s : S) :
    K s * T C s = s - t + t * (1 - t * s) * (s - 2 * t) * T C t := by
  ext N
  have hp := q39 C s N
  have hpt := q39 C t N
  have hH := q116 N s
  have hJ := (q27 N (q32 C)).trans (q135 C hS N)
  have hW := ((q27 N (q46 C s)).mul_left (1 - t * s)).trans
    (q140 C s N)
  have hE := ((q27 N (q74 C s)).mul_left (s - t)).trans
    (q142 C s N)
  have hL : q7 N (K s * T C s) (K s * q23 C s N) := hp.mul_left _
  have hR : q7 N (s - t + t * (1 - t * s) * (s - 2 * t) * T C t)
      (s - t + t * (1 - t * s) * (s - 2 * t) * q23 C t N) :=
    (q7.refl _).add (hpt.mul_left _)
  have h : q7 N
      ((s - t) * ((1 - t * s) * (∑ n ∈ range (N + 1), (t * s) ^ n)
        + (1 - t * s) * q25 N (q32 C)
        + (1 - t * s) * q25 N (q46 C s))
        + (1 - t * s) * ((s - t) * q25 N (q74 C s))
        - t * s * (1 - t^2) * q23 C s N)
      ((s - t) * (1 + (1 - t * s) * (t * q23 C t N) + t^2 * s * q23 C s N)
        + (1 - t * s) * (t * (s * q23 C s N - t * q23 C t N))
        - t * s * (1 - t^2) * q23 C s N) :=
    (((hH.add (hJ.mul_left _)).add hW).mul_left _ |>.add (hE.mul_left _)).sub (q7.refl _)
  have hmid : q7 N (K s * q23 C s N)
      (s - t + t * (1 - t * s) * (s - 2 * t) * q23 C t N) := by
    convert h using 1
    · unfold K
      rw [q138 C hS hD s N]
      ring
    · ring
  exact (hL.trans (hmid.trans hR.symm)) N le_rfl


end q3

namespace q79
open PowerSeries Finset
noncomputable section

private abbrev S := PowerSeries ℚ
private abbrev t : S := X
private def b : S := 1 - t - t^2

-- The successor coefficient of U = t*(1 + U*(U+b)) needs only earlier ones.
private def u : ℕ → ℚ
  | 0 => 0
  | n+1 => coeff n (1 : S) + ∑ p ∈ antidiagonal n,
      if _h : p.1 ≤ n ∧ p.2 ≤ n then u p.1 * (u p.2 + coeff p.2 b) else 0
termination_by n => n
decreasing_by all_goals omega

private def U : S := mk u

private theorem q137 : U = t * (1 + U * (U + b)) := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => simp only [U, coeff_mk, u, coeff_zero_X_mul, t]
  | succ n =>
    rw [coeff_succ_X_mul, map_add, coeff_mul]
    simp only [U, coeff_mk, map_add]
    rw [u]
    congr 1
    apply Finset.sum_congr rfl
    intro p hp
    have h := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    rw [dif_pos (show p.1 ≤ n ∧ p.2 ≤ n by omega)]

theorem exists_small_root : ∃ V : PowerSeries ℚ, constantCoeff V = 0 ∧
    X * V^2 - (1 - X + X^2 + X^3) * V + X = 0 := by
  refine ⟨U, ?_, ?_⟩
  · rw [← coeff_zero_eq_constantCoeff, U, coeff_mk, u]
  · have h := q137
    unfold b at h
    change t * U^2 - (1-t+t^2+t^3)*U+t=0
    linear_combination -h

end
end q79

namespace q67
open PowerSeries
noncomputable section
abbrev S := PowerSeries ℚ
abbrev t : S := X

def K (s : S) := (1-t*s)*(s-t)-t*s*(1-t^2)

def KernelEquation (T : S → S) : Prop :=
  ∀ s, K s * T s = s-t + t*(1-t*s)*(s-2*t)*T t

/-- Select the normalized radical and give the denominator-cleared corner series.
Only the kernel equation is assumed; the zero-constant root is constructed in SmallRoot. -/
theorem q60 (T : S → S) (h : KernelEquation T) :
    ∃ z : S, constantCoeff z = 1 ∧ z^2 = (1-t^4)*(1-2*t-t^2) ∧
      t*(1-2*t-2*t^2+2*t^3)*T 0 = t^4-2*t^3+3*t-1+(1-t)*z := by
  obtain ⟨u, hu0, hq⟩ := q79.exists_small_root
  change t*u^2-(1-t+t^2+t^3)*u+t = 0 at hq
  have ht : t ≠ 0 := X_ne_zero
  have hF : T 0 = 1 + 2*t*T t := by
    apply mul_left_cancel₀ ht
    have h0 := h 0
    unfold K at h0
    linear_combination -h0
  have hKu : K u = 0 := by unfold K; linear_combination -hq
  have hu := h u
  rw [hKu, zero_mul] at hu
  let L := (1-t*u)*(u-2*t)
  have hL : L*(T 0-1) = 2*(t-u) := by
    rw [hF]; dsimp [L]; linear_combination -2*hu
  have hnL : L ≠ 0 := by
    have hfac : L = t*((1+t-t^2)*u-1) := by dsimp [L]; linear_combination -hq
    rw [hfac]
    apply mul_ne_zero ht
    intro he
    have hc := congrArg (constantCoeff (R := ℚ)) he
    simp [hu0] at hc
  let z := 1-t+t^2+t^3-2*t*u
  refine ⟨z, ?_, ?_, ?_⟩
  · simp [z, t]
  · dsimp [z]; linear_combination 4*t*hq
  · let D := t*(1-2*t-2*t^2+2*t^3)
    let Y := t^4-2*t^3+3*t-1+(1-t)*z
    change D*T 0 = Y
    have cert : L*(Y-D) = 2*D*(t-u) := by
      dsimp [L,Y,D,z]; linear_combination 2*t*(2*t^2-t*u-2*t+u-1)*hq
    apply mul_left_cancel₀ hnL
    linear_combination D*hL - cert

end
end q67

namespace q13

noncomputable section
open PowerSeries

abbrev S := PowerSeries ℚ
abbrev t : S := PowerSeries.X

def A : S := 1 - 4*t + t^2 + 8*t^3 - 3*t^4 + 2*t^5 - t^6 - 8*t^7 + 2*t^8 + 2*t^9
def B : S := 1 - 4*t - 3*t^2 + 18*t^3 - 3*t^4 - 6*t^5 + 7*t^6 + 2*t^8
def R : S := 1 - 7*t^2 + 6*t^3 + 5*t^4 - 14*t^5 - 5*t^6 + 2*t^8

/-- The ten coefficients, in descending sequence-index order. -/
def recurrence {K : Type*} [CommRing K] (a : ℕ → K) (n : ℕ) : Prop :=
  ((n : K) + 1) * a n - 4*(n : K) * a (n-1) + ((n : K)-5) * a (n-2)
    + (8*(n : K)-6) * a (n-3) + (9-3*(n : K)) * a (n-4)
    + (2*(n : K)-16) * a (n-5) + (13-(n : K)) * a (n-6)
    + (56-8*(n : K)) * a (n-7) + (2*(n : K)-14) * a (n-8)
    + (2*(n : K)-18) * a (n-9) = 0

private def q125 (F : S) := t * derivative ℚ F

private lemma q139 (n : ℕ) (F : S) : coeff n (q125 F) = n * coeff n F := by
  cases n with
  | zero => simp [q125, t]
  | succ m => simp [q125, t, coeff_succ_X_mul, coeff_derivative, mul_comm]

private lemma q127 (n c : ℕ) (G : S) :
    coeff n ((c : S) * G) = c * coeff n G := by
  simp only [← nsmul_eq_mul, map_nsmul]

private lemma q129 (n c : ℕ) [c.AtLeastTwo] (G : S) :
    coeff n (ofNat(c) * G) = ofNat(c) * coeff n G := by
  simpa only [Nat.cast_ofNat] using q127 n (ofNat(c) : ℕ) G

private lemma q136 (n : ℕ) (G : S) (h : 1 ≤ n) :
    coeff n (t * G) = coeff (n-1) G := by
  simpa [h] using (coeff_X_pow_mul' G 1 n)

/-- Coefficient extraction at every `n ≥ 9`, not just at finitely many test indices. -/
theorem q53 (F : S) (h : A * (t * derivative ℚ F) + B * F = R)
    (n : ℕ) (hn : 9 ≤ n) : recurrence (fun i => coeff i F) n := by
  change A * q125 F + B * F = R at h
  have e := congrArg (coeff n) h
  simp (disch := omega) only [A, B, R, add_mul, sub_mul, one_mul, mul_assoc,
    map_add, map_sub, q129, coeff_X_pow_mul', q136, if_pos,
    coeff_X_pow, coeff_one, if_neg, q139, Nat.cast_sub] at e
  unfold recurrence
  linear_combination e

/-- Integer transport needs only pointwise equality after casting to `ℚ`. -/
theorem integer_recurrence (F : S) (a : ℕ → ℤ) (ha : ∀ i, coeff i F = (a i : ℚ))
    (h : A * (t * derivative ℚ F) + B * F = R) (n : ℕ) (hn : 9 ≤ n) :
    recurrence a n := by
  have e := q53 F h n hn
  unfold recurrence at e ⊢
  simp only [ha] at e
  exact_mod_cast e

end
end q13

namespace q13
noncomputable section
open PowerSeries

/-- The two denominator-cleared radical identities imply the differential equation.
No inverse of the denominator or choice of square-root branch is needed. -/
theorem q87 (F z : S) (hz : z^2 = (1-t^4)*(1-2*t-t^2))
    (hF : t*(1-2*t-2*t^2+2*t^3)*F = t^4-2*t^3+3*t-1+(1-t)*z) :
    A * (t * derivative ℚ F) + B * F = R := by
  have hz' := congrArg (derivative ℚ) hz
  have hF' := congrArg (derivative ℚ) hF
  have dt : derivative ℚ t = 1 := derivative_X
  have d2 : derivative ℚ (2 : S) = 0 := (derivative ℚ).map_natCast 2
  have d3 : derivative ℚ (3 : S) = 0 := (derivative ℚ).map_natCast 3
  simp only [derivative_pow, Derivation.leibniz, smul_eq_mul, map_sub, map_add,
    derivative_one, d2, d3, dt] at hz' hF'
  let Δ := (1-t^4)*(1-2*t-t^2)
  have hrad : 2*Δ*derivative ℚ z = (-2-2*t-4*t^3+10*t^4+6*t^5)*z := by
    change 2*((1-t^4)*(1-2*t-t^2))*_ = _
    rw [← hz]
    linear_combination z*hz'
  dsimp [Δ] at hrad
  unfold A B R
  have two_ne : (2 : S) ≠ 0 := by
    intro e
    have h := congrArg (constantCoeff (R := ℚ)) e
    rw [show (2:S) = 1+1 by ring, map_add, map_one, map_zero] at h
    norm_num at h
  apply mul_left_cancel₀ two_ne
  linear_combination 2*((1-t^4)*(1-2*t-t^2))*hF' +
    2*(2-2*t^2-8*t^4-4*t^5)*hF + (1-t)*hrad

end
end q13

namespace q13
open PowerSeries
open q67 (KernelEquation q60)
noncomputable section

/-- All the algebra between the kernel and the differential equation, with no walk premises. -/
theorem q40 (T : S → S) (hk : KernelEquation T) :
    A * (t * derivative ℚ (T 0)) + B * T 0 = R := by
  obtain ⟨z, _, hz, hF⟩ := q60 T hk
  exact q87 (T 0) z hz hF

/-- Rational coefficients of the corner specialization; no integrality assumption. -/
theorem recurrence_of_kernel (T : S → S) (hk : KernelEquation T) (n : ℕ) (hn : 9 ≤ n) :
    recurrence (fun i => coeff i (T 0)) n :=
  q53 (T 0) (q40 T hk) n hn

/-- Transfer to any integer sequence identified coefficientwise with the corner specialization. -/
theorem integer_recurrence_of_kernel (T : S → S) (hk : KernelEquation T)
    (a : ℕ → ℤ) (ha : ∀ i, coeff i (T 0) = (a i : ℚ)) (n : ℕ) (hn : 9 ≤ n) :
    recurrence a n :=
  integer_recurrence (T 0) a ha (q40 T hk) n hn

end
end q13

open OMA.S_oeis_a191625 (count)
open OMA.S_oeis_a191625.WalkDecomposition (CN q91 q82 q64)

theorem OMA.solution : type_of% @OMA.S_oeis_a191625.main := by
  intro n hn
  let T := q3.T CN
  have hS : q3.Supported CN := q91
  have hD : q3.Decomp CN := fun m d _ => q82 m d
  have hk : q67.KernelEquation T := fun s =>
    q3.kernel_of_decomp CN hS hD s
  have ha (i : ℕ) : PowerSeries.coeff i (T 0) = (count i : ℚ) := by
    rw [q3.coeff_T_zero, q64]
    simp
  have h := q13.integer_recurrence_of_kernel T hk count ha n hn
  unfold q13.recurrence at h
  linear_combination h
