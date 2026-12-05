import OMAStatements.S_oeis_a224295

/-!
The shape-Wilf and direct-sum arguments follow Burstein, Han, Kitaev and
Zhang, *On (shape-)Wilf-equivalence of certain sets of (partially ordered)
patterns*, Section 4. In the Ferrers-board argument, deleting the last row
leaves a smaller board. Reflection identifies the permitted choices when
reinserting the last mark. The direct-sum argument groups permutations by
their uncolored marks and compresses the remaining marked rows and columns
to a common Ferrers board for each fiber.
-/
namespace A224295

open Equiv

/-- A permutation represents one marked column in each row. The largest row index is the top row. -/
def q10 {n : ℕ} (c : Fin (n + 1)) (p : Perm (Fin n)) : Perm (Fin (n + 1)) :=
  (finSuccEquiv' (Fin.last n)).trans ((Equiv.optionCongr p).trans (finSuccEquiv' c).symm)

@[simp] theorem q28 {n : ℕ} (c : Fin (n + 1)) (p : Perm (Fin n)) :
    q10 c p (Fin.last n) = c := by simp [q10]

@[simp] theorem q6 {n : ℕ} (c : Fin (n + 1)) (p : Perm (Fin n)) (r : Fin n) :
    q10 c p r.castSucc = c.succAbove (p r) := by
  simp [q10, finSuccEquiv'_last_apply_castSucc]

private def q48 {n : ℕ} (p : Perm (Fin (n + 1))) : Perm (Fin n) :=
  (finSuccAboveEquiv (Fin.last n)).trans
    ((p.subtypeEquiv (p := fun x => x ≠ Fin.last n) (q := fun x => x ≠ p (Fin.last n))
      (fun _ => p.injective.ne_iff.symm)).trans (finSuccAboveEquiv (p (Fin.last n))).symm)

@[simp] theorem insert_removeTop {n : ℕ} (p : Perm (Fin (n + 1))) :
    q10 (p (Fin.last n)) (q48 p) = p := by
  ext r
  refine Fin.lastCases ?_ (fun i => ?_) r
  · simp
  · rw [q6]
    have hi := (finSuccAboveEquiv (p (Fin.last n))).apply_symm_apply
      ⟨p i.castSucc, p.injective.ne (Fin.castSucc_ne_last i)⟩
    have hr : q48 p i =
        (finSuccAboveEquiv (p (Fin.last n))).symm ⟨p i.castSucc, p.injective.ne (Fin.castSucc_ne_last i)⟩ := by
      simp [q48, finSuccAboveEquiv_apply]
    simpa only [hr, finSuccAboveEquiv_apply] using congrArg (fun x => x.val.val) hi

/-- Deleting the top row and the column of its mark gives a unique residual permutation. -/
noncomputable def q19 (n : ℕ) : Fin (n + 1) × Perm (Fin n) ≃ Perm (Fin (n + 1)) :=
  Equiv.ofBijective (fun cp => q10 cp.1 cp.2) <| by
    constructor
    · rintro ⟨c, p⟩ ⟨d, q⟩ h
      have he : c = d := by simpa using DFunLike.congr_fun h (Fin.last n)
      subst d
      congr 1
      ext r
      have heq : c.succAbove (p r) = c.succAbove (q r) := by
        simpa using DFunLike.congr_fun h r.castSucc
      exact congrArg Fin.val (Fin.succAbove_right_injective heq)
    · intro p
      exact ⟨(p (Fin.last n), q48 p), insert_removeTop p⟩

/-- A Ferrers width function is antitone. Its values count columns from the left. -/
def Fits {n : ℕ} (width : Fin n → ℕ) (p : Perm (Fin n)) : Prop :=
  ∀ r, (p r).val < width r

def q8 {n : ℕ} (width : Fin (n + 1) → ℕ) (r : Fin n) : ℕ :=
  width r.castSucc - 1

theorem q9 {n w : ℕ} {c : Fin (n + 1)} (hc : c.val < w)
    (x : Fin n) : (c.succAbove x).val < w ↔ x.val < w - 1 := by
  by_cases h : x.castSucc < c
  · rw [Fin.succAbove_of_castSucc_lt _ _ h]
    have hx : x.val < c.val := h
    change x.val < w ↔ x.val < w - 1
    omega
  · rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt h)]
    change x.val + 1 < w ↔ x.val < w - 1
    omega

theorem q37 {n : ℕ} {width : Fin (n + 1) → ℕ} (hm : Antitone width)
    (c : Fin (n + 1)) (p : Perm (Fin n)) :
    Fits width (q10 c p) ↔
      c.val < width (Fin.last n) ∧ Fits (q8 width) p := by
  constructor
  · intro h
    have hc : c.val < width (Fin.last n) := by simpa using h (Fin.last n)
    refine ⟨hc, fun i => ?_⟩
    have hw : c.val < width i.castSucc := hc.trans_le (hm (Fin.le_last _))
    apply (q9 hw (p i)).mp
    simpa using h i.castSucc
  · rintro ⟨hc, hp⟩ r
    refine Fin.lastCases ?_ (fun i => ?_) r
    · simpa using hc
    · rw [q6, q9 (hc.trans_le (hm (Fin.le_last _))) (p i)]
      exact hp i

/-- The two smaller rows may be ordered either way in the pattern. The two
columns must be to the chosen side of the highest mark and inside its row. -/
def HasPair {n : ℕ} (left : Bool) (width : Fin n → ℕ) (p : Perm (Fin n)) : Prop :=
  ∃ i j k : Fin n, i < k ∧ j < k ∧ i ≠ j ∧
    (p i).val < width k ∧ (p j).val < width k ∧
    (if left then p i < p k ∧ p j < p k else p k < p i ∧ p k < p j)

private theorem q61 {n : ℕ} (left : Bool) (w : ℕ) (hw : w ≤ n + 1)
    (c : Fin (n + 1)) (hc : c.val < w) (p : Perm (Fin n)) :
    (∃ i j : Fin n, i ≠ j ∧ (c.succAbove (p i)).val < w ∧
      (c.succAbove (p j)).val < w ∧
      (if left then c.succAbove (p i) < c ∧ c.succAbove (p j) < c else
        c < c.succAbove (p i) ∧ c < c.succAbove (p j))) ↔
      (if left then 2 ≤ c.val else c.val + 2 < w) := by
  cases left with
  | true =>
    simp only [if_true]
    constructor
    · rintro ⟨i, j, hne, _, _, hi, hj⟩
      have hi' : (p i).val < c.val := (Fin.succAbove_lt_iff_castSucc_lt _ _).mp hi
      have hj' : (p j).val < c.val := (Fin.succAbove_lt_iff_castSucc_lt _ _).mp hj
      have hd : (p i).val ≠ (p j).val := fun h => hne (p.injective (Fin.ext h))
      omega
    · intro h
      have hn : 1 < n := by have := c.isLt; omega
      let x : Fin n := ⟨0, by omega⟩
      let y : Fin n := ⟨1, hn⟩
      have hx : x.castSucc < c := by change 0 < c.val; omega
      have hy : y.castSucc < c := by change 1 < c.val; omega
      refine ⟨p.symm x, p.symm y, ?_, ?_, ?_, ?_, ?_⟩
      · intro he
        have hv := congrArg (fun i => (p i).val) he
        simp [x, y] at hv
      · simp [Fin.succAbove_of_castSucc_lt _ _ hx, x]
        omega
      · simp [Fin.succAbove_of_castSucc_lt _ _ hy, y]
        omega
      · simpa using (Fin.succAbove_lt_iff_castSucc_lt c x).mpr hx
      · simpa using (Fin.succAbove_lt_iff_castSucc_lt c y).mpr hy
  | false =>
    simp only [Bool.false_eq_true, if_false]
    constructor
    · rintro ⟨i, j, hne, hi, hj, hii, hjj⟩
      have hi' := (q9 hc (p i)).mp hi
      have hj' := (q9 hc (p j)).mp hj
      have hli : c.val ≤ (p i).val := (Fin.lt_succAbove_iff_le_castSucc _ _).mp hii
      have hlj : c.val ≤ (p j).val := (Fin.lt_succAbove_iff_le_castSucc _ _).mp hjj
      have hd : (p i).val ≠ (p j).val := fun h => hne (p.injective (Fin.ext h))
      omega
    · intro h
      let x : Fin n := ⟨c.val, by omega⟩
      let y : Fin n := ⟨c.val + 1, by omega⟩
      have hx : c ≤ x.castSucc := by change c.val ≤ c.val; omega
      have hy : c ≤ y.castSucc := by change c.val ≤ c.val + 1; omega
      refine ⟨p.symm x, p.symm y, ?_, ?_, ?_, ?_, ?_⟩
      · intro he
        have hv := congrArg (fun i => (p i).val) he
        simp [x, y] at hv
      · simpa [x] using (q9 hc x).mpr (by change c.val < w - 1; omega)
      · simpa [y] using (q9 hc y).mpr (by change c.val + 1 < w - 1; omega)
      · simpa using (Fin.lt_succAbove_iff_le_castSucc c x).mpr hx
      · simpa using (Fin.lt_succAbove_iff_le_castSucc c y).mpr hy

theorem q44 {n : ℕ} (left : Bool) {width : Fin (n + 1) → ℕ}
    (hm : Antitone width) (hw : width (Fin.last n) ≤ n + 1)
    (c : Fin (n + 1)) (hc : c.val < width (Fin.last n)) (p : Perm (Fin n)) :
    HasPair left width (q10 c p) ↔ HasPair left (q8 width) p ∨
      (if left then 2 ≤ c.val else c.val + 2 < width (Fin.last n)) := by
  have hlower (i j k : Fin n) : (c.succAbove (p i)).val < width k.castSucc ∧
      (c.succAbove (p j)).val < width k.castSucc ∧
      (if left then c.succAbove (p i) < c.succAbove (p k) ∧
          c.succAbove (p j) < c.succAbove (p k)
        else c.succAbove (p k) < c.succAbove (p i) ∧
          c.succAbove (p k) < c.succAbove (p j)) ↔
      (p i).val < q8 width k ∧ (p j).val < q8 width k ∧
      (if left then p i < p k ∧ p j < p k else p k < p i ∧ p k < p j) := by
    have hb : c.val < width k.castSucc := hc.trans_le (hm (Fin.le_last _))
    simp only [q8, q9 hb, (Fin.strictMono_succAbove c).lt_iff_lt]
  constructor
  · rintro ⟨i, j, k, hik, hjk, hij, hpat⟩
    have hi := hik.trans_le (Fin.le_last _)
    have hj := hjk.trans_le (Fin.le_last _)
    obtain ⟨i, rfl⟩ := Fin.eq_castSucc_of_ne_last hi.ne
    obtain ⟨j, rfl⟩ := Fin.eq_castSucc_of_ne_last hj.ne
    have hdiff : i ≠ j := fun h => hij (congrArg Fin.castSucc h)
    rcases Fin.eq_castSucc_or_eq_last k with ⟨k, rfl⟩ | rfl
    · left
      refine ⟨i, j, k, Fin.castSucc_lt_castSucc_iff.mp hik,
        Fin.castSucc_lt_castSucc_iff.mp hjk, hdiff, (hlower _ _ _).mp ?_⟩
      simpa only [q6] using hpat
    · right
      apply (q61 left _ hw c hc p).mp
      exact ⟨i, j, hdiff, by simpa only [q6, q28] using hpat⟩
  · rintro (⟨i, j, k, hik, hjk, hij, hpat⟩ | hnew)
    · refine ⟨i.castSucc, j.castSucc, k.castSucc, Fin.castSucc_lt_castSucc_iff.mpr hik,
        Fin.castSucc_lt_castSucc_iff.mpr hjk, (Fin.strictMono_castSucc.injective.ne hij), ?_⟩
      simpa only [q6] using (hlower _ _ _).mpr hpat
    · obtain ⟨i, j, hij, hpat⟩ := (q61 left _ hw c hc p).mpr hnew
      refine ⟨i.castSucc, j.castSucc, Fin.last n, Fin.castSucc_lt_last i, Fin.castSucc_lt_last j,
        (Fin.strictMono_castSucc.injective.ne hij), ?_⟩
      simpa only [q6, q28] using hpat

def Clean {n : ℕ} (left : Bool) (width : Fin n → ℕ) :=
  {p : Perm (Fin n) // Fits width p ∧ ¬ HasPair left width p}

def q56 (left : Bool) (n w : ℕ) :=
  {c : Fin (n + 1) // c.val < w ∧ ¬ (if left then 2 ≤ c.val else c.val + 2 < w)}

theorem q51 {n : ℕ} (left : Bool) {width : Fin (n + 1) → ℕ}
    (hm : Antitone width) (hw : width (Fin.last n) ≤ n + 1)
    (c : Fin (n + 1)) (p : Perm (Fin n)) :
    (Fits width (q10 c p) ∧ ¬ HasPair left width (q10 c p)) ↔
      (c.val < width (Fin.last n) ∧ ¬ (if left then 2 ≤ c.val else c.val + 2 < width (Fin.last n))) ∧
      (Fits (q8 width) p ∧ ¬ HasPair left (q8 width) p) := by
  rw [q37 hm]
  constructor
  · rintro ⟨⟨hc, hfit⟩, havoids⟩
    rw [q44 left hm hw c hc p, not_or] at havoids
    exact ⟨⟨hc, havoids.2⟩, hfit, havoids.1⟩
  · rintro ⟨⟨hc, hside⟩, hfit, havoid⟩
    rw [q44 left hm hw c hc p, not_or]
    exact ⟨⟨hc, hfit⟩, havoid, hside⟩

noncomputable def q42 {n : ℕ} (left : Bool) {width : Fin (n + 1) → ℕ}
    (hm : Antitone width) (hw : width (Fin.last n) ≤ n + 1) :
    q56 left n (width (Fin.last n)) × Clean left (q8 width) ≃ Clean left width :=
  Equiv.ofBijective
    (fun cp => ⟨q10 cp.1.val cp.2.val,
      (q51 left hm hw _ _).mpr ⟨cp.1.property, cp.2.property⟩⟩) <| by
    constructor
    · intro x y h
      have hp : (x.1.val, x.2.val) = (y.1.val, y.2.val) :=
        (q19 n).injective (congrArg Subtype.val h)
      exact Prod.ext (Subtype.ext (congrArg Prod.fst hp)) (Subtype.ext (congrArg Prod.snd hp))
    · intro z
      obtain ⟨⟨c,p⟩, hp⟩ := (q19 n).surjective z.val
      change q10 c p = z.val at hp
      have hz := (q51 left hm hw c p).mp (by rw [hp]; exact z.property)
      exact ⟨(⟨c,hz.1⟩,⟨p,hz.2⟩), Subtype.ext hp⟩

/-- Reflection swaps the two permitted end intervals, even when only one column fits. -/
def flipTop {n w : ℕ} (hw : w ≤ n + 1) : q56 true n w ≃ q56 false n w where
  toFun c := by
    obtain ⟨c, hc, hop⟩ := c
    simp only [if_true] at hop
    refine ⟨⟨w - 1 - c.val, by omega⟩, ?_, ?_⟩
    · change w - 1 - c.val < w
      omega
    · change ¬ (if false then 2 ≤ w - 1 - c.val else w - 1 - c.val + 2 < w)
      simp only [Bool.false_eq_true, if_false]
      omega
  invFun c := by
    obtain ⟨c, hc, hop⟩ := c
    simp only [Bool.false_eq_true, if_false] at hop
    refine ⟨⟨w - 1 - c.val, by omega⟩, ?_, ?_⟩
    · change w - 1 - c.val < w
      omega
    · change ¬ 2 ≤ w - 1 - c.val
      omega
  left_inv := by
    rintro ⟨c, hc, hp⟩
    apply Subtype.ext
    apply Fin.ext
    change w - 1 - (w - 1 - c.val) = c.val
    omega
  right_inv := by
    rintro ⟨c, hc, hp⟩
    apply Subtype.ext
    apply Fin.ext
    change w - 1 - (w - 1 - c.val) = c.val
    omega

/-- The top-row argument gives an explicit equivalence of the two classes on every Ferrers board. -/
noncomputable def ferrersPairEquiv (n : ℕ) (width : Fin n → ℕ) (hm : Antitone width)
    (hw : ∀ r, width r ≤ n) : Clean true width ≃ Clean false width := by
  induction n with
  | zero =>
    refine Equiv.subtypeEquivRight (fun p => ?_)
    have h (left : Bool) : ¬ HasPair left width p := fun ⟨i, _⟩ => Fin.elim0 i
    simp [h]
  | succ n ih =>
    have hlow : Antitone (q8 width) :=
      fun _ _ hij => Nat.sub_le_sub_right (hm (Fin.castSucc_le_castSucc_iff.mpr hij)) _
    have hbound : ∀ r, q8 width r ≤ n := by
      intro r
      have h := hw r.castSucc
      dsimp [q8]
      omega
    exact (q42 true hm (hw _)).symm.trans
      ((Equiv.prodCongr (flipTop (hw _)) (ih _ hlow hbound)).trans
        (q42 false hm (hw _)))

end A224295

namespace A224295

open Equiv

def HasOne {n : ℕ} (left : Bool) (width : Fin n → ℕ) (p : Perm (Fin n)) : Prop :=
  ∃ i k : Fin n, i < k ∧ (p i).val < width k ∧
    (if left then p i < p k else p k < p i)

private theorem q64 {n : ℕ} (left : Bool) {w : ℕ} (hw : w ≤ n + 1)
    (c : Fin (n + 1)) (hc : c.val < w) (p : Perm (Fin n)) :
    (∃ i : Fin n, (c.succAbove (p i)).val < w ∧
      (if left then c.succAbove (p i) < c else c < c.succAbove (p i))) ↔
     (if left then 1 ≤ c.val else c.val + 1 < w) := by
  cases left with
  | true =>
    simp only [if_true]
    constructor
    · rintro ⟨i, _, hi⟩
      have h : (p i).val < c.val := (Fin.succAbove_lt_iff_castSucc_lt _ _).mp hi
      omega
    · intro h
      have hn : 0 < n := by have := c.isLt; omega
      let x : Fin n := ⟨0, hn⟩
      have hx : x.castSucc < c := by change 0 < c.val; omega
      refine ⟨p.symm x, ?_, ?_⟩
      · simp [Fin.succAbove_of_castSucc_lt _ _ hx, x]
        omega
      · simpa using (Fin.succAbove_lt_iff_castSucc_lt _ _).mpr hx
  | false =>
    simp only [Bool.false_eq_true, if_false]
    constructor
    · rintro ⟨i, hi, hgt⟩
      have hh : c.val < (c.succAbove (p i)).val := hgt
      omega
    · intro h
      let x : Fin n := ⟨c.val, by omega⟩
      have hx : c ≤ x.castSucc := by change c.val ≤ c.val; rfl
      refine ⟨p.symm x, ?_, ?_⟩
      · simpa [Fin.succAbove_of_le_castSucc _ _ hx, x] using h
      · simpa using (Fin.lt_succAbove_iff_le_castSucc _ _).mpr hx

private theorem q50 {n : ℕ} (left : Bool) {width : Fin (n + 1) → ℕ}
    (hm : Antitone width) (hw : width (Fin.last n) ≤ n + 1)
    (c : Fin (n + 1)) (hc : c.val < width (Fin.last n)) (p : Perm (Fin n)) :
    HasOne left width (q10 c p) ↔ HasOne left (q8 width) p ∨
      (if left then 1 ≤ c.val else c.val + 1 < width (Fin.last n)) := by
  have hlower (i k : Fin n) : (c.succAbove (p i)).val < width k.castSucc ∧
      (if left then c.succAbove (p i) < c.succAbove (p k)
        else c.succAbove (p k) < c.succAbove (p i)) ↔
      (p i).val < q8 width k ∧ (if left then p i < p k else p k < p i) := by
    have hb : c.val < width k.castSucc := hc.trans_le (hm (Fin.le_last _))
    simp only [q8, q9 hb, (Fin.strictMono_succAbove c).lt_iff_lt]
  constructor
  · rintro ⟨i, k, hik, hp⟩
    obtain ⟨i, rfl⟩ := Fin.eq_castSucc_of_ne_last (hik.trans_le (Fin.le_last _)).ne
    rcases Fin.eq_castSucc_or_eq_last k with ⟨k, rfl⟩ | rfl
    · left
      exact ⟨i,k,Fin.castSucc_lt_castSucc_iff.mp hik,(hlower _ _).mp
        (by simpa only [q6] using hp)⟩
    · right
      exact (q64 left hw c hc p).mp
        ⟨i, by simpa only [q6, q28] using hp⟩
  · rintro (⟨i, k, hik, hp⟩ | ht)
    · exact ⟨i.castSucc,k.castSucc,Fin.castSucc_lt_castSucc_iff.mpr hik,
        by simpa only [q6] using (hlower _ _).mpr hp⟩
    · obtain ⟨i,hi⟩ := (q64 left hw c hc p).mpr ht
      exact ⟨i.castSucc,Fin.last n,Fin.castSucc_lt_last i,
        by simpa only [q6, q28] using hi⟩

def CleanOne {n : ℕ} (left : Bool) (width : Fin n → ℕ) :=
  {p : Perm (Fin n) // Fits width p ∧ ¬ HasOne left width p}

private def TopOne (left : Bool) (n w : ℕ) :=
  {c : Fin (n + 1) // c.val < w ∧ ¬ (if left then 1 ≤ c.val else c.val + 1 < w)}

private noncomputable def q49 {n : ℕ} (left : Bool) {width : Fin (n + 1) → ℕ}
    (hm : Antitone width) (hw : width (Fin.last n) ≤ n + 1) :
    TopOne left n (width (Fin.last n)) × CleanOne left (q8 width) ≃ CleanOne left width := by
  let f := fun (cp : TopOne left n (width (Fin.last n)) × CleanOne left (q8 width)) =>
    (⟨q10 cp.1.val cp.2.val, by
      have hc := cp.1.property.1
      exact ⟨(q37 hm _ _).mpr ⟨hc, cp.2.property.1⟩,
        fun hp => ((q50 left hm hw _ hc _).mp hp).elim
          cp.2.property.2 cp.1.property.2⟩⟩ : CleanOne left width)
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro x y h
    have hp : (x.1.val, x.2.val) = (y.1.val, y.2.val) :=
       (q19 n).injective (congrArg Subtype.val h)
    exact Prod.ext (Subtype.ext (congrArg Prod.fst hp)) (Subtype.ext (congrArg Prod.snd hp))
  · intro z
    obtain ⟨⟨c,p⟩, hp⟩ := (q19 n).surjective z.val
    change q10 c p = z.val at hp
    have hfit := (q37 hm c p).mp (by rw [hp]; exact z.property.1)
    have havoid : ¬ HasOne left width (q10 c p) := by rw [hp]; exact z.property.2
    rw [q50 left hm hw c hfit.1 p, not_or] at havoid
    exact ⟨(⟨c,hfit.1,havoid.2⟩,⟨p,hfit.2,havoid.1⟩), Subtype.ext hp⟩

private def flipTopOne {n w : ℕ} (hw : w ≤ n + 1) : TopOne true n w ≃ TopOne false n w where
  toFun := by
    rintro ⟨c,hc,hp⟩
    simp only [if_true] at hp
    refine ⟨⟨w - 1 - c.val, by omega⟩, ?_, ?_⟩
    · change w - 1 - c.val < w
      omega
    · change ¬ (if false then 1 ≤ w - 1 - c.val else w - 1 - c.val + 1 < w)
      simp only [Bool.false_eq_true, if_false]
      omega
  invFun := by
    rintro ⟨c,hc,hp⟩
    simp only [Bool.false_eq_true, if_false] at hp
    refine ⟨⟨w - 1 - c.val, by omega⟩, ?_, ?_⟩
    · change w - 1 - c.val < w
      omega
    · change ¬ 1 ≤ w - 1 - c.val
      omega
  left_inv := by
    rintro ⟨c,hc,hp⟩
    apply Subtype.ext
    apply Fin.ext
    change w - 1 - (w - 1 - c.val) = c.val
    omega
  right_inv := by
    rintro ⟨c,hc,hp⟩
    apply Subtype.ext
    apply Fin.ext
    change w - 1 - (w - 1 - c.val) = c.val
    omega

noncomputable def ferrersOneEquiv (n : ℕ) (width : Fin n → ℕ) (hm : Antitone width)
    (hw : ∀ r, width r ≤ n) : CleanOne true width ≃ CleanOne false width := by
  induction n with
  | zero =>
    refine Equiv.subtypeEquivRight (fun p => ?_)
    have h (left : Bool) : ¬ HasOne left width p := fun ⟨i, _⟩ => Fin.elim0 i
    simp [h]
  | succ n ih =>
    have hlow : Antitone (q8 width) :=
      fun _ _ hij => Nat.sub_le_sub_right (hm (Fin.castSucc_le_castSucc_iff.mpr hij)) _
    have hbound : ∀ r, q8 width r ≤ n := by
      intro r
      have h := hw r.castSucc
      dsimp [q8]
      omega
    exact (q49 true hm (hw _)).symm.trans
      ((Equiv.prodCongr (flipTopOne (hw _)) (ih _ hlow hbound)).trans
        (q49 false hm (hw _)))

end A224295

namespace A224295

abbrev Cell (n : ℕ) := Fin n × Fin n

def q27 {n : ℕ} (a b : Cell n) : Prop := a.1 < b.1 ∧ a.2 < b.2

theorem q27.trans {n : ℕ} {a b c : Cell n} (hab : q27 a b)
    (hbc : q27 b c) : q27 a c := ⟨hab.1.trans hbc.1, hab.2.trans hbc.2⟩

/-- A cell is red when it is strictly southwest of all marked cells in a suffix occurrence. -/
def Red {n k : ℕ} (good : (Fin k → Cell n) → Prop) (marked : Set (Cell n)) (p : Cell n) : Prop :=
  ∃ w, good w ∧ ∀ i, w i ∈ marked ∧ q27 p (w i)

theorem q43 {n k : ℕ} {good : (Fin k → Cell n) → Prop} {marked : Set (Cell n)}
    {p q : Cell n} (hpq : p.1 ≤ q.1 ∧ p.2 ≤ q.2) (h : Red good marked q) :
    Red good marked p := by
  obtain ⟨w, hw, hne⟩ := h
  exact ⟨w, hw, fun i => ⟨(hne i).1, hpq.1.trans_lt (hne i).2.1, hpq.2.trans_lt (hne i).2.2⟩⟩

/-- Every red cell has a suffix witness consisting entirely of uncolored marks. -/
theorem q24 {n k : ℕ} {good : (Fin k → Cell n) → Prop}
    {marked : Set (Cell n)} (p : Cell n) (hred : Red good marked p) :
    ∃ w, good w ∧ ∀ i, w i ∈ marked ∧ q27 p (w i) ∧ ¬ Red good marked (w i) := by
  classical
  generalize hr : n - p.1.val = r
  induction r using Nat.strong_induction_on generalizing p with
  | h r ih =>
    obtain ⟨w, hw, hne⟩ := hred
    by_cases hall : ∀ i, ¬ Red good marked (w i)
    · exact ⟨w, hw, fun i => ⟨(hne i).1, (hne i).2, hall i⟩⟩
    · push Not at hall
      obtain ⟨i, hi⟩ := hall
      have hlt : n - (w i).1.val < r := by
        have hcol : p.1.val < (w i).1.val := (hne i).2.1
        have hbound := (w i).1.isLt
        omega
      obtain ⟨u, hu, hublue⟩ := ih _ hlt (w i) hi rfl
      exact ⟨u, hu, fun j => ⟨(hublue j).1, (hne i).2.trans (hublue j).2.1, (hublue j).2.2⟩⟩

/-- Replacing marks inside the red region preserves the region. -/
theorem red_replace {n k : ℕ} {good : (Fin k → Cell n) → Prop}
    {original replacement : Set (Cell n)}
    (hfix : ∀ x, ¬ Red good original x → (x ∈ original ↔ x ∈ replacement)) :
    ∀ p, Red good original p ↔ Red good replacement p := by
  classical
  intro p
  constructor
  · intro h
    obtain ⟨w, hw, hb⟩ := q24 p h
    exact ⟨w, hw, fun i => ⟨(hfix _ (hb i).2.2).mp (hb i).1, (hb i).2.1⟩⟩
  · rintro ⟨w, hw, hne⟩
    by_cases hall : ∀ i, ¬ Red good original (w i)
    · exact ⟨w, hw, fun i => ⟨(hfix _ (hall i)).mpr (hne i).1, (hne i).2⟩⟩
    · push Not at hall
      obtain ⟨i, u, hu, hmark⟩ := hall
      exact ⟨u, hu, fun j => ⟨(hmark j).1, (hne i).2.trans (hmark j).2⟩⟩

end A224295

namespace A224295

open Finset

/-- Interpret a row-to-column permutation as a set of marked cells. -/
def marks {n : ℕ} (p : Equiv.Perm (Fin n)) : Set (Cell n) :=
  {x | p x.2 = x.1}

@[simp] theorem q68 {n : ℕ} (p : Equiv.Perm (Fin n)) (x : Cell n) :
    x ∈ marks p ↔ p x.2 = x.1 := Iff.rfl

noncomputable def redRows {n k : ℕ} (good : (Fin k → Cell n) → Prop)
    (p : Equiv.Perm (Fin n)) : Finset (Fin n) := by
  classical exact univ.filter fun r => Red good (marks p) (p r, r)

@[simp] theorem q11 {n k : ℕ} (good : (Fin k → Cell n) → Prop)
    (p : Equiv.Perm (Fin n)) (r : Fin n) :
    r ∈ redRows good p ↔ Red good (marks p) (p r, r) := by
  classical simp [redRows]

noncomputable def rowRanks {n : ℕ} (s : Finset (Fin n)) : Fin s.card ≃o s :=
  s.orderIsoOfFin rfl

noncomputable def q7 {n : ℕ} (p : Equiv.Perm (Fin n)) (s : Finset (Fin n)) :
    Fin s.card ≃o s.image p :=
  (s.image p).orderIsoOfFin (card_image_of_injective s p.injective)

@[simp] theorem q16 {n : ℕ} (p : Equiv.Perm (Fin n))
    (s : Finset (Fin n)) (r : Fin n) : p r ∈ s.image p ↔ r ∈ s := by
  simp [mem_image, p.injective.eq_iff]

noncomputable def compress {n : ℕ} (p : Equiv.Perm (Fin n)) (s : Finset (Fin n)) :
    Equiv.Perm (Fin s.card) :=
  let e : s ≃ s.image p := p.subtypeEquiv (fun r => (q16 p s r).symm)
  (rowRanks s).toEquiv.trans (e.trans (q7 p s).toEquiv.symm)

@[simp] theorem q14 {n : ℕ} (p : Equiv.Perm (Fin n)) (s : Finset (Fin n))
    (r : Fin s.card) : ((q7 p s) (compress p s r)).val = p ((rowRanks s) r).val := by
  simp [compress]

private theorem rank_lt_initial_card {m : ℕ} (P : Fin m → Prop) [DecidablePred P]
    (hP : ∀ {i j}, i ≤ j → P j → P i) (j : Fin m) :
    P j ↔ j.val < (univ.filter P).card := by
  constructor
  · intro hj
    have hsub : Iic j ⊆ univ.filter P := by
      intro i hi
      exact mem_filter.mpr ⟨mem_univ _, hP (mem_Iic.mp hi) hj⟩
    have hc := card_le_card hsub
    simpa [Fin.card_Iic] using hc
  · intro hj
    by_contra hn
    have hsub : univ.filter P ⊆ Iio j := by
      intro i hi
      apply mem_Iio.mpr
      exact lt_of_not_ge fun h => hn (hP h (mem_filter.mp hi).2)
    have hc := card_le_card hsub
    simp [Fin.card_Iio] at hc
    omega

noncomputable def q5 {n k : ℕ} (good : (Fin k → Cell n) → Prop)
    (p : Equiv.Perm (Fin n)) (s : Finset (Fin n)) (j : Fin s.card) : ℕ := by
  classical
  exact (univ.filter fun i =>
    Red good (marks p) (((q7 p s) i).val, ((rowRanks s) j).val)).card

theorem q29 {n k : ℕ} (good : (Fin k → Cell n) → Prop)
    (p : Equiv.Perm (Fin n)) (s : Finset (Fin n)) (i j : Fin s.card) :
    Red good (marks p) (((q7 p s) i).val, ((rowRanks s) j).val) ↔
    i.val < q5 good p s j := by
  classical
  unfold q5
  apply rank_lt_initial_card (fun a =>
    Red good (marks p) (((q7 p s) a).val, ((rowRanks s) j).val))
  intro a b hab hred
  exact q43
    (q := (((q7 p s) b).val, ((rowRanks s) j).val))
    ⟨(q7 p s).monotone hab, le_rfl⟩ hred

theorem maskWidth_antitone {n k : ℕ} (good : (Fin k → Cell n) → Prop)
    (p : Equiv.Perm (Fin n)) (s : Finset (Fin n)) :
    Antitone (q5 good p s) := by
  classical
  intro i j hij
  unfold q5
  apply card_le_card
  intro x hx
  have hred : Red good (marks p) (((q7 p s) x).val, ((rowRanks s) j).val) :=
    (mem_filter.mp hx).2
  exact mem_filter.mpr ⟨mem_univ _, q43 (q := (((q7 p s) x).val, ((rowRanks s) j).val))
    ⟨le_rfl, (rowRanks s).monotone hij⟩ hred⟩

theorem maskWidth_le {n k : ℕ} (good : (Fin k → Cell n) → Prop)
    (p : Equiv.Perm (Fin n)) (s : Finset (Fin n)) (j : Fin s.card) :
    q5 good p s j ≤ s.card := by
  classical
  unfold q5
  exact (card_filter_le _ _).trans_eq (by simp)

theorem compress_fits {n k : ℕ} (good : (Fin k → Cell n) → Prop)
    (p : Equiv.Perm (Fin n)) :
    Fits (q5 good p (redRows good p)) (compress p (redRows good p)) := by
  intro j
  apply (q29 _ _ _ _ _).mp
  rw [q14]
  exact (q11 _ _ _).mp ((rowRanks (redRows good p) j).property)

end A224295

namespace A224295

open Finset Equiv

private noncomputable def q30 {n : ℕ} (p : Perm (Fin n))
    (s : Finset (Fin n)) (q : Perm (Fin s.card)) : Perm s :=
  (rowRanks s).toEquiv.symm.trans (q.trans ((compress p s).symm.trans (rowRanks s).toEquiv))

/-- Install a new compressed permutation while keeping all other marks fixed. -/
noncomputable def replace {n : ℕ} (p : Perm (Fin n)) (s : Finset (Fin n))
    (q : Perm (Fin s.card)) : Perm (Fin n) :=
  (Perm.ofSubtype (q30 p s q)).trans p

theorem q36 {n : ℕ} (p : Perm (Fin n)) (s : Finset (Fin n)) (q : Perm (Fin s.card))
    {r : Fin n} (hr : r ∉ s) : replace p s q r = p r := by
  simp [replace, Equiv.trans_apply, Perm.ofSubtype_apply_of_not_mem _ hr]

theorem q15 {n : ℕ} (p : Perm (Fin n)) (s : Finset (Fin n)) (q : Perm (Fin s.card))
    (j : Fin s.card) : replace p s q ((rowRanks s) j).val = ((q7 p s) (q j)).val := by
  change p (Perm.ofSubtype (q30 p s q) ((rowRanks s) j).val) = _
  rw [Perm.ofSubtype_apply_of_mem _ ((rowRanks s) j).property]
  change p ((q30 p s q ((rowRanks s) j)).val) = _
  simpa [q30] using (q14 p s ((compress p s).symm (q j))).symm

theorem q47 {n k : ℕ} (good : (Fin k → Cell n) → Prop)
    (p : Perm (Fin n)) (q : Perm (Fin (redRows good p).card))
    (hq : Fits (q5 good p (redRows good p)) q) {r : Fin n} (hr : r ∈ redRows good p) :
    Red good (marks p) (replace p (redRows good p) q r, r) := by
  let j := (rowRanks (redRows good p)).symm ⟨r, hr⟩
  have hj : ((rowRanks (redRows good p)) j).val = r := by simp [j]
  rw [← hj, q15]
  exact (q29 _ _ _ _ _).mpr (hq j)

theorem replace_red_iff {n k : ℕ} (good : (Fin k → Cell n) → Prop)
    (p : Perm (Fin n)) (q : Perm (Fin (redRows good p).card))
    (hq : Fits (q5 good p (redRows good p)) q) :
    ∀ x, Red good (marks p) x ↔ Red good (marks (replace p (redRows good p) q)) x := by
  apply red_replace
  rintro ⟨c,r⟩ hn
  by_cases h : r ∈ redRows good p
  · constructor
    · intro hp
      have he : p r = c := hp
      exact (hn (he ▸ (q11 _ _ _).mp h)).elim
    · intro hp
      have he : replace p (redRows good p) q r = c := hp
      exact (hn (he ▸ q47 good p q hq h)).elim
  · simp only [q68, q36 _ _ _ h]


theorem replace_retainedColumns {n : ℕ} (p : Perm (Fin n)) (s : Finset (Fin n))
    (q : Perm (Fin s.card)) : s.image (replace p s q) = s.image p := by
  ext c
  simp only [mem_image]
  constructor
  · rintro ⟨r, hr, rfl⟩
    let j := (rowRanks s).symm ⟨r, hr⟩
    have hj : ((rowRanks s) j).val = r := by simp [j]
    rw [← hj, q15]
    exact mem_image.mp ((q7 p s) (q j)).property
  · rintro ⟨r, hr, rfl⟩
    let i := (q7 p s).symm ⟨p r, (q16 p s r).mpr hr⟩
    let j := q.symm i
    refine ⟨((rowRanks s) j).val, ((rowRanks s) j).property, ?_⟩
    rw [q15, show q j = i by simp [j]]
    simp [i]

end A224295

namespace A224295

open Equiv Finset

def OnSide {n : ℕ} (left : Bool) (x y : Fin n) : Prop :=
  if left then x < y else y < x

/-- The lower indices may occur in any order. Their columns and the last
column must all lie in the region on the highest row. -/
def q3 {n : ℕ} (m : ℕ) (left : Bool) (region : Cell n → Prop)
    (p : Perm (Fin n)) : Prop :=
  ∃ top : Fin n, ∃ f : Fin m → Fin n, region (p top, top) ∧ Function.Injective f ∧
    ∀ i, f i < top ∧ region (p (f i), top) ∧ OnSide left (p (f i)) (p top)

theorem q58 {n : ℕ} (left : Bool) (width : Fin n → ℕ) (p : Perm (Fin n))
    (hp : Fits width p) :
    q3 1 left (fun x => x.1.val < width x.2) p ↔ HasOne left width p := by
  constructor
  · rintro ⟨top, f, _, _, h⟩
    exact ⟨f 0, top, h 0⟩
  · rintro ⟨i, top, hrow, hcol, hside⟩
    exact ⟨top, fun _ => i, hp top, fun _ _ _ => Subsingleton.elim _ _,
      fun _ => ⟨hrow, hcol, hside⟩⟩

theorem q57 {n : ℕ} (left : Bool) (width : Fin n → ℕ) (p : Perm (Fin n))
    (hp : Fits width p) :
    q3 2 left (fun x => x.1.val < width x.2) p ↔ HasPair left width p := by
  constructor
  · rintro ⟨top, f, _, hf, h⟩
    refine ⟨f 0, f 1, top, (h 0).1, (h 1).1, fun he => (by decide : (0 : Fin 2) ≠ 1) (hf he),
      (h 0).2.1, (h 1).2.1, ?_⟩
    cases left <;> exact ⟨(h 0).2.2, (h 1).2.2⟩
  · rintro ⟨i, j, top, hi, hj, hne, hci, hcj, hs⟩
    have hside : OnSide left (p i) (p top) ∧ OnSide left (p j) (p top) := by
      cases left <;> exact hs
    refine ⟨top, ![i,j], hp top, ?_, ?_⟩
    · intro a b h
      fin_cases a <;> fin_cases b <;> simp_all
    · intro a
      fin_cases a
      · exact ⟨hi, hci, hside.1⟩
      · exact ⟨hj, hcj, hside.2⟩

/-- A direct-sum occurrence uses a suffix strictly above and to the right of
the last chosen prefix index and of every prefix column. -/
def q1 {n k : ℕ} (m : ℕ) (left : Bool) (good : (Fin k → Cell n) → Prop)
    (p : Perm (Fin n)) : Prop :=
  ∃ top : Fin n, ∃ f : Fin m → Fin n, ∃ w : Fin k → Cell n, Function.Injective f ∧ good w ∧
    (∀ i, f i < top ∧ OnSide left (p (f i)) (p top)) ∧
    (∀ j, w j ∈ marks p ∧ q27 (p top, top) (w j) ∧
      ∀ i, p (f i) < (w j).1)

theorem sum_iff_red {n k m : ℕ} (left : Bool) (good : (Fin k → Cell n) → Prop)
    (p : Perm (Fin n)) :
    q1 m left good p ↔ q3 m left (Red good (marks p)) p := by
  constructor
  · rintro ⟨top, f, w, hf, hw, hside, hs⟩
    exact ⟨top, f, ⟨w, hw, fun j => ⟨(hs j).1, (hs j).2.1⟩⟩, hf, fun i =>
      ⟨(hside i).1, ⟨w, hw, fun j => ⟨(hs j).1, (hs j).2.2 i, (hs j).2.1.2⟩⟩, (hside i).2⟩⟩
  · rintro ⟨top, f, htop, hf, h⟩
    let columns : Finset (Fin n) := insert (p top) (univ.image (p ∘ f))
    have hnonempty : columns.Nonempty := ⟨p top, mem_insert_self _ _⟩
    let biggest := columns.max' hnonempty
    have hbig : Red good (marks p) (biggest, top) := by
      have hmem : biggest ∈ columns := max'_mem columns hnonempty
      rcases mem_insert.mp hmem with hsame | hrest
      · simpa only [hsame] using htop
      · obtain ⟨i, _, hi⟩ := mem_image.mp hrest
        simpa only [← hi, Function.comp_apply] using (h i).2.1
    obtain ⟨w, hw, hne⟩ := hbig
    have htop' : p top ≤ biggest := le_max' _ _ (mem_insert_self _ _)
    have hf' (i : Fin m) : p (f i) ≤ biggest := by
      apply le_max' columns
      exact mem_insert_of_mem (mem_image_of_mem (p ∘ f) (mem_univ i))
    exact ⟨top, f, w, hf, hw, fun i => ⟨(h i).1, (h i).2.2⟩, fun j =>
      ⟨(hne j).1, ⟨htop'.trans_lt (hne j).2.1, (hne j).2.2⟩,
      fun i => (hf' i).trans_lt (hne j).2.1⟩⟩

theorem side_compress_iff {n k m : ℕ} (left : Bool) (good : (Fin k → Cell n) → Prop)
    (p : Perm (Fin n)) :
    q3 m left (Red good (marks p)) p ↔
    q3 m left (fun x => x.1.val < q5 good p (redRows good p) x.2)
      (compress p (redRows good p)) := by
  let s := redRows good p
  let rows := rowRanks s
  let columns := q7 p s
  let q := compress p s
  change q3 m left (Red good (marks p)) p ↔
    q3 m left (fun x => x.1.val < q5 good p s x.2) q
  have hrank (a b : Fin s.card) : rows a < rows b ↔ a < b := rows.lt_iff_lt
  have hside (a b : Fin s.card) :
      OnSide left (p (rows a).val) (p (rows b).val) ↔ OnSide left (q a) (q b) := by
    rw [← q14 p s a, ← q14 p s b]
    change OnSide left (columns (q a)).val (columns (q b)).val ↔ _
    cases left <;> exact columns.lt_iff_lt
  have hmask (a b : Fin s.card) :
      Red good (marks p) (p (rows a).val, (rows b).val) ↔ (q a).val < q5 good p s b := by
    rw [← q14 p s a]
    exact q29 good p s (q a) b
  constructor
  · rintro ⟨top, f, htop, hf, h⟩
    have hrow (i : Fin m) : f i ∈ s :=
      (q11 good p (f i)).mpr (q43 (q := (p (f i), top))
        ⟨le_rfl, (h i).1.le⟩ (h i).2.1)
    let top' := rows.symm ⟨top, (q11 good p top).mpr htop⟩
    let f' (i : Fin m) := rows.symm ⟨f i, hrow i⟩
    have htop' : (rows top').val = top := by simp [top']
    have hf' (i : Fin m) : (rows (f' i)).val = f i := by simp [f']
    refine ⟨top', f', (hmask _ _).mp (by simpa only [htop'] using htop), ?_, ?_⟩
    · intro i j he
      apply hf
      simpa only [hf'] using congrArg (fun x => (rows x).val) he
    · intro i
      refine ⟨(hrank _ _).mp ?_, (hmask _ _).mp ?_, (hside _ _).mp ?_⟩
      · change (rows (f' i)).val < (rows top').val
        simpa only [hf', htop'] using (h i).1
      · simpa only [hf', htop'] using (h i).2.1
      · simpa only [hf', htop'] using (h i).2.2
  · rintro ⟨top, f, htop, hf, h⟩
    refine ⟨(rows top).val, fun i => (rows (f i)).val, (hmask _ _).mpr htop, ?_, fun i =>
      ⟨(hrank _ _).mpr (h i).1, (hmask _ _).mpr (h i).2.1, (hside _ _).mpr (h i).2.2⟩⟩
    intro i j he
    exact hf (rows.injective (Subtype.ext he))

end A224295

namespace A224295

open Equiv Finset

def q2 {n k : ℕ} (good : (Fin k → Cell n) → Prop) (p : Perm (Fin n)) : Set (Cell n) :=
  {x | x ∈ marks p ∧ ¬ Red good (marks p) x}

theorem q25 {n k : ℕ} (good : (Fin k → Cell n) → Prop)
    {p q : Perm (Fin n)} (h : q2 good p = q2 good q) (x : Cell n) :
    Red good (marks p) x ↔ Red good (marks q) x := by
  constructor
  · intro hr
    obtain ⟨w, hw, hblue⟩ := q24 x hr
    have hmem (i : Fin k) : w i ∈ q2 good p := ⟨(hblue i).1, (hblue i).2.2⟩
    rw [h] at hmem
    exact ⟨w, hw, fun i => ⟨(hmem i).1, (hblue i).2.1⟩⟩
  · intro hr
    obtain ⟨w, hw, hblue⟩ := q24 x hr
    have hmem (i : Fin k) : w i ∈ q2 good q := ⟨(hblue i).1, (hblue i).2.2⟩
    rw [← h] at hmem
    exact ⟨w, hw, fun i => ⟨(hmem i).1, (hblue i).2.1⟩⟩

theorem q20 {n k : ℕ} {good : (Fin k → Cell n) → Prop} {p q : Perm (Fin n)}
    (h : q2 good p = q2 good q) {r : Fin n} (hr : r ∉ redRows good p) :
    q r = p r := by
  have hm : (p r, r) ∈ q2 good p := ⟨rfl, fun hred => hr ((q11 _ _ _).mpr hred)⟩
  rw [h] at hm
  exact hm.1

theorem q54 {n k : ℕ} {good : (Fin k → Cell n) → Prop} {p q : Perm (Fin n)}
    (h : q2 good p = q2 good q) : redRows good p = redRows good q := by
  ext r
  constructor
  · intro hp
    by_contra hq
    have he := q20 h.symm hq
    exact hq <| (q11 _ _ _).mpr <| (q25 good h _).mp
      (he ▸ (q11 _ _ _).mp hp)
  · intro hq
    by_contra hp
    have he := q20 h hp
    exact hp <| (q11 _ _ _).mpr <| (q25 good h _).mpr
      (he ▸ (q11 _ _ _).mp hq)

theorem image_eq_of_agree_outside {n : ℕ} {p q : Perm (Fin n)} (s : Finset (Fin n))
    (h : ∀ r, r ∉ s → q r = p r) : s.image p = s.image q := by
  ext c
  have hp : c ∈ s.image p ↔ p.symm c ∈ s := by
    simpa only [apply_symm_apply] using q16 p s (p.symm c)
  have hq : c ∈ s.image q ↔ q.symm c ∈ s := by
    simpa only [apply_symm_apply] using q16 q s (q.symm c)
  rw [hp, hq]
  constructor
  · intro hpc
    by_contra hqc
    have he : p (q.symm c) = c := by simpa using (h _ hqc).symm
    exact hqc ((p.eq_symm_apply.mpr he).symm ▸ hpc)
  · intro hqc
    by_contra hpc
    have he : q (p.symm c) = c := by simpa using h _ hpc
    exact hpc ((q.eq_symm_apply.mpr he).symm ▸ hqc)

private theorem orderIsoOfFin_value_eq {n m : ℕ} {s t : Finset (Fin n)} (hst : s = t)
    (hs : s.card = m) (ht : t.card = m) (i : Fin m) :
    (s.orderIsoOfFin hs i).val = (t.orderIsoOfFin ht i).val := by
  subst t
  rfl

private theorem q32 {n : ℕ} {p q : Perm (Fin n)} (s : Finset (Fin n))
    (h : s.image p = s.image q) (i : Fin s.card) :
    ((q7 p s) i).val = ((q7 q s) i).val :=
  orderIsoOfFin_value_eq h _ _ i

private theorem q65 {n k : ℕ} {good : (Fin k → Cell n) → Prop} {p q : Perm (Fin n)}
    (s : Finset (Fin n)) (h : q2 good p = q2 good q) (hcols : s.image p = s.image q) :
    q5 good p s = q5 good q s := by
  classical
  funext j
  unfold q5
  congr 1
  ext i
  simp only [mem_filter, mem_univ, true_and, q32 s hcols i, q25 good h]

theorem q59 {n k : ℕ} (good : (Fin k → Cell n) → Prop) (p : Perm (Fin n))
    (q : Perm (Fin (redRows good p).card)) (hq : Fits (q5 good p (redRows good p)) q) :
    q2 good p = q2 good (replace p (redRows good p) q) := by
  ext x
  change (_ ∧ ¬ Red good (marks p) x) ↔ (_ ∧ ¬ Red good (marks (replace p (redRows good p) q)) x)
  rw [← replace_red_iff good p q hq x]
  by_cases hx : Red good (marks p) x
  · simp [hx]
  · simp only [hx, not_false_eq_true, and_true]
    rcases x with ⟨c,r⟩
    by_cases hr : r ∈ redRows good p
    · constructor
      · intro hm
        have he : p r = c := hm
        exact (hx (he ▸ (q11 _ _ _).mp hr)).elim
      · intro hm
        have he : replace p (redRows good p) q r = c := hm
        exact (hx (he ▸ q47 good p q hq hr)).elim
    · simp only [q68, q36 _ _ _ hr]

/-- Each fiber of the blue-mark map is represented by the permutations fitting
one Ferrers board. -/
noncomputable def q67 {n k : ℕ} (good : (Fin k → Cell n) → Prop) (p : Perm (Fin n)) :
    {q : Perm (Fin (redRows good p).card) // Fits (q5 good p (redRows good p)) q} ≃
    {q : Perm (Fin n) // q2 good q = q2 good p} := by
  let s := redRows good p
  refine Equiv.ofBijective (fun q => ⟨replace p s q.val, (q59 good p q.val q.property).symm⟩)
    ⟨?_, ?_⟩
  · intro a b h
    apply Subtype.ext
    apply Equiv.ext
    intro j
    apply (q7 p s).injective
    apply Subtype.ext
    have he := congrArg (fun q : {q : Perm (Fin n) // q2 good q = q2 good p} =>
      q.val ((rowRanks s) j).val) h
    simpa only [q15] using he
  · rintro ⟨q, hq⟩
    have hsame : redRows good q = s := q54 hq
    have hcols : s.image p = s.image q :=
      image_eq_of_agree_outside s fun _ hr => q20 hq.symm hr
    have hfit : Fits (q5 good p s) (compress q s) := by
      rw [q65 s hq.symm hcols, ← hsame]
      exact compress_fits good q
    refine ⟨⟨compress q s, hfit⟩, Subtype.ext ?_⟩
    apply Equiv.ext
    intro r
    change replace p s (compress q s) r = q r
    by_cases hr : r ∈ s
    · let j := (rowRanks s).symm ⟨r, hr⟩
      have hj : ((rowRanks s) j).val = r := by simp [j]
      rw [← hj, q15, q32 s hcols, q14]
    · exact (q36 p s _ hr).trans (q20 hq.symm hr).symm

theorem fiber_sum_iff {n k m : ℕ} (left : Bool) (good : (Fin k → Cell n) → Prop)
    (p : Perm (Fin n))
    (v : {q : Perm (Fin (redRows good p).card) // Fits (q5 good p (redRows good p)) q}) :
    q1 m left good (q67 good p v).val ↔
      q3 m left (fun x => x.1.val < q5 good p (redRows good p) x.2) v.val := by
  let s := redRows good p
  let q := replace p s v.val
  have hblue : q2 good p = q2 good q := q59 good p v.val v.property
  have hs : redRows good q = s := q54 hblue.symm
  have hcols : s.image p = s.image q := (replace_retainedColumns p s v.val).symm
  have hwidth := q65 s hblue hcols
  have hcompress : compress q s = v.val := by
    apply Equiv.ext
    intro j
    apply (q7 q s).injective
    apply Subtype.ext
    rw [q14, ← q32 s hcols]
    exact q15 p s v.val j
  change q1 m left good q ↔ _
  rw [sum_iff_red, side_compress_iff]
  -- Generalizing the retained set keeps the dependent rank type aligned.
  have htransport (t : Finset (Fin n)) (ht : t = s) :
      q3 m left (fun x => x.1.val < q5 good q t x.2) (compress q t) ↔
      q3 m left (fun x => x.1.val < q5 good p s x.2) v.val := by
    subst t
    rw [← hwidth, hcompress]
  exact htransport _ hs

private theorem fiberCardCongr {α : Type*} {β : Type*} [Fintype α] [Fintype β]
    {γ : Type*} (f : α → γ) (g : β → γ)
    (h : ∀ c, {a // f a = c} ≃ {b // g b = c}) :
    Fintype.card α = Fintype.card β :=
  Fintype.card_congr ((sigmaFiberEquiv f).symm.trans ((sigmaCongrRight h).trans (sigmaFiberEquiv g)))

noncomputable def q52 {n k m : ℕ} (left : Bool) (good : (Fin k → Cell n) → Prop)
    (p : Perm (Fin n)) :
    {v : {q : Perm (Fin (redRows good p).card) // Fits (q5 good p (redRows good p)) q} //
      ¬ q3 m left (fun x => x.1.val < q5 good p (redRows good p) x.2) v.val} ≃
    {q : {q : Perm (Fin n) // ¬ q1 m left good q} // q2 good q.val = q2 good p} := by
  let rearrange : {q : {q : Perm (Fin n) // q2 good q = q2 good p} //
      ¬ q1 m left good q.val} ≃
      {q : {q : Perm (Fin n) // ¬ q1 m left good q} // q2 good q.val = q2 good p} :=
    { toFun := fun q => ⟨⟨q.val.val, q.property⟩, q.val.property⟩
      invFun := fun q => ⟨⟨q.val.val, q.property⟩, q.val.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact ((q67 good p).subtypeEquiv (q := fun q => ¬ q1 m left good q.val)
    (fun v => (not_congr (fiber_sum_iff left good p v)).symm)).trans rearrange

noncomputable def q21 {α : Type*} [Fintype α] (C : α → Prop) : ℕ :=
  @Fintype.card {q // C q} (@Subtype.fintype α C (fun q => Classical.propDecidable (C q)) inferInstance)

theorem q62 {n k m : ℕ} (good : (Fin k → Cell n) → Prop)
    (hbase : ∀ (t : ℕ) (width : Fin t → ℕ), Antitone width → (∀ r, width r ≤ t) →
      {v : {q : Perm (Fin t) // Fits width q} //
        ¬ q3 m true (fun x => x.1.val < width x.2) v.val} ≃
      {v : {q : Perm (Fin t) // Fits width q} //
        ¬ q3 m false (fun x => x.1.val < width x.2) v.val}) :
    q21 (fun q : Perm (Fin n) => ¬ q1 m true good q) =
    q21 (fun q : Perm (Fin n) => ¬ q1 m false good q) := by
  classical
  unfold q21
  refine @fiberCardCongr
    {q : Perm (Fin n) // ¬ q1 m true good q}
    {q : Perm (Fin n) // ¬ q1 m false good q}
    (@Subtype.fintype _ _ (fun _ => Classical.propDecidable _) inferInstance)
    (@Subtype.fintype _ _ (fun _ => Classical.propDecidable _) inferInstance)
    _ (fun q => q2 good q.val) (fun q => q2 good q.val) ?_
  intro b
  by_cases h : ∃ p : Perm (Fin n), q2 good p = b
  · let p := Classical.choose h
    have he : q2 good p = b := Classical.choose_spec h
    rw [← he]
    exact (q52 true good p).symm.trans
      ((hbase _ _ (maskWidth_antitone good p _) (maskWidth_le good p _)).trans (q52 false good p))
  · have nobody (left : Bool) :
        IsEmpty {q : {q : Perm (Fin n) // ¬ q1 m left good q} // q2 good q.val = b} :=
      ⟨fun q => h ⟨q.val.val, q.property⟩⟩
    letI := nobody true
    letI := nobody false
    exact Equiv.equivOfIsEmpty _ _

end A224295

open OMA.S_oeis_a224295 (Avoids oneLine b)

namespace A224295

private theorem preserves_orders_reverse {u p : List ℕ} (hlen : u.length = p.length)
    (h : ∀ i j : ℕ, i < p.length → j < p.length →
      (u.getD i 0 < u.getD j 0 ↔ p.getD i 0 < p.getD j 0)) :
    ∀ i j : ℕ, i < p.reverse.length → j < p.reverse.length →
      (u.reverse.getD i 0 < u.reverse.getD j 0 ↔ p.reverse.getD i 0 < p.reverse.getD j 0) := by
  intro i j hi hj
  simp only [List.length_reverse] at hi hj
  rw [List.getD_reverse i (by omega), List.getD_reverse j (by omega),
    List.getD_reverse i hi, List.getD_reverse j hj, hlen]
  exact h _ _ (by omega) (by omega)

private theorem q34 {w p : List ℕ} (h : Avoids w p) :
    Avoids w.reverse p.reverse := by
  intro u hu hlen heq
  have hU : List.Sublist u.reverse w := by simpa using hu.reverse
  have hlength : u.reverse.length = p.length := by simpa using hlen
  apply h u.reverse hU hlength
  simpa using preserves_orders_reverse hlen heq

theorem q55 (w p : List ℕ) :
    Avoids w.reverse p.reverse ↔ Avoids w p := by
  constructor
  · intro h
    simpa using q34 h
  · exact q34

private def revIndex {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  Fin.revPerm.trans σ

private theorem revIndex_involutive (n : ℕ) :
    Function.Involutive (@revIndex n) := by
  intro σ
  ext i
  simp [revIndex]

theorem oneLine_revIndex {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    oneLine (revIndex σ) = (oneLine σ).reverse := by
  unfold oneLine
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp only [List.length_ofFn] at hi
    simp only [revIndex, List.getElem_ofFn, List.getElem_reverse, List.length_ofFn,
      Equiv.trans_apply, Fin.revPerm_apply, Fin.rev]
    apply congrArg (fun j : Fin n => (σ j).val)
    apply Fin.ext
    change n - (i + 1) = n - 1 - i
    omega

noncomputable def q46 (n : ℕ) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun σ =>
    Avoids (oneLine σ) [2, 1, 0, 4, 3] ∧ Avoids (oneLine σ) [2, 0, 1, 4, 3]).card

theorem b_eq_reversedB (n : ℕ) : b n = q46 n := by
  classical
  unfold b q46
  apply Finset.card_bijective (@revIndex n) (revIndex_involutive n).bijective
  intro σ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, oneLine_revIndex]
  have h₁ := q55 (oneLine σ) [3, 4, 0, 1, 2]
  have h₂ := q55 (oneLine σ) [3, 4, 1, 0, 2]
  exact and_congr h₁.symm h₂.symm

end A224295

namespace A224295

open Equiv
open OMA.S_oeis_a224295 (Avoids oneLine)

def Occurs {n k : ℕ} (p : Perm (Fin n)) (v : Fin k → Fin k) : Prop :=
  ∃ f : Fin k → Fin n, StrictMono f ∧ ∀ i j, p (f i) < p (f j) ↔ v i < v j

theorem occurs_iff {n k : ℕ} (p : Perm (Fin n)) (v : Fin k → Fin k) :
    Occurs p v ↔ ¬ Avoids (oneLine p) (List.ofFn fun i => (v i).val) := by
  classical
  constructor
  · rintro ⟨f, hf, hlt⟩ hav
    let u := List.ofFn fun i => (p (f i)).val
    have hsub : List.Sublist u (oneLine p) := by
      apply List.sublist_iff_exists_fin_orderEmbedding_get_eq.mpr
      have hu : u.length = k := List.length_ofFn
      have hp : (oneLine p).length = n := List.length_ofFn
      refine ⟨((Fin.castOrderIso hu).toOrderEmbedding.trans
        (OrderEmbedding.ofStrictMono f hf)).trans (Fin.castOrderIso hp.symm).toOrderEmbedding, ?_⟩
      intro i
      simp [u, oneLine]
      rfl
    apply hav u hsub (by simp [u])
    intro i j hi hj
    have hi' : i < k := by simpa using hi
    have hj' : j < k := by simpa using hj
    rw [List.getD_eq_getElem u 0 (show i < u.length by simpa [u] using hi'),
      List.getD_eq_getElem u 0 (show j < u.length by simpa [u] using hj'),
      List.getD_eq_getElem _ 0 hi, List.getD_eq_getElem _ 0 hj]
    simpa only [u, List.getElem_ofFn, Fin.lt_def] using hlt ⟨i,hi'⟩ ⟨j,hj'⟩
  · unfold Avoids
    push Not
    rintro ⟨u, hsub, hlength, hlt⟩
    have hu : u.length = k := by simpa using hlength
    have hp : (oneLine p).length = n := List.length_ofFn
    obtain ⟨e, he⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp hsub
    let f : Fin k ↪o Fin n := ((Fin.castOrderIso hu.symm).toOrderEmbedding.trans e).trans
      (Fin.castOrderIso hp).toOrderEmbedding
    refine ⟨f, f.strictMono, ?_⟩
    intro i j
    have he' (t : Fin k) : u[t.val]'(by rw [hu]; exact t.isLt) = (p (f t)).val := by
      convert he (Fin.cast hu.symm t) using 1
      · rfl
      · simp [oneLine]
        rfl
    have hi : i.val < (List.ofFn fun i => (v i).val).length := by simp
    have hj : j.val < (List.ofFn fun i => (v i).val).length := by simp
    specialize hlt i.val j.val hi hj
    rw [List.getD_eq_getElem u 0 (show i.val < u.length by rw [hu]; exact i.isLt),
      List.getD_eq_getElem u 0 (show j.val < u.length by rw [hu]; exact j.isLt), he', he',
      List.getD_eq_getElem _ 0 hi, List.getD_eq_getElem _ 0 hj] at hlt
    simpa only [List.getElem_ofFn, Fin.eta, Fin.lt_def] using hlt

def revComp {n : ℕ} (p : Perm (Fin n)) : Perm (Fin n) :=
  (Fin.revPerm.trans p).trans Fin.revPerm

theorem q39 (n : ℕ) : Function.Involutive (@revComp n) := by
  intro p
  apply Equiv.ext
  intro i
  simp [revComp]

def q13 {k : ℕ} (v : Fin k → Fin k) (i : Fin k) : Fin k := (v i.rev).rev

private theorem q33 {n k : ℕ} {p : Perm (Fin n)} {v : Fin k → Fin k}
    (h : Occurs p v) : Occurs (revComp p) (q13 v) := by
  obtain ⟨f, hf, hlt⟩ := h
  refine ⟨fun i => (f i.rev).rev, ?_, ?_⟩
  · intro i j hij
    rw [Fin.rev_lt_rev]
    exact hf (Fin.rev_lt_rev.mpr hij)
  · intro i j
    simpa [revComp, q13, Fin.rev_lt_rev] using hlt j.rev i.rev

theorem q53 {n k : ℕ} (p : Perm (Fin n)) (v : Fin k → Fin k) :
    Occurs (revComp p) (q13 v) ↔ Occurs p v := by
  constructor
  · intro h
    have hv : q13 (q13 v) = v := by funext i; simp [q13]
    simpa only [q39 n p, hv] using q33 h
  · exact q33

private theorem q40 {n k : ℕ} {p : Perm (Fin n)} {v r : Fin k → Fin k}
    (hr : Function.RightInverse r v) (h : Occurs p v) : Occurs p.symm r := by
  obtain ⟨f, hf, hlt⟩ := h
  refine ⟨fun i => p (f (r i)), ?_, ?_⟩
  · intro i j hij
    apply (hlt (r i) (r j)).mpr
    rw [hr i, hr j]
    exact hij
  · intro i j
    simpa only [symm_apply_apply] using hf.lt_iff_lt (a := r i) (b := r j)

theorem q66 {n k : ℕ} (p : Perm (Fin n)) (v r : Fin k → Fin k)
    (hl : Function.LeftInverse r v) (hr : Function.RightInverse r v) :
    Occurs p.symm r ↔ Occurs p v := by
  constructor
  · intro h
    simpa only [symm_symm] using q40 hl h
  · exact q40 hr

end A224295

namespace A224295

open Equiv

def q22 {n : ℕ} (w : Fin 2 → Cell n) : Prop :=
  (w 0).2 < (w 1).2 ∧ (w 0).1 < (w 1).1

def q26 {n : ℕ} (w : Fin 3 → Cell n) : Prop :=
  (w 0).2 < (w 1).2 ∧ (w 1).2 < (w 2).2 ∧
    (w 2).1 < (w 0).1 ∧ (w 2).1 < (w 1).1

def q45 {n : ℕ} (left : Bool) (p : Perm (Fin n)) : Prop :=
  ∃ f : Fin 5 → Fin n, StrictMono f ∧
    OnSide left (p (f 0)) (p (f 1)) ∧
    p (f 0) < p (f 4) ∧ p (f 1) < p (f 4) ∧
    p (f 4) < p (f 2) ∧ p (f 4) < p (f 3)

def q35 {n : ℕ} (left : Bool) (p : Perm (Fin n)) : Prop :=
  ∃ f : Fin 5 → Fin n, StrictMono f ∧
    OnSide left (p (f 0)) (p (f 2)) ∧ OnSide left (p (f 1)) (p (f 2)) ∧
    p (f 0) < p (f 3) ∧ p (f 1) < p (f 3) ∧ p (f 2) < p (f 3) ∧
    p (f 3) < p (f 4)

private theorem monoFive {n : ℕ} {a b c d e : Fin n}
    (h₁ : a < b) (h₂ : b < c) (h₃ : c < d) (h₄ : d < e) :
    StrictMono (![a,b,c,d,e] : Fin 5 → Fin n) := by
  rw [Fin.strictMono_iff_lt_succ]
  intro i
  fin_cases i <;> first | exact h₁ | exact h₂ | exact h₃ | exact h₄

theorem q63 {n : ℕ} (left : Bool) (p : Perm (Fin n)) :
    q1 1 left q26 p ↔ q45 left p := by
  constructor
  · rintro ⟨top, g, w, _, hw, hg, hs⟩
    have h0 : p (w 0).2 = (w 0).1 := (hs 0).1
    have h1 : p (w 1).2 = (w 1).1 := (hs 1).1
    have h2 : p (w 2).2 = (w 2).1 := (hs 2).1
    refine ⟨![g 0, top, (w 0).2, (w 1).2, (w 2).2],
      monoFive (hg 0).1 (hs 0).2.1.2 hw.1 hw.2.1, (hg 0).2, ?_, ?_, ?_, ?_⟩
    · exact h2.symm ▸ (hs 2).2.2 0
    · exact h2.symm ▸ (hs 2).2.1.1
    · exact h0.symm ▸ h2.symm ▸ hw.2.2.1
    · exact h1.symm ▸ h2.symm ▸ hw.2.2.2
  · rintro ⟨f, hf, hside, h04, h14, h42, h43⟩
    let w : Fin 3 → Cell n := ![(p (f 2), f 2), (p (f 3), f 3), (p (f 4), f 4)]
    refine ⟨f 1, fun _ => f 0, w, fun _ _ _ => Subsingleton.elim _ _, ?_,
      fun _ => ⟨hf (by decide), hside⟩, ?_⟩
    · exact ⟨hf (by decide), hf (by decide), h42, h43⟩
    · intro j
      fin_cases j
      · exact ⟨rfl, ⟨h14.trans h42, hf (by decide)⟩, fun _ => h04.trans h42⟩
      · exact ⟨rfl, ⟨h14.trans h43, hf (by decide)⟩, fun _ => h04.trans h43⟩
      · exact ⟨rfl, ⟨h14, hf (by decide)⟩, fun _ => h04⟩

theorem q60 {n : ℕ} (left : Bool) (p : Perm (Fin n)) :
    q1 2 left q22 p ↔ q35 left p := by
  constructor
  · rintro ⟨top, g, w, hginj, hw, hg, hs⟩
    have h0 : p (w 0).2 = (w 0).1 := (hs 0).1
    have h1 : p (w 1).2 = (w 1).1 := (hs 1).1
    have hcomp (i j : Fin 2) (hij : g i < g j) :
        q35 left p := by
      refine ⟨![g i, g j, top, (w 0).2, (w 1).2],
        monoFive hij (hg j).1 (hs 0).2.1.2 hw.1,
        (hg i).2, (hg j).2, ?_, ?_, ?_, ?_⟩
      · exact h0.symm ▸ (hs 0).2.2 i
      · exact h0.symm ▸ (hs 0).2.2 j
      · exact h0.symm ▸ (hs 0).2.1.1
      · exact h0.symm ▸ h1.symm ▸ hw.2
    have hne : g 0 ≠ g 1 := fun h => (by decide : (0 : Fin 2) ≠ 1) (hginj h)
    exact (lt_or_gt_of_ne hne).elim (hcomp 0 1) (hcomp 1 0)
  · rintro ⟨f, hf, hside₀, hside₁, h03, h13, h23, h34⟩
    let g : Fin 2 → Fin n := ![f 0, f 1]
    let w : Fin 2 → Cell n := ![(p (f 3), f 3), (p (f 4), f 4)]
    refine ⟨f 2, g, w, ?_, ⟨hf (by decide), h34⟩, ?_, ?_⟩
    · intro a b he
      have h01 : f 0 < f 1 := hf (by decide)
      fin_cases a <;> fin_cases b <;> simp_all [g, h01.ne, h01.ne']
    · intro i
      fin_cases i
      · exact ⟨hf (by decide), hside₀⟩
      · exact ⟨hf (by decide), hside₁⟩
    · intro j
      fin_cases j
      · refine ⟨rfl, ⟨h23, hf (by decide)⟩, ?_⟩
        intro i
        fin_cases i
        · exact h03
        · exact h13
      · refine ⟨rfl, ⟨h23.trans h34, hf (by decide)⟩, ?_⟩
        intro i
        fin_cases i
        · exact h03.trans h34
        · exact h13.trans h34

end A224295

namespace A224295

open Equiv

private theorem q12 {n : ℕ} (p : Perm (Fin n)) (v r : Fin 5 → Fin 5)
    (hl : Function.LeftInverse r v) (hr : Function.RightInverse r v) :
    Occurs p v ↔ ∃ f : Fin 5 → Fin n, StrictMono f ∧
      p (f (r 0)) < p (f (r 1)) ∧ p (f (r 1)) < p (f (r 2)) ∧
      p (f (r 2)) < p (f (r 3)) ∧ p (f (r 3)) < p (f (r 4)) := by
  constructor
  · rintro ⟨f, hf, hcmp⟩
    have hlt {i j : Fin 5} (hij : i < j) : p (f (r i)) < p (f (r j)) :=
      (hcmp (r i) (r j)).mpr (by rw [hr i, hr j]; exact hij)
    exact ⟨f, hf, hlt (by decide), hlt (by decide), hlt (by decide), hlt (by decide)⟩
  · rintro ⟨f, hf, h01, h12, h23, h34⟩
    have hlt : StrictMono (fun i => p (f (r i))) := by
      rw [Fin.strictMono_iff_lt_succ]
      intro i
      fin_cases i <;> first | exact h01 | exact h12 | exact h23 | exact h34
    exact ⟨f, hf, fun i j => by
      simpa only [hl i, hl j] using hlt.lt_iff_lt (a := v i) (b := v j)⟩

private theorem q23 {n : ℕ} (p : Perm (Fin n)) {f : Fin 5 → Fin n}
    (hf : StrictMono f) {i j : Fin 5} (hij : i < j) :
    p (f i) < p (f j) ∨ p (f j) < p (f i) := by
  exact lt_or_gt_of_ne fun h => hij.ne (hf.injective (p.injective h))

theorem three_left_iff {n : ℕ} (p : Perm (Fin n)) :
    q35 true p ↔ Occurs p ![0,1,2,3,4] ∨ Occurs p ![1,0,2,3,4] := by
  rw [q12 _ ![0,1,2,3,4] ![0,1,2,3,4]
    (by intro i; fin_cases i <;> decide) (by intro i; fin_cases i <;> decide)]
  rw [q12 _ ![1,0,2,3,4] ![1,0,2,3,4]
    (by intro i; fin_cases i <;> decide) (by intro i; fin_cases i <;> decide)]
  constructor
  · rintro ⟨f, hf, h02, h12, _, _, h23, h34⟩
    rcases q23 p hf (i := 0) (j := 1) (by decide) with h01 | h10
    · exact Or.inl ⟨f, hf, h01, h12, h23, h34⟩
    · exact Or.inr ⟨f, hf, h10, h02, h23, h34⟩
  · rintro (⟨f, hf, h01, h12, h23, h34⟩ | ⟨f, hf, h10, h02, h23, h34⟩)
    · have h02 := h01.trans h12
      exact ⟨f, hf, h02, h12, h02.trans h23, h12.trans h23, h23, h34⟩
    · have h12 := h10.trans h02
      exact ⟨f, hf, h02, h12, h02.trans h23, h12.trans h23, h23, h34⟩

theorem three_right_iff {n : ℕ} (p : Perm (Fin n)) :
    q35 false p ↔ Occurs p ![1,2,0,3,4] ∨ Occurs p ![2,1,0,3,4] := by
  rw [q12 _ ![1,2,0,3,4] ![2,0,1,3,4]
    (by intro i; fin_cases i <;> decide) (by intro i; fin_cases i <;> decide)]
  rw [q12 _ ![2,1,0,3,4] ![2,1,0,3,4]
    (by intro i; fin_cases i <;> decide) (by intro i; fin_cases i <;> decide)]
  constructor
  · rintro ⟨f, hf, h20, h21, h03, h13, _, h34⟩
    rcases q23 p hf (i := 0) (j := 1) (by decide) with h01 | h10
    · exact Or.inl ⟨f, hf, h20, h01, h13, h34⟩
    · exact Or.inr ⟨f, hf, h21, h10, h03, h34⟩
  · rintro (⟨f, hf, h20, h01, h13, h34⟩ | ⟨f, hf, h21, h10, h03, h34⟩)
    · exact ⟨f, hf, h20, h20.trans h01, h01.trans h13, h13, h20.trans (h01.trans h13), h34⟩
    · exact ⟨f, hf, h21.trans h10, h21, h03, h10.trans h03, h21.trans (h10.trans h03), h34⟩

theorem two_left_iff {n : ℕ} (p : Perm (Fin n)) :
    q45 true p ↔ Occurs p ![0,1,3,4,2] ∨ Occurs p ![0,1,4,3,2] := by
  rw [q12 _ ![0,1,3,4,2] ![0,1,4,2,3]
    (by intro i; fin_cases i <;> decide) (by intro i; fin_cases i <;> decide)]
  rw [q12 _ ![0,1,4,3,2] ![0,1,4,3,2]
    (by intro i; fin_cases i <;> decide) (by intro i; fin_cases i <;> decide)]
  constructor
  · rintro ⟨f, hf, h01, _, h14, h42, h43⟩
    rcases q23 p hf (i := 2) (j := 3) (by decide) with h23 | h32
    · exact Or.inl ⟨f, hf, h01, h14, h42, h23⟩
    · exact Or.inr ⟨f, hf, h01, h14, h43, h32⟩
  · rintro (⟨f, hf, h01, h14, h42, h23⟩ | ⟨f, hf, h01, h14, h43, h32⟩)
    · exact ⟨f, hf, h01, h01.trans h14, h14, h42, h42.trans h23⟩
    · exact ⟨f, hf, h01, h01.trans h14, h14, h43.trans h32, h43⟩

theorem two_right_iff {n : ℕ} (p : Perm (Fin n)) :
    q45 false p ↔ Occurs p ![1,0,3,4,2] ∨ Occurs p ![1,0,4,3,2] := by
  rw [q12 _ ![1,0,3,4,2] ![1,0,4,2,3]
    (by intro i; fin_cases i <;> decide) (by intro i; fin_cases i <;> decide)]
  rw [q12 _ ![1,0,4,3,2] ![1,0,4,3,2]
    (by intro i; fin_cases i <;> decide) (by intro i; fin_cases i <;> decide)]
  constructor
  · rintro ⟨f, hf, h10, h04, _, h42, h43⟩
    rcases q23 p hf (i := 2) (j := 3) (by decide) with h23 | h32
    · exact Or.inl ⟨f, hf, h10, h04, h42, h23⟩
    · exact Or.inr ⟨f, hf, h10, h04, h43, h32⟩
  · rintro (⟨f, hf, h10, h04, h42, h23⟩ | ⟨f, hf, h10, h04, h43, h32⟩)
    · exact ⟨f, hf, h10, h04, h10.trans h04, h42, h42.trans h23⟩
    · exact ⟨f, hf, h10, h04, h10.trans h04, h43.trans h32, h43⟩

end A224295

namespace A224295

open Equiv
open OMA.S_oeis_a224295 (a b Avoids oneLine)

private noncomputable def count {n : ℕ} (C : Perm (Fin n) → Prop) : ℕ := by
  classical
  exact (Finset.univ.filter C).card

private theorem q31 {n : ℕ} (C : Perm (Fin n) → Prop) :
    count C = q21 C := by
  classical
  unfold q21
  let s := Finset.univ.filter C
  change s.card = _
  rw [← Fintype.card_coe s]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun p => by simp [s])

private theorem q17 {n : ℕ} {C D : Perm (Fin n) → Prop} (e : Perm (Perm (Fin n)))
    (h : ∀ p, C p ↔ D (e p)) : count C = count D := by
  classical
  unfold count
  apply Finset.card_bijective e e.bijective
  simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using h

private noncomputable def q4 (n : ℕ) (v w : Fin 5 → Fin 5) : ℕ :=
  count (fun p : Perm (Fin n) => ¬ (Occurs p v ∨ Occurs p w))

private theorem q41 (n : ℕ) (v w : Fin 5 → Fin 5) :
    q4 n v w = count (fun p : Perm (Fin n) =>
      Avoids (oneLine p) (List.ofFn fun i => (v i).val) ∧
      Avoids (oneLine p) (List.ofFn fun i => (w i).val)) := by
  apply q17 (Equiv.refl _)
  intro p
  simp only [Equiv.refl_apply, not_or, occurs_iff, not_not]

private theorem q38 (n : ℕ) (v w : Fin 5 → Fin 5) :
    q4 n v w = q4 n (q13 v) (q13 w) := by
  apply q17 (q39 n).toPerm
  intro p
  change (¬ (Occurs p v ∨ Occurs p w)) ↔
    ¬ (Occurs (revComp p) (q13 v) ∨ Occurs (revComp p) (q13 w))
  rw [q53, q53]

private theorem count_inv (n : ℕ) (v w r s : Fin 5 → Fin 5)
    (hvr : Function.LeftInverse r v) (hrv : Function.RightInverse r v)
    (hws : Function.LeftInverse s w) (hsw : Function.RightInverse s w) :
    q4 n v w = q4 n r s := by
  let inv : Perm (Perm (Fin n)) := (show Function.Involutive (fun p : Perm (Fin n) => p.symm)
    from fun p => Equiv.symm_symm p).toPerm
  apply q17 inv
  intro p
  change (¬ (Occurs p v ∨ Occurs p w)) ↔ ¬ (Occurs p.symm r ∨ Occurs p.symm s)
  rw [q66 p v r hvr hrv, q66 p w s hws hsw]

private theorem sum_two_count (n : ℕ) :
    count (fun p : Perm (Fin n) => ¬ q1 2 true q22 p) =
    count (fun p : Perm (Fin n) => ¬ q1 2 false q22 p) := by
  rw [q31, q31]
  apply q62
  intro t width hm hw
  let e (left : Bool) :
      {v : {q : Perm (Fin t) // Fits width q} //
        ¬ q3 2 left (fun x => x.1.val < width x.2) v.val} ≃ Clean left width :=
    { toFun := fun q => ⟨q.val.val, q.val.property, (not_congr
        (q57 left width q.val.val q.val.property)).mp q.property⟩
      invFun := fun q => ⟨⟨q.val, q.property.1⟩, (not_congr
        (q57 left width q.val q.property.1)).mpr q.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (e true).trans ((ferrersPairEquiv t width hm hw).trans (e false).symm)

private theorem sum_one_count (n : ℕ) :
    count (fun p : Perm (Fin n) => ¬ q1 1 true q26 p) =
    count (fun p : Perm (Fin n) => ¬ q1 1 false q26 p) := by
  rw [q31, q31]
  apply q62
  intro t width hm hw
  let e (left : Bool) :
      {v : {q : Perm (Fin t) // Fits width q} //
        ¬ q3 1 left (fun x => x.1.val < width x.2) v.val} ≃ CleanOne left width :=
    { toFun := fun q => ⟨q.val.val, q.val.property, (not_congr
        (q58 left width q.val.val q.val.property)).mp q.property⟩
      invFun := fun q => ⟨⟨q.val, q.property.1⟩, (not_congr
        (q58 left width q.val q.property.1)).mpr q.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (e true).trans ((ferrersOneEquiv t width hm hw).trans (e false).symm)

private theorem q18 (v w : Fin 5 → Fin 5)
    (h : ∀ i, q13 v i = w i) : q13 v = w := funext h

theorem avoids_main (n : ℕ) : a n = b n := by
  classical
  have hThreeLeft : q4 n ![0,1,2,3,4] ![1,0,2,3,4] =
      count (fun p : Perm (Fin n) => ¬ q1 2 true q22 p) :=
    q17 (Equiv.refl _) fun p => (not_congr ((q60 true p).trans (three_left_iff p))).symm
  have hThreeRight : q4 n ![1,2,0,3,4] ![2,1,0,3,4] =
      count (fun p : Perm (Fin n) => ¬ q1 2 false q22 p) :=
    q17 (Equiv.refl _) fun p => (not_congr ((q60 false p).trans (three_right_iff p))).symm
  have hTwoLeft : q4 n ![0,1,3,4,2] ![0,1,4,3,2] =
      count (fun p : Perm (Fin n) => ¬ q1 1 true q26 p) :=
    q17 (Equiv.refl _) fun p => (not_congr ((q63 true p).trans (two_left_iff p))).symm
  have hTwoRight : q4 n ![1,0,3,4,2] ![1,0,4,3,2] =
      count (fun p : Perm (Fin n) => ¬ q1 1 false q26 p) :=
    q17 (Equiv.refl _) fun p => (not_congr ((q63 false p).trans (two_right_iff p))).symm
  calc
    a n = q4 n ![0,1,2,3,4] ![0,1,2,4,3] := by
      have ha : (List.ofFn fun i => (![0,1,2,3,4] i : Fin 5).val) = [0,1,2,3,4] := by decide
      have hb : (List.ofFn fun i => (![0,1,2,4,3] i : Fin 5).val) = [0,1,2,4,3] := by decide
      rw [q41, ha, hb]
      unfold a count
      apply congrArg Finset.card
      ext p
      simp only [Finset.mem_filter]
    _ = q4 n ![0,1,2,3,4] ![1,0,2,3,4] := by
      have ha := q18 ![0,1,2,3,4] ![0,1,2,3,4] (by intro i; fin_cases i <;> decide)
      have hb := q18 ![0,1,2,4,3] ![1,0,2,3,4] (by intro i; fin_cases i <;> decide)
      simpa only [ha, hb] using q38 n ![0,1,2,3,4] ![0,1,2,4,3]
    _ = q4 n ![1,2,0,3,4] ![2,1,0,3,4] :=
      hThreeLeft.trans ((sum_two_count n).trans hThreeRight.symm)
    _ = q4 n ![2,0,1,3,4] ![2,1,0,3,4] := by
      apply count_inv <;> intro i <;> fin_cases i <;> decide
    _ = q4 n ![0,1,3,4,2] ![0,1,4,3,2] := by
      have ha := q18 ![0,1,3,4,2] ![2,0,1,3,4] (by intro i; fin_cases i <;> decide)
      have hb := q18 ![0,1,4,3,2] ![2,1,0,3,4] (by intro i; fin_cases i <;> decide)
      symm
      simpa only [ha, hb] using q38 n ![0,1,3,4,2] ![0,1,4,3,2]
    _ = q4 n ![1,0,3,4,2] ![1,0,4,3,2] :=
      hTwoLeft.trans ((sum_one_count n).trans hTwoRight.symm)
    _ = q4 n ![2,0,1,4,3] ![2,1,0,4,3] := by
      have ha := q18 ![1,0,3,4,2] ![2,0,1,4,3] (by intro i; fin_cases i <;> decide)
      have hb := q18 ![1,0,4,3,2] ![2,1,0,4,3] (by intro i; fin_cases i <;> decide)
      simpa only [ha, hb] using q38 n ![1,0,3,4,2] ![1,0,4,3,2]
    _ = q46 n := by
      have ha : (List.ofFn fun i => (![2,0,1,4,3] i : Fin 5).val) = [2,0,1,4,3] := by decide
      have hb : (List.ofFn fun i => (![2,1,0,4,3] i : Fin 5).val) = [2,1,0,4,3] := by decide
      rw [q41, ha, hb]
      unfold count q46
      apply congrArg Finset.card
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact and_comm
    _ = b n := (b_eq_reversedB n).symm

end A224295

theorem OMA.solution : type_of% @OMA.S_oeis_a224295.main := by
  exact A224295.avoids_main
