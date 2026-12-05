import OMAStatements.S_oeis_a233162
import Mathlib

/-!
Proof of the conjectures of OEIS A233162 (the empirical recurrence of R. H. Hardin, and the g.f.
and closed form of C. Barker).

Method: an n X 1 array is a word; it is valid iff its first letter is 0, consecutive letters do not
clash, and each letter constrained by the row-major order rules has the required letter before it.
Appending a letter keeps a valid word valid exactly under a condition on the last letter and on
which of 1, 2, 3 already occur, a state among 72. The words are counted by the corresponding
transfer matrix; the order-3 recurrence is checked on the row vectors by kernel evaluation, and
the g.f. and closed form follow from it and the first values.
-/

namespace OMA.Helpers_a233162

open Finset OMA.S_oeis_a233162

section Gen
variable {K : ℕ} (M : Fin K → Fin K → ℤ)

def stepF (v : Fin K → ℤ) : Fin K → ℤ := fun j => ∑ i, M i j * v i

def itF : ℕ → (Fin K → ℤ) → (Fin K → ℤ)
  | 0, v => v
  | n + 1, v => stepF M (itF n v)

theorem itF_add (m n : ℕ) (v : Fin K → ℤ) : itF M (m + n) v = itF M m (itF M n v) := by
  induction m with
  | zero => simp [itF]
  | succ m ih => rw [show m + 1 + n = (m + n) + 1 by omega]; simp only [itF, ih]

theorem itF_lin (n : ℕ) (v : Fin K → ℤ) (j : Fin K) :
    itF M n v j = ∑ i, v i * itF M n (Pi.single i 1) j := by
  induction n generalizing j with
  | zero =>
    simp only [itF, Pi.single_apply]
    rw [Finset.sum_eq_single j (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
    simp
  | succ n ih =>
    simp only [itF, stepF]
    simp_rw [ih, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    ring

def stepL (v : List ℤ) : List ℤ := (List.finRange K).map fun j => ∑ i : Fin K, M i j * v.getD i 0

def itL : ℕ → List ℤ → List ℤ
  | 0, v => v
  | n + 1, v => stepL M (itL n v)

theorem getD_map_finRange (g : Fin K → ℤ) (j : Fin K) :
    ((List.finRange K).map g).getD j 0 = g j := by
  rw [List.getD_eq_getElem _ _ (by simp)]
  simp

theorem itL_eq (n : ℕ) (v : List ℤ) (j : Fin K) :
    (itL M n v).getD j 0 = itF M n (fun i => v.getD i 0) j := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    simp only [itL, itF, stepL, stepF]
    rw [getD_map_finRange]
    simp_rw [ih]

def basisL (i : Fin K) : List ℤ := (List.finRange K).map fun k => if k = i then 1 else 0

theorem basisL_getD (i k : Fin K) : (basisL i).getD k 0 = (Pi.single i (1 : ℤ) : Fin K → ℤ) k := by
  unfold basisL
  rw [getD_map_finRange, Pi.single_apply]

def stepR (g : Fin K → ℤ) : Fin K → ℤ := fun i => ∑ j, M i j * g j

def itR : ℕ → (Fin K → ℤ) → (Fin K → ℤ)
  | 0, g => g
  | t + 1, g => itR t (stepR M g)

theorem adj (t : ℕ) : ∀ (f v : Fin K → ℤ), ∑ j, f j * itF M t v j = ∑ i, itR M t f i * v i := by
  induction t with
  | zero => intro f v; rfl
  | succ t ih =>
    intro f v
    rw [show itR M (t + 1) f = itR M t (stepR M f) from rfl, ← ih]
    simp only [itF, stepF, stepR, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring

def stepRL (g : List ℤ) : List ℤ := (List.finRange K).map fun i => ∑ j : Fin K, M i j * g.getD j 0

def itRL : ℕ → List ℤ → List ℤ
  | 0, g => g
  | t + 1, g => itRL t (stepRL M g)

theorem itRL_eq (t : ℕ) : ∀ (g : List ℤ) (i : Fin K), (itRL M t g).getD i 0 = itR M t (fun j => g.getD j 0) i := by
  induction t with
  | zero => intro g i; rfl
  | succ t ih =>
    intro g i
    rw [show itRL M (t + 1) g = itRL M t (stepRL M g) from rfl, ih]
    show itR M t _ i = itR M t (stepR M _) i
    congr 1
    funext j
    rw [stepRL, getD_map_finRange]
    rfl

/-- the row vector of the recurrence `Σ_l cs_l u(n + m + l) = 0` -/
def chkL (cs fL : List ℤ) (m : ℕ) : Bool :=
  (List.finRange K).all fun i => (∑ l ∈ Finset.range cs.length, cs.getD l 0 * (itRL M (m + l) fL).getD i 0) == 0

theorem rec_of_check (cs fL : List ℤ) (m : ℕ) (h : chkL M cs fL m = true) (v : Fin K → ℤ) (n : ℕ) :
    ∑ l ∈ Finset.range cs.length, cs.getD l 0 * (∑ j : Fin K, fL.getD (j : ℕ) 0 * itF M (n + m + l) v j) = 0 := by
  unfold chkL at h
  simp only [List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq, itRL_eq] at h
  have e : ∀ l, ∑ j : Fin K, fL.getD (j : ℕ) 0 * itF M (n + m + l) v j =
      ∑ i, itR M (m + l) (fun j : Fin K => fL.getD (j : ℕ) 0) i * itF M n v i := by
    intro l; rw [show n + m + l = (m + l) + n by omega, itF_add, adj]
  simp only [e, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ => ?_
  have := h i
  calc ∑ l ∈ Finset.range cs.length, cs.getD l 0 * (itR M (m + l) (fun j : Fin K => fL.getD (j : ℕ) 0) i * itF M n v i)
      = (∑ l ∈ Finset.range cs.length, cs.getD l 0 * itR M (m + l) (fun j : Fin K => fL.getD (j : ℕ) 0) i) * itF M n v i := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun l _ => ?_; ring
    _ = 0 := by rw [this, zero_mul]

end Gen


/-- valid words -/
def GW {m : ℕ} (w : Fin m → Fin 8) : Prop :=
  (∀ i i' : Fin m, i'.val = i.val + 1 → ¬ clash (w i) (w i')) ∧ (∀ i : Fin m, i.val = 0 → w i = 0) ∧
  (∀ i, (w i = 2 ∨ w i = 3 ∨ w i = 4 ∨ w i = 5 ∨ w i = 6) → ∃ i' : Fin m, i'.val < i.val ∧ w i' = 1) ∧
  (∀ i, (w i = 3 ∨ w i = 4 ∨ w i = 5) → ∃ i' : Fin m, i'.val < i.val ∧ w i' = 2) ∧
  (∀ i, w i = 4 → ∃ i' : Fin m, i'.val < i.val ∧ w i' = 3)

instance {m : ℕ} : DecidablePred (@GW m) := fun w => by unfold GW; infer_instance

theorem fin1 (j : Fin 1) : (j : ℕ) = 0 := by have := j.2; omega

theorem before_iff {n : ℕ} (i' i : Fin n) (j' j : Fin 1) : before i' j' i j ↔ i'.val < i.val := by
  unfold before
  have := fin1 j; have := fin1 j'
  constructor
  · rintro (h | ⟨-, h⟩)
    · exact h
    · omega
  · exact Or.inl

theorem arr_iff {n : ℕ} (w : Fin n → Fin 8) :
    (noClash (fun i (_ : Fin 1) => w i) ∧ topLeftZero (fun i (_ : Fin 1) => w i) ∧
      oneBefore (fun i (_ : Fin 1) => w i) ∧ twoBefore (fun i (_ : Fin 1) => w i) ∧
      threeBefore (fun i (_ : Fin 1) => w i)) ↔ GW w := by
  unfold noClash topLeftZero oneBefore twoBefore threeBefore GW
  simp only [before_iff]
  constructor
  · rintro ⟨⟨-, h2, -, -⟩, h3, h4, h5, h6⟩
    refine ⟨fun i i' h => h2 i i' 0 h, fun i hi => h3 i 0 hi rfl, fun i hv => ?_, fun i hv => ?_, fun i hv => ?_⟩
    · obtain ⟨i', -, h, e⟩ := h4 i 0 hv; exact ⟨i', h, e⟩
    · obtain ⟨i', -, h, e⟩ := h5 i 0 hv; exact ⟨i', h, e⟩
    · obtain ⟨i', -, h, e⟩ := h6 i 0 hv; exact ⟨i', h, e⟩
  · rintro ⟨h2, h3, h4, h5, h6⟩
    refine ⟨⟨fun i j₁ j₂ h => absurd h (by rw [fin1 j₁, fin1 j₂]; omega), fun i₁ i₂ j h => h2 i₁ i₂ h,
      fun i₁ i₂ j₁ j₂ _ h => absurd h (by rw [fin1 j₁, fin1 j₂]; omega),
      fun i₁ i₂ j₁ j₂ _ h => absurd h (by rw [fin1 j₁, fin1 j₂]; omega)⟩,
      fun i j hi _ => h3 i hi, fun i j hv => ?_, fun i j hv => ?_, fun i j hv => ?_⟩
    · obtain ⟨i', h, e⟩ := h4 i hv; exact ⟨i', 0, h, e⟩
    · obtain ⟨i', h, e⟩ := h5 i hv; exact ⟨i', 0, h, e⟩
    · obtain ⟨i', h, e⟩ := h6 i hv; exact ⟨i', 0, h, e⟩

/-! appending a letter -/

theorem snoc_val {m : ℕ} (w : Fin m → Fin 8) (v : Fin 8) (i : Fin (m + 1)) :
    Fin.snoc (α := fun _ => Fin 8) w v i = if h : i.val < m then w ⟨i.val, h⟩ else v := by
  simp only [Fin.snoc]
  split_ifs <;> rfl

theorem before_snoc {m : ℕ} (P : Fin 8 → Prop) (u : Fin 8) (w : Fin m → Fin 8) (v : Fin 8) :
    (∀ i : Fin (m + 1), P (Fin.snoc (α := fun _ => Fin 8) w v i) →
        ∃ i' : Fin (m + 1), i'.val < i.val ∧ Fin.snoc (α := fun _ => Fin 8) w v i' = u) ↔
      (∀ i : Fin m, P (w i) → ∃ i' : Fin m, i'.val < i.val ∧ w i' = u) ∧ (P v → ∃ i, w i = u) := by
  simp only [snoc_val]
  constructor
  · intro h
    refine ⟨fun i hi => ?_, fun hv => ?_⟩
    · obtain ⟨i', h1, h2⟩ := h ⟨i.val, by omega⟩ (by simpa [i.2] using hi)
      have : i'.val < m := by simp only at h1; omega
      rw [dif_pos this] at h2
      exact ⟨⟨i'.val, this⟩, by simp only at h1 ⊢; omega, h2⟩
    · obtain ⟨i', h1, h2⟩ := h ⟨m, by omega⟩ (by simpa using hv)
      have : i'.val < m := by simp only at h1; omega
      rw [dif_pos this] at h2
      exact ⟨⟨i'.val, this⟩, h2⟩
  · rintro ⟨h1, h2⟩ i hi
    by_cases hm : i.val < m
    · rw [dif_pos hm] at hi
      obtain ⟨i', h3, h4⟩ := h1 ⟨i.val, hm⟩ hi
      refine ⟨⟨i'.val, by omega⟩, by simp only at h3 ⊢; omega, ?_⟩
      rw [dif_pos (by simp only; omega)]
      exact h4
    · rw [dif_neg hm] at hi
      obtain ⟨i', h4⟩ := h2 hi
      refine ⟨⟨i'.val, by omega⟩, by simp only; omega, ?_⟩
      rw [dif_pos (by simp only; omega)]
      exact h4

theorem clash_snoc {m : ℕ} (w : Fin m → Fin 8) (v : Fin 8) :
    (∀ i i' : Fin (m + 1), i'.val = i.val + 1 →
        ¬ clash (Fin.snoc (α := fun _ => Fin 8) w v i) (Fin.snoc (α := fun _ => Fin 8) w v i')) ↔
      (∀ i i' : Fin m, i'.val = i.val + 1 → ¬ clash (w i) (w i')) ∧
        (∀ h : 0 < m, ¬ clash (w ⟨m - 1, by omega⟩) v) := by
  simp only [snoc_val]
  constructor
  · intro h
    refine ⟨fun i i' hii => ?_, fun hm => ?_⟩
    · have := h ⟨i.val, by omega⟩ ⟨i'.val, by omega⟩ (by simp only; omega)
      rwa [dif_pos (show i.val < m from i.2), dif_pos (show i'.val < m from i'.2)] at this
    · have := h ⟨m - 1, by omega⟩ ⟨m, by omega⟩ (by simp only; omega)
      rwa [dif_pos (show m - 1 < m by omega), dif_neg (show ¬ m < m by omega)] at this
  · rintro ⟨h1, h2⟩ i i' hii
    have hi : i.val < m := by omega
    rw [dif_pos hi]
    by_cases hi' : i'.val < m
    · rw [dif_pos hi']; exact h1 ⟨i.val, hi⟩ ⟨i'.val, hi'⟩ hii
    · rw [dif_neg hi']
      have := h2 (by omega)
      have e : (⟨i.val, hi⟩ : Fin m) = ⟨m - 1, by omega⟩ := Fin.ext (by simp only; omega)
      rw [e]; exact this

theorem first_snoc {m : ℕ} (w : Fin m → Fin 8) (v : Fin 8) :
    (∀ i : Fin (m + 1), i.val = 0 → Fin.snoc (α := fun _ => Fin 8) w v i = 0) ↔
      (∀ i : Fin m, i.val = 0 → w i = 0) ∧ (m = 0 → v = 0) := by
  simp only [snoc_val]
  constructor
  · intro h
    refine ⟨fun i hi => ?_, fun hm => ?_⟩
    · have := h ⟨i.val, by omega⟩ hi
      rwa [dif_pos (show i.val < m from i.2)] at this
    · have := h ⟨0, by omega⟩ rfl
      rwa [dif_neg (show ¬ 0 < m by omega)] at this
  · rintro ⟨h1, h2⟩ i hi
    by_cases hm : i.val < m
    · rw [dif_pos hm]; exact h1 _ hi
    · rw [dif_neg hm]; exact h2 (by omega)

/-! the state: the last letter (8 for the empty word) and which of 1, 2, 3 occur -/

def lastL {m : ℕ} (w : Fin m → Fin 8) : ℕ := if h : 0 < m then (w ⟨m - 1, by omega⟩ : ℕ) else 8

theorem lastL_le {m : ℕ} (w : Fin m → Fin 8) : lastL w ≤ 8 := by
  unfold lastL; split_ifs
  · have := (w ⟨m - 1, by omega⟩).2; omega
  · rfl

def fl {m : ℕ} (w : Fin m → Fin 8) : ℕ :=
  (if ∃ i, w i = 1 then 1 else 0) + (if ∃ i, w i = 2 then 2 else 0) + (if ∃ i, w i = 3 then 4 else 0)

def st {m : ℕ} (w : Fin m → Fin 8) : Fin 72 :=
  ⟨lastL w + 9 * fl w, by have := lastL_le w; unfold fl; split_ifs <;> omega⟩

def dl (s : Fin 72) : ℕ := (s : ℕ) % 9
def df (s : Fin 72) : ℕ := (s : ℕ) / 9

theorem dl_st {m : ℕ} (w : Fin m → Fin 8) : dl (st w) = lastL w := by
  have := lastL_le w; unfold dl st; simp only; omega

theorem df_st {m : ℕ} (w : Fin m → Fin 8) : df (st w) = fl w := by
  have := lastL_le w; unfold df st; simp only; omega

theorem bit1_iff {m : ℕ} (w : Fin m → Fin 8) : fl w % 2 = 1 ↔ ∃ i, w i = 1 := by
  unfold fl; split_ifs <;> simp_all <;> omega
theorem bit2_iff {m : ℕ} (w : Fin m → Fin 8) : fl w / 2 % 2 = 1 ↔ ∃ i, w i = 2 := by
  unfold fl; split_ifs <;> simp_all <;> omega
theorem bit3_iff {m : ℕ} (w : Fin m → Fin 8) : fl w / 4 % 2 = 1 ↔ ∃ i, w i = 3 := by
  unfold fl; split_ifs <;> simp_all <;> omega

/-- the letter v may be appended to a word of state s -/
def cond (s : Fin 72) (v : Fin 8) : Prop :=
  (dl s = 8 → v = 0) ∧ (∀ h : dl s < 8, ¬ clash ⟨dl s, h⟩ v) ∧
  ((v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6) → df s % 2 = 1) ∧
  ((v = 3 ∨ v = 4 ∨ v = 5) → df s / 2 % 2 = 1) ∧ (v = 4 → df s / 4 % 2 = 1)

instance (s : Fin 72) : DecidablePred (cond s) := fun v => by unfold cond; infer_instance

def nf (s : Fin 72) (v : Fin 8) : ℕ :=
  (if df s % 2 = 1 ∨ v = 1 then 1 else 0) + (if df s / 2 % 2 = 1 ∨ v = 2 then 2 else 0) +
    (if df s / 4 % 2 = 1 ∨ v = 3 then 4 else 0)

def succ (s : Fin 72) (v : Fin 8) : Fin 72 :=
  ⟨(v : ℕ) + 9 * nf s v, by have := v.2; unfold nf; split_ifs <;> omega⟩

theorem has_snoc {m : ℕ} (w : Fin m → Fin 8) (v u : Fin 8) :
    (∃ i, Fin.snoc (α := fun _ => Fin 8) w v i = u) ↔ (∃ i, w i = u) ∨ v = u := by
  constructor
  · rintro ⟨i, hi⟩
    induction i using Fin.lastCases with
    | last => rw [Fin.snoc_last] at hi; exact Or.inr hi
    | cast i => rw [Fin.snoc_castSucc] at hi; exact Or.inl ⟨i, hi⟩
  · rintro (⟨i, hi⟩ | hv)
    · exact ⟨i.castSucc, by rw [Fin.snoc_castSucc]; exact hi⟩
    · exact ⟨Fin.last m, by rw [Fin.snoc_last]; exact hv⟩

theorem st_snoc {m : ℕ} (w : Fin m → Fin 8) (v : Fin 8) :
    st (Fin.snoc (α := fun _ => Fin 8) w v) = succ (st w) v := by
  apply Fin.ext
  show lastL (Fin.snoc (α := fun _ => Fin 8) w v) + 9 * fl (Fin.snoc (α := fun _ => Fin 8) w v) =
    (v : ℕ) + 9 * nf (st w) v
  have h1 : lastL (Fin.snoc (α := fun _ => Fin 8) w v) = v := by
    unfold lastL
    rw [dif_pos (by omega)]
    have : (⟨m + 1 - 1, by omega⟩ : Fin (m + 1)) = Fin.last m := Fin.ext (by simp)
    rw [this, Fin.snoc_last]
  have h2 : fl (Fin.snoc (α := fun _ => Fin 8) w v) = nf (st w) v := by
    unfold fl nf
    simp only [df_st, bit1_iff, bit2_iff, bit3_iff, has_snoc]
  rw [h1, h2]

theorem gw_snoc {m : ℕ} (w : Fin m → Fin 8) (v : Fin 8) :
    GW (Fin.snoc (α := fun _ => Fin 8) w v) ↔ GW w ∧ cond (st w) v := by
  unfold GW cond
  rw [clash_snoc, first_snoc, before_snoc (fun x => x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6) 1,
    before_snoc (fun x => x = 3 ∨ x = 4 ∨ x = 5) 2, before_snoc (fun x => x = 4) 3, dl_st, df_st,
    bit1_iff, bit2_iff, bit3_iff]
  have hl : (m = 0 → v = 0) ↔ (lastL w = 8 → v = 0) := by
    unfold lastL
    split_ifs with hm
    · have := (w ⟨m - 1, by omega⟩).2
      constructor
      · intro _ h; omega
      · intro _ h; omega
    · constructor
      · intro h _; exact h (by omega)
      · intro h _; exact h rfl
  have hc : (∀ h : 0 < m, ¬ clash (w ⟨m - 1, by omega⟩) v) ↔ (∀ h : lastL w < 8, ¬ clash ⟨lastL w, h⟩ v) := by
    unfold lastL
    split_ifs with hm
    · constructor
      · intro h _; exact h hm
      · intro h _; exact h (w ⟨m - 1, by omega⟩).2
    · constructor
      · intro _ h; omega
      · intro _ h; omega
  rw [hl, hc]
  tauto

/-! counting valid words by state -/

def cntW (m : ℕ) (s : Fin 72) : ℕ := (univ.filter fun w : Fin m → Fin 8 => GW w ∧ st w = s).card

theorem sum_fiber {m : ℕ} (g : Fin 72 → ℕ) :
    ∑ w : Fin m → Fin 8, (if GW w then g (st w) else 0) = ∑ s, cntW m s * g s := by
  rw [← Finset.sum_fiberwise (s := univ) (g := st) (f := fun w => if GW w then g (st w) else 0)]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [cntW, card_eq_sum_ones, Finset.sum_mul, one_mul, ← Finset.sum_filter]
  rw [show (univ.filter fun w : Fin m → Fin 8 => GW w ∧ st w = s) =
      ((univ.filter fun w : Fin m → Fin 8 => st w = s).filter fun w => GW w) by
    ext w; simp [and_comm]]
  refine Finset.sum_congr rfl fun w hw => ?_
  simp only [mem_filter] at hw
  rw [hw.1.2]

def MZ (s s' : Fin 72) : ℤ := ((univ.filter fun v : Fin 8 => cond s v ∧ succ s v = s').card : ℤ)

theorem cntW_succ (m : ℕ) (s' : Fin 72) : (cntW (m + 1) s' : ℤ) = ∑ s, MZ s s' * cntW m s := by
  have h1 : cntW (m + 1) s' = ∑ w : Fin m → Fin 8,
      (if GW w then (univ.filter fun v : Fin 8 => cond (st w) v ∧ succ (st w) v = s').card else 0) := by
    unfold cntW
    rw [card_filter, ← Fintype.sum_equiv (Fin.snocEquiv fun _ => Fin 8) _ _ (fun _ => rfl),
      Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    split_ifs with hm
    · rw [card_filter]
      refine Finset.sum_congr rfl fun v _ => ?_
      show (if GW (Fin.snoc (α := fun _ => Fin 8) w v) ∧ st (Fin.snoc (α := fun _ => Fin 8) w v) = s' then 1 else 0) = _
      simp only [st_snoc, gw_snoc, hm, true_and]
    · refine Finset.sum_eq_zero fun v _ => ?_
      show (if GW (Fin.snoc (α := fun _ => Fin 8) w v) ∧ st (Fin.snoc (α := fun _ => Fin 8) w v) = s' then 1 else 0) = 0
      simp only [gw_snoc, hm, false_and, if_false]
  rw [h1, sum_fiber (fun s => (univ.filter fun v : Fin 8 => cond s v ∧ succ s v = s').card)]
  push_cast
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [MZ]; ring

theorem cntW_zero (s : Fin 72) : cntW 0 s = if s = 8 then 1 else 0 := by
  have h : ∀ w : Fin 0 → Fin 8, st w = 8 := fun w => by
    apply Fin.ext; simp [st, lastL, fl]
  have hm : ∀ w : Fin 0 → Fin 8, GW w := fun w =>
    ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  unfold cntW
  split_ifs with hs
  · subst hs; rw [card_eq_one]
    refine ⟨Fin.elim0, ?_⟩
    ext w
    simp only [mem_filter, mem_univ, true_and, mem_singleton, h, hm]
    constructor <;> intro _ <;> first | exact funext fun i => i.elim0 | simp
  · rw [card_eq_zero, filter_eq_empty_iff]; intro w _ hw; rw [h] at hw; exact hs hw.2.symm

def e8 : Fin 72 → ℤ := fun s => if s = 8 then 1 else 0

theorem cnt_itF (m : ℕ) (s : Fin 72) : (cntW m s : ℤ) = itF MZ m e8 s := by
  induction m generalizing s with
  | zero => rw [cntW_zero, itF, e8]; split_ifs <;> simp
  | succ m ih => rw [cntW_succ, itF, stepF]; exact Finset.sum_congr rfl fun i _ => by rw [ih]

def wF : Fin 72 → ℤ := fun _ => 1

def U (t : ℕ) : ℤ := ∑ j : Fin 72, wF j * itF MZ t e8 j

theorem a_U (n : ℕ) : (a n : ℤ) = U n := by
  have h0 : a n = ((univ : Finset (Fin n → Fin 8)).filter fun w => GW w).card := by
    unfold a
    rw [← card_map ⟨fun w : Fin n → Fin 8 => fun i (_ : Fin 1) => w i, fun w w' h => funext fun i => congrFun (congrFun h i) 0⟩]
    congr 1
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_map, Function.Embedding.coeFn_mk]
    constructor
    · intro hx
      refine ⟨fun i => x i 0, ?_, ?_⟩
      · rw [← arr_iff]
        have e : (fun i (_ : Fin 1) => x i 0) = x := funext fun i => funext fun j => by rw [Subsingleton.elim j 0]
        rw [e]; exact hx
      · show (fun i (_ : Fin 1) => x i 0) = x
        exact funext fun i => funext fun j => by rw [Subsingleton.elim j 0]
    · rintro ⟨w, hw, rfl⟩
      exact (arr_iff w).mpr hw
  have h1 : ((univ : Finset (Fin n → Fin 8)).filter fun w => GW w).card =
      ∑ w : Fin n → Fin 8, (if GW w then (fun _ : Fin 72 => 1) (st w) else 0) := by
    rw [card_filter]
  rw [h0, h1, sum_fiber (fun _ : Fin 72 => 1)]
  push_cast
  unfold U
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [cnt_itF, wF]; ring

/-! sparse row iteration -/

def stepS (g : List ℤ) : List ℤ :=
  (List.finRange 72).map fun s => ∑ v : Fin 8, if cond s v then g.getD (succ s v : ℕ) 0 else 0

def itS : ℕ → List ℤ → List ℤ
  | 0, g => g
  | t + 1, g => itS t (stepS g)

theorem stepRL_eq (g : List ℤ) : stepRL MZ g = stepS g := by
  unfold stepRL stepS
  congr 1
  funext s
  unfold MZ
  simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases hv : cond s v
  · simp only [hv, true_and, if_true]
    rw [Finset.sum_ite_eq]
    simp
  · simp [hv]

theorem itRL_eq' (t : ℕ) : ∀ g : List ℤ, itRL MZ t g = itS t g := by
  induction t with
  | zero => intro g; rfl
  | succ t ih => intro g; rw [show itRL MZ (t + 1) g = itRL MZ t (stepRL MZ g) from rfl, ih, stepRL_eq]; rfl

def wL : List ℤ := (List.finRange 72).map wF

def L1 : List ℤ := [1, 2, 3, 3, 3, 3, 2, 1, 1, 3, 3, 4, 5, 5, 4, 3, 3, 1, 1, 2, 3, 3, 3, 3, 2, 1, 1, 5, 5, 5, 6, 6, 5, 5, 5, 1, 1, 2, 3, 3, 3, 3, 2, 1, 1, 3, 3, 4, 5, 5, 4, 3, 3, 1, 1, 2, 3, 3, 3, 3, 2, 1, 1, 6, 6, 6, 6, 6, 6, 6, 6, 1]

def L2 : List ℤ := [3, 2, 5, 5, 5, 5, 2, 3, 1, 11, 11, 12, 17, 17, 12, 11, 11, 3, 5, 2, 7, 7, 7, 7, 2, 5, 1, 26, 26, 26, 30, 30, 26, 26, 26, 5, 3, 2, 5, 5, 5, 5, 2, 3, 1, 12, 12, 12, 18, 18, 12, 12, 12, 3, 6, 2, 8, 8, 8, 8, 2, 6, 1, 36, 36, 36, 36, 36, 36, 36, 36, 6]

def L3 : List ℤ := [11, 6, 17, 17, 17, 17, 6, 11, 3, 48, 48, 44, 70, 70, 44, 48, 48, 11, 26, 10, 36, 36, 36, 36, 10, 26, 5, 140, 140, 140, 156, 156, 140, 140, 140, 26, 12, 6, 18, 18, 18, 18, 6, 12, 3, 60, 60, 48, 84, 84, 48, 60, 60, 12, 36, 12, 48, 48, 48, 48, 12, 36, 6, 216, 216, 216, 216, 216, 216, 216, 216, 36]

def L4 : List ℤ := [48, 22, 70, 70, 70, 70, 22, 48, 11, 236, 236, 192, 332, 332, 192, 236, 236, 48, 140, 52, 192, 192, 192, 192, 52, 140, 26, 776, 776, 776, 840, 840, 776, 776, 776, 140, 60, 24, 84, 84, 84, 84, 24, 60, 12, 336, 336, 240, 456, 456, 240, 336, 336, 60, 216, 72, 288, 288, 288, 288, 72, 216, 36, 1296, 1296, 1296, 1296, 1296, 1296, 1296, 1296, 216]

def L5 : List ℤ := [236, 96, 332, 332, 332, 332, 96, 236, 48, 1248, 1248, 944, 1720, 1720, 944, 1248, 1248, 236, 776, 280, 1056, 1056, 1056, 1056, 280, 776, 140, 4400, 4400, 4400, 4656, 4656, 4400, 4400, 4400, 776, 336, 120, 456, 456, 456, 456, 120, 336, 60, 1968, 1968, 1344, 2640, 2640, 1344, 1968, 1968, 336, 1296, 432, 1728, 1728, 1728, 1728, 432, 1296, 216, 7776, 7776, 7776, 7776, 7776, 7776, 7776, 7776, 1296]

theorem itS_succ' (t : ℕ) : ∀ g : List ℤ, itS (t + 1) g = stepS (itS t g) := by
  induction t with
  | zero => intro g; rfl
  | succ t ih => intro g; rw [show itS (t + 1 + 1) g = itS (t + 1) (stepS g) from rfl, ih]; rfl

theorem s0 : stepS wL = L1 := by decide +kernel
theorem s1 : stepS L1 = L2 := by decide +kernel
theorem s2 : stepS L2 = L3 := by decide +kernel
theorem s3 : stepS L3 = L4 := by decide +kernel
theorem s4 : stepS L4 = L5 := by decide +kernel

theorem i1 : itS 1 wL = L1 := by rw [itS_succ', show itS 0 wL = wL from rfl, s0]
theorem i2 : itS 2 wL = L2 := by rw [itS_succ', i1, s1]
theorem i3 : itS 3 wL = L3 := by rw [itS_succ', i2, s2]
theorem i4 : itS 4 wL = L4 := by rw [itS_succ', i3, s3]
theorem i5 : itS 5 wL = L5 := by rw [itS_succ', i4, s4]

theorem chkLit : (List.finRange 72).all (fun i => (-48 * L2.getD i 0 + 44 * L3.getD i 0 + -12 * L4.getD i 0 +
    1 * L5.getD i 0) == 0) = true := by decide +kernel

theorem chk : chkL MZ [-48, 44, -12, 1] wL 2 = true := by
  unfold chkL
  simp only [itRL_eq', List.length, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd,
    List.getD_cons_succ, List.getD_cons_zero]
  rw [i2, i3, i4, i5]
  exact chkLit

theorem U_eq (t : ℕ) : U t = (itS t wL).getD 8 0 := by
  unfold U
  rw [adj, Finset.sum_eq_single (8 : Fin 72) (fun b _ hb => by simp [e8, hb]) (by simp)]
  simp only [e8, if_true, mul_one]
  rw [← itRL_eq']
  have := itRL_eq MZ t wL 8
  rw [show ((8 : Fin 72) : ℕ) = 8 from rfl] at this
  rw [this]
  congr 1
  funext j
  rw [wL, getD_map_finRange]

theorem U_rec (k : ℕ) : -48 * U (k + 2) + 44 * U (k + 3) - 12 * U (k + 4) + U (k + 5) = 0 := by
  have := rec_of_check MZ _ _ 2 chk e8 k
  simp only [List.length, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, List.getD_cons_succ,
    List.getD_cons_zero] at this
  have hw : ∀ j : Fin 72, wL.getD (j : ℕ) 0 = wF j := fun j => by rw [wL, getD_map_finRange]
  simp only [hw] at this
  unfold U
  linear_combination this

theorem U_vals : U 1 = 1 ∧ U 2 = 1 ∧ U 3 = 3 ∧ U 4 = 11 := by
  simp only [U_eq, i1, i2, i3, i4]
  decide +kernel

theorem a_rec (n : ℕ) (hn : 4 < n) : (a n : ℤ) = 12 * a (n - 1) - 44 * a (n - 2) + 48 * a (n - 3) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := ⟨n - 5, by omega⟩
  simp only [show k + 5 - 1 = k + 4 by omega, show k + 5 - 2 = k + 3 by omega, show k + 5 - 3 = k + 2 by omega, a_U]
  linear_combination U_rec k

theorem vals : (a 1 : ℚ) = 1 ∧ (a 2 : ℚ) = 1 ∧ (a 3 : ℚ) = 3 ∧ (a 4 : ℚ) = 11 := by
  obtain ⟨u1, u2, u3, u4⟩ := U_vals
  have e : ∀ n, ((a n : ℤ) : ℚ) = (a n : ℚ) := fun n => by push_cast; rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← e, a_U, u1]; norm_num
  · rw [← e, a_U, u2]; norm_num
  · rw [← e, a_U, u3]; norm_num
  · rw [← e, a_U, u4]; norm_num

theorem a_recQ (n : ℕ) (hn : 4 < n) : (a n : ℚ) = 12 * a (n - 1) - 44 * a (n - 2) + 48 * a (n - 3) := by
  have := a_rec n hn
  exact_mod_cast this

theorem closed (n : ℕ) (hn : 1 < n) :
    (a n : ℚ) = ((2 : ℚ) ^ ((n : ℤ) - 6) * (90 + 9 * 2 ^ n + 2 * 3 ^ n)) / 9 := by
  have hz : ∀ m : ℕ, (2 : ℚ) ^ ((m : ℤ) - 6) = 2 ^ m / 64 := by
    intro m
    rw [zpow_sub₀ (by norm_num), zpow_natCast]; norm_num
  rw [hz]
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    obtain ⟨v1, v2, v3, v4⟩ := vals
    by_cases hs : n ≤ 4
    · interval_cases n
      · rw [v2]; norm_num
      · rw [v3]; norm_num
      · rw [v4]; norm_num
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := ⟨n - 5, by omega⟩
      rw [a_recQ (k + 5) (by omega)]
      simp only [show k + 5 - 1 = k + 4 by omega, show k + 5 - 2 = k + 3 by omega, show k + 5 - 3 = k + 2 by omega]
      rw [ih (k + 4) (by omega) (by omega), ih (k + 3) (by omega) (by omega), ih (k + 2) (by omega) (by omega)]
      ring

open PowerSeries in
theorem gf_eq : PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) *
        ((1 - 2 * X) * (1 - 4 * X) * (1 - 6 * X)) =
      X * (1 - 11 * X + 35 * X ^ 2 - 29 * X ^ 3) := by
  obtain ⟨v1, v2, v3, v4⟩ := vals
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℚ, f = fun n => if n = 0 then (0 : ℚ) else (a n : ℚ) := ⟨_, rfl⟩
  have g0 : f 0 = 0 := by simp [hf]
  have g1 : f 1 = 1 := by rw [hf]; simp only [one_ne_zero, if_false]; exact v1
  have g2 : f 2 = 1 := by rw [hf]; simp only [OfNat.ofNat_ne_zero, if_false]; exact v2
  have g3 : f 3 = 3 := by rw [hf]; simp only [OfNat.ofNat_ne_zero, if_false]; exact v3
  have g4 : f 4 = 11 := by rw [hf]; simp only [OfNat.ofNat_ne_zero, if_false]; exact v4
  have grec : ∀ k, 5 ≤ k → f k = 12 * f (k - 1) - 44 * f (k - 2) + 48 * f (k - 3) := by
    intro k hk
    rw [hf]; simp only [show k ≠ 0 by omega, show k - 1 ≠ 0 by omega, show k - 2 ≠ 0 by omega,
      show k - 3 ≠ 0 by omega, if_false]
    exact a_recQ k (by omega)
  rw [← hf]
  clear hf
  set F : PowerSeries ℚ := PowerSeries.mk f with hF
  have hD : F * ((1 - 2 * X) * (1 - 4 * X) * (1 - 6 * X)) = C (1 : ℚ) * (F * X ^ 0) - C (12 : ℚ) * (F * X ^ 1) +
      C (44 : ℚ) * (F * X ^ 2) - C (48 : ℚ) * (F * X ^ 3) := by
    simp only [map_ofNat, map_one]; ring
  have hN : (X * (1 - 11 * X + 35 * X ^ 2 - 29 * X ^ 3) : PowerSeries ℚ) =
      C (1 : ℚ) * X ^ 1 - C (11 : ℚ) * X ^ 2 + C (35 : ℚ) * X ^ 3 - C (29 : ℚ) * X ^ 4 := by
    simp only [map_ofNat, map_one]; ring
  rw [hD, hN]
  ext k
  simp only [map_sub, map_add, coeff_C_mul, coeff_mul_X_pow', hF, coeff_mk, Nat.sub_zero]
  rcases Nat.lt_or_ge k 5 with h | h
  · interval_cases k <;> simp only [coeff_C, g0, g1, g2, g3, g4] <;> norm_num
  · simp only [show 0 ≤ k by omega, show 1 ≤ k by omega, show 2 ≤ k by omega, show 3 ≤ k by omega,
      show 4 ≤ k by omega, coeff_C, show k - 1 ≠ 0 by omega, show k - 2 ≠ 0 by omega, show k - 3 ≠ 0 by omega,
      show k - 4 ≠ 0 by omega, if_true, if_false]
    linear_combination grec k h

end OMA.Helpers_a233162

open OMA.Helpers_a233162 in
theorem OMA.solution : type_of% @OMA.S_oeis_a233162.main :=
  ⟨a_rec, gf_eq, closed⟩
