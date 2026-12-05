import OMAStatements.S_mo_72699

/-!
The upper bound counts vertices where a path does not use exactly one edge in
a given direction. Each straight vertex contributes in both directions and each
endpoint in one. Along any row or column the number of such vertices has the
parity of the side length, since the edge bits begin and end at zero. At even
width, a pair of defect-free rows and a pair of defect-free columns would force
a four-cycle in the path.

The lower bound follows Ian Martin's answer to MathOverflow 72699. An L-shaped
border of thickness two extends a smaller path by exactly two straight vertices,
and a half-turn restores its terminal edge for the next extension.
-/

namespace OMA.MO72699

open Finset

/-- The cross-edge profile is indexed by the gap just before column `c`. The outer gaps
`0` and `n` are absent. A defect is a vertex whose left and right edge bits agree. -/
def q9 (e : ℕ → Bool) (n : ℕ) : ℕ :=
  ∑ c ∈ range n, if e c = e (c + 1) then 1 else 0

private theorem defects_mod_two (e : ℕ → Bool) (n : ℕ) :
    (q9 e n + if e 0 = e n then 0 else 1) % 2 = n % 2 := by
  induction n with
  | zero => simp [q9]
  | succ n ih =>
    have hrec : q9 e (n + 1) =
        q9 e n + (if e n = e (n + 1) then 1 else 0) := by
      simp only [q9, sum_range_succ]
    rw [hrec]
    generalize e 0 = a at ih ⊢
    generalize e n = b at ih ⊢
    generalize e (n + 1) = c
    cases a <;> cases b <;> cases c <;> simp at ih ⊢ <;> omega

private theorem defects_boundary (e : ℕ → Bool) (n : ℕ)
    (h : e 0 = e n) : q9 e n % 2 = n % 2 := by
  simpa only [h, if_true, add_zero] using defects_mod_two e n

private theorem q18 (e : ℕ → Bool) (n : ℕ) (hzero : e 0 = false)
    (hclean : q9 e n = 0) (c : ℕ) (hc : c ≤ n) :
    e c = decide (c % 2 = 1) := by
  induction c with
  | zero => simpa using hzero
  | succ c ih =>
    have bnd : c < n := by omega
    have hflip : e c ≠ e (c + 1) := by
      intro he
      have hle : (if e c = e (c + 1) then 1 else 0) ≤ q9 e n :=
        single_le_sum (f := fun x => if e x = e (x+1) then 1 else 0)
          (fun _ _ => Nat.zero_le _) (mem_range.mpr bnd)
      simp [he, hclean] at hle
    have hprior := ih (by omega)
    by_cases h : c % 2 = 1
    · simp only [h, decide_true] at hprior
      have hs : (c + 1) % 2 ≠ 1 := by omega
      have hnext : e (c + 1) = false := by
        cases he : e (c + 1) <;> simp_all
      simpa [hs] using hnext
    · have hs : (c + 1) % 2 = 1 := by omega
      simp only [h, decide_false] at hprior
      have hnext : e (c + 1) = true := by
        cases he : e (c + 1) <;> simp_all
      simpa [hs] using hnext

private theorem sum_range_pairs (f : ℕ → ℕ) (m : ℕ) :
    (∑ r ∈ range (2 * m), f r) =
      ∑ j ∈ range m, (f (2 * j) + f (2 * j + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega,
      sum_range_succ, sum_range_succ, ih, sum_range_succ]
    omega

private theorem exists_clean_pair (e : ℕ → ℕ → Bool) (n : ℕ) (heven : Even n)
    (hboundary : ∀ r < n, e r 0 = e r n)
    (hbound : (∑ r ∈ range n, q9 (e r) n) < n) :
    ∃ j : ℕ, 2 * j + 1 < n ∧ q9 (e (2 * j)) n = 0 ∧
      q9 (e (2 * j + 1)) n = 0 := by
  obtain ⟨m, hm⟩ := heven
  have heq : n = 2 * m := by omega
  clear hm
  subst n
  by_contra! hn
  have hh : ∀ j ∈ range m,
      2 ≤ q9 (e (2 * j)) (2 * m) + q9 (e (2 * j + 1)) (2 * m) := by
    intro j hj
    have hj' := mem_range.mp hj
    have h₁ : 2 * j < 2 * m := by omega
    have h₂ : 2 * j + 1 < 2 * m := by omega
    have ha := defects_boundary (e (2 * j)) (2 * m) (hboundary _ h₁)
    have hb := defects_boundary (e (2 * j + 1)) (2 * m) (hboundary _ h₂)
    have hc := hn j h₂
    omega
  have hs : 2 * m ≤ ∑ j ∈ range m, (q9 (e (2 * j)) (2 * m) +
      q9 (e (2 * j + 1)) (2 * m)) := by
    calc
      2 * m = ∑ _j ∈ range m, (2 : ℕ) := by simp [Nat.mul_comm]
      _ ≤ _ := sum_le_sum hh
  rw [sum_range_pairs] at hbound
  omega

/-- The horizontal and vertical edges of a vertex-linear path in the grid. The two directions
use the same gap indexing, so the row lemmas also apply to columns. -/
structure q19 (n : ℕ) where
  horiz : ℕ → ℕ → Bool
  vert : ℕ → ℕ → Bool
  horiz_zero : ∀ r < n, horiz r 0 = false
  horiz_end : ∀ r < n, horiz r n = false
  vert_zero : ∀ c < n, vert c 0 = false
  vert_end : ∀ c < n, vert c n = false
  no_square : ∀ x y : ℕ, x + 1 < n → y + 1 < n →
    horiz y (x + 1) = true → horiz (y + 1) (x + 1) = true →
    vert x (y + 1) = true → vert (x + 1) (y + 1) = true → False

def q7 {n : ℕ} (P : q19 n) : ℕ :=
  ∑ r ∈ range n, q9 (P.horiz r) n

def q11 {n : ℕ} (P : q19 n) : ℕ :=
  ∑ c ∈ range n, q9 (P.vert c) n

theorem odd_defect_count {n : ℕ} (P : q19 n) (hodd : n % 2 = 1) :
    n ≤ q7 P ∧ n ≤ q11 P := by
  have single (e : ℕ → ℕ → Bool) (h : ∀ r < n, e r 0 = e r n) :
      n ≤ ∑ r ∈ range n, q9 (e r) n := by
    have hs : ∀ r ∈ range n, 1 ≤ q9 (e r) n := by
      intro r hr
      have h' := defects_boundary (e r) n (h _ (mem_range.mp hr))
      omega
    calc
      n = ∑ _r ∈ range n, (1 : ℕ) := by simp
      _ ≤ _ := sum_le_sum hs
  exact ⟨single P.horiz (fun r hr => (P.horiz_zero r hr).trans (P.horiz_end r hr).symm),
    single P.vert (fun c hc => (P.vert_zero c hc).trans (P.vert_end c hc).symm)⟩

theorem even_defect_count {n : ℕ} (P : q19 n) (heven : Even n) :
    n ≤ q7 P ∨ n ≤ q11 P := by
  by_contra! hn
  obtain ⟨r, hr, hr₁, hr₂⟩ := exists_clean_pair P.horiz n heven
    (fun r hr => (P.horiz_zero r hr).trans (P.horiz_end r hr).symm) hn.1
  obtain ⟨c, hc, hc₁, hc₂⟩ := exists_clean_pair P.vert n heven
    (fun c hc => (P.vert_zero c hc).trans (P.vert_end c hc).symm) hn.2
  have h₁ := q18 (P.horiz (2 * r)) n (P.horiz_zero _ (by omega)) hr₁ (2 * c + 1) hc.le
  have h₂ := q18 (P.horiz (2 * r + 1)) n (P.horiz_zero _ hr) hr₂ (2 * c + 1) hc.le
  have h₃ := q18 (P.vert (2 * c)) n (P.vert_zero _ (by omega)) hc₁ (2 * r + 1) hr.le
  have h₄ := q18 (P.vert (2 * c + 1)) n (P.vert_zero _ hc) hc₂ (2 * r + 1) hr.le
  have hr' : (2 * r + 1) % 2 = 1 := by omega
  have hc' : (2 * c + 1) % 2 = 1 := by omega
  simp only [hr', hc', decide_true] at h₁ h₂ h₃ h₄
  exact P.no_square (2 * c) (2 * r) hc hr h₁ h₂ h₃ h₄

theorem turn_upper_bound {n : ℕ} (P : q19 n) (t : ℕ)
    (htotal : q7 P + q11 P + 2 * t + 2 = 2 * n ^ 2)
    (hH : q7 P + t ≤ n ^ 2) (hV : q11 P + t ≤ n ^ 2) :
    t ≤ if Even n then n ^ 2 - n else n ^ 2 - n - 1 := by
  by_cases h : Even n
  · simp only [h, if_true]
    have hh := even_defect_count P h
    omega
  · simp only [h, if_false]
    have hodd : n % 2 = 1 := by
      rw [Nat.even_iff] at h
      omega
    obtain ⟨hh, hv⟩ := odd_defect_count P hodd
    omega

end OMA.MO72699

namespace OMA.MO72699

open Finset OMA.S_mo_72699

abbrev Point := ℤ × ℤ

def point (l : List Point) (i : ℕ) : Point := l.getD i 0

theorem point_mem {l : List Point} {i : ℕ} (hi : i < l.length) : point l i ∈ l := by
  rw [point, List.getD_eq_getElem _ _ hi]
  exact List.getElem_mem hi

theorem point_inj {l : List Point} (hl : l.Nodup) {i j : ℕ}
    (hi : i < l.length) (hj : j < l.length) (h : point l i = point l j) : i = j :=
  (List.getD_inj hi hj hl).mp h

theorem point_step {l : List Point} {n : ℕ} (hl : IsHamPath n l) {i : ℕ}
    (hi : i + 1 < l.length) :
    |(point l i).1 - (point l (i + 1)).1| + |(point l i).2 - (point l (i + 1)).2| = 1 := by
  have chain := hl.2.2.2
  change l.IsChain _ at chain
  rw [List.isChain_iff_getElem] at chain
  simpa only [point, List.getD_eq_getElem _ _ hi,
    List.getD_eq_getElem _ _ (show i < l.length by omega)] using chain i hi

theorem manhattan_one {a b : Point}
    (h : |a.1 - b.1| + |a.2 - b.2| = 1) :
    (b.1 = a.1 - 1 ∧ b.2 = a.2) ∨
    (b.1 = a.1 + 1 ∧ b.2 = a.2) ∨
    (b.1 = a.1 ∧ b.2 = a.2 - 1) ∨
    (b.1 = a.1 ∧ b.2 = a.2 + 1) := by
  by_cases hx : 0 ≤ a.1 - b.1 <;> by_cases hy : 0 ≤ a.2 - b.2
  · rw [abs_of_nonneg hx, abs_of_nonneg hy] at h
    omega
  · rw [abs_of_nonneg hx, abs_of_neg (lt_of_not_ge hy)] at h
    omega
  · rw [abs_of_neg (lt_of_not_ge hx), abs_of_nonneg hy] at h
    omega
  · rw [abs_of_neg (lt_of_not_ge hx), abs_of_neg (lt_of_not_ge hy)] at h
    omega

/-- Two grid points are linked if the Hamilton path traverses their edge in either direction. -/
def used (l : List Point) (p q : Point) : Prop :=
  ∃ i : ℕ, i + 1 < l.length ∧
    ((point l i = p ∧ point l (i + 1) = q) ∨ (point l i = q ∧ point l (i + 1) = p))

theorem used_symm {l : List Point} {p q : Point} : used l p q ↔ used l q p := by
  simp only [used, or_comm]

theorem used_mem {l : List Point} {p q : Point} (h : used l p q) : p ∈ l ∧ q ∈ l := by
  obtain ⟨i, hi, he | he⟩ := h
  · exact ⟨he.1 ▸ point_mem (by omega : i < l.length), he.2 ▸ point_mem hi⟩
  · exact ⟨he.2 ▸ point_mem hi, he.1 ▸ point_mem (by omega : i < l.length)⟩

theorem used_at {l : List Point} (hnd : l.Nodup) {i : ℕ} (hi : i < l.length) (q : Point) :
    used l (point l i) q ↔
      (0 < i ∧ point l (i - 1) = q) ∨ (i + 1 < l.length ∧ point l (i + 1) = q) := by
  constructor
  · rintro ⟨j, hj, he | he⟩
    · have hij : j = i := point_inj hnd (by omega) hi he.1
      subst j
      exact Or.inr ⟨hj, he.2⟩
    · have hij : j + 1 = i := point_inj hnd hj hi he.2
      exact Or.inl ⟨by omega,
        (congrArg (point l) (show i - 1 = j by omega)).trans he.1⟩
  · rintro (⟨h, he⟩ | ⟨h, he⟩)
    · refine ⟨i - 1, by omega, Or.inr ⟨he, ?_⟩⟩
      exact congrArg (point l) (by omega)
    · exact ⟨i, h, Or.inl ⟨rfl, he⟩⟩

theorem used_rank {l : List Point} (hnd : l.Nodup) {i j : ℕ}
    (hi : i < l.length) (hj : j < l.length) (h : used l (point l i) (point l j)) :
    i + 1 = j ∨ j + 1 = i := by
  rcases (used_at hnd hi _).mp h with ⟨hpos, he⟩ | ⟨hplus, he⟩
  · have hh := point_inj hnd (by omega) hj he
    exact Or.inr (by omega)
  · exact Or.inl (point_inj hnd hplus hj he)

noncomputable def q26 (l : List Point) (r c : ℕ) : Bool :=
  haveI := Classical.propDecidable
  decide (used l ((c : ℤ) - 1, r) (c, r))

noncomputable def q24 (l : List Point) (c r : ℕ) : Bool :=
  haveI := Classical.propDecidable
  decide (used l (c, (r : ℤ) - 1) (c, r))

theorem horiz_true {l : List Point} {r c : ℕ} :
    q26 l r c = true ↔ used l ((c : ℤ) - 1, r) (c, r) := by
  simp [q26]

theorem vert_true {l : List Point} {c r : ℕ} :
    q24 l c r = true ↔ used l (c, (r : ℤ) - 1) (c, r) := by
  simp [q24]

private theorem no_four_cycle {l : List Point} (hnd : l.Nodup) {a b c d : Point}
    (hac : a ≠ c) (hbd : b ≠ d) (ab : used l a b) (bc : used l b c)
    (cd : used l c d) (da : used l d a) : False := by
  obtain ⟨i, hi, hi'⟩ := List.mem_iff_getElem.mp (used_mem ab).1
  obtain ⟨j, hj, hj'⟩ := List.mem_iff_getElem.mp (used_mem ab).2
  obtain ⟨k, hk, hk'⟩ := List.mem_iff_getElem.mp (used_mem bc).2
  obtain ⟨q, hq, hq'⟩ := List.mem_iff_getElem.mp (used_mem cd).2
  have ha : point l i = a := (List.getD_eq_getElem l _ hi).trans hi'
  have hb : point l j = b := (List.getD_eq_getElem l _ hj).trans hj'
  have hc : point l k = c := (List.getD_eq_getElem l _ hk).trans hk'
  have hd : point l q = d := (List.getD_eq_getElem l _ hq).trans hq'
  have h₁ := used_rank hnd hi hj (by rwa [ha, hb])
  have h₂ := used_rank hnd hj hk (by rwa [hb, hc])
  have h₃ := used_rank hnd hk hq (by rwa [hc, hd])
  have h₄ := used_rank hnd hq hi (by rwa [hd, ha])
  have hneq₁ : i ≠ k := by
    intro hh
    exact hac (ha.symm.trans ((congrArg (point l) hh).trans hc))
  have hneq₂ : j ≠ q := by
    intro hh
    exact hbd (hb.symm.trans ((congrArg (point l) hh).trans hd))
  omega

noncomputable def profiles {n : ℕ} {l : List Point} (hl : IsHamPath n l) : q19 n where
  horiz := q26 l
  vert := q24 l
  horiz_zero := by
    intro r _
    cases h : q26 l r 0
    · rfl
    · have hg := hl.2.2.1 _ (used_mem (horiz_true.mp h)).1
      unfold InGrid at hg
      norm_num at hg
  horiz_end := by
    intro r _
    cases h : q26 l r n
    · rfl
    · have hg := hl.2.2.1 _ (used_mem (horiz_true.mp h)).2
      unfold InGrid at hg
      omega
  vert_zero := by
    intro c _
    cases h : q24 l c 0
    · rfl
    · have hg := hl.2.2.1 _ (used_mem (vert_true.mp h)).1
      unfold InGrid at hg
      norm_num at hg
  vert_end := by
    intro c _
    cases h : q24 l c n
    · rfl
    · have hg := hl.2.2.1 _ (used_mem (vert_true.mp h)).2
      unfold InGrid at hg
      omega
  no_square := by
    intro x y _ _ t b a d
    have e₁ : used l (x, y) ((x : ℤ) + 1, y) := by
      convert horiz_true.mp t using 3 <;> push_cast <;> ring
    have e₂ : used l ((x : ℤ) + 1, y) ((x : ℤ) + 1, (y : ℤ) + 1) := by
      convert vert_true.mp d using 3 <;> push_cast <;> ring
    have e₃ : used l (x, (y : ℤ) + 1) ((x : ℤ) + 1, (y : ℤ) + 1) := by
      convert horiz_true.mp b using 3 <;> push_cast <;> ring
    have e₄ : used l (x, y) (x, (y : ℤ) + 1) := by
      convert vert_true.mp a using 3 <;> push_cast <;> ring
    exact no_four_cycle hl.1 (by simp) (by simp) e₁ e₂ (used_symm.mp e₃) (used_symm.mp e₄)

end OMA.MO72699

namespace OMA.MO72699

open Finset OMA.S_mo_72699

private noncomputable def q15 (l : List Point) (p q : Point) : Bool :=
  haveI := Classical.propDecidable
  decide (used l p q)

private def hFault (e : Point → Bool) (p : Point) : ℕ :=
  if e (p.1 - 1, p.2) = e (p.1 + 1, p.2) then 1 else 0

private def vFault (e : Point → Bool) (p : Point) : ℕ :=
  if e (p.1, p.2 - 1) = e (p.1, p.2 + 1) then 1 else 0

noncomputable def q27 (l : List Point) (p : Point) : ℕ :=
  hFault (q15 l p) p

noncomputable def q25 (l : List Point) (p : Point) : ℕ :=
  vFault (q15 l p) p

private theorem hFault_eq_profile (l : List Point) (x y : ℕ) :
    q27 l (x, y) = if q26 l y x = q26 l y (x + 1) then 1 else 0 := by
  have hc₁ : q15 l (x, y) ((x : ℤ) - 1, y) = q26 l y x :=
    decide_eq_decide.mpr used_symm
  have hc₂ : q15 l (x, y) ((x : ℤ) + 1, y) = q26 l y (x + 1) := by
    have hx : ((x + 1 : ℕ) : ℤ) = (x : ℤ) + 1 := by omega
    have hx' : ((x + 1 : ℕ) : ℤ) - 1 = (x : ℤ) := by omega
    unfold q15 q26
    exact decide_eq_decide.mpr (by rw [hx', hx])
  simp [q27, hFault, hc₁, hc₂]

private theorem vFault_eq_profile (l : List Point) (x y : ℕ) :
    q25 l (x, y) = if q24 l x y = q24 l x (y + 1) then 1 else 0 := by
  have hc₁ : q15 l (x, y) (x, (y : ℤ) - 1) = q24 l x y :=
    decide_eq_decide.mpr used_symm
  have hc₂ : q15 l (x, y) (x, (y : ℤ) + 1) = q24 l x (y + 1) := by
    have hy : ((y + 1 : ℕ) : ℤ) = (y : ℤ) + 1 := by omega
    have hy' : ((y + 1 : ℕ) : ℤ) - 1 = (y : ℤ) := by omega
    unfold q15 q24
    exact decide_eq_decide.mpr (by rw [hy', hy])
  simp [q25, vFault, hc₁, hc₂]

private theorem four_neighbors {a b : Point}
    (h : |a.1 - b.1| + |a.2 - b.2| = 1) :
    b = (a.1 - 1, a.2) ∨ b = (a.1 + 1, a.2) ∨
      b = (a.1, a.2 - 1) ∨ b = (a.1, a.2 + 1) := by
  simpa only [Prod.ext_iff] using manhattan_one h

def q6 (P : Prop) [Decidable P] : ℕ := if P then 1 else 0

private theorem two_neighbors_classify (u a b : Point)
    (ha : |u.1 - a.1| + |u.2 - a.2| = 1) (hb : |u.1 - b.1| + |u.2 - b.2| = 1)
    (hab : a ≠ b) (e : Point → Bool) (he : ∀ q, e q = decide (a = q ∨ b = q)) :
    hFault e u + vFault e u + 2 * q6 (b - u ≠ u - a) = 2 ∧
      hFault e u + q6 (b - u ≠ u - a) ≤ 1 ∧
      vFault e u + q6 (b - u ≠ u - a) ≤ 1 := by
  rcases four_neighbors ha with h | h | h | h <;>
    rcases four_neighbors hb with h' | h' | h' | h' <;>
    subst a <;> subst b <;> try contradiction
  all_goals
    simp only [hFault, vFault, he, q6, Prod.sub_def, Prod.mk.injEq]
    norm_num <;> simp_all <;> omega

private theorem one_neighbor_classify (u a : Point) (ha : |u.1 - a.1| + |u.2 - a.2| = 1)
    (e : Point → Bool) (he : ∀ q, e q = decide (a = q)) :
    hFault e u + vFault e u = 1 ∧ hFault e u ≤ 1 ∧ vFault e u ≤ 1 := by
  rcases four_neighbors ha with h | h | h | h <;>
    subst a <;> simp only [hFault, vFault, he, Prod.mk.injEq] <;> norm_num <;>
    split_ifs <;> simp_all <;> omega

def turnAt (l : List Point) (i : ℕ) : ℕ :=
  q6 (0 < i ∧ i + 1 < l.length ∧ point l (i + 1) - point l i ≠ point l i - point l (i - 1))

def endAt (l : List Point) (i : ℕ) : ℕ :=
  q6 (i = 0 ∨ i + 1 = l.length)

theorem classify_at {n : ℕ} {l : List Point} (hl : IsHamPath n l)
    (hln : 2 ≤ l.length) {i : ℕ} (hi : i < l.length) :
    q27 l (point l i) + q25 l (point l i) + 2 * turnAt l i + endAt l i = 2 ∧
      q27 l (point l i) + turnAt l i ≤ 1 ∧ q25 l (point l i) + turnAt l i ≤ 1 := by
  by_cases hp : 0 < i
  · have hprev : i - 1 + 1 = i := by omega
    have ha := point_step hl (i := i - 1) (by omega)
    rw [hprev, abs_sub_comm (point l (i - 1)).1, abs_sub_comm (point l (i - 1)).2] at ha
    by_cases hn : i + 1 < l.length
    · have hab : point l (i - 1) ≠ point l (i + 1) := by
        intro he
        have ht := point_inj hl.1 (by omega) hn he
        omega
      have he (q : Point) : q15 l (point l i) q =
          decide (point l (i - 1) = q ∨ point l (i + 1) = q) :=
        decide_eq_decide.mpr (by rw [used_at hl.1 hi]; simp [hp, hn])
      have hnonend : ¬ (i = 0 ∨ i + 1 = l.length) := by omega
      simpa only [q27, q25, turnAt, endAt, hp, hn, true_and,
        q6, hnonend, if_false, add_zero] using
        two_neighbors_classify _ _ _ ha (point_step hl hn) hab _ he
    · have he (q : Point) : q15 l (point l i) q = decide (point l (i - 1) = q) :=
        decide_eq_decide.mpr (by rw [used_at hl.1 hi]; simp [hp, hn])
      have hend : i + 1 = l.length := by omega
      obtain ⟨h₁, h₂, h₃⟩ := one_neighbor_classify _ _ ha _ he
      have ht : turnAt l i = 0 := by simp [turnAt, q6, hn]
      have he' : endAt l i = 1 := by simp [endAt, q6, hend]
      simp only [q27, q25, ht, he', mul_zero, add_zero]
      exact ⟨by omega, h₂, h₃⟩
  · have hz : i = 0 := by omega
    have hn : i + 1 < l.length := by omega
    have he (q : Point) : q15 l (point l i) q = decide (point l (i + 1) = q) :=
      decide_eq_decide.mpr (by rw [used_at hl.1 hi]; simp [hp, hn])
    obtain ⟨h₁, h₂, h₃⟩ := one_neighbor_classify _ _ (point_step hl hn) _ he
    have ht : turnAt l i = 0 := by simp [turnAt, q6, hp]
    have he' : endAt l i = 1 := by simp [endAt, q6, hz]
    simp only [q27, q25, ht, he', mul_zero, add_zero]
    exact ⟨by omega, h₂, h₃⟩

private def toPoint : ℕ × ℕ ↪ Point where
  toFun q := (q.1, q.2)
  inj' := by intro a b h; cases a; cases b; simpa [Prod.mk.injEq] using h

private def gridFinset (n : ℕ) : Finset Point := ((range n) ×ˢ (range n)).map toPoint

private theorem mem_grid_iff {n : ℕ} {p : Point} : p ∈ gridFinset n ↔ InGrid n p := by
  rcases p with ⟨x,y⟩
  constructor
  · rintro h
    obtain ⟨⟨a,b⟩, hab, h⟩ := mem_map.mp h
    have ha := (mem_product.mp hab).1
    have hb := (mem_product.mp hab).2
    have hx : (a : ℤ) = x := congrArg Prod.fst h
    have hy : (b : ℤ) = y := congrArg Prod.snd h
    subst x
    subst y
    unfold InGrid
    simp only [mem_range] at ha hb
    omega
  · rintro ⟨hx₀, hx₁, hy₀, hy₁⟩
    apply mem_map.mpr
    refine ⟨(x.toNat,y.toNat), mem_product.mpr ⟨mem_range.mpr (by omega), mem_range.mpr (by omega)⟩, ?_⟩
    exact Prod.ext (Int.toNat_of_nonneg hx₀) (Int.toNat_of_nonneg hy₀)

private theorem point_image_eq_grid {n : ℕ} {l : List Point} (hl : IsHamPath n l) :
    ((range l.length).image (point l)) = gridFinset n := by
  have hi : Set.InjOn (point l) (↑(range l.length)) := by
    intro a ha b hb hab
    exact point_inj hl.1 (mem_range.mp ha) (mem_range.mp hb) hab
  apply eq_of_subset_of_card_le
  · intro a ha
    obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
    exact mem_grid_iff.mpr (hl.2.2.1 _ (point_mem (mem_range.mp hi)))
  · rw [card_image_of_injOn hi, card_range, hl.2.1]
    simp [gridFinset, pow_two]

theorem grid_sum_eq_path_sum {n : ℕ} {l : List Point} (hl : IsHamPath n l) (f : Point → ℕ) :
    (∑ x ∈ range n, ∑ y ∈ range n, f (x, y)) =
      ∑ i ∈ range l.length, f (point l i) := by
  have hprod : (∑ p ∈ (range n) ×ˢ (range n), f (toPoint p)) =
      ∑ x ∈ range n, ∑ y ∈ range n, f (x, y) := by
    rw [sum_product]
    rfl
  rw [← hprod]
  have h₁ : (∑ p ∈ gridFinset n, f p) =
      ∑ p ∈ (range n) ×ˢ (range n), f (toPoint p) := sum_map _ _ _
  rw [← h₁, ← point_image_eq_grid hl, sum_image]
  intro a ha b hb hab
  exact point_inj hl.1 (mem_range.mp ha) (mem_range.mp hb) hab

private theorem horizontal_sum {n : ℕ} {l : List Point} (hl : IsHamPath n l) :
    q7 (profiles hl) = ∑ i ∈ range l.length, q27 l (point l i) := by
  rw [← grid_sum_eq_path_sum hl, sum_comm]
  simp only [hFault_eq_profile, q7, profiles, q9]
  rfl

private theorem vertical_sum {n : ℕ} {l : List Point} (hl : IsHamPath n l) :
    q11 (profiles hl) = ∑ i ∈ range l.length, q25 l (point l i) := by
  rw [← grid_sum_eq_path_sum hl]
  simp only [vFault_eq_profile, q11, profiles, q9]
  rfl

private theorem stair_sum_decompose (f : ℕ → ℕ) (m : ℕ) :
    (∑ i ∈ range (m + 2), f i) = f 0 + (∑ i ∈ range m, f (i + 1)) + f (m + 1) := by
  rw [show m + 2 = (m + 1) + 1 by omega, sum_range_succ, sum_range_succ']
  omega

private theorem sum_endAt (l : List Point) (hl : 2 ≤ l.length) :
    (∑ i ∈ range l.length, endAt l i) = 2 := by
  let m := l.length - 2
  have hm : l.length = m + 2 := by omega
  conv_lhs => rw [hm]
  rw [stair_sum_decompose]
  have hz : (∑ i ∈ range m, endAt l (i + 1)) = 0 := by
    apply sum_eq_zero
    intro i hi
    have hi' := mem_range.mp hi
    have hs : ¬ (i + 1 = 0 ∨ (i + 1) + 1 = l.length) := by omega
    simp only [endAt, q6, hs, if_false]
  have hf : endAt l (m + 1) = 1 := by
    simp [endAt, q6, hm]
  rw [hz, hf]
  simp [endAt, q6]

private theorem sum_turnAt (l : List Point) (hl : 2 ≤ l.length) :
    (∑ i ∈ range l.length, turnAt l i) = turns l := by
  let m := l.length - 2
  have hm : l.length = m + 2 := by omega
  conv_lhs => rw [hm]
  rw [stair_sum_decompose]
  have hf : turnAt l (m + 1) = 0 := by
    simp [turnAt, q6, hm]
  have hzero : turnAt l 0 = 0 := by simp [turnAt, q6]
  rw [hzero, hf, zero_add, add_zero]
  unfold turns
  rw [card_filter]
  change (∑ i ∈ range m, turnAt l (i + 1)) =
    ∑ i ∈ range m, if l.getD (i + 2) 0 - l.getD (i + 1) 0 ≠
      l.getD (i + 1) 0 - l.getD i 0 then 1 else 0
  apply sum_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  have hp : 0 < i + 1 := by omega
  have hn : i + 1 + 1 < l.length := by omega
  simp only [turnAt, q6, point, hp, hn, true_and, Nat.add_sub_cancel, Nat.add_assoc]

theorem registered_upper_bound {n : ℕ} (hn : 2 ≤ n) {l : List Point} (hl : IsHamPath n l) :
    turns l ≤ f n := by
  have hln : 2 ≤ l.length := by
    rw [hl.2.1]
    nlinarith
  have hv (i : ℕ) (hi : i ∈ range l.length) := classify_at hl hln (mem_range.mp hi)
  have hsum :
      (∑ i ∈ range l.length,
        (q27 l (point l i) + q25 l (point l i) + 2 * turnAt l i + endAt l i)) =
        2 * l.length := by
    calc
      _ = ∑ _ ∈ range l.length, 2 := sum_congr rfl fun i hi => (hv i hi).1
      _ = _ := by simp [Nat.mul_comm]
  simp only [sum_add_distrib, ← mul_sum, sum_turnAt l hln, sum_endAt l hln] at hsum
  have hle (E : Point → ℕ) (he : ∀ i ∈ range l.length, E (point l i) + turnAt l i ≤ 1) :
      (∑ i ∈ range l.length, E (point l i)) + turns l ≤ l.length := by
    rw [← sum_turnAt l hln, ← sum_add_distrib]
    calc
      _ ≤ ∑ _i ∈ range l.length, (1 : ℕ) := sum_le_sum he
      _ = _ := by simp
  have hH := hle (q27 l) (fun i hi => (hv i hi).2.1)
  have hV := hle (q25 l) (fun i hi => (hv i hi).2.2)
  have len := hl.2.1
  rw [← horizontal_sum hl, ← vertical_sum hl, len] at hsum
  rw [← horizontal_sum hl, len] at hH
  rw [← vertical_sum hl, len] at hV
  exact turn_upper_bound (profiles hl) (turns l) hsum hH hV

end OMA.MO72699

namespace OMA.MO72699

open Finset OMA.S_mo_72699

private def q4 (m k : ℕ) : Point :=
  ((m + (k + k / 2) % 2 : ℕ), (k / 2 : ℕ))

private def q2 (m k : ℕ) : Point :=
  let x := m - 1 - k / 2
  (x, (m + (k + x) % 2 : ℕ))

private def q8 (m k : ℕ) : Point :=
  if m % 2 = 0 then
    if k = 0 then (m, m)
    else if k = 1 then ((m : ℤ) + 1, m)
    else if k = 2 then ((m : ℤ) + 1, (m : ℤ) + 1)
    else (m, (m : ℤ) + 1)
  else
    if k = 0 then ((m : ℤ) + 1, m)
    else if k = 1 then ((m : ℤ) + 1, (m : ℤ) + 1)
    else if k = 2 then (m, (m : ℤ) + 1)
    else (m, m)

/-- The old path's last two vertices followed by the new L-shaped border. -/
def q1 (m k : ℕ) : Point :=
  if k = 0 then ((m : ℤ) - 1, 1)
  else if k = 1 then ((m : ℤ) - 1, 0)
  else if k < 2 * m + 2 then q4 m (k - 2)
  else if k < 2 * m + 6 then q8 m (k - (2 * m + 2))
  else q2 m (k - (2 * m + 6))

def q5 (m : ℕ) : List Point :=
  List.ofFn fun i : Fin (4 * m + 4) => q1 m (i.val + 2)

def q3 (m : ℕ) : List Point :=
  List.ofFn fun i : Fin (4 * m + 6) => q1 m i.val

theorem q23 (m : ℕ) :
    q3 m = [((m : ℤ) - 1, 1), ((m : ℤ) - 1, 0)] ++ q5 m := by
  unfold q3
  rw [List.ofFn_succ, List.ofFn_succ]
  simp [q1, q5, Fin.val_succ, List.cons_append, Nat.add_assoc]

private theorem q28 {m k : ℕ} (hk : k < 2 * m) :
    (m : ℤ) ≤ (q4 m k).1 ∧ (q4 m k).1 < (m : ℤ) + 2 ∧
      0 ≤ (q4 m k).2 ∧ (q4 m k).2 < m := by
  unfold q4
  push_cast
  omega

private theorem q21 {m k : ℕ} (hk : k < 2 * m) :
    0 ≤ (q2 m k).1 ∧ (q2 m k).1 < m ∧
      (m : ℤ) ≤ (q2 m k).2 ∧ (q2 m k).2 < (m : ℤ) + 2 := by
  unfold q2
  dsimp
  omega

private theorem q20 {m k : ℕ} :
    (m : ℤ) ≤ (q8 m k).1 ∧ (q8 m k).1 < (m : ℤ) + 2 ∧
      (m : ℤ) ≤ (q8 m k).2 ∧ (q8 m k).2 < (m : ℤ) + 2 := by
  unfold q8
  split_ifs <;> simp

theorem border_outer {m k : ℕ} (hlo : 2 ≤ k) (hhi : k < 4 * m + 6) :
    InGrid (m + 2) (q1 m k) ∧ ¬ InGrid m (q1 m k) := by
  unfold q1
  rw [if_neg (by omega), if_neg (by omega)]
  split_ifs with h₁ h₂
  · have h := q28 (m := m) (k := k - 2) (by omega)
    simp only [InGrid, Nat.cast_add, Nat.cast_ofNat]
    omega
  · have h := q20 (m := m) (k := k - (2 * m + 2))
    simp only [InGrid, Nat.cast_add, Nat.cast_ofNat]
    omega
  · have h := q21 (m := m) (k := k - (2 * m + 6)) (by omega)
    simp only [InGrid, Nat.cast_add, Nat.cast_ofNat]
    omega

private theorem right_inj {m i j : ℕ} (h : q4 m i = q4 m j) : i = j := by
  simp only [q4, Prod.mk.injEq, Nat.cast_inj] at h
  omega

private theorem bottom_inj {m i j : ℕ} (hi : i < 2 * m) (hj : j < 2 * m)
    (h : q2 m i = q2 m j) : i = j := by
  simp only [q2, Prod.mk.injEq, Nat.cast_inj] at h
  omega

private theorem corner_inj {m i j : ℕ} (hi : i < 4) (hj : j < 4)
    (h : q8 m i = q8 m j) : i = j := by
  interval_cases i <;> interval_cases j <;> by_cases hp : m % 2 = 0 <;>
    simp [q8, hp] at h ⊢

theorem border_outer_inj {m i j : ℕ} (hi₀ : 2 ≤ i) (hj₀ : 2 ≤ j)
    (hi₁ : i < 4 * m + 6) (hj₁ : j < 4 * m + 6)
    (h : q1 m i = q1 m j) : i = j := by
  unfold q1 at h
  rw [if_neg (by omega : i ≠ 0), if_neg (by omega : i ≠ 1),
    if_neg (by omega : j ≠ 0), if_neg (by omega : j ≠ 1)] at h
  split_ifs at h with hi hq hj hr
  · have h' := right_inj h
    omega
  · have ha := q28 (m := m) (k := i - 2) (by omega)
    have hb := q20 (m := m) (k := j - (2 * m + 2))
    rw [h] at ha
    omega
  · have ha := q28 (m := m) (k := i - 2) (by omega)
    have hb := q21 (m := m) (k := j - (2 * m + 6)) (by omega)
    rw [h] at ha
    omega
  · have ha := q20 (m := m) (k := i - (2 * m + 2))
    have hb := q28 (m := m) (k := j - 2) (by omega)
    rw [h] at ha
    omega
  · have h' := corner_inj (by omega) (by omega) h
    omega
  · have ha := q20 (m := m) (k := i - (2 * m + 2))
    have hb := q21 (m := m) (k := j - (2 * m + 6)) (by omega)
    rw [h] at ha
    omega
  · have ha := q21 (m := m) (k := i - (2 * m + 6)) (by omega)
    have hb := q28 (m := m) (k := j - 2) (by omega)
    rw [h] at ha
    omega
  · have ha := q21 (m := m) (k := i - (2 * m + 6)) (by omega)
    have hb := q20 (m := m) (k := j - (2 * m + 2))
    rw [h] at ha
    omega
  · have h' := bottom_inj (by omega) (by omega) h
    omega

theorem borderTail_nodup (m : ℕ) : (q5 m).Nodup := by
  apply List.nodup_iff_injective_getElem.mpr
  intro i j h
  apply Fin.ext
  simp only [q5, List.getElem_ofFn] at h
  have hlen : (q5 m).length = 4 * m + 4 := List.length_ofFn
  have hi : i.val < 4 * m + 4 := by simpa only [hlen] using i.isLt
  have hj : j.val < 4 * m + 4 := by simpa only [hlen] using j.isLt
  have he := border_outer_inj (by omega) (by omega)
    (show i.val + 2 < 4 * m + 6 by omega)
    (show j.val + 2 < 4 * m + 6 by omega) h
  omega

theorem borderTail_outer {m : ℕ} {p : Point} (hp : p ∈ q5 m) :
    InGrid (m + 2) p ∧ ¬ InGrid m p := by
  obtain ⟨i, hi, h⟩ := List.mem_iff_getElem.mp hp
  simp only [q5, List.getElem_ofFn, List.length_ofFn] at hi h
  rw [← h]
  exact border_outer (by omega) (by omega)

private theorem q16 {a b : Point}
    (h : (b.1 = a.1 - 1 ∧ b.2 = a.2) ∨
      (b.1 = a.1 + 1 ∧ b.2 = a.2) ∨
      (b.1 = a.1 ∧ b.2 = a.2 - 1) ∨
      (b.1 = a.1 ∧ b.2 = a.2 + 1)) :
    |a.1 - b.1| + |a.2 - b.2| = 1 := by
  rcases h with h | h | h | h <;> rw [h.1, h.2] <;> ring_nf <;> norm_num

private theorem q29 {m k : ℕ} (hk : 2 ≤ k) (hk' : k < 2 * m + 2) :
    q1 m k = q4 m (k - 2) := by
  unfold q1
  rw [if_neg (by omega), if_neg (by omega), if_pos hk']

private theorem q14 {m k : ℕ} (hk : 2 * m + 6 ≤ k) :
    q1 m k = q2 m (k - (2 * m + 6)) := by
  unfold q1
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]

private theorem right_step (m k : ℕ) :
    |(q4 m k).1 - (q4 m (k + 1)).1| +
      |(q4 m k).2 - (q4 m (k + 1)).2| = 1 := by
  apply q16
  simp only [q4]
  push_cast
  omega

private theorem bottom_step {m k : ℕ} (hk : k + 1 < 2 * m) :
    |(q2 m k).1 - (q2 m (k + 1)).1| +
      |(q2 m k).2 - (q2 m (k + 1)).2| = 1 := by
  apply q16
  simp only [q2]
  push_cast
  omega

set_option maxHeartbeats 1000000 in
theorem border_step {m k : ℕ} (hm : 2 ≤ m) (hk : k + 1 < 4 * m + 6) :
    |(q1 m k).1 - (q1 m (k + 1)).1| +
      |(q1 m k).2 - (q1 m (k + 1)).2| = 1 := by
  by_cases hr : 2 ≤ k ∧ k + 1 < 2 * m + 2
  · rw [q29 hr.1 (by omega), q29 (k := k + 1) (by omega) hr.2,
      show k + 1 - 2 = k - 2 + 1 by omega]
    exact right_step _ _
  by_cases hb : 2 * m + 6 ≤ k
  · rw [q14 hb, q14 (k := k + 1) (by omega),
      show k + 1 - (2 * m + 6) = k - (2 * m + 6) + 1 by omega]
    exact bottom_step (by omega)
  have hseams : k = 0 ∨ k = 1 ∨ k = 2*m+1 ∨ k = 2*m+2 ∨
      k = 2*m+3 ∨ k = 2*m+4 ∨ k = 2*m+5 := by omega
  rcases hseams with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    apply q16 <;>
    simp (disch := omega) only [q1, if_pos, if_neg] <;>
    simp only [q4, q2, q8] <;>
    (try split_ifs) <;> dsimp <;> push_cast <;> norm_num <;> omega

theorem fullBorder_chain (m : ℕ) (hm : 2 ≤ m) :
    (q3 m).IsChain (fun a b : Point => |a.1 - b.1| + |a.2 - b.2| = 1) := by
  rw [List.isChain_iff_getElem]
  intro i hi
  simp only [q3, List.length_ofFn, List.getElem_ofFn] at hi ⊢
  exact border_step hm hi

private theorem right_turn (m k : ℕ) :
    q4 m (k + 2) - q4 m (k + 1) ≠ q4 m (k + 1) - q4 m k := by
  intro h
  have hc := congrArg Prod.snd h
  simp only [Prod.sub_def, q4] at hc
  omega

private theorem bottom_turn {m k : ℕ} (hk : k + 2 < 2 * m) :
    q2 m (k + 2) - q2 m (k + 1) ≠ q2 m (k + 1) - q2 m k := by
  intro h
  have hc := congrArg Prod.fst h
  simp only [Prod.sub_def, q2] at hc
  omega

set_option maxHeartbeats 1800000 in
theorem border_straight {m k : ℕ} (hm : 2 ≤ m) (hk : k + 2 < 4 * m + 6) :
    q1 m (k + 2) - q1 m (k + 1) =
      q1 m (k + 1) - q1 m k ↔
    k = 1 ∨ k = (if m % 2 = 0 then 2 * m + 4 else 2 * m + 1) := by
  by_cases hr : 2 ≤ k ∧ k + 2 < 2 * m + 2
  · rw [q29 hr.1 (by omega), q29 (k := k + 1) (by omega) (by omega),
      q29 (k := k + 2) (by omega) hr.2, show k + 1 - 2 = k - 2 + 1 by omega,
      show k + 2 - 2 = k - 2 + 2 by omega]
    simp only [right_turn, false_iff]
    split <;> omega
  by_cases hb : 2 * m + 6 ≤ k
  · rw [q14 hb, q14 (k := k + 1) (by omega), q14 (k := k + 2) (by omega),
      show k + 1 - (2 * m + 6) = k - (2 * m + 6) + 1 by omega,
      show k + 2 - (2 * m + 6) = k - (2 * m + 6) + 2 by omega]
    have hturn := bottom_turn (m := m) (k := k - (2 * m + 6)) (by omega)
    simp only [hturn, false_iff]
    split <;> omega
  have hseams : k = 0 ∨ k = 1 ∨ k = 2*m ∨ k = 2*m+1 ∨ k = 2*m+2 ∨
      k = 2*m+3 ∨ k = 2*m+4 ∨ k = 2*m+5 := by omega
  rcases hseams with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp (disch := omega) only [q1, if_pos, if_neg] <;>
    simp only [q4, q2, q8, Prod.sub_def, Prod.mk.injEq] <;>
    (try split_ifs) <;> dsimp <;> push_cast <;> norm_num <;> omega

theorem fullBorder_turns (m : ℕ) (hm : 2 ≤ m) : turns (q3 m) = 4 * m + 2 := by
  unfold turns
  have hlen : (q3 m).length - 2 = 4 * m + 4 := by simp [q3]
  rw [hlen]
  have hx : 1 < 4 * m + 4 := by omega
  let c := if m % 2 = 0 then 2 * m + 4 else 2 * m + 1
  have hc : c < 4 * m + 4 := by dsimp [c]; split <;> omega
  have hne : 1 ≠ c := by dsimp [c]; split <;> omega
  have get (j : ℕ) (hj : j < 4 * m + 6) :
      (q3 m).getD j 0 = q1 m j := by
    have hlen' : j < (q3 m).length := by simpa only [q3, List.length_ofFn] using hj
    rw [List.getD_eq_getElem _ _ hlen']
    simp only [q3, List.getElem_ofFn]
  have hcomp :
      ((range (4 * m + 4)).filter fun i =>
        (q3 m).getD (i + 2) 0 - (q3 m).getD (i + 1) 0 =
          (q3 m).getD (i + 1) 0 - (q3 m).getD i 0) = {1, c} := by
    ext i
    simp only [mem_filter, mem_range, mem_insert, mem_singleton]
    by_cases hi : i < 4 * m + 4
    · rw [get (i + 2) (by omega), get (i + 1) (by omega), get i (by omega)]
      simp only [hi, true_and]
      exact border_straight (m := m) (k := i) hm (by omega)
    · simp only [hi, false_and, false_iff]
      rintro (rfl | rfl)
      · exact hi hx
      · exact hi hc
  have hc' : ({1,c} : Finset ℕ).card = 2 := by simp [hne]
  have hsum := card_filter_add_card_filter_not (s := range (4 * m + 4)) fun i =>
    (q3 m).getD (i + 2) 0 - (q3 m).getD (i + 1) 0 =
      (q3 m).getD (i + 1) 0 - (q3 m).getD i 0
  rw [hcomp, hc', card_range] at hsum
  have hs : 2 + ((range (4 * m + 4)).filter fun i =>
      (q3 m).getD (i + 2) 0 - (q3 m).getD (i + 1) 0 ≠
        (q3 m).getD (i + 1) 0 - (q3 m).getD i 0).card = 4 * m + 4 := hsum
  exact Nat.add_left_cancel (hs.trans (by omega : 4 * m + 4 = 2 + (4 * m + 2)))

theorem border_last_two {m : ℕ} (hm : 2 ≤ m) :
    q1 m (4 * m + 4) = (0, (m : ℤ)) ∧
      q1 m (4 * m + 5) = (0, (m : ℤ) + 1) := by
  rw [q14 (k := 4 * m + 4) (by omega), q14 (k := 4 * m + 5) (by omega)]
  simp only [q2, Prod.mk.injEq]
  push_cast
  omega

end OMA.MO72699

namespace OMA.MO72699

open Finset OMA.S_mo_72699

private theorem q12 (a b : List Point) (i : ℕ) (hi : i < a.length) :
    point (a ++ b) i = point a i := List.getD_append a b 0 i hi

private theorem q22 (a b : List Point) (i : ℕ) (hi : a.length ≤ i) :
    point (a ++ b) i = point b (i - a.length) := List.getD_append_right a b 0 i hi

private theorem point_append_shift (a b : List Point) (i : ℕ) :
    point (a ++ b) (a.length + i) = point b i := by
  rw [q22 _ _ _ (by omega), show a.length + i - a.length = i by omega]

private def turnTerm (l : List Point) (i : ℕ) : ℕ :=
  if point l (i + 2) - point l (i + 1) ≠ point l (i + 1) - point l i then 1 else 0

private theorem turns_eq_sum (l : List Point) :
    turns l = ∑ i ∈ range (l.length - 2), turnTerm l i := by
  unfold turns turnTerm point
  rw [Finset.card_filter]

private theorem append_turns (pre tail : List Point) (a b : Point) :
    turns ((pre ++ [a,b]) ++ tail) = turns (pre ++ [a,b]) + turns ([a,b] ++ tail) := by
  simp only [turns_eq_sum, List.length_append, List.length_cons, List.length_nil,
    Nat.zero_add]
  rw [show pre.length + 2 + tail.length - 2 = pre.length + tail.length by omega,
    show pre.length + 2 - 2 = pre.length by omega,
    show 2 + tail.length - 2 = tail.length by omega, sum_range_add]
  congr 1
  · apply sum_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    unfold turnTerm
    rw [q12 _ tail (i + 2) (by simp; omega),
      q12 _ tail (i + 1) (by simp; omega),
      q12 _ tail i (by simp; omega)]
  · apply sum_congr rfl
    intro i _
    unfold turnTerm
    rw [List.append_assoc, show pre.length + i + 2 = pre.length + (i + 2) by omega,
      show pre.length + i + 1 = pre.length + (i + 1) by omega]
    simp only [point_append_shift]

private def q17 (a b : Point) : Prop := |a.1 - b.1| + |a.2 - b.2| = 1

private theorem chain_iff_points (l : List Point) :
    l.IsChain q17 ↔ ∀ i, i + 1 < l.length → q17 (point l i) (point l (i + 1)) := by
  rw [List.isChain_iff_getElem]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro hi
  simp only [point, List.getD_eq_getElem _ _ hi,
    List.getD_eq_getElem _ _ (show i < l.length by omega)]

private theorem append_chain (pre tail : List Point) (a b : Point)
    (ha : (pre ++ [a,b]).IsChain q17) (hb : ([a,b] ++ tail).IsChain q17) :
    ((pre ++ [a,b]) ++ tail).IsChain q17 := by
  rw [chain_iff_points] at ha hb ⊢
  intro i hi
  by_cases h : i + 1 < (pre ++ [a,b]).length
  · rw [q12 _ tail _ h, q12 _ tail i (by omega)]
    exact ha i h
  · have hpre : pre.length ≤ i := by simp at h; omega
    rw [List.append_assoc, q22 _ _ i hpre,
      q22 _ _ (i + 1) (by omega),
      show i + 1 - pre.length = i - pre.length + 1 by omega]
    apply hb
    simp only [List.length_append] at hi ⊢
    omega

private def q10 (n : ℕ) (p : Point) : Point :=
  ((n : ℤ) - 1 - p.1, (n : ℤ) - 1 - p.2)

private theorem halfTurn_injective (n : ℕ) : Function.Injective (q10 n) := by
  intro p q h
  apply Prod.ext
  · have h' := congrArg Prod.fst h
    simp [q10] at h'
    exact h'
  · have h' := congrArg Prod.snd h
    simp [q10] at h'
    exact h'

private theorem halfTurn_inGrid {n : ℕ} {p : Point} (h : InGrid n p) :
    InGrid n (q10 n p) := by
  unfold InGrid at h ⊢
  unfold q10
  dsimp
  omega

private theorem halfTurn_adjacent (n : ℕ) {a b : Point} (h : q17 a b) :
    q17 (q10 n a) (q10 n b) := by
  have h₁ : ((n : ℤ) - 1 - a.1) - ((n : ℤ) - 1 - b.1) = b.1 - a.1 := by omega
  have h₂ : ((n : ℤ) - 1 - a.2) - ((n : ℤ) - 1 - b.2) = b.2 - a.2 := by omega
  unfold q17 q10
  dsimp
  rw [h₁, h₂, abs_sub_comm b.1 a.1, abs_sub_comm b.2 a.2]
  exact h

private theorem halfTurn_path {n : ℕ} {l : List Point} (h : IsHamPath n l) :
    IsHamPath n (l.map (q10 n)) := by
  refine ⟨h.1.map (halfTurn_injective n), by simpa using h.2.1, ?_, ?_⟩
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact halfTurn_inGrid (h.2.2.1 _ hq)
  · exact List.isChain_map_of_isChain _ (fun a b h' => halfTurn_adjacent n h')
      (show l.IsChain q17 from h.2.2.2)

private theorem point_map (g : Point → Point) (l : List Point) (i : ℕ) (hi : i < l.length) :
    point (l.map g) i = g (point l i) := by
  unfold point
  rw [List.getD_eq_getElem _ _ (show i < (l.map g).length by simpa using hi),
    List.getD_eq_getElem _ _ hi, List.getElem_map]

private theorem halfTurn_sub (n : ℕ) (a b : Point) :
    q10 n a - q10 n b = -(a - b) := by
  apply Prod.ext
  · change ((n : ℤ) - 1 - a.1) - ((n : ℤ) - 1 - b.1) = -(a.1 - b.1)
    omega
  · change ((n : ℤ) - 1 - a.2) - ((n : ℤ) - 1 - b.2) = -(a.2 - b.2)
    omega

private theorem halfTurn_turns (n : ℕ) (l : List Point) :
    turns (l.map (q10 n)) = turns l := by
  unfold turns
  rw [List.length_map]
  congr 1
  apply filter_congr
  intro i hi
  have hi' := mem_range.mp hi
  change (point (l.map _) (i + 2) - point (l.map _) (i + 1) ≠
    point (l.map _) (i + 1) - point (l.map _) i) ↔
    (point l (i + 2) - point l (i + 1) ≠ point l (i + 1) - point l i)
  rw [point_map _ _ _ (by omega), point_map _ _ _ (by omega), point_map _ _ _ (by omega)]
  simp only [halfTurn_sub]
  exact not_congr neg_inj

private theorem split_last_two (l : List Point) (m : ℕ) (h : l.length = m + 2) :
    l = l.take m ++ [point l m, point l (m + 1)] := by
  have hm : m < l.length := by omega
  have hm' : m + 1 < l.length := by omega
  have hd : l.drop (m + 1 + 1) = [] := List.drop_eq_nil_iff.mpr (by omega)
  conv_lhs => rw [← List.take_append_drop m l]
  rw [List.drop_eq_getElem_cons hm, List.drop_eq_getElem_cons hm', hd]
  simp only [point, List.getD_eq_getElem _ _ hm, List.getD_eq_getElem _ _ hm']

private def q13 (m : ℕ) : List Point := [((m : ℤ) - 1, 1), ((m : ℤ) - 1, 0)]

private theorem borderTail_end (m : ℕ) (hm : 2 ≤ m) :
    q5 m = (q5 m).take (4 * m + 2) ++ ([(0, (m : ℤ)), (0, (m : ℤ) + 1)] : List Point) := by
  have hl : (q5 m).length = (4 * m + 2) + 2 := by simp [q5, Nat.add_assoc]
  have hg (i : ℕ) (hi : i < (q5 m).length) : point (q5 m) i =
      q1 m (i + 2) := by
    rw [point, List.getD_eq_getElem _ _ hi]
    simp only [q5, List.getElem_ofFn]
  conv_lhs => rw [split_last_two (q5 m) (4 * m + 2) hl]
  rw [hg _ (by omega), hg _ (by omega)]
  have hb := border_last_two hm
  simp only [Nat.add_assoc, hb.1, hb.2]

private theorem append_path {m : ℕ} (hm : 2 ≤ m) {pre : List Point}
    (h : IsHamPath m (pre ++ q13 m)) :
    IsHamPath (m + 2) ((pre ++ q13 m) ++ q5 m) := by
  refine ⟨List.nodup_append.mpr ⟨h.1, borderTail_nodup m, ?_⟩, ?_, ?_, ?_⟩
  · intro a ha b hb heq
    subst b
    exact (borderTail_outer hb).2 (h.2.2.1 _ ha)
  · rw [List.length_append, h.2.1]
    simp only [q5, List.length_ofFn]
    ring
  · intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · have ha' := h.2.2.1 _ ha
      unfold InGrid at ha' ⊢
      omega
    · exact (borderTail_outer ha).1
  · exact append_chain pre (q5 m) _ _ h.2.2.2
      ((q23 m) ▸ fullBorder_chain m hm)

private theorem target_step (m : ℕ) (hm : 2 ≤ m) : f (m + 2) = f m + (4 * m + 2) := by
  have hs : (m + 2)^2 = m^2 + 4*m + 4 := by ring
  have hm' : m + 1 ≤ m^2 := by nlinarith
  have he : Even (m + 2) ↔ Even m := by simp [Nat.even_iff]
  unfold f
  by_cases hmpar : Even m <;> simp [hs, he, hmpar] <;> omega

private theorem base_two :
    IsHamPath 2 ([(0,0),(0,1)] ++ q13 2) ∧
      turns ([(0,0),(0,1)] ++ q13 2) = f 2 := by
  constructor
  · refine ⟨by decide, by decide, ?_, ?_⟩
    · norm_num [q13, InGrid]
    · change List.IsChain q17 _
      norm_num [q13, q17, List.isChain_cons_cons]
  · decide

private theorem base_three :
    IsHamPath 3 ([(0,0),(1,0),(1,1),(0,1),(0,2),(1,2),(2,2)] ++ q13 3) ∧
      turns ([(0,0),(1,0),(1,1),(0,1),(0,2),(1,2),(2,2)] ++ q13 3) = f 3 := by
  constructor
  · refine ⟨by decide, by decide, ?_, ?_⟩
    · norm_num [q13, InGrid]
    · change List.IsChain q17 _
      norm_num [q13, q17, List.isChain_cons_cons]
  · decide

theorem registered_lower_bound (n : ℕ) (hn : 2 ≤ n) :
    ∃ pre : List Point, IsHamPath n (pre ++ q13 n) ∧ turns (pre ++ q13 n) = f n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases eq_or_lt_of_le hn with rfl | h
    · exact ⟨_, base_two⟩
    by_cases h3 : n = 3
    · subst n
      exact ⟨_, base_three⟩
    let m := n - 2
    have hm : 2 ≤ m := by omega
    have hn' : m + 2 = n := by omega
    obtain ⟨pre, hpre, hturn⟩ := ih m (by omega) hm
    let grown := (pre ++ q13 m) ++ q5 m
    have hg : IsHamPath (m + 2) grown := append_path hm hpre
    have ht : turns grown = f (m + 2) := by
      unfold grown q13
      rw [append_turns, ← q23, fullBorder_turns m hm, ← q13,
        hturn, target_step m hm]
    have he : grown.map (q10 (m + 2)) =
        (((pre ++ q13 m) ++ (q5 m).take (4 * m + 2)).map (q10 (m + 2))) ++
          q13 (m + 2) := by
      unfold grown
      conv_lhs => rw [borderTail_end m hm, ← List.append_assoc, List.map_append]
      congr 1
      simp [q10, q13]; omega
    refine ⟨(((pre ++ q13 m) ++ (q5 m).take (4 * m + 2)).map (q10 (m + 2))), ?_, ?_⟩
    · rw [← hn', ← he]
      exact halfTurn_path hg
    · rw [← hn', ← he, halfTurn_turns, ht]

end OMA.MO72699

theorem OMA.solution : type_of% @OMA.S_mo_72699.main := by
  intro n hn
  obtain ⟨pre, hl, ht⟩ := OMA.MO72699.registered_lower_bound n hn
  refine ⟨⟨_, hl, ht⟩, ?_⟩
  rintro t ⟨l, hp, rfl⟩
  exact OMA.MO72699.registered_upper_bound hn hp
