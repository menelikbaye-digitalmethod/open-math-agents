import OMAStatements.S_oeis_a330705
import Mathlib

/-!
Disproof of the conjecture in OEIS A330705 (no prime k has A173419(k) < A173419(k-1)),
at k = 3359, the counterexample recorded in the comments of A173419.

* Upper bound: 1, 2, 4, 16, 15, 225, 3375, 3359 is a computation of length 7.
* Lower bound: no computation of length at most 7 reaches 3358.
  Taking absolute values, a computation becomes one in the naturals where a step is
  a + b, a - b (truncated, in either order) or a * b. `L j` lists the value sets
  reachable after j steps that each add a new nonzero value. Every computation is covered:
  after k steps all |x_i| lie in `T ∪ {0}` for some `T ∈ L j`, `j ≤ k` (`cover`).
  For the sets of at most five steps, `good 3358` checks by kernel evaluation that 3358
  cannot appear within two more steps (`no7`). The 82 sets after four steps are first
  reduced to the 59 distinct ones (`S4`), and the 976 sets one step after those are
  checked in 20 chunks.
-/

namespace OMA.A330705Disproof

open OMA.S_oeis_a330705

/-- All a + b, a - b, b - a, a * b over pairs of elements of T (a at or before b). -/
def ops : List ℕ → List ℕ
  | [] => []
  | a :: l => (a :: l).flatMap (fun b => [a + b, a - b, b - a, a * b]) ++ ops l

theorem mem_ops : ∀ {T : List ℕ} {a b : ℕ}, a ∈ T → b ∈ T →
    a + b ∈ ops T ∧ a - b ∈ ops T ∧ a * b ∈ ops T
  | [], _, _, ha, _ => by simp at ha
  | h :: l, a, b, ha, hb => by
    have key : ∀ v ∈ [h + b, h - b, b - h, h * b], v ∈ ops (h :: l) := fun v hv => by
      simp only [ops, List.mem_append, List.mem_flatMap]
      exact Or.inl ⟨b, hb, hv⟩
    rcases List.mem_cons.1 ha with rfl | ha'
    · exact ⟨key _ (by simp), key _ (by simp), key _ (by simp)⟩
    rcases List.mem_cons.1 hb with hbh | hb'
    · subst hbh
      have hmem : ∀ v ∈ [b + a, b - a, a - b, b * a], v ∈ ops (b :: l) := fun v hv => by
        simp only [ops, List.mem_append, List.mem_flatMap]
        exact Or.inl ⟨a, List.mem_cons_of_mem _ ha', hv⟩
      refine ⟨?_, hmem _ (by simp), ?_⟩
      · rw [Nat.add_comm]; exact hmem _ (by simp)
      · rw [Nat.mul_comm]; exact hmem _ (by simp)
    · obtain ⟨h1, h2, h3⟩ := mem_ops ha' hb'
      simp only [ops, List.mem_append]
      exact ⟨Or.inr h1, Or.inr h2, Or.inr h3⟩

/-- Remove duplicates. -/
def nub : List ℕ → List ℕ
  | [] => []
  | a :: l => if l.contains a then nub l else a :: nub l

theorem mem_nub {x : ℕ} : ∀ {l : List ℕ}, x ∈ nub l ↔ x ∈ l
  | [] => by simp [nub]
  | a :: l => by
    unfold nub
    split_ifs with h
    · rw [mem_nub]
      simp only [List.contains_iff_mem] at h
      constructor
      · exact List.mem_cons_of_mem _
      · intro hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact h
        · exact hx
    · simp [mem_nub]

/-- One more step that adds a new nonzero value. -/
def ext (T : List ℕ) : List (List ℕ) :=
  ((nub (ops T)).filter (fun c => c != 0 && !(T.contains c))).map (fun c => c :: T)

/-- Value sets after j steps. -/
def L : ℕ → List (List ℕ)
  | 0 => [[1]]
  | k + 1 => (L k).flatMap ext

theorem mem_L_succ {k : ℕ} {T : List ℕ} (hT : T ∈ L k) {c : ℕ} (hc : c ∈ ops T)
    (h0 : c ≠ 0) (hn : c ∉ T) : c :: T ∈ L (k + 1) := by
  simp only [L, List.mem_flatMap]
  refine ⟨T, hT, ?_⟩
  simp only [ext, List.mem_map, List.mem_filter, mem_nub]
  exact ⟨c, ⟨hc, by simp [h0, hn]⟩, rfl⟩

theorem abs_op (u v w : ℤ) (h : w = u + v ∨ w = u * v ∨ w = u - v) :
    w.natAbs = u.natAbs + v.natAbs ∨ w.natAbs = u.natAbs - v.natAbs ∨
      w.natAbs = v.natAbs - u.natAbs ∨ w.natAbs = u.natAbs * v.natAbs := by
  rcases h with rfl | rfl | rfl
  · rcases Int.natAbs_eq u with hu | hu <;> rcases Int.natAbs_eq v with hv | hv <;>
      rcases Int.natAbs_eq (u + v) with hw | hw <;> omega
  · exact Or.inr (Or.inr (Or.inr (Int.natAbs_mul u v)))
  · rcases Int.natAbs_eq u with hu | hu <;> rcases Int.natAbs_eq v with hv | hv <;>
      rcases Int.natAbs_eq (u - v) with hw | hw <;> omega

theorem ok_step {T : List ℕ} {a b w : ℕ} (ha : a = 0 ∨ a ∈ T) (hb : b = 0 ∨ b ∈ T)
    (hw : w = a + b ∨ w = a - b ∨ w = b - a ∨ w = a * b) : (w = 0 ∨ w ∈ T) ∨ w ∈ ops T := by
  rcases ha with rfl | ha
  · left
    rcases hw with rfl | rfl | rfl | rfl <;> simp_all
  rcases hb with rfl | hb
  · left
    rcases hw with rfl | rfl | rfl | rfl <;> simp_all
  right
  rcases hw with rfl | rfl | rfl | rfl
  exacts [(mem_ops ha hb).1, (mem_ops ha hb).2.1, (mem_ops hb ha).2.1, (mem_ops ha hb).2.2]

theorem cover {m : ℕ} (x : ℕ → ℤ) (h0 : x 0 = 1)
    (hx : ∀ k, 0 < k → k ≤ m → ∃ i < k, ∃ j < k,
      x k = x i + x j ∨ x k = x i * x j ∨ x k = x i - x j) :
    ∀ k ≤ m, ∃ j ≤ k, ∃ T ∈ L j, ∀ i ≤ k, (x i).natAbs = 0 ∨ (x i).natAbs ∈ T := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨0, le_rfl, [1], by simp [L], fun i hi => ?_⟩
    have : i = 0 := by omega
    subst this
    simp [h0]
  | succ k ih =>
    intro hk
    obtain ⟨j, hj, T, hT, hcov⟩ := ih (by omega)
    obtain ⟨p, hp, q, hq, hw⟩ := hx (k + 1) (by omega) hk
    have hst := ok_step (hcov p (by omega)) (hcov q (by omega)) (abs_op _ _ _ hw)
    by_cases hc : (x (k + 1)).natAbs = 0 ∨ (x (k + 1)).natAbs ∈ T
    · refine ⟨j, by omega, T, hT, fun i hi => ?_⟩
      rcases (show i ≤ k ∨ i = k + 1 by omega) with hi | rfl
      · exact hcov i hi
      · exact hc
    · have hc' := hst.resolve_left hc
      simp only [not_or] at hc
      refine ⟨j + 1, by omega, _, mem_L_succ hT hc' hc.1 hc.2, fun i hi => ?_⟩
      rcases (show i ≤ k ∨ i = k + 1 by omega) with hi | rfl
      · rcases hcov i hi with h | h
        · exact Or.inl h
        · exact Or.inr (List.mem_cons_of_mem _ h)
      · exact Or.inr List.mem_cons_self

def memb (N : ℕ) (l : List ℕ) : Bool := l.contains N

theorem memb_false {N : ℕ} {l : List ℕ} (h : (!(memb N l)) = true) : N ∉ l := by
  simpa [memb] using h

theorem beq_false {a b : ℕ} (h : (!(Nat.beq a b)) = true) : a ≠ b := by
  rintro rfl
  simp at h

/-- The values c with c + y = N, c - y = N, y - c = N or c * y = N for some y in T
(together with some zeros). -/
def targets (N : ℕ) (T : List ℕ) : List ℕ :=
  T.flatMap (fun y => (if y ≤ N then [N - y, N + y] else [y - N, N + y]) ++
    (if N % y = 0 then [N / y] else []))

/-- N is not in T, and N is not reached from T within two more steps. -/
def good (N : ℕ) (T : List ℕ) : Bool :=
  !(memb N T) && (ops T).all (fun c => Nat.beq c 0 || (!(Nat.beq c N) &&
    !(memb c (targets N T)) && !(Nat.beq (c + c) N) && !(Nat.beq (c * c) N)))

theorem good_spec {N : ℕ} {T : List ℕ} (hN : N ≠ 0) (h : good N T = true) :
    N ∉ T ∧ ∀ c ∈ ops T, c ≠ N ∧
      ∀ y ∈ c :: T, c + y ≠ N ∧ c - y ≠ N ∧ y - c ≠ N ∧ c * y ≠ N := by
  simp only [good, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true] at h
  have hNT := memb_false h.1
  refine ⟨hNT, fun c hc => ?_⟩
  rcases h.2 c hc with h0 | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
  · have hc0 : c = 0 := Nat.eq_of_beq_eq_true h0
    subst hc0
    refine ⟨hN.symm, fun y hy => ?_⟩
    have hyN : y ≠ N := by
      rcases List.mem_cons.1 hy with rfl | hy
      · exact hN.symm
      · exact fun e => hNT (e ▸ hy)
    refine ⟨by simpa using hyN, by simpa using hN.symm, by simpa using hyN, by simpa using hN.symm⟩
  have hnt := memb_false h2
  have h1' := beq_false h1
  have h3' := beq_false h3
  have h4' := beq_false h4
  refine ⟨h1', fun y hy => ?_⟩
  rcases List.mem_cons.1 hy with rfl | hy
  · exact ⟨h3', by omega, by omega, h4'⟩
  · have ht : ∀ v ∈ (if y ≤ N then [N - y, N + y] else [y - N, N + y]) ++
        (if N % y = 0 then [N / y] else []), v ∈ targets N T := fun v hv =>
      List.mem_flatMap.2 ⟨y, hy, hv⟩
    refine ⟨fun e => hnt ?_, fun e => hnt ?_, fun e => hnt ?_, fun e => hnt ?_⟩
    · rw [show c = N - y by omega]
      exact ht _ (by simp [show y ≤ N by omega])
    · rw [show c = N + y by omega]
      exact ht _ (by by_cases hyN : y ≤ N <;> simp [hyN])
    · by_cases hc0 : c = 0
      · exact absurd (show y = N by omega) (fun e' => hNT (e' ▸ hy))
      · rw [show c = y - N by omega]
        exact ht _ (by simp [show ¬ y ≤ N by omega])
    · have hy0 : 0 < y := by
        rcases Nat.eq_zero_or_pos y with h0 | h0
        · subst h0
          simp at e
          omega
        · exact h0
      have hdiv : N % y = 0 := by rw [← e]; simp
      rw [show c = N / y by rw [← e, Nat.mul_div_cancel _ hy0]]
      exact ht _ (by simp [hdiv])

theorem all_of_chunks {α : Type} (f : α → Bool) (k : ℕ) : ∀ (n : ℕ) (l : List α),
    l.length ≤ k * n → (∀ i < n, ((l.drop (k * i)).take k).all f = true) → l.all f = true
  | 0, l, hl, _ => by
    have : l = [] := List.eq_nil_of_length_eq_zero (by simpa using hl)
    simp [this]
  | n + 1, l, hl, h => by
    rw [← List.take_append_drop k l, List.all_append, Bool.and_eq_true]
    refine ⟨by simpa using h 0 (by omega), all_of_chunks f k n _ ?_ (fun i hi => ?_)⟩
    · simp only [List.length_drop]
      rw [Nat.mul_succ] at hl
      omega
    · have := h (i + 1) (by omega)
      rw [List.drop_drop]
      rw [show k * (i + 1) = k + k * i by ring] at this
      simpa [Nat.add_comm] using this

theorem ops_char : ∀ {T : List ℕ} {v : ℕ}, v ∈ ops T →
    ∃ a ∈ T, ∃ b ∈ T, v = a + b ∨ v = a - b ∨ v = b - a ∨ v = a * b
  | [], _, h => by simp [ops] at h
  | h :: l, v, hv => by
    simp only [ops, List.mem_append, List.mem_flatMap] at hv
    rcases hv with ⟨b, hb, hv⟩ | hv
    · refine ⟨h, List.mem_cons_self, b, hb, ?_⟩
      simpa using hv
    · obtain ⟨a, ha, b, hb, e⟩ := ops_char hv
      exact ⟨a, List.mem_cons_of_mem _ ha, b, List.mem_cons_of_mem _ hb, e⟩

theorem ops_congr {T T' : List ℕ} (hT : ∀ v, v ∈ T' ↔ v ∈ T) {c : ℕ} (hc : c ∈ ops T) :
    c ∈ ops T' := by
  obtain ⟨a, ha, b, hb, e⟩ := ops_char hc
  have ha' := (hT a).2 ha
  have hb' := (hT b).2 hb
  rcases e with rfl | rfl | rfl | rfl
  exacts [(mem_ops ha' hb').1, (mem_ops ha' hb').2.1, (mem_ops hb' ha').2.1,
    (mem_ops ha' hb').2.2]

theorem mem_ext {U T : List ℕ} (h : T ∈ ext U) : ∃ c ∈ ops U, c ≠ 0 ∧ c ∉ U ∧ T = c :: U := by
  simp only [ext, List.mem_map, List.mem_filter, mem_nub] at h
  obtain ⟨c, ⟨hc, hb⟩, rfl⟩ := h
  have hb' : c ≠ 0 ∧ c ∉ U := by simpa using hb
  exact ⟨c, hc, hb'.1, hb'.2, rfl⟩

theorem mem_ext' {U : List ℕ} {c : ℕ} (hc : c ∈ ops U) (h0 : c ≠ 0) (hn : c ∉ U) :
    c :: U ∈ ext U := by
  simp only [ext, List.mem_map, List.mem_filter, mem_nub]
  exact ⟨c, ⟨hc, by simp [h0, hn]⟩, rfl⟩

def memL (v : List ℕ) (S : List (List ℕ)) : Bool := S.contains v

theorem memL_mem {v : List ℕ} {S : List (List ℕ)} (h : memL v S = true) : v ∈ S :=
  List.contains_iff_mem.mp h

/-- The 59 distinct value sets after four steps, sorted. -/
def S4 : List (List ℕ) :=
  ((L 4).map (List.insertionSort (fun a b : ℕ => a ≤ b))).eraseDups

theorem s4cov : (L 4).all (fun T => memL (List.insertionSort (fun a b : ℕ => a ≤ b) T) S4) = true := by
  decide +kernel

/-- The sets one step after the elements 3j, 3j+1, 3j+2 of S4. -/
def chunk (j : ℕ) : Bool := ((S4.drop (3 * j)).take 3).all (fun U => (ext U).all (good 3358))

theorem c0 : chunk 0 = true := by decide +kernel

theorem c1 : chunk 1 = true := by decide +kernel

theorem c2 : chunk 2 = true := by decide +kernel

theorem c3 : chunk 3 = true := by decide +kernel

theorem c4 : chunk 4 = true := by decide +kernel

theorem c5 : chunk 5 = true := by decide +kernel

theorem c6 : chunk 6 = true := by decide +kernel

theorem c7 : chunk 7 = true := by decide +kernel

theorem c8 : chunk 8 = true := by decide +kernel

theorem c9 : chunk 9 = true := by decide +kernel

theorem c10 : chunk 10 = true := by decide +kernel

theorem c11 : chunk 11 = true := by decide +kernel

theorem c12 : chunk 12 = true := by decide +kernel

theorem c13 : chunk 13 = true := by decide +kernel

theorem c14 : chunk 14 = true := by decide +kernel

theorem c15 : chunk 15 = true := by decide +kernel

theorem c16 : chunk 16 = true := by decide +kernel

theorem c17 : chunk 17 = true := by decide +kernel

theorem c18 : chunk 18 = true := by decide +kernel

theorem c19 : chunk 19 = true := by decide +kernel

theorem lenS4 : S4.length = 59 := by decide +kernel

theorem low4 : (List.range 5).all (fun j => (L j).all (good 3358)) = true := by decide +kernel

theorem check3358 : ∀ j ≤ 5, ∀ T ∈ L j, ∃ T' : List ℕ, (∀ v, v ∈ T' ↔ v ∈ T) ∧
    good 3358 T' = true := by
  intro j hj T hT
  rcases (show j ≤ 4 ∨ j = 5 by omega) with hj | rfl
  · have := List.all_eq_true.1 low4 j (List.mem_range.2 (by omega))
    exact ⟨T, fun v => Iff.rfl, List.all_eq_true.1 this T hT⟩
  · have hc : ∀ i < 20, chunk i = true := by
      intro i hi
      interval_cases i
      exacts [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19]
    have h5 : S4.all (fun U => (ext U).all (good 3358)) = true :=
      all_of_chunks _ 3 20 _ (by rw [lenS4]; norm_num) (fun i hi => hc i hi)
    rw [L, List.mem_flatMap] at hT
    obtain ⟨U, hU, hTU⟩ := hT
    obtain ⟨c, hc, hc0, hcU, rfl⟩ := mem_ext hTU
    set U' := List.insertionSort (fun a b : ℕ => a ≤ b) U with hU'
    have hUU : ∀ v, v ∈ U' ↔ v ∈ U := fun v => (List.perm_insertionSort _ U).mem_iff
    have hU'S : U' ∈ S4 := memL_mem (List.all_eq_true.1 s4cov U hU)
    have hext : c :: U' ∈ ext U' :=
      mem_ext' (ops_congr hUU hc) hc0 (fun h => hcU ((hUU c).1 h))
    refine ⟨c :: U', fun v => ?_, List.all_eq_true.1 (List.all_eq_true.1 h5 U' hU'S) _ hext⟩
    simp only [List.mem_cons, hUU]

theorem fin_step {T : List ℕ} {N c A B w : ℕ} (hN : N ≠ 0) (hNT : ∀ v ∈ T, v ≠ N)
    (hopsN : ∀ e ∈ ops T, e ≠ N) (hcN : c ≠ N)
    (hc : ∀ y, (y = c ∨ y ∈ T) → c + y ≠ N ∧ c - y ≠ N ∧ y - c ≠ N ∧ c * y ≠ N)
    (hA : A = 0 ∨ A ∈ T ∨ A = c) (hB : B = 0 ∨ B ∈ T ∨ B = c)
    (hw : w = A + B ∨ w = A - B ∨ w = B - A ∨ w = A * B) : w ≠ N := by
  rcases hA with hA | hA | hA <;> rcases hB with hB | hB | hB
  · subst hA; subst hB
    rcases hw with rfl | rfl | rfl | rfl <;> omega
  · subst hA
    have := hNT B hB
    rcases hw with rfl | rfl | rfl | rfl <;> omega
  · subst hA; subst hB
    rcases hw with rfl | rfl | rfl | rfl <;> omega
  · subst hB
    have := hNT A hA
    rcases hw with rfl | rfl | rfl | rfl <;> omega
  · rcases hw with rfl | rfl | rfl | rfl
    exacts [hopsN _ (mem_ops hA hB).1, hopsN _ (mem_ops hA hB).2.1,
      hopsN _ (mem_ops hB hA).2.1, hopsN _ (mem_ops hA hB).2.2]
  · subst hB
    obtain ⟨h1, h2, h3, h4⟩ := hc A (Or.inr hA)
    rcases hw with rfl | rfl | rfl | rfl
    · rwa [Nat.add_comm]
    · exact h3
    · exact h2
    · rwa [Nat.mul_comm]
  · subst hB
    rcases hw with rfl | rfl | rfl | rfl <;> omega
  · subst hA
    obtain ⟨h1, h2, h3, h4⟩ := hc B (Or.inr hB)
    rcases hw with rfl | rfl | rfl | rfl
    exacts [h1, h2, h3, h4]
  · subst hA; subst hB
    obtain ⟨h1, h2, h3, h4⟩ := hc _ (Or.inl rfl)
    rcases hw with rfl | rfl | rfl | rfl
    exacts [h1, h2, h3, h4]

theorem no7 (N : ℕ) (hN : N ≠ 0)
    (hg : ∀ j ≤ 5, ∀ T ∈ L j, ∃ T' : List ℕ, (∀ v, v ∈ T' ↔ v ∈ T) ∧ good N T' = true)
    (x : ℕ → ℤ)
    (h0 : x 0 = 1)
    (hx : ∀ k, 0 < k → k ≤ 7 → ∃ i < k, ∃ j < k,
      x k = x i + x j ∨ x k = x i * x j ∨ x k = x i - x j) :
    ∀ i ≤ 7, (x i).natAbs ≠ N := by
  obtain ⟨j, hj, T0, hT0, hcov0⟩ := cover x h0 hx 5 (by norm_num)
  obtain ⟨T, hTT, hgT⟩ := hg j hj T0 hT0
  have hcov : ∀ i ≤ 5, (x i).natAbs = 0 ∨ (x i).natAbs ∈ T := fun i hi =>
    (hcov0 i hi).imp_right (hTT _).2
  have hTg := good_spec hN hgT
  obtain ⟨hNT, hops⟩ := hTg
  have hNT' : ∀ v ∈ T, v ≠ N := fun v hv h => hNT (h ▸ hv)
  have hopsN : ∀ e ∈ ops T, e ≠ N := fun e he => (hops e he).1
  have hok : ∀ v : ℕ, (v = 0 ∨ v ∈ T) → v ≠ N := by
    rintro v (rfl | hv)
    · exact hN.symm
    · exact hNT' v hv
  -- step 6
  obtain ⟨p, hp, q, hq, hw6⟩ := hx 6 (by norm_num) (by norm_num)
  have h6 := ok_step (hcov p (by omega)) (hcov q (by omega)) (abs_op _ _ _ hw6)
  intro i hi
  rcases (show i ≤ 5 ∨ i = 6 ∨ i = 7 by omega) with hi | rfl | rfl
  · exact hok _ (hcov i hi)
  · rcases h6 with h6 | h6
    · exact hok _ h6
    · exact hopsN _ h6
  · obtain ⟨p', hp', q', hq', hw7⟩ := hx 7 (by norm_num) (by norm_num)
    have hw := abs_op _ _ _ hw7
    rcases h6 with h6 | h6
    · have hr : ∀ r < 7, (x r).natAbs = 0 ∨ (x r).natAbs ∈ T := by
        intro r hr
        rcases (show r ≤ 5 ∨ r = 6 by omega) with hr | rfl
        · exact hcov r hr
        · exact h6
      rcases ok_step (hr p' hp') (hr q' hq') hw with h | h
      · exact hok _ h
      · exact hopsN _ h
    · have hc := hops _ h6
      have hr : ∀ r < 7, (x r).natAbs = 0 ∨ (x r).natAbs ∈ T ∨ (x r).natAbs = (x 6).natAbs := by
        intro r hr
        rcases (show r ≤ 5 ∨ r = 6 by omega) with hr | rfl
        · rcases hcov r hr with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr rfl)
      refine fin_step hN hNT' hopsN hc.1 ?_ (hr p' hp') (hr q' hq') hw
      intro y hy
      have := hc.2 y (by rcases hy with rfl | hy; exact List.mem_cons_self; exact List.mem_cons_of_mem _ hy)
      exact this

theorem not_comp (m : ℕ) (hm : m ≤ 7) : ¬ Computes m ((3358 : ℕ) : ℤ) := by
  rintro ⟨x, h0, hxm, hx⟩
  let y : ℕ → ℤ := fun k => if k ≤ m then x k else 1
  have hy0 : y 0 = 1 := by simp [y, h0]
  have hy : ∀ k, 0 < k → k ≤ 7 → ∃ i < k, ∃ j < k,
      y k = y i + y j ∨ y k = y i * y j ∨ y k = y i - y j := by
    intro k hk1 hk2
    by_cases hkm : k ≤ m
    · obtain ⟨i, hi, j, hj, h⟩ := hx k hk1 hkm
      refine ⟨i, hi, j, hj, ?_⟩
      simp only [y, if_pos hkm, if_pos (show i ≤ m by omega), if_pos (show j ≤ m by omega)]
      exact h
    · refine ⟨0, hk1, 0, hk1, Or.inr (Or.inl ?_)⟩
      simp [y, hkm, h0]
  have := no7 3358 (by norm_num) check3358 y hy0 hy m hm
  apply this
  simp [y, hxm]

/-- The computation 1, 2, 4, 16, 15, 225, 3375, 3359, 3358. -/
def w : ℕ → ℤ := fun k => [1, 2, 4, 16, 15, 225, 3375, 3359, 3358].getD k 0

theorem comp7 : Computes 7 ((3359 : ℕ) : ℤ) := by
  refine ⟨w, rfl, rfl, fun k hk1 hk2 => ?_⟩
  interval_cases k <;> decide

theorem comp8 : Computes 8 ((3358 : ℕ) : ℤ) := by
  refine ⟨w, rfl, rfl, fun k hk1 hk2 => ?_⟩
  interval_cases k <;> decide

theorem cost3359 : cost 3359 ≤ 7 := Nat.sInf_le comp7

theorem cost3358 : 8 ≤ cost 3358 :=
  le_csInf ⟨8, comp8⟩ (fun m hm => by
    by_contra h
    exact not_comp m (by omega) hm)

end OMA.A330705Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a330705.main) := by
  intro h
  have hlt : OMA.S_oeis_a330705.cost 3359 < OMA.S_oeis_a330705.cost (3359 - 1) := by
    have h1 := OMA.A330705Disproof.cost3359
    have h2 := OMA.A330705Disproof.cost3358
    show OMA.S_oeis_a330705.cost 3359 < OMA.S_oeis_a330705.cost 3358
    omega
  exact h 3359 (by norm_num) hlt (by norm_num)
