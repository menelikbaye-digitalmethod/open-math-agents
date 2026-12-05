import OMAStatements.S_oeis_a193168
import Mathlib

open PowerSeries

namespace KingProof

open OMA.S_oeis_a193168

abbrev V := ℕ × ℕ
abbrev Spec := List ℕ × Option (List ℕ)
abbrev Pair := List (List V) × List (List V)

def chainFrom : V → List V → Prop
  | _, [] => True
  | v, w :: T => KingAdj v w ∧ chainFrom w T

def lst : V → List V → V
  | v, [] => v
  | _, w :: T => lst w T

theorem lst_append (v : V) (T U : List V) : lst v (T ++ U) = lst (lst v T) U := by
  induction T generalizing v with
  | nil => rfl
  | cons w T ih => exact ih w

theorem lst_mem (v : V) (T : List V) : lst v T ∈ v :: T := by
  induction T generalizing v with
  | nil => exact List.mem_singleton_self v
  | cons w T ih => exact List.mem_cons_of_mem v (ih w)

theorem chainFrom_append (v : V) (T U : List V) :
    chainFrom v (T ++ U) ↔ chainFrom v T ∧ chainFrom (lst v T) U := by
  induction T generalizing v with
  | nil => simp [chainFrom, lst]
  | cons w T ih => simp only [List.cons_append, chainFrom, lst, ih, and_assoc]

theorem chainFrom_iff_isChain (v : V) (T : List V) :
    chainFrom v T ↔ (v :: T).IsChain KingAdj := by
  induction T generalizing v with
  | nil => simp [chainFrom]
  | cons w T ih => simp only [chainFrom, List.isChain_cons_cons, ih]

theorem getLast?_cons_lst (v : V) (T : List V) : (v :: T).getLast? = some (lst v T) := by
  induction T generalizing v with
  | nil => rfl
  | cons w T ih => rw [List.getLast?_cons_cons, ih w]; rfl

def rw3 : List ℕ := [1, 2, 3]

theorem mem_rw3 {r : ℕ} : r ∈ rw3 ↔ 1 ≤ r ∧ r ≤ 3 := by
  simp only [rw3, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]
  omega

def nb (r : ℕ) : List ℕ := rw3.filter (fun t => decide (t ≤ r + 1 ∧ r ≤ t + 1))

theorem mem_nb {r t : ℕ} : t ∈ nb r ↔ (1 ≤ t ∧ t ≤ 3) ∧ t ≤ r + 1 ∧ r ≤ t + 1 := by
  simp only [nb, List.mem_filter, mem_rw3, decide_eq_true_eq]

theorem kadj_iff (u v : V) : KingAdj u v ↔ (u.1 ≠ v.1 ∨ u.2 ≠ v.2) ∧ u.1 ≤ v.1 + 1 ∧
    v.1 ≤ u.1 + 1 ∧ u.2 ≤ v.2 + 1 ∧ v.2 ≤ u.2 + 1 := by
  obtain ⟨u1, u2⟩ := u
  obtain ⟨v1, v2⟩ := v
  simp only [KingAdj, ne_eq, Prod.mk.injEq, not_and_or]

theorem full3 (F : List ℕ) (hF : F.Nodup) (hr : ∀ r ∈ F, 1 ≤ r ∧ r ≤ 3) (hl : 3 ≤ F.length)
    (r : ℕ) (h1 : 1 ≤ r) (h3 : r ≤ 3) : r ∈ F := by
  by_contra hn
  have hsub : F.toFinset ⊆ (Finset.Icc 1 3).erase r := by
    intro x hx
    rw [List.mem_toFinset] at hx
    rw [Finset.mem_erase, Finset.mem_Icc]
    exact ⟨fun h => hn (h ▸ hx), hr x hx⟩
  have hc := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hF, Finset.card_erase_of_mem (by simp; omega)] at hc
  simp at hc
  omega

def InStrip (n c : ℕ) (v : V) : Prop := c ≤ v.1 ∧ v.1 ≤ n ∧ 1 ≤ v.2 ∧ v.2 ≤ 3

def EndOK (n c : ℕ) : Option (List ℕ) → V → Prop
  | none, v => v = (n, 3)
  | some B, v => v.1 = c ∧ v.2 ∈ B

def IsRun (n c : ℕ) (s : Spec) (R : List V) : Prop :=
  ∃ r T, R = (c, r) :: T ∧ r ∈ s.1 ∧ chainFrom (c, r) T ∧ (∀ v ∈ R, InStrip n c v) ∧
    EndOK n c s.2 (lst (c, r) T)

def J (n c : ℕ) (done todo : List Spec) (F : List ℕ) (x : Pair) : Prop :=
  List.Forall₂ (IsRun n (c + 1)) done x.1 ∧ List.Forall₂ (IsRun n c) todo x.2 ∧
    (F.map (fun r => ((c, r) : V)) ++ (x.1.flatten ++ x.2.flatten)).Nodup

theorem strip_of_runs {n c : ℕ} {ss : List Spec} {rs : List (List V)}
    (h : List.Forall₂ (IsRun n c) ss rs) : ∀ v ∈ rs.flatten, InStrip n c v := by
  induction h with
  | nil => simp
  | cons hR _ ih =>
    intro v hv
    rw [List.flatten_cons, List.mem_append] at hv
    rcases hv with hv | hv
    · obtain ⟨r, T, rfl, -, -, hs', -⟩ := hR
      exact hs' v hv
    · exact ih v hv

theorem nodup_of_count {l₁ l₂ : List V} (h : ∀ a, l₁.count a = l₂.count a) (h1 : l₁.Nodup) :
    l₂.Nodup :=
  (List.perm_iff_count.mpr h).nodup_iff.mp h1

def end1 (cn : Bool) : Option (List ℕ) → ℕ → Bool
  | some B, r => decide (r ∈ B)
  | none, r => cn && decide (r = 3)

theorem endOK_of_end1 {n c r : ℕ} {B : Option (List ℕ)}
    (h : end1 (decide (c = n)) B r = true) : EndOK n c B (c, r) := by
  cases B with
  | none =>
    simp only [end1, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h1, h2⟩ := h
    simp only [EndOK, h1, h2]
  | some B =>
    simp only [end1, decide_eq_true_eq] at h
    exact ⟨rfl, h⟩

theorem end1_of_endOK {n c r : ℕ} {B : Option (List ℕ)} (h : EndOK n c B (c, r)) :
    end1 (decide (c = n)) B r = true := by
  cases B with
  | none =>
    simp only [EndOK, Prod.mk.injEq] at h
    simp only [end1, Bool.and_eq_true, decide_eq_true_eq]
    exact h
  | some B =>
    simp only [EndOK] at h
    simp only [end1, decide_eq_true_eq]
    exact h.2

def g1 (v : V) (x : Pair) : Pair := (x.1, [v] :: x.2)

def g2 (v : V) : Pair → Pair
  | (es, R :: rs) => (es, (v :: R) :: rs)
  | (es, []) => (es, [[v]])

def g3a (v : V) : Pair → Pair
  | (Y :: es, rs) => (es, (v :: Y) :: rs)
  | ([], rs) => ([], [v] :: rs)

def g3b (v : V) : Pair → Pair
  | (Y :: es, R :: rs) => (es, (v :: (Y ++ R)) :: rs)
  | (es, rs) => (es, [v] :: rs)

theorem sound1 {n c : ℕ} (hc : c ≤ n) {s : Spec} {done todo : List Spec} {F : List ℕ} {r : ℕ}
    (hrA : r ∈ s.1) (hr : 1 ≤ r ∧ r ≤ 3) (he : end1 (decide (c = n)) s.2 r = true)
    {y : Pair} (hy : J n c done todo (r :: F) y) : J n c done (s :: todo) F (g1 (c, r) y) := by
  obtain ⟨es, rs⟩ := y
  obtain ⟨hd, ht, hnd⟩ := hy
  refine ⟨hd, List.Forall₂.cons ⟨r, [], rfl, hrA, trivial, ?_, endOK_of_end1 he⟩ ht, ?_⟩
  · intro v hv
    rw [List.mem_singleton] at hv
    subst hv
    exact ⟨le_rfl, hc, hr.1, hr.2⟩
  · refine nodup_of_count (fun a => ?_) hnd
    simp only [g1, List.map_cons, List.flatten_cons, List.count_append, List.count_cons,
      List.count_nil, List.singleton_append]
    omega

theorem sound2 {n c : ℕ} (hc : c ≤ n) {s : Spec} {done todo : List Spec} {F : List ℕ}
    {r r' : ℕ} (hrA : r ∈ s.1) (hr : 1 ≤ r ∧ r ≤ 3) (hadj : r' + 1 = r ∨ r + 1 = r')
    {y : Pair} (hy : J n c done (([r'], s.2) :: todo) (r :: F) y) :
    J n c done (s :: todo) F (g2 (c, r) y) := by
  obtain ⟨es, rs⟩ := y
  obtain ⟨hd, ht, hnd⟩ := hy
  obtain ⟨R', rs', hR', ht', rfl⟩ := List.forall₂_cons_left_iff.mp ht
  obtain ⟨r2, T', rfl, hr2, hch, hstrip, hend⟩ := hR'
  have hr2' : r2 = r' := by simpa using hr2
  subst hr2'
  refine ⟨hd, List.Forall₂.cons ⟨r, (c, r2) :: T', rfl, hrA, ⟨?_, hch⟩, ?_, hend⟩ ht', ?_⟩
  · rw [kadj_iff]
    simp only
    omega
  · intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact ⟨le_rfl, hc, hr.1, hr.2⟩
    · exact hstrip v hv
  · refine nodup_of_count (fun a => ?_) hnd
    simp only [g2, List.map_cons, List.flatten_cons, List.count_append, List.count_cons,
      List.count_nil, List.cons_append]
    omega

theorem sound3b {n c : ℕ} (hc : c ≤ n) {s : Spec} {done todo : List Spec} {F : List ℕ}
    {r r' : ℕ} (hrA : r ∈ s.1) (hr : 1 ≤ r ∧ r ≤ 3)
    {y : Pair} (hy : J n c ((nb r, some (nb r')) :: done) (([r'], s.2) :: todo) (r :: F) y) :
    J n c done (s :: todo) F (g3b (c, r) y) := by
  obtain ⟨es, rs⟩ := y
  obtain ⟨hd, ht, hnd⟩ := hy
  obtain ⟨Y, es', hY, hd', rfl⟩ := List.forall₂_cons_left_iff.mp hd
  obtain ⟨R', rs', hR', ht', rfl⟩ := List.forall₂_cons_left_iff.mp ht
  obtain ⟨y0, TY, rfl, hy0, hchY, hstripY, hendY⟩ := hY
  obtain ⟨r2, T', rfl, hr2, hch, hstrip, hend⟩ := hR'
  have hr2' : r2 = r' := by simpa using hr2
  subst hr2'
  rw [mem_nb] at hy0
  simp only [EndOK] at hendY
  obtain ⟨hz1, hz2⟩ := hendY
  rw [mem_nb] at hz2
  refine ⟨hd', List.Forall₂.cons ⟨r, ((c + 1, y0) :: TY) ++ ((c, r2) :: T'), rfl, hrA, ?_, ?_, ?_⟩
    ht', ?_⟩
  · rw [chainFrom_append]
    refine ⟨⟨?_, hchY⟩, ?_⟩
    · rw [kadj_iff]
      simp only
      omega
    · refine ⟨?_, hch⟩
      rw [kadj_iff]
      have : lst (c, r) ((c + 1, y0) :: TY) = lst (c + 1, y0) TY := rfl
      rw [this]
      omega
  · intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact ⟨le_rfl, hc, hr.1, hr.2⟩
    · rcases List.mem_append.mp hv with hv | hv
      · have := hstripY v hv
        exact ⟨Nat.le_of_succ_le this.1, this.2.1, this.2.2.1, this.2.2.2⟩
      · exact hstrip v hv
  · rw [lst_append]
    exact hend
  · refine nodup_of_count (fun a => ?_) hnd
    simp only [g3b, List.map_cons, List.flatten_cons, List.count_append, List.count_cons,
      List.count_nil, List.cons_append]
    omega

theorem sound3a {n c : ℕ} (hc : c ≤ n) {s : Spec} {done todo : List Spec} {F : List ℕ}
    {r : ℕ} (hrA : r ∈ s.1) (hr : 1 ≤ r ∧ r ≤ 3) (hB : s.2 = none)
    {y : Pair} (hy : J n c ((nb r, none) :: done) todo (r :: F) y) :
    J n c done (s :: todo) F (g3a (c, r) y) := by
  obtain ⟨es, rs⟩ := y
  obtain ⟨hd, ht, hnd⟩ := hy
  obtain ⟨Y, es', hY, hd', rfl⟩ := List.forall₂_cons_left_iff.mp hd
  obtain ⟨y0, TY, rfl, hy0, hchY, hstripY, hendY⟩ := hY
  rw [mem_nb] at hy0
  refine ⟨hd', List.Forall₂.cons ⟨r, (c + 1, y0) :: TY, rfl, hrA, ⟨?_, hchY⟩, ?_, ?_⟩ ht, ?_⟩
  · rw [kadj_iff]
    simp only
    omega
  · intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact ⟨le_rfl, hc, hr.1, hr.2⟩
    · have := hstripY v hv
      exact ⟨Nat.le_of_succ_le this.1, this.2.1, this.2.2.1, this.2.2.2⟩
  · rw [hB]
    exact hendY
  · refine nodup_of_count (fun a => ?_) hnd
    simp only [g3a, List.map_cons, List.flatten_cons, List.count_append, List.count_cons,
      List.count_nil, List.cons_append]
    omega

theorem split_first (c : ℕ) (T : List V) :
    (∀ u ∈ T, u.1 ≠ c) ∨ ∃ Y r' R, T = Y ++ (c, r') :: R ∧ ∀ u ∈ Y, u.1 ≠ c := by
  induction T with
  | nil => exact Or.inl (by simp)
  | cons u T ih =>
    by_cases hu : u.1 = c
    · obtain ⟨u1, u2⟩ := u
      simp only at hu
      subst hu
      exact Or.inr ⟨[], u2, T, rfl, by simp⟩
    · rcases ih with h | ⟨Y, r', R, hT, hY⟩
      · refine Or.inl (fun v hv => ?_)
        rcases List.mem_cons.mp hv with rfl | hv
        · exact hu
        · exact h v hv
      · refine Or.inr ⟨u :: Y, r', R, by rw [hT]; rfl, fun v hv => ?_⟩
        rcases List.mem_cons.mp hv with rfl | hv
        · exact hu
        · exact hY v hv

theorem complete {n c : ℕ} {s : Spec} {done todo : List Spec} {F : List ℕ} {x : Pair}
    (hx : J n c done (s :: todo) F x) :
    ∃ r, r ∈ s.1 ∧ r ∉ F ∧ (1 ≤ r ∧ r ≤ 3) ∧
      ((end1 (decide (c = n)) s.2 r = true ∧ ∃ y, J n c done todo (r :: F) y ∧ x = g1 (c, r) y) ∨
       (∃ r', (r' ∉ F ∧ (r' + 1 = r ∨ r + 1 = r')) ∧ (1 ≤ r' ∧ r' ≤ 3) ∧
          ∃ y, J n c done (([r'], s.2) :: todo) (r :: F) y ∧ x = g2 (c, r) y) ∨
       (∃ r', (r' ∉ F ∧ r' ≠ r) ∧ (1 ≤ r' ∧ r' ≤ 3) ∧
          ∃ y, J n c ((nb r, some (nb r')) :: done) (([r'], s.2) :: todo) (r :: F) y ∧
            x = g3b (c, r) y) ∨
       (s.2 = none ∧ ∃ y, J n c ((nb r, none) :: done) todo (r :: F) y ∧ x = g3a (c, r) y)) := by
  obtain ⟨es, rs⟩ := x
  obtain ⟨hd, ht, hnd⟩ := hx
  obtain ⟨R, rs', hR, ht', hrs⟩ := List.forall₂_cons_left_iff.mp ht
  simp only at hrs
  subst hrs
  obtain ⟨r, T, rfl, hrA, hch, hstrip, hend⟩ := hR
  have hr : 1 ≤ r ∧ r ≤ 3 := by
    have := hstrip (c, r) (List.mem_cons_self ..)
    exact ⟨this.2.2.1, this.2.2.2⟩
  have hdisj := List.disjoint_of_nodup_append hnd
  have hinR : ∀ v ∈ (c, r) :: T, v ∈ es.flatten ++ (((c, r) :: T) :: rs').flatten := by
    intro v hv
    simp only [List.flatten_cons, List.mem_append]
    exact Or.inr (Or.inl hv)
  have hnotF : ∀ r'', (c, r'') ∈ (c, r) :: T → r'' ∉ F := by
    intro r'' hm hF
    exact hdisj (List.mem_map.mpr ⟨r'', hF, rfl⟩) (hinR _ hm)
  have hRnd : ((c, r) :: T).Nodup := by
    have h2 := hnd.of_append_right
    simp only [List.flatten_cons] at h2
    exact (h2.of_append_right).of_append_left
  have hrF : r ∉ F := hnotF r (List.mem_cons_self ..)
  refine ⟨r, hrA, hrF, hr, ?_⟩
  rcases T with _ | ⟨w, T'⟩
  · refine Or.inl ⟨end1_of_endOK hend, (es, rs'), ⟨hd, ht', ?_⟩, rfl⟩
    refine nodup_of_count (fun a => ?_) hnd
    simp only [List.map_cons, List.flatten_cons, List.count_append, List.count_cons,
      List.count_nil, List.cons_append, List.nil_append]
    omega
  obtain ⟨hadj, hch'⟩ := hch
  have hw := hstrip w (by simp)
  obtain ⟨w1, w2⟩ := w
  have hadj' := (kadj_iff _ _).mp hadj
  simp only [InStrip] at hadj' hw
  rcases Nat.lt_or_ge w1 (c + 1) with hlt | hge
  · -- a vertical step inside column c
    have hw1 : c = w1 := by omega
    subst hw1
    have hw2F : w2 ∉ F := hnotF w2 (by simp)
    refine Or.inr (Or.inl ⟨w2, ⟨hw2F, by omega⟩, ⟨hw.2.2.1, hw.2.2.2⟩,
      (es, ((c, w2) :: T') :: rs'), ⟨hd, List.Forall₂.cons ⟨w2, T', rfl,
        List.mem_singleton_self _, hch', fun v hv => hstrip v (List.mem_cons_of_mem _ hv),
        hend⟩ ht', ?_⟩, rfl⟩)
    refine nodup_of_count (fun a => ?_) hnd
    simp only [List.map_cons, List.flatten_cons, List.count_append, List.count_cons,
      List.count_nil, List.cons_append]
    omega
  · -- an excursion into the columns to the right of column c
    obtain rfl : w1 = c + 1 := by omega
    have hw2 : w2 ∈ nb r := by
      rw [mem_nb]
      omega
    rcases split_first c T' with hT | ⟨Y', r', R'', rfl, hY'⟩
    · -- the excursion runs to the end of the path
      have hlast : (lst (c + 1, w2) T').1 ≠ c := by
        rcases List.mem_cons.mp (lst_mem (c + 1, w2) T') with h | h
        · rw [h]
          simp
        · exact hT _ h
      cases hB : s.2 with
      | some B =>
        exfalso
        rw [hB] at hend
        exact hlast hend.1
      | none =>
        rw [hB] at hend
        refine Or.inr (Or.inr (Or.inr ⟨rfl, (((c + 1, w2) :: T') :: es, rs'),
          ⟨List.Forall₂.cons ⟨w2, T', rfl, hw2, hch', ?_, hend⟩ hd, ht', ?_⟩, rfl⟩))
        · intro u hu
          have h1 := hstrip u (List.mem_cons_of_mem _ hu)
          have h2 : u.1 ≠ c := by
            rcases List.mem_cons.mp hu with rfl | hu
            · simp
            · exact hT u hu
          exact ⟨by have := h1.1; omega, h1.2.1, h1.2.2.1, h1.2.2.2⟩
        · refine nodup_of_count (fun a => ?_) hnd
          simp only [List.map_cons, List.flatten_cons, List.count_append, List.count_cons,
            List.count_nil, List.cons_append]
          omega
    · -- the excursion returns to column c at the vertex (c, r')
      have hzmem : lst (c + 1, w2) Y' ∈ (c + 1, w2) :: Y' := lst_mem _ _
      have hzc : (lst (c + 1, w2) Y').1 ≠ c := by
        rcases List.mem_cons.mp hzmem with h | h
        · rw [h]
          simp
        · exact hY' _ h
      have hzR : lst (c + 1, w2) Y' ∈ (c, r) :: (c + 1, w2) :: (Y' ++ (c, r') :: R'') := by
        rcases List.mem_cons.mp hzmem with h | h
        · rw [h]
          simp
        · simp [h]
      have hzs := hstrip _ hzR
      simp only [InStrip] at hzs
      rw [chainFrom_append] at hch'
      obtain ⟨hchY, hadj2, hchR⟩ := hch'
      have hadj2' := (kadj_iff _ _).mp hadj2
      simp only at hadj2'
      have hvR : (c, r') ∈ (c, r) :: (c + 1, w2) :: (Y' ++ (c, r') :: R'') := by simp
      have hvs := hstrip _ hvR
      simp only [InStrip] at hvs
      have hr'F : r' ∉ F := hnotF r' hvR
      have hr'r : r' ≠ r := by
        intro h
        subst h
        rw [List.nodup_cons] at hRnd
        exact hRnd.1 (by simp)
      have hl : lst (c, r) ((c + 1, w2) :: (Y' ++ (c, r') :: R'')) = lst (c, r') R'' := by
        show lst (c + 1, w2) (Y' ++ (c, r') :: R'') = lst (c, r') R''
        rw [lst_append]
        rfl
      refine Or.inr (Or.inr (Or.inl ⟨r', ⟨hr'F, hr'r⟩, ⟨hvs.2.2.1, hvs.2.2.2⟩,
        (((c + 1, w2) :: Y') :: es, ((c, r') :: R'') :: rs'),
        ⟨List.Forall₂.cons ⟨w2, Y', rfl, hw2, hchY, ?_, ?_⟩ hd,
          List.Forall₂.cons ⟨r', R'', rfl, List.mem_singleton_self _, hchR, ?_, hl ▸ hend⟩ ht',
          ?_⟩, rfl⟩))
      · intro u hu
        have h1 := hstrip u (by
          rcases List.mem_cons.mp hu with h | h
          · rw [h]
            simp
          · simp [h])
        have h2 : u.1 ≠ c := by
          rcases List.mem_cons.mp hu with h | h
          · rw [h]
            simp
          · exact hY' u h
        exact ⟨by have := h1.1; omega, h1.2.1, h1.2.2.1, h1.2.2.2⟩
      · refine ⟨by omega, ?_⟩
        rw [mem_nb]
        omega
      · intro u hu
        exact hstrip u (by simp [hu])
      · refine nodup_of_count (fun a => ?_) hnd
        simp only [List.map_cons, List.flatten_cons, List.count_append, List.count_cons,
          List.count_nil, List.cons_append, List.append_assoc]
        omega

def ex (cn : Bool) : ℕ → List Spec → List Spec → List ℕ → List (List Spec)
  | _, done, [], _ => [done.reverse]
  | 0, _, _ :: _, _ => []
  | f + 1, done, s :: todo, F =>
    (rw3.filter (fun r => decide (r ∈ s.1 ∧ r ∉ F))).flatMap fun r =>
      (if end1 cn s.2 r then ex cn f done todo (r :: F) else []) ++
      ((rw3.filter (fun r' => decide (r' ∉ F ∧ (r' + 1 = r ∨ r + 1 = r')))).flatMap fun r' =>
        ex cn f done (([r'], s.2) :: todo) (r :: F)) ++
      ((rw3.filter (fun r' => decide (r' ∉ F ∧ r' ≠ r))).flatMap fun r' =>
        ex cn f ((nb r, some (nb r')) :: done) (([r'], s.2) :: todo) (r :: F)) ++
      (if s.2 = none then ex cn f ((nb r, none) :: done) todo (r :: F) else [])

def enCol (n c : ℕ) (next : List Spec → List Pair) :
    ℕ → List Spec → List Spec → List ℕ → List Pair
  | _, done, [], _ => (next done.reverse).map (fun y => (y.2.reverse, []))
  | 0, _, _ :: _, _ => []
  | f + 1, done, s :: todo, F =>
    (rw3.filter (fun r => decide (r ∈ s.1 ∧ r ∉ F))).flatMap fun r =>
      (if end1 (decide (c = n)) s.2 r then
        (enCol n c next f done todo (r :: F)).map (g1 (c, r)) else []) ++
      ((rw3.filter (fun r' => decide (r' ∉ F ∧ (r' + 1 = r ∨ r + 1 = r')))).flatMap fun r' =>
        (enCol n c next f done (([r'], s.2) :: todo) (r :: F)).map (g2 (c, r))) ++
      ((rw3.filter (fun r' => decide (r' ∉ F ∧ r' ≠ r))).flatMap fun r' =>
        (enCol n c next f ((nb r, some (nb r')) :: done) (([r'], s.2) :: todo) (r :: F)).map
          (g3b (c, r))) ++
      (if s.2 = none then
        (enCol n c next f ((nb r, none) :: done) todo (r :: F)).map (g3a (c, r)) else [])

def en (n : ℕ) : ℕ → ℕ → List Spec → List Pair
  | 0, _, st => if st = [] then [([], [])] else []
  | k + 1, c, st => enCol n c (en n k (c + 1)) 3 [] st []

theorem sum_flatMap {α : Type} (l : List α) (f : α → List ℕ) :
    (l.flatMap f).sum = (l.map (fun a => (f a).sum)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, List.sum_append, ih]

theorem enCol_length (n c : ℕ) (next : List Spec → List Pair) :
    ∀ f done todo F, (enCol n c next f done todo F).length =
      ((ex (decide (c = n)) f done todo F).map (fun t => (next t).length)).sum := by
  intro f
  induction f with
  | zero =>
    intro done todo F
    cases todo with
    | nil => simp [enCol, ex]
    | cons s todo => simp [enCol, ex]
  | succ f ih =>
    intro done todo F
    cases todo with
    | nil => simp [enCol, ex]
    | cons s todo =>
      simp only [enCol, ex, List.length_flatMap, List.map_flatMap, sum_flatMap]
      congr 1
      refine List.map_congr_left (fun r _ => ?_)
      simp only [List.length_append, List.map_append, List.sum_append, List.length_flatMap,
        List.map_flatMap, sum_flatMap]
      congr 1
      · congr 1
        · congr 1
          · cases h1 : end1 (decide (c = n)) s.2 r <;> simp [ih]
          · congr 1
            exact List.map_congr_left (fun r' _ => by simp [ih])
        · congr 1
          exact List.map_congr_left (fun r' _ => by simp [ih])
      · by_cases h2 : s.2 = none <;> simp [h2, ih]

def cnt : ℕ → List Spec → ℕ
  | 0, st => if st = [] then 1 else 0
  | k + 1, st => ((ex (decide (k = 0)) 3 [] st []).map (cnt k)).sum

theorem en_length (n : ℕ) : ∀ k, k ≤ n + 1 → ∀ st, (en n k (n + 1 - k) st).length = cnt k st := by
  intro k
  induction k with
  | zero =>
    intro _ st
    simp only [en, cnt]
    split <;> rfl
  | succ k ih =>
    intro hk st
    simp only [en, cnt]
    rw [enCol_length]
    have h1 : (n + 1 - (k + 1) = n) ↔ (k = 0) := by
      constructor <;> intro h <;> omega
    simp only [h1]
    congr 1
    refine List.map_congr_left (fun t _ => ?_)
    rw [show n + 1 - (k + 1) + 1 = n + 1 - k by omega]
    exact ih (by omega) t

theorem enCol_nil (n c : ℕ) (next : List Spec → List Pair) (f : ℕ) (done : List Spec)
    (F : List ℕ) : enCol n c next f done [] F = (next done.reverse).map (fun y => (y.2.reverse, [])) := by
  cases f <;> rfl

theorem mem_nil_case (n c : ℕ) (next : List Spec → List Pair)
    (hnext : ∀ t y, y ∈ next t ↔ y.1 = [] ∧ List.Forall₂ (IsRun n (c + 1)) t y.2 ∧
      y.2.flatten.Nodup)
    (f : ℕ) (done : List Spec) (F : List ℕ) (hF : F.Nodup) (x : Pair) :
    x ∈ enCol n c next f done [] F ↔ J n c done [] F x := by
  rw [enCol_nil, List.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨-, hy2, hy3⟩ := (hnext _ y).mp hy
    have hrev : List.Forall₂ (IsRun n (c + 1)) done y.2.reverse :=
      List.forall₂_reverse_iff.mp (by simpa using hy2)
    refine ⟨hrev, List.Forall₂.nil, ?_⟩
    simp only [List.flatten_nil, List.append_nil]
    rw [List.nodup_append]
    refine ⟨hF.map (fun a b h => by simpa using h), ?_, ?_⟩
    · exact ((List.Perm.flatten (List.reverse_perm y.2)).nodup_iff).mpr hy3
    · intro a ha b hb hab
      obtain ⟨r0, -, rfl⟩ := List.mem_map.mp ha
      have := strip_of_runs hrev b hb
      rw [← hab] at this
      simp [InStrip] at this
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨es, rs⟩ := x
    simp only at h1 h2 h3
    rw [List.forall₂_nil_left_iff] at h2
    subst h2
    refine ⟨([], es.reverse), (hnext _ _).mpr ⟨rfl, ?_, ?_⟩, ?_⟩
    · exact List.forall₂_reverse_iff.mpr h1
    · simp only [List.flatten_nil, List.append_nil] at h3
      exact ((List.Perm.flatten (List.reverse_perm es)).nodup_iff).mpr h3.of_append_right
    · simp

theorem enCol_mem (n c : ℕ) (hc : c ≤ n) (next : List Spec → List Pair)
    (hnext : ∀ t y, y ∈ next t ↔ y.1 = [] ∧ List.Forall₂ (IsRun n (c + 1)) t y.2 ∧
      y.2.flatten.Nodup) :
    ∀ f done todo F, F.Nodup → (∀ r ∈ F, 1 ≤ r ∧ r ≤ 3) → 3 ≤ f + F.length →
      ∀ x, x ∈ enCol n c next f done todo F ↔ J n c done todo F x := by
  intro f
  induction f with
  | zero =>
    intro done todo F hF hFr hl x
    cases todo with
    | nil => exact mem_nil_case n c next hnext 0 done F hF x
    | cons s todo =>
      simp only [enCol, List.not_mem_nil, false_iff]
      intro hx
      obtain ⟨r, -, hrF, hr, -⟩ := complete hx
      exact hrF (full3 F hF hFr (by omega) r hr.1 hr.2)
  | succ f ih =>
    intro done todo F hF hFr hl x
    cases todo with
    | nil => exact mem_nil_case n c next hnext (f + 1) done F hF x
    | cons s todo =>
      have ih' : ∀ (done' todo' : List Spec) (r : ℕ), r ∉ F → (1 ≤ r ∧ r ≤ 3) →
          ∀ y, y ∈ enCol n c next f done' todo' (r :: F) ↔ J n c done' todo' (r :: F) y :=
        fun done' todo' r hrF hr y =>
          ih done' todo' (r :: F) (List.nodup_cons.mpr ⟨hrF, hF⟩)
            (fun r' hr' => by
              rcases List.mem_cons.mp hr' with rfl | hr'
              · exact hr
              · exact hFr r' hr')
            (by simp; omega) y
      simp only [enCol]
      rw [List.mem_flatMap]
      constructor
      · rintro ⟨r, hrm, hx⟩
        rw [List.mem_filter, mem_rw3, decide_eq_true_eq] at hrm
        obtain ⟨hr, hrA, hrF⟩ := hrm
        simp only [List.mem_append] at hx
        rcases hx with ((hx | hx) | hx) | hx
        · split_ifs at hx with he
          · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
            exact sound1 hc hrA hr he ((ih' _ _ r hrF hr y).mp hy)
          · simp at hx
        · obtain ⟨r', hr', hx⟩ := List.mem_flatMap.mp hx
          rw [List.mem_filter, decide_eq_true_eq] at hr'
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
          exact sound2 hc hrA hr hr'.2.2 ((ih' _ _ r hrF hr y).mp hy)
        · obtain ⟨r', hr', hx⟩ := List.mem_flatMap.mp hx
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
          exact sound3b hc hrA hr ((ih' _ _ r hrF hr y).mp hy)
        · split_ifs at hx with hB
          · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
            exact sound3a hc hrA hr hB ((ih' _ _ r hrF hr y).mp hy)
          · simp at hx
      · intro hx
        obtain ⟨r, hrA, hrF, hr, hcase⟩ := complete hx
        refine ⟨r, ?_, ?_⟩
        · rw [List.mem_filter, mem_rw3, decide_eq_true_eq]
          exact ⟨hr, hrA, hrF⟩
        simp only [List.mem_append]
        rcases hcase with ⟨he, y, hy, rfl⟩ | ⟨r', ⟨hr'F, hadj⟩, hr', y, hy, rfl⟩ |
            ⟨r', ⟨hr'F, hr'r⟩, hr', y, hy, rfl⟩ | ⟨hB, y, hy, rfl⟩
        · refine Or.inl (Or.inl (Or.inl ?_))
          rw [if_pos he]
          exact List.mem_map.mpr ⟨y, (ih' _ _ r hrF hr y).mpr hy, rfl⟩
        · refine Or.inl (Or.inl (Or.inr ?_))
          refine List.mem_flatMap.mpr ⟨r', ?_, List.mem_map.mpr ⟨y, (ih' _ _ r hrF hr y).mpr hy, rfl⟩⟩
          rw [List.mem_filter, mem_rw3, decide_eq_true_eq]
          exact ⟨hr', hr'F, hadj⟩
        · refine Or.inl (Or.inr ?_)
          refine List.mem_flatMap.mpr ⟨r', ?_, List.mem_map.mpr ⟨y, (ih' _ _ r hrF hr y).mpr hy, rfl⟩⟩
          rw [List.mem_filter, mem_rw3, decide_eq_true_eq]
          exact ⟨hr', hr'F, hr'r⟩
        · refine Or.inr ?_
          rw [if_pos hB]
          exact List.mem_map.mpr ⟨y, (ih' _ _ r hrF hr y).mpr hy, rfl⟩

theorem en_mem (n : ℕ) : ∀ k c, c + k = n + 1 → ∀ st y, y ∈ en n k c st ↔
    y.1 = [] ∧ List.Forall₂ (IsRun n c) st y.2 ∧ y.2.flatten.Nodup := by
  intro k
  induction k with
  | zero =>
    intro c hck st y
    simp only [en]
    cases st with
    | nil =>
      simp only [if_true, List.mem_singleton, List.forall₂_nil_left_iff]
      constructor
      · rintro rfl
        simp
      · rintro ⟨h1, h2, -⟩
        obtain ⟨y1, y2⟩ := y
        simp only at h1 h2
        rw [h1, h2]
    | cons s st =>
      simp only [reduceCtorEq, if_false, List.not_mem_nil, false_iff]
      rintro ⟨-, h2, -⟩
      obtain ⟨R, rs, hR, -, -⟩ := List.forall₂_cons_left_iff.mp h2
      obtain ⟨r, T, rfl, -, -, hstrip, -⟩ := hR
      have := hstrip _ (List.mem_cons_self ..)
      simp only [InStrip] at this
      omega
  | succ k ih =>
    intro c hck st y
    simp only [en]
    rw [enCol_mem n c (by omega) (en n k (c + 1)) (ih (c + 1) (by omega)) 3 [] st []
      List.nodup_nil (by simp) (by simp) y]
    simp only [J, List.forall₂_nil_left_iff, List.map_nil, List.nil_append]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨h1, h2, ?_⟩
      rw [h1] at h3
      simpa using h3
    · rintro ⟨h1, h2, h3⟩
      refine ⟨h1, h2, ?_⟩
      rw [h1]
      simpa using h3

def S : Fin 22 → List Spec := ![
[([1], none)],
  [([2, 3], none)],
  [([1, 2, 3], some [2, 3]), ([2, 3], none)],
  [([1, 2, 3], none)],
  [([1, 2], some [1, 2, 3]), ([2, 3], none)],
  [([1, 2], some [1, 2, 3]), ([1, 2, 3], some [2, 3]), ([2, 3], none)],
  [([1, 2], some [1, 2, 3]), ([1, 2, 3], none)],
  [([1, 2], some [2, 3]), ([1, 2, 3], none)],
  [([1, 2], some [2, 3]), ([2, 3], some [1, 2, 3]), ([1, 2, 3], none)],
  [([1, 2], some [2, 3]), ([2, 3], none)],
  [([1, 2], none)],
  [([2, 3], some [1, 2]), ([1, 2], none)],
  [([1, 2, 3], some [1, 2]), ([1, 2], some [2, 3]), ([2, 3], none)],
  [([1, 2, 3], some [1, 2]), ([1, 2], none)],
  [([1, 2, 3], some [2, 3]), ([2, 3], some [1, 2]), ([1, 2], none)],
  [([2, 3], some [1, 2]), ([1, 2, 3], none)],
  [([2, 3], some [1, 2]), ([1, 2], some [1, 2, 3]), ([1, 2, 3], none)],
  [([2, 3], some [1, 2, 3]), ([1, 2], none)],
  [([2, 3], some [1, 2, 3]), ([1, 2, 3], some [1, 2]), ([1, 2], none)],
  [([2, 3], some [1, 2, 3]), ([1, 2, 3], none)],
  [([1, 2, 3], some [1, 2]), ([2, 3], none)],
  [([1, 2, 3], some [2, 3]), ([1, 2], none)]]

def Lidx : Fin 22 → List (Fin 22) := ![
[1, 2, 3, 4, 5, 6, 7, 8, 9, 10],
  [9, 10, 11, 1, 12, 13, 14, 2, 3, 10, 13, 3, 15, 16, 11, 17, 18, 19, 1],
  [1, 4, 7, 11, 1, 10, 13, 3],
  [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 9, 10, 11, 1, 12, 13, 14, 2, 3, 10, 13, 3, 15, 16, 11, 17, 18, 19, 1],
  [1, 2, 3, 3, 19, 1, 1, 4, 7, 11, 1, 1, 20],
  [1, 3],
  [1, 2, 3, 3, 19, 1, 1, 4, 7, 9, 10, 11, 1, 1, 10, 20, 21],
  [1, 4, 7, 9, 10, 11, 1, 10, 21],
  [10],
  [1, 4, 7, 11, 1],
  [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 9, 10, 11, 1, 12, 13, 14, 2, 3],
  [9, 10, 10, 15, 17],
  [1],
  [1, 2, 3, 9, 10, 10, 15, 17],
  [10],
  [9, 10, 11, 1, 1, 20, 10, 15, 17],
  [1],
  [9, 10, 10, 21, 3, 6, 10, 10, 13, 3, 10, 15, 17],
  [3, 10],
  [9, 10, 11, 1, 1, 10, 20, 21, 3, 6, 10, 10, 13, 3, 10, 15, 17],
  [1, 2, 3, 3, 19, 1, 1, 4, 11, 1, 1, 20, 15],
  [7, 9, 10, 10, 21, 3, 6, 10, 10, 13, 3, 10, 17]]

def base : Fin 22 → ℤ := ![1, 2, 2, 3, 5, 1, 5, 2, 0, 2, 2, 0, 1, 1, 0, 2, 1, 0, 0, 2, 5, 0]

def u1 : Fin 22 → ℤ := ![24, 26, 17, 50, 32, 5, 38, 17, 2, 11, 37, 8, 2, 15, 2, 17, 2, 26, 5, 35, 32, 26]

def u2 : Fin 22 → ℤ := ![235, 389, 211, 624, 371, 76, 482, 220, 37, 109, 403, 128, 26, 221, 37, 220, 26, 418, 87, 510, 371, 418]

def u3 : Fin 22 → ℤ := ![2922, 5174, 2745, 8096, 5004, 1013, 6337, 2830, 403, 1497, 5070, 1553, 389, 2777, 403, 2830, 389, 5131, 1027, 6408, 5004, 5131]

def u4 : Fin 22 → ℤ := ![38169, 66159, 35678, 104328, 65606, 13270, 82374, 36503, 5070, 19735, 65873, 19598, 5174, 35613, 5070, 36503, 5174, 65245, 13166, 82150, 65606, 65245]

def u5 : Fin 22 → ℤ := ![494596, 851037, 459839, 1345633, 844592, 170487, 1061318, 470751, 65873, 254025, 851824, 253229, 66159, 459394, 65873, 470751, 66159, 842736, 170201, 1060258, 844592, 842736]

def u6 : Fin 22 → ℤ := ![6375379, 10978235, 5927497, 17353614, 10879712, 2196670, 13680121, 6071055, 851824, 3270646, 10982392, 3271160, 851037, 5927669, 851824, 6071055, 851037, 10881346, 2197457, 13681241, 10879712, 10881346]

def u7 : Fin 22 → ℤ := ![82191766, 141609280, 76442072, 223801046, 140308780, 28331849, 176425556, 78295173, 10982392, 42178397, 141605840, 42187831, 10978235, 76447177, 10982392, 78295173, 10978235, 140331371, 28336006, 176438713, 140308780, 140331371]

def u8 : Fin 22 → ℤ := ![1059980385, 1826262942, 985864407, 2886243327, 1809629841, 365410326, 2275351289, 1009731792, 141605840, 544010344, 1826212655, 544016621, 141609280, 985869019, 141605840, 1009731792, 141609280, 1809640337, 365406886, 2275355508, 1809629841, 1809640337]

def u9 : Fin 22 → ℤ := ![13670322763, 23552042802, 12714229139, 37222365565, 23338029374, 4712506269, 29344105365, 13021980129, 1826212655, 7015904138, 23552017198, 7015807783, 1826262942, 12714178459, 1826212655, 13021980129, 1826262942, 23337793047, 4712455982, 29343965393, 23338029374, 23337793047]

def u10 : Fin 22 → ℤ := ![176299392634, 303737889981, 163968464112, 480037282615, 300976986332, 60774408367, 378434717913, 167937634471, 23552017198, 90479902890, 303738413315, 90479711710, 23552042802, 163968349216, 23552017198, 167937634471, 23552042802, 300976571305, 60774382763, 378434494066, 300976986332, 300976571305]

def u11 : Fin 22 → ℤ := ![2273637717194, 3917150846083, 2114614157621, 6190788563277, 3881538292158, 783775172596, 4880471592983, 2165803413300, 303738413315, 1166870112475, 3917151791033, 1166870935296, 303737889981, 2114614572004, 303738413315, 2165803413300, 303737889981, 3881540378905, 783775695930, 4880472856909, 3881538292158, 3881540378905]

def u12 : Fin 22 → ℤ := ![29321902354841, 50517444223803, 27271069259234, 79839346578644, 50058169304411, 10107939409360, 62940883377857, 27931228406366, 3917151791033, 15048514332920, 50517439635926, 15048517486746, 3917150846083, 27271071053727, 3917151791033, 27931228406366, 3917150846083, 50058176530291, 10107940354310, 62940887449911, 50058169304411, 50058176530291]

def hv (x : Pair) : Option V := x.2.head?.bind List.head?

theorem hv_g1 (v : V) (y : Pair) : hv (g1 v y) = some v := rfl

theorem hv_g2 (v : V) (y : Pair) : hv (g2 v y) = some v := by
  obtain ⟨es, rs⟩ := y
  cases rs <;> rfl

theorem hv_g3a (v : V) (y : Pair) : hv (g3a v y) = some v := by
  obtain ⟨es, rs⟩ := y
  cases es <;> rfl

theorem hv_g3b (v : V) (y : Pair) : hv (g3b v y) = some v := by
  obtain ⟨es, rs⟩ := y
  cases es <;> cases rs <;> rfl

def tl (x : Pair) : List V :=
  match x.2 with
  | (_ :: T) :: _ => T
  | _ => []

def cls (c : ℕ) (x : Pair) : ℕ × ℕ :=
  match tl x with
  | [] => (0, 0)
  | u :: T =>
    if u.1 = c then (1, u.2) else
      match (u :: T).find? (fun w => decide (w.1 = c)) with
      | some w => (2, w.2)
      | none => (3, 0)

theorem cls_g1 (c : ℕ) (v : V) (y : Pair) : cls c (g1 v y) = (0, 0) := rfl

theorem cls_g2 {n c : ℕ} {done todo : List Spec} {F : List ℕ} {r' : ℕ} {B : Option (List ℕ)}
    {y : Pair} (hy : J n c done (([r'], B) :: todo) F y) (v : V) : cls c (g2 v y) = (1, r') := by
  obtain ⟨es, rs⟩ := y
  obtain ⟨-, ht, -⟩ := hy
  obtain ⟨R, rs', hR, -, hrs⟩ := List.forall₂_cons_left_iff.mp ht
  simp only at hrs
  subst hrs
  obtain ⟨r2, T, rfl, hr2, -⟩ := hR
  have h2 : r2 = r' := by simpa using hr2
  subst h2
  simp [g2, cls, tl]

theorem cls_g3b {n c : ℕ} {done todo : List Spec} {F : List ℕ} {s1 : Spec} {r' : ℕ}
    {B : Option (List ℕ)} {y : Pair} (hy : J n c (s1 :: done) (([r'], B) :: todo) F y) (v : V) :
    cls c (g3b v y) = (2, r') := by
  obtain ⟨es, rs⟩ := y
  obtain ⟨hd, ht, -⟩ := hy
  obtain ⟨Y, es', hY, -, hes⟩ := List.forall₂_cons_left_iff.mp hd
  obtain ⟨R, rs', hR, -, hrs⟩ := List.forall₂_cons_left_iff.mp ht
  simp only at hes hrs
  subst hes hrs
  obtain ⟨y0, TY, rfl, -, -, hstripY, -⟩ := hY
  obtain ⟨r2, T, rfl, hr2, -⟩ := hR
  have h2 : r2 = r' := by simpa using hr2
  subst h2
  have hTY : ∀ u ∈ TY, ¬ (decide (u.1 = c) = true) := by
    intro u hu h
    have := (hstripY u (List.mem_cons_of_mem _ hu)).1
    simp only [decide_eq_true_eq] at h
    omega
  have hne : ¬ (c + 1 = c) := by omega
  simp only [g3b, cls, tl, List.cons_append, if_neg hne]
  simp [List.find?_eq_none.mpr hTY]

theorem cls_g3a {n c : ℕ} {done todo : List Spec} {F : List ℕ} {A1 : List ℕ} {y : Pair}
    (hy : J n c ((A1, none) :: done) todo F y) (v : V) : cls c (g3a v y) = (3, 0) := by
  obtain ⟨es, rs⟩ := y
  obtain ⟨hd, -, -⟩ := hy
  obtain ⟨Y, es', hY, -, hes⟩ := List.forall₂_cons_left_iff.mp hd
  simp only at hes
  subst hes
  obtain ⟨y0, TY, rfl, -, -, hstripY, -⟩ := hY
  have hall : ∀ u ∈ (c + 1, y0) :: TY, ¬ (decide (u.1 = c) = true) := by
    intro u hu h
    have := (hstripY u hu).1
    simp only [decide_eq_true_eq] at h
    omega
  have hne : ¬ (c + 1 = c) := by omega
  simp only [g3a, cls, tl, if_neg hne]
  rw [List.find?_eq_none.mpr hall]

theorem take_drop_split (c : ℕ) (Y R : List V) (hY : ∀ u ∈ Y, u.1 ≠ c)
    (hR : ∃ r t, R = (c, r) :: t) :
    (Y ++ R).takeWhile (fun w => decide (w.1 ≠ c)) = Y ∧
      (Y ++ R).dropWhile (fun w => decide (w.1 ≠ c)) = R := by
  induction Y with
  | nil =>
    obtain ⟨r, t, rfl⟩ := hR
    simp
  | cons u Y ih =>
    have hu : decide (u.1 ≠ c) = true := by simpa using hY u (List.mem_cons_self ..)
    have h := ih (fun w hw => hY w (List.mem_cons_of_mem _ hw))
    simp only [List.cons_append, List.takeWhile_cons_of_pos (p := fun w : V => decide (w.1 ≠ c)) hu,
      List.dropWhile_cons_of_pos (p := fun w : V => decide (w.1 ≠ c)) hu, h.1, h.2, and_self]

def ug2 (x : Pair) : Pair :=
  match x.2 with
  | (_ :: R) :: rs => (x.1, R :: rs)
  | _ => x

def ug3a (x : Pair) : Pair :=
  match x.2 with
  | (_ :: Y) :: rs => (Y :: x.1, rs)
  | _ => x

def ug3b (c : ℕ) (x : Pair) : Pair :=
  match x.2 with
  | (_ :: T) :: rs => (T.takeWhile (fun w => decide (w.1 ≠ c)) :: x.1,
      T.dropWhile (fun w => decide (w.1 ≠ c)) :: rs)
  | _ => x

theorem shape2 {n c : ℕ} {done todo : List Spec} {F : List ℕ} {s : Spec} {y : Pair}
    (hy : J n c done (s :: todo) F y) : ∃ es R rs, y = (es, R :: rs) := by
  obtain ⟨es, rs⟩ := y
  obtain ⟨-, ht, -⟩ := hy
  obtain ⟨R, rs', -, -, hrs⟩ := List.forall₂_cons_left_iff.mp ht
  simp only at hrs
  exact ⟨es, R, rs', by rw [hrs]⟩

theorem shape3a {n c : ℕ} {done todo : List Spec} {F : List ℕ} {s : Spec} {y : Pair}
    (hy : J n c (s :: done) todo F y) : ∃ Y es rs, y = (Y :: es, rs) := by
  obtain ⟨es, rs⟩ := y
  obtain ⟨hd, -, -⟩ := hy
  obtain ⟨Y, es', -, -, hes⟩ := List.forall₂_cons_left_iff.mp hd
  simp only at hes
  exact ⟨Y, es', rs, by rw [hes]⟩

theorem shape3b {n c : ℕ} {done todo : List Spec} {F : List ℕ} {s s' : Spec} {y : Pair}
    (hy : J n c (s' :: done) (s :: todo) F y) :
    ∃ Y es R rs, y = (Y :: es, R :: rs) ∧ (∀ u ∈ Y, u.1 ≠ c) ∧ ∃ r t, R = (c, r) :: t := by
  obtain ⟨es0, rs0⟩ := y
  obtain ⟨hd, ht, -⟩ := hy
  obtain ⟨Y, es, hY, -, hes⟩ := List.forall₂_cons_left_iff.mp hd
  obtain ⟨R, rs, hR, -, hrs⟩ := List.forall₂_cons_left_iff.mp ht
  simp only at hes hrs
  subst hes hrs
  obtain ⟨y0, TY, rfl, -, -, hstripY, -⟩ := hY
  obtain ⟨r2, T, rfl, -⟩ := hR
  refine ⟨_, es, _, rs, rfl, fun u hu => ?_, r2, T, rfl⟩
  have := (hstripY u hu).1
  omega

def blkOf (n c : ℕ) (E : List Spec → List Spec → List ℕ → List Pair) (done : List Spec)
    (s : Spec) (todo : List Spec) (F : List ℕ) (r : ℕ) : List Pair :=
  (if end1 (decide (c = n)) s.2 r then (E done todo (r :: F)).map (g1 (c, r)) else []) ++
  ((rw3.filter (fun r' => decide (r' ∉ F ∧ (r' + 1 = r ∨ r + 1 = r')))).flatMap fun r' =>
    (E done (([r'], s.2) :: todo) (r :: F)).map (g2 (c, r))) ++
  ((rw3.filter (fun r' => decide (r' ∉ F ∧ r' ≠ r))).flatMap fun r' =>
    (E ((nb r, some (nb r')) :: done) (([r'], s.2) :: todo) (r :: F)).map (g3b (c, r))) ++
  (if s.2 = none then (E ((nb r, none) :: done) todo (r :: F)).map (g3a (c, r)) else [])

theorem enCol_succ (n c : ℕ) (next : List Spec → List Pair) (f : ℕ) (done : List Spec)
    (s : Spec) (todo : List Spec) (F : List ℕ) :
    enCol n c next (f + 1) done (s :: todo) F =
      (rw3.filter (fun r => decide (r ∈ s.1 ∧ r ∉ F))).flatMap
        (blkOf n c (enCol n c next f) done s todo F) := rfl

theorem hv_blk (n c : ℕ) (E : List Spec → List Spec → List ℕ → List Pair) (done : List Spec)
    (s : Spec) (todo : List Spec) (F : List ℕ) (r : ℕ) :
    ∀ x ∈ blkOf n c E done s todo F r, hv x = some (c, r) := by
  intro x hx
  simp only [blkOf, List.mem_append, List.mem_flatMap, List.mem_map] at hx
  rcases hx with ((hx | ⟨r', -, y, -, rfl⟩) | ⟨r', -, y, -, rfl⟩) | hx
  · split_ifs at hx
    · obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
      exact hv_g1 _ _
    · simp at hx
  · exact hv_g2 _ _
  · exact hv_g3b _ _
  · split_ifs at hx
    · obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
      exact hv_g3a _ _
    · simp at hx

theorem rw3_nodup : rw3.Nodup := by decide

theorem blk_nodup (n c : ℕ) (E : List Spec → List Spec → List ℕ → List Pair) (done : List Spec)
    (s : Spec) (todo : List Spec) (F : List ℕ) (r : ℕ)
    (hE : ∀ done' todo', (E done' todo' (r :: F)).Nodup ∧
      ∀ y, y ∈ E done' todo' (r :: F) → J n c done' todo' (r :: F) y) :
    (blkOf n c E done s todo F r).Nodup := by
  -- the four parts
  have hP1 : (if end1 (decide (c = n)) s.2 r then (E done todo (r :: F)).map (g1 (c, r))
      else []).Nodup ∧ ∀ x ∈ (if end1 (decide (c = n)) s.2 r then
        (E done todo (r :: F)).map (g1 (c, r)) else []), cls c x = (0, 0) := by
    split_ifs
    · refine ⟨(hE done todo).1.map_on (fun y _ y' _ h => ?_), fun x hx => ?_⟩
      · have := congrArg (fun z : Pair => (z.1, z.2.tail)) h
        simpa [g1] using this
      · obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
        exact cls_g1 _ _ _
    · simp
  have hP2 : ((rw3.filter (fun r' => decide (r' ∉ F ∧ (r' + 1 = r ∨ r + 1 = r')))).flatMap
      fun r' => (E done (([r'], s.2) :: todo) (r :: F)).map (g2 (c, r))).Nodup ∧
      ∀ x ∈ (rw3.filter (fun r' => decide (r' ∉ F ∧ (r' + 1 = r ∨ r + 1 = r')))).flatMap
        (fun r' => (E done (([r'], s.2) :: todo) (r :: F)).map (g2 (c, r))), (cls c x).1 = 1 := by
    refine ⟨List.nodup_flatMap.mpr ⟨fun r' _ => ?_, ?_⟩, fun x hx => ?_⟩
    · refine (hE done _).1.map_on (fun y hy y' hy' h => ?_)
      obtain ⟨es, R, rs, rfl⟩ := shape2 ((hE done _).2 y hy)
      obtain ⟨es', R', rs', rfl⟩ := shape2 ((hE done _).2 y' hy')
      have := congrArg ug2 h
      simpa [g2, ug2] using this
    · refine (rw3_nodup.filter _).pairwise_of_forall_ne (fun r1 _ r2 _ hne => ?_)
      exact fun x hx1 hx2 => by
        obtain ⟨y1, hy1, rfl⟩ := List.mem_map.mp hx1
        obtain ⟨y2, hy2, h12⟩ := List.mem_map.mp hx2
        have c1 := cls_g2 ((hE done _).2 y1 hy1) (c, r)
        have c2 := cls_g2 ((hE done _).2 y2 hy2) (c, r)
        rw [h12, c1] at c2
        simp only [Prod.mk.injEq, true_and] at c2
        exact hne c2
    · obtain ⟨r', -, hx⟩ := List.mem_flatMap.mp hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      rw [cls_g2 ((hE done _).2 y hy) (c, r)]
  have hP3 : ((rw3.filter (fun r' => decide (r' ∉ F ∧ r' ≠ r))).flatMap fun r' =>
      (E ((nb r, some (nb r')) :: done) (([r'], s.2) :: todo) (r :: F)).map (g3b (c, r))).Nodup ∧
      ∀ x ∈ (rw3.filter (fun r' => decide (r' ∉ F ∧ r' ≠ r))).flatMap (fun r' =>
        (E ((nb r, some (nb r')) :: done) (([r'], s.2) :: todo) (r :: F)).map (g3b (c, r))),
        (cls c x).1 = 2 := by
    refine ⟨List.nodup_flatMap.mpr ⟨fun r' _ => ?_, ?_⟩, fun x hx => ?_⟩
    · refine (hE _ _).1.map_on (fun y hy y' hy' h => ?_)
      obtain ⟨Y, es, R, rs, rfl, hY, hR⟩ := shape3b ((hE _ _).2 y hy)
      obtain ⟨Y', es', R', rs', rfl, hY', hR'⟩ := shape3b ((hE _ _).2 y' hy')
      have h1 := congrArg (ug3b c) h
      have e1 : ug3b c (g3b (c, r) (Y :: es, R :: rs)) = (Y :: es, R :: rs) := by
        have := take_drop_split c Y R hY hR
        simp only [g3b, ug3b, this.1, this.2]
      have e2 : ug3b c (g3b (c, r) (Y' :: es', R' :: rs')) = (Y' :: es', R' :: rs') := by
        have := take_drop_split c Y' R' hY' hR'
        simp only [g3b, ug3b, this.1, this.2]
      rw [e1, e2] at h1
      exact h1
    · refine (rw3_nodup.filter _).pairwise_of_forall_ne (fun r1 _ r2 _ hne => ?_)
      exact fun x hx1 hx2 => by
        obtain ⟨y1, hy1, rfl⟩ := List.mem_map.mp hx1
        obtain ⟨y2, hy2, h12⟩ := List.mem_map.mp hx2
        have c1 := cls_g3b ((hE _ _).2 y1 hy1) (c, r)
        have c2 := cls_g3b ((hE _ _).2 y2 hy2) (c, r)
        rw [h12, c1] at c2
        simp only [Prod.mk.injEq, true_and] at c2
        exact hne c2
    · obtain ⟨r', -, hx⟩ := List.mem_flatMap.mp hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      rw [cls_g3b ((hE _ _).2 y hy) (c, r)]
  have hP4 : (if s.2 = none then (E ((nb r, none) :: done) todo (r :: F)).map (g3a (c, r))
      else []).Nodup ∧ ∀ x ∈ (if s.2 = none then
        (E ((nb r, none) :: done) todo (r :: F)).map (g3a (c, r)) else []), cls c x = (3, 0) := by
    split_ifs
    · refine ⟨(hE _ _).1.map_on (fun y hy y' hy' h => ?_), fun x hx => ?_⟩
      · obtain ⟨Y, es, rs, rfl⟩ := shape3a ((hE _ _).2 y hy)
        obtain ⟨Y', es', rs', rfl⟩ := shape3a ((hE _ _).2 y' hy')
        have := congrArg ug3a h
        simpa [g3a, ug3a] using this
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        exact cls_g3a ((hE _ _).2 y hy) _
    · simp
  simp only [blkOf]
  refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨List.nodup_append.mpr
    ⟨hP1.1, hP2.1, ?_⟩, hP3.1, ?_⟩, hP4.1, ?_⟩
  · intro a ha b hb hab
    subst hab
    have := hP2.2 a hb
    rw [hP1.2 a ha] at this
    simp at this
  · intro a ha b hb hab
    subst hab
    have h3 := hP3.2 a hb
    rcases List.mem_append.mp ha with ha | ha
    · rw [hP1.2 a ha] at h3
      simp at h3
    · rw [hP2.2 a ha] at h3
      simp at h3
  · intro a ha b hb hab
    subst hab
    have h4 := hP4.2 a hb
    rcases List.mem_append.mp ha with ha | ha
    · rcases List.mem_append.mp ha with ha | ha
      · rw [hP1.2 a ha] at h4
        simp at h4
      · have := hP2.2 a ha
        rw [h4] at this
        simp at this
    · have := hP3.2 a ha
      rw [h4] at this
      simp at this

theorem enCol_nodup (n c : ℕ) (hc : c ≤ n) (next : List Spec → List Pair)
    (hnext : ∀ t y, y ∈ next t ↔ y.1 = [] ∧ List.Forall₂ (IsRun n (c + 1)) t y.2 ∧
      y.2.flatten.Nodup)
    (hnn : ∀ t, (next t).Nodup) :
    ∀ f done todo F, F.Nodup → (∀ r ∈ F, 1 ≤ r ∧ r ≤ 3) → 3 ≤ f + F.length →
      (enCol n c next f done todo F).Nodup := by
  have hnil : ∀ f done F, (enCol n c next f done [] F).Nodup := by
    intro f done F
    rw [enCol_nil]
    refine (hnn _).map_on (fun y hy y' hy' h => ?_)
    have h1 := ((hnext _ y).mp hy).1
    have h2 := ((hnext _ y').mp hy').1
    simp only [Prod.mk.injEq, List.reverse_inj, and_true] at h
    exact Prod.ext (h1.trans h2.symm) h
  intro f
  induction f with
  | zero =>
    intro done todo F _ _ _
    cases todo with
    | nil => exact hnil 0 done F
    | cons s todo => exact List.nodup_nil
  | succ f ih =>
    intro done todo F hF hFr hl
    cases todo with
    | nil => exact hnil (f + 1) done F
    | cons s todo =>
      rw [enCol_succ, List.nodup_flatMap]
      refine ⟨fun r hr => ?_, ?_⟩
      · rw [List.mem_filter, mem_rw3, decide_eq_true_eq] at hr
        obtain ⟨hr13, -, hrF⟩ := hr
        have hF' : (r :: F).Nodup := List.nodup_cons.mpr ⟨hrF, hF⟩
        have hFr' : ∀ r'' ∈ r :: F, 1 ≤ r'' ∧ r'' ≤ 3 := by
          intro r'' h
          rcases List.mem_cons.mp h with rfl | h
          · exact hr13
          · exact hFr r'' h
        have hl' : 3 ≤ f + (r :: F).length := by simp; omega
        exact blk_nodup n c (enCol n c next f) done s todo F r (fun done' todo' =>
          ⟨ih done' todo' (r :: F) hF' hFr' hl',
            fun y hy => (enCol_mem n c hc next hnext f done' todo' (r :: F) hF' hFr' hl' y).mp hy⟩)
      · refine (rw3_nodup.filter _).pairwise_of_forall_ne (fun r1 _ r2 _ hne => ?_)
        exact fun x hx1 hx2 => by
          have e1 := hv_blk n c (enCol n c next f) done s todo F r1 x hx1
          have e2 := hv_blk n c (enCol n c next f) done s todo F r2 x hx2
          rw [e1] at e2
          simp only [Option.some.injEq, Prod.mk.injEq, true_and] at e2
          exact hne e2

theorem en_nodup (n : ℕ) : ∀ k c, c + k = n + 1 → ∀ st, (en n k c st).Nodup := by
  intro k
  induction k with
  | zero =>
    intro c _ st
    simp only [en]
    split <;> simp
  | succ k ih =>
    intro c hck st
    simp only [en]
    exact enCol_nodup n c (by omega) (en n k (c + 1)) (en_mem n k (c + 1) (by omega))
      (ih (c + 1) (by omega)) 3 [] st [] List.nodup_nil (by simp) (by simp)

def s0 : Spec := ([1], none)

theorem path_iff (n : ℕ) (p : List V) : IsKingPath n p ↔ IsRun n 1 s0 p ∧ p.Nodup := by
  constructor
  · rintro ⟨hh, hl, hnd, hg, hch⟩
    cases p with
    | nil => simp at hh
    | cons v T =>
      simp only [List.head?_cons, Option.some.injEq] at hh
      subst hh
      refine ⟨⟨1, T, rfl, List.mem_singleton_self 1, (chainFrom_iff_isChain _ _).mpr hch, hg, ?_⟩,
        hnd⟩
      rw [getLast?_cons_lst, Option.some.injEq] at hl
      exact hl
  · rintro ⟨⟨r, T, rfl, hr, hch, hstrip, hend⟩, hnd⟩
    have hr1 : r = 1 := by simpa [s0] using hr
    subst hr1
    refine ⟨rfl, ?_, hnd, hstrip, (chainFrom_iff_isChain _ _).mp hch⟩
    rw [getLast?_cons_lst]
    exact congrArg some hend

theorem a_eq (n : ℕ) (hn : 1 ≤ n) : a n = (en n n 1 [s0]).length := by
  have hmem := en_mem n n 1 (by omega) [s0]
  have hnd := en_nodup n n 1 (by omega) [s0]
  have hset : {p : List V | IsKingPath n p} =
      (((en n n 1 [s0]).map (fun y => y.2.headD [])).toFinset : Set (List V)) := by
    ext p
    simp only [Set.mem_ofPred_eq, List.coe_toFinset, List.mem_map]
    constructor
    · intro hp
      obtain ⟨h1, h2⟩ := (path_iff n p).mp hp
      exact ⟨([], [p]), (hmem _).mpr ⟨rfl, List.Forall₂.cons h1 List.Forall₂.nil,
        by simpa using h2⟩, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨-, h2, h3⟩ := (hmem y).mp hy
      obtain ⟨R, rs, hR, hrs, h⟩ := List.forall₂_cons_left_iff.mp h2
      rw [List.forall₂_nil_left_iff] at hrs
      subst hrs
      rw [h] at h3 ⊢
      exact (path_iff n R).mpr ⟨hR, by simpa using h3⟩
  unfold a
  rw [hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup, List.length_map]
  refine hnd.map_on (fun y hy y' hy' h => ?_)
  obtain ⟨h1, h2, -⟩ := (hmem y).mp hy
  obtain ⟨h1', h2', -⟩ := (hmem y').mp hy'
  obtain ⟨R, rs, -, hrs, e⟩ := List.forall₂_cons_left_iff.mp h2
  obtain ⟨R', rs', -, hrs', e'⟩ := List.forall₂_cons_left_iff.mp h2'
  rw [List.forall₂_nil_left_iff] at hrs hrs'
  subst hrs hrs'
  rw [e, e'] at h
  simp only [List.headD_cons] at h
  exact Prod.ext (h1.trans h1'.symm) (by rw [e, e', h])

theorem a_zero : a 0 = 0 := by
  unfold a
  have h : {p : List (ℕ × ℕ) | IsKingPath 0 p} = ∅ := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hh, -, -, hg, -⟩
    cases p with
    | nil => simp at hh
    | cons v T =>
      simp only [List.head?_cons, Option.some.injEq] at hh
      have := hg v (List.mem_cons_self ..)
      rw [hh] at this
      simp [InGrid] at this
  rw [h, Set.ncard_empty]

theorem a_cnt (k : ℕ) : a (k + 1) = cnt (k + 1) [s0] := by
  rw [a_eq (k + 1) (by omega)]
  have h := en_length (k + 1) (k + 1) (by omega) [s0]
  rw [show k + 1 + 1 - (k + 1) = 1 by omega] at h
  exact h

theorem exS : ∀ i : Fin 22, ex false 3 [] (S i) [] = (Lidx i).map S := by decide +kernel

theorem cnt1 : ∀ i : Fin 22, (cnt 1 (S i) : ℤ) = base i := by decide +kernel

def step (v : Fin 22 → ℤ) : Fin 22 → ℤ := fun i => ((Lidx i).map v).sum

def vec : ℕ → Fin 22 → ℤ
  | 0 => base
  | k + 1 => step (vec k)

theorem cnt_vec : ∀ k, ∀ i : Fin 22, (cnt (k + 1) (S i) : ℤ) = vec k i := by
  intro k
  induction k with
  | zero => exact cnt1
  | succ k ih =>
    intro i
    show (((ex (decide (k + 1 = 0)) 3 [] (S i) []).map (cnt (k + 1))).sum : ℤ) =
      ((Lidx i).map (vec k)).sum
    rw [show decide (k + 1 = 0) = false by simp, exS i, List.map_map, Nat.cast_list_sum,
      List.map_map]
    congr 1
    exact List.map_congr_left (fun j _ => by simp [ih j])

theorem v1 : vec 1 = u1 := by
  show step base = u1
  decide +kernel

theorem v2 : vec 2 = u2 := by
  show step (vec 1) = u2
  rw [v1]
  decide +kernel

theorem v3 : vec 3 = u3 := by
  show step (vec 2) = u3
  rw [v2]
  decide +kernel

theorem v4 : vec 4 = u4 := by
  show step (vec 3) = u4
  rw [v3]
  decide +kernel

theorem v5 : vec 5 = u5 := by
  show step (vec 4) = u5
  rw [v4]
  decide +kernel

theorem v6 : vec 6 = u6 := by
  show step (vec 5) = u6
  rw [v5]
  decide +kernel

theorem v7 : vec 7 = u7 := by
  show step (vec 6) = u7
  rw [v6]
  decide +kernel

theorem v8 : vec 8 = u8 := by
  show step (vec 7) = u8
  rw [v7]
  decide +kernel

theorem v9 : vec 9 = u9 := by
  show step (vec 8) = u9
  rw [v8]
  decide +kernel

theorem v10 : vec 10 = u10 := by
  show step (vec 9) = u10
  rw [v9]
  decide +kernel

theorem v11 : vec 11 = u11 := by
  show step (vec 10) = u11
  rw [v10]
  decide +kernel

theorem v12 : vec 12 = u12 := by
  show step (vec 11) = u12
  rw [v11]
  decide +kernel

theorem lsum_add (L : List (Fin 22)) (f g : Fin 22 → ℤ) :
    (L.map (fun j => f j + g j)).sum = (L.map f).sum + (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [List.map_cons, List.sum_cons, ih]; ring

theorem lsum_sub (L : List (Fin 22)) (f g : Fin 22 → ℤ) :
    (L.map (fun j => f j - g j)).sum = (L.map f).sum - (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [List.map_cons, List.sum_cons, ih]; ring

theorem lsum_mul (L : List (Fin 22)) (c : ℤ) (f : Fin 22 → ℤ) :
    (L.map (fun j => c * f j)).sum = c * (L.map f).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [List.map_cons, List.sum_cons, ih]; ring

theorem rec_vec : ∀ m, ∀ i : Fin 22, vec (m + 12) i = 12 * vec (m + 11) i + 6 * vec (m + 10) i
    + 50 * vec (m + 9) i + 300 * vec (m + 8) i - 194 * vec (m + 7) i - 833 * vec (m + 6) i
    + 352 * vec (m + 5) i + 661 * vec (m + 4) i - 84 * vec (m + 3) i - 219 * vec (m + 2) i
    + 72 * vec (m + 1) i + 54 * vec m i := by
  intro m
  induction m with
  | zero =>
    intro i
    simp only [Nat.zero_add]
    rw [v12, v11, v10, v9, v8, v7, v6, v5, v4, v3, v2, v1]
    show u12 i = 12 * u11 i + 6 * u10 i + 50 * u9 i + 300 * u8 i - 194 * u7 i - 833 * u6 i
      + 352 * u5 i + 661 * u4 i - 84 * u3 i - 219 * u2 i + 72 * u1 i + 54 * base i
    revert i
    decide +kernel
  | succ m ih =>
    intro i
    show ((Lidx i).map (vec (m + 12))).sum = 12 * ((Lidx i).map (vec (m + 11))).sum
      + 6 * ((Lidx i).map (vec (m + 10))).sum + 50 * ((Lidx i).map (vec (m + 9))).sum
      + 300 * ((Lidx i).map (vec (m + 8))).sum - 194 * ((Lidx i).map (vec (m + 7))).sum
      - 833 * ((Lidx i).map (vec (m + 6))).sum + 352 * ((Lidx i).map (vec (m + 5))).sum
      + 661 * ((Lidx i).map (vec (m + 4))).sum - 84 * ((Lidx i).map (vec (m + 3))).sum
      - 219 * ((Lidx i).map (vec (m + 2))).sum + 72 * ((Lidx i).map (vec (m + 1))).sum
      + 54 * ((Lidx i).map (vec m)).sum
    rw [List.map_congr_left (fun j _ => ih j)]
    simp only [lsum_add, lsum_sub, lsum_mul]

theorem a_vec (k : ℕ) : (a (k + 1) : ℤ) = vec k 0 := by
  rw [a_cnt]
  exact cnt_vec k 0

theorem recurrence (n : ℕ) (hn : n > 12) :
    (a n : ℤ) = 12 * a (n - 1) + 6 * a (n - 2) + 50 * a (n - 3) + 300 * a (n - 4)
      - 194 * a (n - 5) - 833 * a (n - 6) + 352 * a (n - 7) + 661 * a (n - 8)
      - 84 * a (n - 9) - 219 * a (n - 10) + 72 * a (n - 11) + 54 * a (n - 12) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 13 := ⟨n - 13, by omega⟩
  rw [show m + 13 = m + 12 + 1 by omega, show m + 12 + 1 - 1 = m + 11 + 1 by omega,
    show m + 12 + 1 - 2 = m + 10 + 1 by omega, show m + 12 + 1 - 3 = m + 9 + 1 by omega,
    show m + 12 + 1 - 4 = m + 8 + 1 by omega, show m + 12 + 1 - 5 = m + 7 + 1 by omega,
    show m + 12 + 1 - 6 = m + 6 + 1 by omega, show m + 12 + 1 - 7 = m + 5 + 1 by omega,
    show m + 12 + 1 - 8 = m + 4 + 1 by omega, show m + 12 + 1 - 9 = m + 3 + 1 by omega,
    show m + 12 + 1 - 10 = m + 2 + 1 by omega, show m + 12 + 1 - 11 = m + 1 + 1 by omega,
    show m + 12 + 1 - 12 = m + 1 by omega]
  simp only [a_vec]
  exact rec_vec m 0

theorem a0q : (a 0 : ℚ) = 0 := by rw [a_zero]; rfl

theorem a1q : (a 1 : ℚ) = 1 := by
  have h := a_vec 0
  have h2 : vec 0 0 = 1 := rfl
  rw [h2] at h
  exact_mod_cast h

theorem a2q : (a 2 : ℚ) = 24 := by
  have h := a_vec 1
  rw [v1] at h
  have h2 : u1 0 = 24 := rfl
  rw [h2] at h
  exact_mod_cast h

theorem a3q : (a 3 : ℚ) = 235 := by
  have h := a_vec 2
  rw [v2] at h
  have h2 : u2 0 = 235 := rfl
  rw [h2] at h
  exact_mod_cast h

theorem a4q : (a 4 : ℚ) = 2922 := by
  have h := a_vec 3
  rw [v3] at h
  have h2 : u3 0 = 2922 := rfl
  rw [h2] at h
  exact_mod_cast h

theorem a5q : (a 5 : ℚ) = 38169 := by
  have h := a_vec 4
  rw [v4] at h
  have h2 : u4 0 = 38169 := rfl
  rw [h2] at h
  exact_mod_cast h

theorem a6q : (a 6 : ℚ) = 494596 := by
  have h := a_vec 5
  rw [v5] at h
  have h2 : u5 0 = 494596 := rfl
  rw [h2] at h
  exact_mod_cast h

theorem a7q : (a 7 : ℚ) = 6375379 := by
  have h := a_vec 6
  rw [v6] at h
  have h2 : u6 0 = 6375379 := rfl
  rw [h2] at h
  exact_mod_cast h

theorem a8q : (a 8 : ℚ) = 82191766 := by
  have h := a_vec 7
  rw [v7] at h
  have h2 : u7 0 = 82191766 := rfl
  rw [h2] at h
  exact_mod_cast h

theorem a9q : (a 9 : ℚ) = 1059980385 := by
  have h := a_vec 8
  rw [v8] at h
  have h2 : u8 0 = 1059980385 := rfl
  rw [h2] at h
  exact_mod_cast h

theorem a10q : (a 10 : ℚ) = 13670322763 := by
  have h := a_vec 9
  rw [v9] at h
  have h2 : u9 0 = 13670322763 := rfl
  rw [h2] at h
  exact_mod_cast h

theorem a11q : (a 11 : ℚ) = 176299392634 := by
  have h := a_vec 10
  rw [v10] at h
  have h2 : u10 0 = 176299392634 := rfl
  rw [h2] at h
  exact_mod_cast h

theorem a12q : (a 12 : ℚ) = 2273637717194 := by
  have h := a_vec 11
  rw [v11] at h
  have h2 : u11 0 = 2273637717194 := rfl
  rw [h2] at h
  exact_mod_cast h

noncomputable def Qc : ℚ⟦X⟧ := C 1 * X ^ 0 + C (-12) * X ^ 1 + C (-6) * X ^ 2 + C (-50) * X ^ 3 + C (-300) * X ^ 4 + C 194 * X ^ 5 + C 833 * X ^ 6 + C (-352) * X ^ 7 + C (-661) * X ^ 8 + C 84 * X ^ 9 + C 219 * X ^ 10 + C (-72) * X ^ 11 + C (-54) * X ^ 12

noncomputable def Pc : ℚ⟦X⟧ := C 1 * X ^ 1 + C 12 * X ^ 2 + C (-59) * X ^ 3 + C (-92) * X ^ 4 + C 195 * X ^ 5 + C 280 * X ^ 6 + C 102 * X ^ 7 + C (-178) * X ^ 8 + C (-67) * X ^ 9 + C 109 * X ^ 10 + C (-75) * X ^ 11 + C (-54) * X ^ 12

theorem coeff_term (A : ℕ → ℚ) (q : ℚ) (t k : ℕ) :
    coeff k (PowerSeries.mk A * (C q * X ^ t)) = q * (if t ≤ k then A (k - t) else 0) := by
  rw [show PowerSeries.mk A * (C q * X ^ t) = C q * (PowerSeries.mk A * X ^ t) by ring,
    coeff_C_mul, coeff_mul_X_pow', coeff_mk]

theorem coeff_pterm (q : ℚ) (t k : ℕ) :
    coeff k (C q * X ^ t : ℚ⟦X⟧) = q * (if k = t then 1 else 0) := by
  rw [coeff_C_mul, coeff_X_pow]

theorem gf_mul : PowerSeries.mk (fun n => (a n : ℚ)) * Qc = Pc := by
  ext k
  simp only [Qc, Pc, mul_add, map_add, coeff_term, coeff_pterm]
  by_cases hk : 13 ≤ k
  · have hrec := recurrence k (by omega)
    have hq : (a k : ℚ) = 12 * a (k - 1) + 6 * a (k - 2) + 50 * a (k - 3) + 300 * a (k - 4)
        - 194 * a (k - 5) - 833 * a (k - 6) + 352 * a (k - 7) + 661 * a (k - 8)
        - 84 * a (k - 9) - 219 * a (k - 10) + 72 * a (k - 11) + 54 * a (k - 12) := by
      exact_mod_cast hrec
    rw [if_pos (show 0 ≤ k by omega), if_pos (show 1 ≤ k by omega), if_pos (show 2 ≤ k by omega), if_pos (show 3 ≤ k by omega), if_pos (show 4 ≤ k by omega), if_pos (show 5 ≤ k by omega), if_pos (show 6 ≤ k by omega), if_pos (show 7 ≤ k by omega), if_pos (show 8 ≤ k by omega), if_pos (show 9 ≤ k by omega), if_pos (show 10 ≤ k by omega), if_pos (show 11 ≤ k by omega), if_pos (show 12 ≤ k by omega), if_neg (show k ≠ 1 by omega), if_neg (show k ≠ 2 by omega), if_neg (show k ≠ 3 by omega), if_neg (show k ≠ 4 by omega), if_neg (show k ≠ 5 by omega), if_neg (show k ≠ 6 by omega), if_neg (show k ≠ 7 by omega), if_neg (show k ≠ 8 by omega), if_neg (show k ≠ 9 by omega), if_neg (show k ≠ 10 by omega), if_neg (show k ≠ 11 by omega), if_neg (show k ≠ 12 by omega)]
    simp only [Nat.sub_zero]
    push_cast
    linarith
  · interval_cases k <;> simp [a0q, a1q, a2q, a3q, a4q, a5q, a6q, a7q, a8q, a9q, a10q, a11q, a12q] <;> norm_num

theorem gf : PowerSeries.mk (fun n => (a n : ℚ)) =
      X * (1 + 12 * X - 59 * X ^ 2 - 92 * X ^ 3 + 195 * X ^ 4 + 280 * X ^ 5 + 102 * X ^ 6
        - 178 * X ^ 7 - 67 * X ^ 8 + 109 * X ^ 9 - 75 * X ^ 10 - 54 * X ^ 11) *
      ((1 + X + 9 * X ^ 2 + 24 * X ^ 3 + 9 * X ^ 4) *
        (1 - 13 * X - 2 * X ^ 2 + 45 * X ^ 3 - 24 * X ^ 4 - 22 * X ^ 5 + 9 * X ^ 6 + 8 * X ^ 7
          - 6 * X ^ 8))⁻¹ := by
  have hQ : ((1 + X + 9 * X ^ 2 + 24 * X ^ 3 + 9 * X ^ 4) *
        (1 - 13 * X - 2 * X ^ 2 + 45 * X ^ 3 - 24 * X ^ 4 - 22 * X ^ 5 + 9 * X ^ 6 + 8 * X ^ 7
          - 6 * X ^ 8) : ℚ⟦X⟧) = Qc := by
    simp only [Qc, map_one, map_neg, map_ofNat, pow_zero, pow_one, mul_one, one_mul]
    ring
  have hP : (X * (1 + 12 * X - 59 * X ^ 2 - 92 * X ^ 3 + 195 * X ^ 4 + 280 * X ^ 5 + 102 * X ^ 6
        - 178 * X ^ 7 - 67 * X ^ 8 + 109 * X ^ 9 - 75 * X ^ 10 - 54 * X ^ 11) : ℚ⟦X⟧) = Pc := by
    simp only [Pc, map_one, map_neg, map_ofNat, pow_zero, pow_one, mul_one, one_mul]
    ring
  have hcc : constantCoeff ((1 + X + 9 * X ^ 2 + 24 * X ^ 3 + 9 * X ^ 4) *
        (1 - 13 * X - 2 * X ^ 2 + 45 * X ^ 3 - 24 * X ^ 4 - 22 * X ^ 5 + 9 * X ^ 6 + 8 * X ^ 7
          - 6 * X ^ 8) : ℚ⟦X⟧) ≠ 0 := by
    simp [constantCoeff_X]
  rw [← (show PowerSeries.mk (fun n => (a n : ℚ)) * ((1 + X + 9 * X ^ 2 + 24 * X ^ 3 + 9 * X ^ 4) *
        (1 - 13 * X - 2 * X ^ 2 + 45 * X ^ 3 - 24 * X ^ 4 - 22 * X ^ 5 + 9 * X ^ 6 + 8 * X ^ 7
          - 6 * X ^ 8)) = X * (1 + 12 * X - 59 * X ^ 2 - 92 * X ^ 3 + 195 * X ^ 4 + 280 * X ^ 5
        + 102 * X ^ 6 - 178 * X ^ 7 - 67 * X ^ 8 + 109 * X ^ 9 - 75 * X ^ 10 - 54 * X ^ 11) by
      rw [hQ, hP]; exact gf_mul),
    mul_assoc, PowerSeries.mul_inv_cancel _ hcc, mul_one]

end KingProof

theorem OMA.solution : type_of% @OMA.S_oeis_a193168.main :=
  ⟨KingProof.recurrence, KingProof.gf⟩
