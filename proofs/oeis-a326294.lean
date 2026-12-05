import OMAStatements.S_oeis_a326294
import Mathlib

namespace WisemanA326294

open scoped BigOperators
open OMA.S_oeis_a326294

def Connected {n : ℕ} (E : Edges n) : Prop :=
  ∀ a b, Relation.ReflTransGen (Adj E) a b

theorem first_neighbor_partition {n : ℕ} (E : Edges (n+2))
    (h : Allowed E) (b : Fin (n+2)) (hb : (0,b) ∈ E)
    (hmax : ∀ d, (0,d) ∈ E → d ≤ b) (a d : Fin (n+2))
    (had : (a,d) ∈ E) :
    a = 0 ∧ d ≤ b ∨ 0 < a ∧ a < b ∧ d = b ∨ b ≤ a := by
  rcases eq_or_ne a 0 with rfl | ha
  · exact Or.inl ⟨rfl, hmax d had⟩
  by_cases hab : a < b
  · have hap : 0 < a := pos_iff_ne_zero.mpr ha
    exact Or.inr (Or.inl ⟨hap, hab, h.2 0 b a d hb had hap hab⟩)
  · exact Or.inr (Or.inr (le_of_not_gt hab))

theorem intermediate_adj {n : ℕ} {E : Edges (n+2)}
    (h : Allowed E) (b : Fin (n+2)) (hb : (0,b) ∈ E)
    (i : Fin (n+2)) (hip : 0 < i) (hib : i < b) (j : Fin (n+2))
    (hij : Adj E i j) : j = 0 ∨ j = b := by
  rcases hij with hij | hji
  · exact Or.inr (h.2 0 b i j hb hij hip hib)
  · by_cases hj : j = 0
    · exact Or.inl hj
    have hjp : 0 < j := pos_iff_ne_zero.mpr hj
    have hjb : j < b := lt_trans (h.1 j i hji) hib
    have heq := h.2 0 b j i hb hji hjp hjb
    exact (ne_of_lt hib heq).elim

theorem no_reversed_spokes {n : ℕ} {E : Edges (n+2)}
    (h : Allowed E) (b i j : Fin (n+2)) (hi : 0 < i) (hij : i < j) (hj : j < b)
    (hr : (i,b) ∈ E) (hl : (0,j) ∈ E) : False :=
  (ne_of_lt hj).symm (h.2 0 j i b hl hr hi hij)

theorem connected_has_neighbor {n : ℕ} {E : Edges n} (h : Connected E)
    {a b : Fin n} (hab : a ≠ b) : ∃ c, Adj E a c := by
  have go : ∀ b, Relation.ReflTransGen (Adj E) a b → b = a ∨ ∃ c, Adj E a c := by
    intro b walk
    induction walk with
    | refl => exact Or.inl rfl
    | @tail b c _ hbc ih =>
      rcases ih with rfl | h'
      · exact Or.inr ⟨c, hbc⟩
      · exact Or.inr h'
  rcases go b (h a b) with heq | h'
  · exact (hab heq.symm).elim
  · exact h'

theorem intermediate_covered {n : ℕ} {E : Edges (n+2)}
    (h : Allowed E) (hc : Connected E) (b : Fin (n+2)) (hb : (0,b) ∈ E)
    (i : Fin (n+2)) (hip : 0 < i) (hib : i < b) :
    (0,i) ∈ E ∨ (i,b) ∈ E := by
  obtain ⟨j, hj⟩ := connected_has_neighbor hc (ne_of_gt hip)
  rcases intermediate_adj h b hb i hip hib j hj with hj0 | hjb
  · subst j
    rcases hj with hji | hji
    · exact (not_lt_of_gt hip (h.1 i 0 hji)).elim
    · exact Or.inl hji
  · subst j
    rcases hj with hji | hji
    · exact Or.inr hji
    · exact (not_lt_of_gt hib (h.1 b i hji)).elim

theorem suffix_connected {n : ℕ} {E : Edges (n+2)}
    (h : Allowed E) (hc : Connected E) (b : Fin (n+2)) (hb : (0,b) ∈ E)
    (hmax : ∀ d, (0,d) ∈ E → d ≤ b)
    (u v : Fin (n+2)) (hu : b ≤ u) (hv : b ≤ v) :
    Relation.ReflTransGen (fun x y => Adj E x y ∧ b ≤ x ∧ b ≤ y) u v := by
  let r : Fin (n+2) → Fin (n+2) → Prop := fun x y => Adj E x y ∧ b ≤ x ∧ b ≤ y
  have hmove (x y : Fin (n+2)) (hxy : (x,y) ∈ E) :
      Relation.ReflTransGen r (max b x) (max b y) := by
    rcases first_neighbor_partition E h b hb hmax x y hxy with hxy' | hxy' | hxy'
    · have hx : x ≤ b := by simp [hxy'.1]
      rw [max_eq_left hx, max_eq_left hxy'.2]
    · rw [max_eq_left (le_of_lt hxy'.2.1), hxy'.2.2, max_self]
    · have hy := le_trans hxy' (le_of_lt (h.1 x y hxy))
      rw [max_eq_right hxy', max_eq_right hy]
      exact Relation.ReflTransGen.single ⟨Or.inl hxy, hxy', hy⟩
  have hmap (x y : Fin (n+2)) (hxy : Adj E x y) :
      Relation.ReflTransGen r (max b x) (max b y) := by
    rcases hxy with hxy | hyx
    · exact hmove x y hxy
    · exact Relation.ReflTransGen.mono
        (fun _ _ h => ⟨Or.symm h.1, h.2.2, h.2.1⟩) (max b x) (max b y)
        (Relation.ReflTransGen.swap (max b x) (max b y) (hmove y x hyx))
  have hmap' : Relation.ReflTransGen r (max b u) (max b v) :=
    Relation.ReflTransGen.lift' (max b) hmap u v (hc u v)
  rwa [max_eq_right hu, max_eq_right hv] at hmap'

/-- The normalized covering count, indexed by one less than the number of
vertices. The proof will identify these numbers with the literal edge sets. -/
def CoverCount : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | (k+2) => 4 * 3^k



/-- Given the covering-graph count, taking the binomial transform proves the
OEIS comparison with the empty graph counted once. -/
theorem target_of_covering (n : ℕ) :
    (n+2).choose 2 +
      (∑ k ∈ Finset.range n, (n+2).choose (k+3) * CoverCount (k+2)) = Target n := by
  have e (k : ℕ) : (n + 3).choose (k + 3) =
      (n + 2).choose (k + 3) + (n + 2).choose (k + 2) := by
    rw [show n+3 = (n+2)+1 by omega, show k+3 = (k+2)+1 by omega, Nat.choose_succ_succ]
    simp only [Nat.succ_eq_add_one, add_comm]
  have hwhole : Target n =
      (∑ k ∈ Finset.range (n+1), (n+2).choose (k+3) * 3^k) +
      (∑ k ∈ Finset.range (n+1), (n+2).choose (k+2) * 3^k) := by
    simp only [Target, e, add_mul, Finset.sum_add_distrib]
  rw [hwhole, Finset.sum_range_succ (f := fun k => (n+2).choose (k+3) * 3^k),
      Finset.sum_range_succ' (f := fun k => (n+2).choose (k+2) * 3^k)]
  simp only [Nat.choose_eq_zero_of_lt (show n+2 < n+3 by omega), zero_mul, add_zero,
    pow_zero, mul_one, zero_add, show ∀ k : ℕ, k+1+2=k+3 by omega]
  calc
    _ = (n+2).choose 2 +
        ∑ k ∈ Finset.range n, ((n+2).choose (k+3) * 3^(k+1) + (n+2).choose (k+3) * 3^k) := by
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      simp only [CoverCount, pow_succ]
      ring
    _ = _ := by rw [Finset.sum_add_distrib]; ac_rfl

/-- 0 denotes left-only, 1 denotes both edges, and 2 denotes right-only. -/
def SpokePattern (s : ℕ) :=
  {f : Fin s → Fin 3 // ∀ i j, i < j → f i = 0 ∨ f j = 2}

noncomputable instance (s : ℕ) : Fintype (SpokePattern s) := by
  classical
  unfold SpokePattern
  infer_instance

private def consPattern {s : ℕ} (p : SpokePattern s) : SpokePattern (s+1) :=
  ⟨Fin.cases 0 p.1, by
    intro i j
    refine Fin.cases ?_ (fun i' => ?_) i
    · intro _
      exact Or.inl rfl
    · refine Fin.cases ?_ (fun j' => ?_) j
      · intro hij
        exact (Fin.not_lt_zero _ hij).elim
      · intro hij
        exact p.2 i' j' (Fin.succ_lt_succ_iff.mp hij)⟩

private def forcedPattern {s : ℕ} (c : Fin 2) : SpokePattern (s+1) :=
  ⟨Fin.cases (Fin.succ c) (fun _ => 2), by
    intro i j
    refine Fin.cases ?_ (fun j' => ?_) j
    · intro hij
      exact (Fin.not_lt_zero _ hij).elim
    · intro _
      exact Or.inr rfl⟩

private def tailPattern {s : ℕ} (p : SpokePattern (s+1)) : SpokePattern s :=
  ⟨fun i => p.1 i.succ, fun i j h => p.2 i.succ j.succ (Fin.succ_lt_succ_iff.mpr h)⟩

private noncomputable def spokeSplit (s : ℕ) : SpokePattern s ⊕ Fin 2 ≃ SpokePattern (s+1) :=
  Equiv.ofBijective (Sum.elim consPattern forcedPattern) <| by
    constructor
    · intro a b hab
      cases a <;> cases b <;> simp only [Sum.elim_inl, Sum.elim_inr] at hab
      · exact congrArg Sum.inl (congrArg tailPattern hab)
      · have h0 := congrArg (fun p : SpokePattern (s+1) => p.1 0) hab
        simp [consPattern, forcedPattern] at h0
        exact (Fin.succ_ne_zero _ h0.symm).elim
      · have h0 := congrArg (fun p : SpokePattern (s+1) => p.1 0) hab
        simp [consPattern, forcedPattern] at h0
      · have h0 := congrArg (fun p : SpokePattern (s+1) => p.1 0) hab
        exact congrArg Sum.inr (Fin.succ_injective _ h0)
    · intro p
      by_cases h0 : p.1 0 = 0
      · refine ⟨Sum.inl (tailPattern p), Subtype.ext ?_⟩
        funext i
        refine Fin.cases ?_ (fun i' => ?_) i
        · exact h0.symm
        · rfl
      · let c : Fin 2 := (p.1 0).pred h0
        refine ⟨Sum.inr c, Subtype.ext ?_⟩
        funext i
        refine Fin.cases ?_ (fun i' => ?_) i
        · exact Fin.succ_pred (p.1 0) h0
        · rcases p.2 0 i'.succ (Fin.succ_pos _) with he | he
          · exact (h0 he).elim
          · exact he.symm

theorem card_spokePattern (s : ℕ) : Fintype.card (SpokePattern s) = 2*s+1 := by
  induction s with
  | zero =>
    have h : Unique (SpokePattern 0) := by
      refine { default := ⟨Fin.elim0, fun i => Fin.elim0 i⟩, uniq := ?_ }
      intro p
      apply Subtype.ext
      exact funext fun i => Fin.elim0 i
    rw [Fintype.card_unique]
  | succ s ih =>
    rw [← Fintype.card_congr (spokeSplit s), Fintype.card_sum, Fintype.card_fin, ih]
    omega

theorem covering_recurrence_solved (d : ℕ → ℕ) (h0 : d 0 = 1)
    (hr : ∀ n, d (n+1) =
      ∑ k ∈ Finset.range (n+1), (2*(n-k)+1)*d k) :
    ∀ n, d n = CoverCount n := by
  have h1 : d 1 = 1 := by simpa [h0] using hr 0
  have hdiff (n : ℕ) : d (n+2) = 2*d (n+1) + 2*∑ k ∈ Finset.range (n+1), d k := by
    have hsum : (∑ k ∈ Finset.range (n+1), (2*(n+1-k)+1)*d k) =
        (∑ k ∈ Finset.range (n+1), (2*(n-k)+1)*d k) +
        (∑ k ∈ Finset.range (n+1), 2*d k) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k hk
      have hk' : k ≤ n := by simpa using Finset.mem_range.mp hk
      rw [show n+1-k = n-k+1 by omega]
      ring
    calc
      d (n+2) = (∑ k ∈ Finset.range (n+1), (2*(n+1-k)+1)*d k) + d (n+1) := by
        rw [hr (n+1), Finset.sum_range_succ]
        simp
      _ = _ := by rw [hsum, ← hr, ← Finset.mul_sum]; omega
  have h2 : d 2 = 4 := by simpa [h0, h1] using hdiff 0
  have hstep (n : ℕ) : d (n+3) = 3*d (n+2) := by
    have hprev := hdiff n
    have hnext := hdiff (n+1)
    rw [Finset.sum_range_succ] at hnext
    change d (n+3) = 2*d (n+2) + 2*((∑ k ∈ Finset.range (n+1), d k) + d (n+1)) at hnext
    omega
  intro n
  match n with
  | 0 => exact h0
  | 1 => exact h1
  | n+2 =>
    induction n with
    | zero => simpa [CoverCount] using h2
    | succ n ih =>
      change d (n+3) = 4*3^(n+1)
      rw [hstep, ih, CoverCount, pow_succ]
      ring


def CoverGraphs (n : ℕ) := {e : Edges n // Allowed e ∧ Connected e}

noncomputable instance (n : ℕ) : Fintype (CoverGraphs n) := by
  classical
  unfold CoverGraphs
  infer_instance

def firstRight {n : ℕ} (s : Fin (n+1)) : Fin (n+2) := s.succ

def midVertex {n : ℕ} (s : Fin (n+1)) (i : Fin s.val) : Fin (n+2) :=
  ⟨i.val+1, by omega⟩

def tailVertex {n : ℕ} (s : Fin (n+1)) (i : Fin (n+1-s.val)) : Fin (n+2) :=
  ⟨s.val+1+i.val, by omega⟩

theorem firstRight_pos {n : ℕ} (s : Fin (n+1)) : 0 < firstRight s := Fin.succ_pos _

theorem midVertex_pos {n : ℕ} (s : Fin (n+1)) (i : Fin s.val) :
    0 < midVertex s i := by
  change 0 < i.val+1
  omega

theorem midVertex_lt_right {n : ℕ} (s : Fin (n+1)) (i : Fin s.val) :
    midVertex s i < firstRight s := by
  change i.val + 1 < s.val + 1
  omega

theorem tailVertex_ge_right {n : ℕ} (s : Fin (n+1)) (i : Fin (n+1-s.val)) :
    firstRight s ≤ tailVertex s i := by
  change s.val + 1 ≤ s.val + 1 + i.val
  omega

theorem tailVertex_lt_iff {n : ℕ} (s : Fin (n+1))
    (i j : Fin (n+1-s.val)) : tailVertex s i < tailVertex s j ↔ i < j := by
  change s.val+1+i.val < s.val+1+j.val ↔ i.val < j.val
  omega

theorem midVertex_injective {n : ℕ} (s : Fin (n+1)) : Function.Injective (midVertex s) := by
  intro i j hij
  apply Fin.ext
  have h := congrArg Fin.val hij
  change i.val+1=j.val+1 at h
  omega

theorem tailVertex_injective {n : ℕ} (s : Fin (n+1)) : Function.Injective (tailVertex s) := by
  intro i j hij
  apply Fin.ext
  have h := congrArg Fin.val hij
  change s.val+1+i.val=s.val+1+j.val at h
  omega

theorem exists_midVertex {n : ℕ} (s : Fin (n+1)) (a : Fin (n+2))
    (ha : 0 < a) (hb : a < firstRight s) : ∃ i, midVertex s i = a := by
  have ha' : 0 < a.val := ha
  have hb' : a.val < s.val+1 := hb
  exact ⟨⟨a.val-1, by omega⟩, Fin.ext (by change a.val-1+1=a.val; omega)⟩

theorem exists_tailVertex {n : ℕ} (s : Fin (n+1)) (a : Fin (n+2))
    (ha : firstRight s ≤ a) : ∃ i, tailVertex s i = a := by
  have h' : s.val+1 ≤ a.val := ha
  exact ⟨⟨a.val-(s.val+1), by omega⟩,
    Fin.ext (by change s.val+1+(a.val-(s.val+1))=a.val; omega)⟩

def Assembled {n : ℕ} (s : Fin (n+1)) (p : SpokePattern s.val)
    (e : Edges (n+1-s.val)) (a d : Fin (n+2)) : Prop :=
  (a = 0 ∧ d = firstRight s) ∨
  (∃ i, a = 0 ∧ d = midVertex s i ∧ p.1 i ≠ 2) ∨
  (∃ i, a = midVertex s i ∧ d = firstRight s ∧ p.1 i ≠ 0) ∨
  (∃ i j, a = tailVertex s i ∧ d = tailVertex s j ∧ (i,j) ∈ e)

noncomputable def assemble {n : ℕ} (s : Fin (n+1)) (p : SpokePattern s.val)
    (e : Edges (n+1-s.val)) : Edges (n+2) := by
  classical
  exact Finset.univ.filter fun ad => Assembled s p e ad.1 ad.2

@[simp] theorem mem_assemble {n : ℕ} {s : Fin (n+1)} {p : SpokePattern s.val}
    {e : Edges (n+1-s.val)} {a d : Fin (n+2)} :
    (a,d) ∈ assemble s p e ↔ Assembled s p e a d := by
  simp [assemble]

theorem assembled_ordered {n : ℕ} {s : Fin (n+1)} {p : SpokePattern s.val}
    {e : Edges (n+1-s.val)} (he : Allowed e) {a d : Fin (n+2)}
    (h : Assembled s p e a d) : a < d := by
  rcases h with ⟨rfl, rfl⟩ | ⟨i, rfl, rfl, _⟩ | ⟨i, rfl, rfl, _⟩ | ⟨i,j,rfl,rfl,hij⟩
  · exact firstRight_pos s
  · exact midVertex_pos s i
  · exact midVertex_lt_right s i
  · exact (tailVertex_lt_iff s i j).2 (he.1 i j hij)

theorem assembled_allowed {n : ℕ} {s : Fin (n+1)} {p : SpokePattern s.val}
    {e : Edges (n+1-s.val)} (he : Allowed e) : Allowed (assemble s p e) := by
  refine ⟨fun _ _ h => assembled_ordered he (mem_assemble.mp h), ?_⟩
  intro a b c d hab hcd hac hcb
  simp only [mem_assemble] at hab hcd
  rcases hab with ⟨rfl, rfl⟩ | ⟨i,rfl,rfl,hpi⟩ | ⟨i,rfl,rfl,_⟩ | ⟨i,j,rfl,rfl,hij⟩
  · rcases hcd with ⟨rfl, rfl⟩ | ⟨j,rfl,rfl,_⟩ | ⟨j,rfl,rfl,_⟩ | ⟨j,k,rfl,rfl,_⟩
    · exact (lt_irrefl _ hac).elim
    · exact (lt_irrefl _ hac).elim
    · rfl
    · exact (not_lt_of_ge (tailVertex_ge_right s j) hcb).elim
  · rcases hcd with ⟨rfl, rfl⟩ | ⟨j,rfl,rfl,_⟩ | ⟨j,rfl,rfl,hpj⟩ | ⟨j,k,rfl,rfl,_⟩
    · exact (lt_irrefl _ hac).elim
    · exact (lt_irrefl _ hac).elim
    · have hij : j < i := by
        change j.val+1 < i.val+1 at hcb
        exact Nat.lt_of_succ_lt_succ hcb
      exact (p.2 j i hij).elim (fun hp => (hpj hp).elim) (fun hp => (hpi hp).elim)
    · exact (not_lt_of_ge (le_trans (le_of_lt (midVertex_lt_right s i))
        (tailVertex_ge_right s j)) hcb).elim
  · rcases hcd with ⟨rfl, rfl⟩ | ⟨j,rfl,rfl,_⟩ | ⟨j,rfl,rfl,_⟩ | ⟨j,k,rfl,rfl,_⟩
    · exact (not_lt_of_ge (le_of_lt (midVertex_pos s i)) hac).elim
    · exact (not_lt_of_ge (le_of_lt (midVertex_pos s i)) hac).elim
    · rfl
    · exact (not_lt_of_ge (tailVertex_ge_right s j) hcb).elim
  · rcases hcd with ⟨rfl, rfl⟩ | ⟨k,rfl,rfl,_⟩ | ⟨k,rfl,rfl,_⟩ | ⟨k,l,rfl,rfl,hkl⟩
    · exact (not_lt_of_ge (le_trans (le_of_lt (firstRight_pos s))
        (tailVertex_ge_right s i)) hac).elim
    · exact (not_lt_of_ge (le_trans (le_of_lt (firstRight_pos s))
        (tailVertex_ge_right s i)) hac).elim
    · exact (not_lt_of_ge (le_trans (le_of_lt (midVertex_lt_right s k))
        (tailVertex_ge_right s i)) hac).elim
    · exact congrArg (tailVertex s) (he.2 i j k l hij hkl
        ((tailVertex_lt_iff s i k).1 hac) ((tailVertex_lt_iff s k j).1 hcb))


def tailZero {n : ℕ} (s : Fin (n+1)) : Fin (n+1-s.val) := ⟨0, by omega⟩

theorem tailVertex_zero {n : ℕ} (s : Fin (n+1)) :
    tailVertex s (tailZero s) = firstRight s := Fin.ext (by simp [tailVertex, tailZero, firstRight])

theorem reverse_walk {n : ℕ} {E : Edges n} {u v : Fin n}
    (h : Relation.ReflTransGen (Adj E) u v) :
    Relation.ReflTransGen (Adj E) v u :=
  Relation.ReflTransGen.mono (fun _ _ h' => Or.symm h') v u (Relation.ReflTransGen.swap v u h)

theorem assembled_connected {n : ℕ} {s : Fin (n+1)} {p : SpokePattern s.val}
    {e : Edges (n+1-s.val)} (he : Connected e) : Connected (assemble s p e) := by
  have hbase : Adj (assemble s p e) 0 (firstRight s) :=
    Or.inl (mem_assemble.mpr (Or.inl ⟨rfl,rfl⟩))
  have toB (u : Fin (n+2)) :
      Relation.ReflTransGen (Adj (assemble s p e)) u (firstRight s) := by
    by_cases h0 : u = 0
    · subst u
      exact .single hbase
    by_cases hlt : u < firstRight s
    · obtain ⟨i, rfl⟩ := exists_midVertex s u (pos_iff_ne_zero.mpr h0) hlt
      by_cases hp : p.1 i = 0
      · have hleft : Adj (assemble s p e) (midVertex s i) 0 :=
          Or.inr (mem_assemble.mpr (Or.inr (Or.inl ⟨i,rfl,rfl,by simp [hp]⟩)))
        exact .head hleft (.single hbase)
      · exact .single (Or.inl (mem_assemble.mpr (Or.inr (Or.inr (Or.inl ⟨i,rfl,rfl,hp⟩)))))
    · obtain ⟨i, rfl⟩ := exists_tailVertex s u (le_of_not_gt hlt)
      rw [← tailVertex_zero s]
      apply Relation.ReflTransGen.lift (tailVertex s) _ i (tailZero s) (he i (tailZero s))
      intro j k hjk
      rcases hjk with hjk | hkj
      · exact Or.inl (mem_assemble.mpr (Or.inr (Or.inr (Or.inr ⟨j,k,rfl,rfl,hjk⟩))))
      · exact Or.inr (mem_assemble.mpr (Or.inr (Or.inr (Or.inr ⟨k,j,rfl,rfl,hkj⟩))))
  intro u v
  exact (toB u).trans (reverse_walk (toB v))

theorem assembled_largest {n : ℕ} {s : Fin (n+1)} {p : SpokePattern s.val}
    {e : Edges (n+1-s.val)} {d : Fin (n+2)} (h : (0,d) ∈ assemble s p e) : d ≤ firstRight s := by
  rcases mem_assemble.mp h with ⟨_,rfl⟩ | ⟨i,_,rfl,_⟩ | ⟨i,hi,_,_⟩ | ⟨i,j,hi,_,_⟩
  · exact le_rfl
  · exact le_of_lt (midVertex_lt_right s i)
  · exact (ne_of_gt (midVertex_pos s i) hi.symm).elim
  · exact (ne_of_gt (lt_of_lt_of_le (firstRight_pos s) (tailVertex_ge_right s i)) hi.symm).elim

theorem assembled_left_iff {n : ℕ} {s : Fin (n+1)} {p : SpokePattern s.val}
    {e : Edges (n+1-s.val)} (i : Fin s.val) :
    (0,midVertex s i) ∈ assemble s p e ↔ p.1 i ≠ 2 := by
  constructor
  · intro hi
    rcases mem_assemble.mp hi with ⟨_,hi⟩ | ⟨j,_,hij,hj⟩ | ⟨j,hj,_,_⟩ | ⟨j,k,hj,_,_⟩
    · exact (ne_of_lt (midVertex_lt_right s i) hi).elim
    · simpa [midVertex_injective s hij] using hj
    · exact (ne_of_gt (midVertex_pos s j) hj.symm).elim
    · exact (ne_of_gt (lt_of_lt_of_le (firstRight_pos s) (tailVertex_ge_right s j)) hj.symm).elim
  · exact fun hi => mem_assemble.mpr (Or.inr (Or.inl ⟨i,rfl,rfl,hi⟩))

theorem assembled_right_iff {n : ℕ} {s : Fin (n+1)} {p : SpokePattern s.val}
    {e : Edges (n+1-s.val)} (i : Fin s.val) :
    (midVertex s i,firstRight s) ∈ assemble s p e ↔ p.1 i ≠ 0 := by
  constructor
  · intro hi
    rcases mem_assemble.mp hi with ⟨hi,_⟩ | ⟨j,hj,_,_⟩ | ⟨j,hij,_,hj⟩ | ⟨j,k,hj,_,_⟩
    · exact (ne_of_gt (midVertex_pos s i) hi).elim
    · exact (ne_of_gt (midVertex_pos s i) hj).elim
    · simpa [midVertex_injective s hij] using hj
    · exact (ne_of_lt (lt_of_lt_of_le (midVertex_lt_right s i)
        (tailVertex_ge_right s j)) hj).elim
  · exact fun hi => mem_assemble.mpr (Or.inr (Or.inr (Or.inl ⟨i,rfl,rfl,hi⟩)))

theorem assembled_tail_iff {n : ℕ} {s : Fin (n+1)} {p : SpokePattern s.val}
    {e : Edges (n+1-s.val)} (i j : Fin (n+1-s.val)) :
    (tailVertex s i,tailVertex s j) ∈ assemble s p e ↔ (i,j) ∈ e := by
  constructor
  · intro hi
    have hpi := lt_of_lt_of_le (firstRight_pos s) (tailVertex_ge_right s i)
    rcases mem_assemble.mp hi with ⟨hi,_⟩ | ⟨k,hk,_,_⟩ | ⟨k,hk,_,_⟩ | ⟨k,l,hik,hjl,hkl⟩
    · exact (ne_of_gt hpi hi).elim
    · exact (ne_of_gt hpi hk).elim
    · exact (ne_of_gt (lt_of_lt_of_le (midVertex_lt_right s k)
        (tailVertex_ge_right s i)) hk).elim
    · simpa [tailVertex_injective s hik, tailVertex_injective s hjl] using hkl
  · exact fun hi => mem_assemble.mpr (Or.inr (Or.inr (Or.inr ⟨i,j,rfl,rfl,hi⟩)))


def tailPreimage {n : ℕ} (s : Fin (n+1)) (a : Fin (n+2)) : Fin (n+1-s.val) :=
  ⟨a.val-(s.val+1), by omega⟩

theorem tailVertex_preimage {n : ℕ} (s : Fin (n+1)) (a : Fin (n+2))
    (ha : firstRight s ≤ a) : tailVertex s (tailPreimage s a) = a := by
  apply Fin.ext
  change s.val+1+(a.val-(s.val+1))=a.val
  have h : s.val+1 ≤ a.val := ha
  omega

theorem tailPreimage_vertex {n : ℕ} (s : Fin (n+1)) (i : Fin (n+1-s.val)) :
    tailPreimage s (tailVertex s i) = i := by
  apply Fin.ext
  change s.val+1+i.val-(s.val+1)=i.val
  omega

noncomputable def extractTail {n : ℕ} (s : Fin (n+1)) (E : Edges (n+2)) :
    Edges (n+1-s.val) := by
  classical
  exact Finset.univ.filter fun ij => (tailVertex s ij.1, tailVertex s ij.2) ∈ E

@[simp] theorem mem_extractTail {n : ℕ} {s : Fin (n+1)} {E : Edges (n+2)}
    {i j : Fin (n+1-s.val)} :
    (i,j) ∈ extractTail s E ↔ (tailVertex s i,tailVertex s j) ∈ E := by
  simp [extractTail]

theorem extracted_tail_allowed {n : ℕ} (s : Fin (n+1)) {E : Edges (n+2)}
    (h : Allowed E) : Allowed (extractTail s E) := by
  constructor
  · intro i j hij
    exact (tailVertex_lt_iff s i j).1 (h.1 _ _ (mem_extractTail.mp hij))
  · intro i j k l hij hkl hik hkj
    apply tailVertex_injective s
    exact h.2 _ _ _ _ (mem_extractTail.mp hij) (mem_extractTail.mp hkl)
      ((tailVertex_lt_iff s i k).2 hik) ((tailVertex_lt_iff s k j).2 hkj)

theorem extracted_tail_connected {n : ℕ} (s : Fin (n+1)) {E : Edges (n+2)}
    (h : Allowed E) (hc : Connected E) (hb : (0,firstRight s) ∈ E)
    (hmax : ∀ d, (0,d) ∈ E → d ≤ firstRight s) : Connected (extractTail s E) := by
  intro i j
  have hw := suffix_connected h hc (firstRight s) hb hmax (tailVertex s i) (tailVertex s j)
    (tailVertex_ge_right s i) (tailVertex_ge_right s j)
  have hmap (a d : Fin (n+2)) (ha : Adj E a d ∧ firstRight s ≤ a ∧ firstRight s ≤ d) :
      Adj (extractTail s E) (tailPreimage s a) (tailPreimage s d) := by
    obtain ⟨had, hpa, hpd⟩ := ha
    simpa only [Adj, mem_extractTail, tailVertex_preimage s a hpa, tailVertex_preimage s d hpd] using had
  have hmapped : Relation.ReflTransGen (Adj (extractTail s E))
      (tailPreimage s (tailVertex s i)) (tailPreimage s (tailVertex s j)) :=
    Relation.ReflTransGen.lift (tailPreimage s) hmap (tailVertex s i) (tailVertex s j) hw
  simpa only [tailPreimage_vertex] using hmapped

def spokeCode {n : ℕ} (s : Fin (n+1)) (E : Edges (n+2)) (i : Fin s.val) : Fin 3 :=
  if (0,midVertex s i) ∈ E then
    if (midVertex s i,firstRight s) ∈ E then 1 else 0
  else 2

theorem spokeCode_left {n : ℕ} (s : Fin (n+1)) (E : Edges (n+2)) (i : Fin s.val) :
    spokeCode s E i ≠ 2 ↔ (0,midVertex s i) ∈ E := by
  by_cases hl : (0,midVertex s i) ∈ E <;> by_cases hr : (midVertex s i,firstRight s) ∈ E
  all_goals simp [spokeCode, hl, hr]

theorem spokeCode_right {n : ℕ} (s : Fin (n+1)) {E : Edges (n+2)} (h : Allowed E)
    (hc : Connected E) (hb : (0,firstRight s) ∈ E) (i : Fin s.val) :
    spokeCode s E i ≠ 0 ↔ (midVertex s i,firstRight s) ∈ E := by
  rcases intermediate_covered h hc _ hb _ (midVertex_pos s i) (midVertex_lt_right s i) with hl | hr
  · by_cases hr : (midVertex s i,firstRight s) ∈ E <;> simp [spokeCode, hl, hr]
  · by_cases hl : (0,midVertex s i) ∈ E <;> simp [spokeCode, hl, hr]

def extractSpokes {n : ℕ} (s : Fin (n+1)) {E : Edges (n+2)} (h : Allowed E)
    (hc : Connected E) (hb : (0,firstRight s) ∈ E) : SpokePattern s.val :=
  ⟨spokeCode s E, by
    intro i j hij
    by_contra! hcontra
    apply no_reversed_spokes h (firstRight s) (midVertex s i) (midVertex s j)
      (midVertex_pos s i) _ (midVertex_lt_right s j)
      ((spokeCode_right s h hc hb i).1 hcontra.1) ((spokeCode_left s E j).1 hcontra.2)
    change i.val+1 < j.val+1
    exact Nat.succ_lt_succ hij⟩

theorem assembled_reconstruct {n : ℕ} (s : Fin (n+1)) {E : Edges (n+2)} (h : Allowed E)
    (hc : Connected E) (hb : (0,firstRight s) ∈ E) (hmax : ∀ d, (0,d) ∈ E → d ≤ firstRight s) :
    assemble s (extractSpokes s h hc hb) (extractTail s E) = E := by
  ext ⟨a,d⟩
  constructor
  · intro had
    rcases mem_assemble.mp had with ⟨rfl,rfl⟩ | ⟨i,rfl,rfl,hi⟩ | ⟨i,rfl,rfl,hi⟩ | ⟨i,j,rfl,rfl,hij⟩
    · exact hb
    · exact (spokeCode_left s E i).1 hi
    · exact (spokeCode_right s h hc hb i).1 hi
    · exact mem_extractTail.mp hij
  · intro had
    rcases first_neighbor_partition E h _ hb hmax a d had with ⟨ha,hd⟩ | ⟨ha,hab,hd⟩ | ha
    · subst a
      rcases eq_or_lt_of_le hd with hde | hdl
      · exact mem_assemble.mpr (Or.inl ⟨rfl,hde⟩)
      · obtain ⟨i, rfl⟩ := exists_midVertex s d (h.1 0 d had) hdl
        exact mem_assemble.mpr (Or.inr (Or.inl ⟨i,rfl,rfl,(spokeCode_left s E i).2 had⟩))
    · obtain ⟨i, rfl⟩ := exists_midVertex s a ha hab
      subst d
      exact mem_assemble.mpr (Or.inr (Or.inr (Or.inl ⟨i,rfl,rfl,(spokeCode_right s h hc hb i).2 had⟩)))
    · obtain ⟨i, rfl⟩ := exists_tailVertex s a ha
      obtain ⟨j, rfl⟩ := exists_tailVertex s d (le_trans ha (le_of_lt (h.1 _ _ had)))
      exact mem_assemble.mpr (Or.inr (Or.inr (Or.inr ⟨i,j,rfl,rfl,mem_extractTail.mpr had⟩)))


theorem largest_first_neighbor {n : ℕ} {E : Edges (n+2)} (h : Allowed E) (hc : Connected E) :
    ∃ b : Fin (n+2), (0,b) ∈ E ∧ ∀ d, (0,d) ∈ E → d ≤ b := by
  obtain ⟨j, hj⟩ := connected_has_neighbor hc (show (0 : Fin (n+2)) ≠ 1 by simp)
  have hj' : (0,j) ∈ E := by
    rcases hj with hj | hj
    · exact hj
    · exact (Fin.not_lt_zero _ (h.1 _ _ hj)).elim
  let neighbors : Finset (Fin (n+2)) := Finset.univ.filter (fun j => (0,j) ∈ E)
  have hnon : neighbors.Nonempty := ⟨j, by simpa [neighbors] using hj'⟩
  exact ⟨neighbors.max' hnon, by simpa [neighbors] using neighbors.max'_mem hnon,
    fun d hd => neighbors.le_max' _ (by simpa [neighbors] using hd)⟩

noncomputable def assembleCover {n : ℕ}
    (data : Σ s : Fin (n+1), SpokePattern s.val × CoverGraphs (n+1-s.val)) :
    CoverGraphs (n+2) :=
  ⟨assemble data.1 data.2.1 data.2.2.1,
    assembled_allowed data.2.2.2.1,
    assembled_connected data.2.2.2.2⟩

theorem assembleCover_surjective (n : ℕ) : Function.Surjective (assembleCover (n := n)) := by
  intro e
  obtain ⟨b,hb,hmax⟩ := largest_first_neighbor e.2.1 e.2.2
  have hb0 := ne_of_gt (e.2.1.1 0 b hb)
  let s : Fin (n+1) := b.pred hb0
  have hs : firstRight s = b := Fin.succ_pred b hb0
  rw [← hs] at hb hmax
  let p := extractSpokes s e.2.1 e.2.2 hb
  let t : CoverGraphs (n+1-s.val) := ⟨extractTail s e.1, extracted_tail_allowed s e.2.1,
    extracted_tail_connected s e.2.1 e.2.2 hb hmax⟩
  exact ⟨⟨s,p,t⟩, Subtype.ext (assembled_reconstruct s e.2.1 e.2.2 hb hmax)⟩

theorem assembleCover_injective (n : ℕ) : Function.Injective (assembleCover (n := n)) := by
  rintro ⟨s,p,e⟩ ⟨s',p',e'⟩ h
  have heq : assemble s p e.1 = assemble s' p' e'.1 := congrArg Subtype.val h
  have heq_b : firstRight s = firstRight s' := by
    have hm : (0,firstRight s) ∈ assemble s p e.1 := mem_assemble.mpr (Or.inl ⟨rfl,rfl⟩)
    have hm' : (0,firstRight s') ∈ assemble s' p' e'.1 := mem_assemble.mpr (Or.inl ⟨rfl,rfl⟩)
    rw [heq] at hm
    rw [← heq] at hm'
    exact le_antisymm (assembled_largest hm) (assembled_largest hm')
  have heq_s : s = s' := Fin.succ_injective _ heq_b
  subst s'
  have heq_p : p = p' := by
    apply Subtype.ext
    funext i
    have hleft : p.1 i ≠ 2 ↔ p'.1 i ≠ 2 := by
      rw [← assembled_left_iff (e := e.1), ← assembled_left_iff (e := e'.1), heq]
    have hright : p.1 i ≠ 0 ↔ p'.1 i ≠ 0 := by
      rw [← assembled_right_iff (e := e.1), ← assembled_right_iff (e := e'.1), heq]
    omega
  have heq_e : e = e' := by
    apply Subtype.ext
    ext ⟨i,j⟩
    rw [← assembled_tail_iff (p := p), ← assembled_tail_iff (p := p'), heq]
  subst p'
  subst e'
  rfl

noncomputable def coveringSplit (n : ℕ) :
    (Σ s : Fin (n+1), SpokePattern s.val × CoverGraphs (n+1-s.val)) ≃ CoverGraphs (n+2) :=
  Equiv.ofBijective assembleCover ⟨assembleCover_injective n, assembleCover_surjective n⟩

theorem card_coverGraphs_one : Fintype.card (CoverGraphs 1) = 1 := by
  have h : Unique (CoverGraphs 1) := by
    refine { default := ⟨∅, ⟨by simp, by simp⟩, ?_⟩, uniq := ?_ }
    · intro a b
      obtain rfl := Subsingleton.elim a b
      rfl
    · intro e
      apply Subtype.ext
      apply Finset.eq_empty_iff_forall_notMem.mpr
      rintro ⟨a,b⟩ hab
      exact (lt_irrefl _ ((Subsingleton.elim b a) ▸ e.2.1.1 a b hab))
  rw [Fintype.card_unique]

theorem card_coverGraphs (n : ℕ) : Fintype.card (CoverGraphs (n+1)) = CoverCount n := by
  let d (k : ℕ) := Fintype.card (CoverGraphs (k+1))
  have hr (k : ℕ) : d (k+1) =
      ∑ s ∈ Finset.range (k+1), (2*(k-s)+1)*d s := by
    unfold d
    change Fintype.card (CoverGraphs (k+2)) = _
    rw [← Fintype.card_congr (coveringSplit k), Fintype.card_sigma]
    simp only [Fintype.card_prod, card_spokePattern]
    rw [Fin.sum_univ_eq_sum_range (fun s => (2*s+1) * Fintype.card (CoverGraphs (k+1-s)))]
    rw [← Finset.sum_range_reflect (fun s => (2*s+1) * Fintype.card (CoverGraphs (k+1-s)))]
    apply Finset.sum_congr rfl
    intro s hs
    have hsk : s ≤ k := by simpa using Finset.mem_range.mp hs
    have hsub' : k+1-(k-s) = s+1 := by omega
    simp [hsub']
  exact covering_recurrence_solved d card_coverGraphs_one hr n

noncomputable def vertices {n : ℕ} (E : Edges n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (Incident E)

@[simp] theorem mem_vertices {n : ℕ} {E : Edges n} {a : Fin n} :
    a ∈ vertices E ↔ Incident E a := by simp [vertices]

theorem left_incident {n : ℕ} {E : Edges n} {a b : Fin n} (h : (a,b) ∈ E) :
    Incident E a := ⟨b, Or.inl h⟩

theorem right_incident {n : ℕ} {E : Edges n} {a b : Fin n} (h : (a,b) ∈ E) :
    Incident E b := ⟨a, Or.inr h⟩

theorem vertices_card_ge_two {n : ℕ} {E : Edges n} (h : Allowed E) (hne : E.Nonempty) :
    2 ≤ (vertices E).card := by
  obtain ⟨⟨a,b⟩, hab⟩ := hne
  exact Finset.one_lt_card.mpr ⟨a,mem_vertices.mpr (left_incident hab),
    b,mem_vertices.mpr (right_incident hab),ne_of_lt (h.1 _ _ hab)⟩

def upward {n m : ℕ} (S : Set.powersetCard (Fin n) (m+2)) : Fin (m+2) ↪o Fin n :=
  S.val.orderEmbOfFin S.prop

theorem upward_mem {n m : ℕ} (S : Set.powersetCard (Fin n) (m+2)) (i : Fin (m+2)) :
    upward S i ∈ S.val := Finset.orderEmbOfFin_mem _ _ _

def downward {n m : ℕ} (S : Set.powersetCard (Fin n) (m+2)) (a : Fin n) : Fin (m+2) :=
  if ha : a ∈ S.val then (S.val.orderIsoOfFin S.prop).symm ⟨a,ha⟩ else 0

theorem upward_downward {n m : ℕ} (S : Set.powersetCard (Fin n) (m+2)) {a : Fin n}
    (ha : a ∈ S.val) : upward S (downward S a) = a := by
  rw [downward, dif_pos ha]
  change ((S.val.orderIsoOfFin S.prop) ((S.val.orderIsoOfFin S.prop).symm ⟨a,ha⟩)).val = a
  rw [OrderIso.apply_symm_apply]

@[simp] theorem downward_upward {n m : ℕ} (S : Set.powersetCard (Fin n) (m+2)) (i : Fin (m+2)) :
    downward S (upward S i) = i := by
  apply (upward S).injective
  exact upward_downward S (upward_mem S i)

def inflate {n m : ℕ} (S : Set.powersetCard (Fin n) (m+2)) (E : Edges (m+2)) : Edges n :=
  E.map ((upward S).toEmbedding.prodMap (upward S).toEmbedding)

theorem mem_inflate {n m : ℕ} {S : Set.powersetCard (Fin n) (m+2)} {E : Edges (m+2)}
    {a b : Fin n} : (a,b) ∈ inflate S E ↔
      ∃ i j, (i,j) ∈ E ∧ upward S i = a ∧ upward S j = b := by
  simp [inflate, Finset.mem_map, Prod.exists, Prod.ext_iff, Function.Embedding.prodMap]

theorem inflated_allowed {n m : ℕ} (S : Set.powersetCard (Fin n) (m+2))
    {E : Edges (m+2)} (h : Allowed E) : Allowed (inflate S E) := by
  constructor
  · intro a b hab
    obtain ⟨i,j,hij,rfl,rfl⟩ := mem_inflate.mp hab
    exact (upward S).lt_iff_lt.mpr (h.1 i j hij)
  · intro a b c d hab hcd hac hcb
    obtain ⟨i,j,hij,rfl,rfl⟩ := mem_inflate.mp hab
    obtain ⟨k,l,hkl,rfl,rfl⟩ := mem_inflate.mp hcd
    exact congrArg (upward S) (h.2 _ _ _ _ hij hkl
      ((upward S).lt_iff_lt.mp hac) ((upward S).lt_iff_lt.mp hcb))

theorem lifted_incident_mem {n m : ℕ} {S : Set.powersetCard (Fin n) (m+2)}
    {E : Edges (m+2)} {a : Fin n} (ha : Incident (inflate S E) a) : a ∈ S.val := by
  obtain ⟨b,hab|hba⟩ := ha
  · obtain ⟨i,_,_,rfl,_⟩ := mem_inflate.mp hab
    exact upward_mem S i
  · obtain ⟨_,j,_,_,rfl⟩ := mem_inflate.mp hba
    exact upward_mem S j

theorem inflated_connected {n m : ℕ} (S : Set.powersetCard (Fin n) (m+2))
    {E : Edges (m+2)} (hc : Connected E) : ConnectedOnSupport (inflate S E) := by
  intro a b ha hb
  rw [← upward_downward S (lifted_incident_mem ha), ← upward_downward S (lifted_incident_mem hb)]
  apply Relation.ReflTransGen.lift (upward S) _ _ _ (hc (downward S a) (downward S b))
  intro i j h
  rcases h with h | h
  · exact Or.inl (mem_inflate.mpr ⟨i,j,h,rfl,rfl⟩)
  · exact Or.inr (mem_inflate.mpr ⟨j,i,h,rfl,rfl⟩)

theorem inflated_vertices {n m : ℕ} (S : Set.powersetCard (Fin n) (m+2))
    {E : Edges (m+2)} (hc : Connected E) : vertices (inflate S E) = S.val := by
  ext a
  rw [mem_vertices]
  constructor
  · exact lifted_incident_mem
  · intro ha
    let i := downward S a
    have hii : upward S i = a := upward_downward S ha
    obtain ⟨j,h⟩ := connected_has_neighbor hc (a := i) (b := if i = 0 then 1 else 0)
      (by split <;> simp_all)
    refine ⟨upward S j,?_⟩
    rcases h with h | h
    · exact Or.inl (mem_inflate.mpr ⟨i,j,h,hii,rfl⟩)
    · exact Or.inr (mem_inflate.mpr ⟨j,i,h,rfl,hii⟩)

noncomputable def deflate {n m : ℕ} (S : Set.powersetCard (Fin n) (m+2)) (E : Edges n) :
    Edges (m+2) :=
  Finset.univ.filter fun ij => (upward S ij.1,upward S ij.2) ∈ E

@[simp] theorem mem_deflate {n m : ℕ} {S : Set.powersetCard (Fin n) (m+2)} {E : Edges n}
    {i j : Fin (m+2)} : (i,j) ∈ deflate S E ↔ (upward S i,upward S j) ∈ E := by
  simp [deflate]

theorem deflated_allowed {n m : ℕ} (S : Set.powersetCard (Fin n) (m+2))
    {E : Edges n} (h : Allowed E) : Allowed (deflate S E) := by
  constructor
  · intro i j hij
    exact (upward S).lt_iff_lt.mp (h.1 _ _ (mem_deflate.mp hij))
  · intro i j k l hij hkl hik hkj
    apply (upward S).injective
    exact h.2 _ _ _ _ (mem_deflate.mp hij) (mem_deflate.mp hkl)
      ((upward S).lt_iff_lt.mpr hik) ((upward S).lt_iff_lt.mpr hkj)

theorem deflated_connected {n m : ℕ} (S : Set.powersetCard (Fin n) (m+2))
    {E : Edges n} (hs : vertices E = S.val) (hc : ConnectedOnSupport E) :
    Connected (deflate S E) := by
  intro i j
  have hw := hc (upward S i) (upward S j)
    (mem_vertices.mp (by rw [hs]; exact upward_mem S i)) (mem_vertices.mp (by rw [hs]; exact upward_mem S j))
  have hmap (a b : Fin n) (h : Adj E a b) : Adj (deflate S E) (downward S a) (downward S b) := by
    have ha : a ∈ S.val := by
      rw [← hs]
      exact mem_vertices.mpr ⟨b,h⟩
    have hb : b ∈ S.val := by
      rw [← hs]
      exact mem_vertices.mpr ⟨a,Or.symm h⟩
    simpa only [Adj, mem_deflate, upward_downward S ha, upward_downward S hb] using h
  have hmapped : Relation.ReflTransGen (Adj (deflate S E))
      (downward S (upward S i)) (downward S (upward S j)) :=
    Relation.ReflTransGen.lift (downward S) hmap _ _ hw
  simpa using hmapped

theorem inflate_deflate {n m : ℕ} (S : Set.powersetCard (Fin n) (m+2))
    {E : Edges n} (hs : vertices E = S.val) :
    inflate S (deflate S E) = E := by
  ext ⟨a,b⟩
  rw [mem_inflate]
  constructor
  · rintro ⟨i,j,hij,rfl,rfl⟩
    exact mem_deflate.mp hij
  · intro hab
    have ha : a ∈ S.val := hs ▸ mem_vertices.mpr (left_incident hab)
    have hb : b ∈ S.val := hs ▸ mem_vertices.mpr (right_incident hab)
    refine ⟨downward S a,downward S b,?_,upward_downward S ha,upward_downward S hb⟩
    simpa only [mem_deflate,upward_downward S ha,upward_downward S hb] using hab

theorem deflate_inflate {n m : ℕ} (S : Set.powersetCard (Fin n) (m+2))
    (E : Edges (m+2)) : deflate S (inflate S E) = E := by
  ext ⟨i,j⟩
  rw [mem_deflate,mem_inflate]
  constructor
  · rintro ⟨i',j',h,i'e,j'e⟩
    simpa [(upward S).injective i'e,(upward S).injective j'e] using h
  · exact fun h => ⟨i,j,h,rfl,rfl⟩


abbrev SupportData (n : ℕ) :=
  Unit ⊕ (Σ m : Fin (n+1), Set.powersetCard (Fin (n+2)) (m.val+2) × CoverGraphs (m.val+2))

def emptySupportGraph (n : ℕ) : SupportGraphs n :=
  ⟨∅,⟨by simp [Allowed], by simp [ConnectedOnSupport, Incident, Adj]⟩⟩

def fromSupportData (n : ℕ) : SupportData n → SupportGraphs (n+2)
  | Sum.inl _ => emptySupportGraph (n+2)
  | Sum.inr ⟨_,S,e⟩ => ⟨inflate S e.1, inflated_allowed S e.2.1, inflated_connected S e.2.2⟩

@[simp] theorem vertices_empty (n : ℕ) : vertices (∅ : Edges n) = ∅ := by
  ext a
  simp [Incident,Adj]

theorem fromSupportData_surjective (n : ℕ) : Function.Surjective (fromSupportData n) := by
  intro e
  by_cases he : e.1 = ∅
  · exact ⟨Sum.inl (), Subtype.ext he.symm⟩
  have hc := vertices_card_ge_two e.2.1 (Finset.nonempty_iff_ne_empty.mpr he)
  have hupper : (vertices e.1).card ≤ n+2 := by simpa using Finset.card_le_univ (vertices e.1)
  let m : Fin (n+1) := ⟨(vertices e.1).card-2, by omega⟩
  let S : Set.powersetCard (Fin (n+2)) (m.val+2) :=
    ⟨vertices e.1, by
      change (vertices e.1).card = (vertices e.1).card-2+2
      omega⟩
  let covered : CoverGraphs (m.val+2) := ⟨deflate S e.1,
    deflated_allowed S e.2.1, deflated_connected S rfl e.2.2⟩
  exact ⟨Sum.inr ⟨m,S,covered⟩, Subtype.ext (inflate_deflate S rfl)⟩

theorem fromSupportData_injective (n : ℕ) : Function.Injective (fromSupportData n) := by
  intro x y h
  rcases x with ⟨⟩ | ⟨m,S,e⟩ <;> rcases y with ⟨⟩ | ⟨k,T,f⟩
  · rfl
  · have hh : (∅ : Edges (n+2)) = inflate T f.1 := congrArg Subtype.val h
    have he : (∅ : Finset (Fin (n+2))) = T.val := by
      have := congrArg vertices hh
      simpa [inflated_vertices T f.2.2] using this
    have hzero : (0 : ℕ) = k.val + 2 := by simpa [T.prop] using congrArg Finset.card he
    omega
  · have hh : inflate S e.1 = (∅ : Edges (n+2)) := congrArg Subtype.val h
    have he : S.val = (∅ : Finset (Fin (n+2))) := by
      have := congrArg vertices hh
      simpa [inflated_vertices S e.2.2] using this
    have hzero : m.val + 2 = (0 : ℕ) := by simpa [S.prop] using congrArg Finset.card he
    omega
  · have hh : inflate S e.1 = inflate T f.1 := congrArg Subtype.val h
    have hv : S.val = T.val := by
      have := congrArg vertices hh
      simpa [inflated_vertices S e.2.2,inflated_vertices T f.2.2] using this
    have hmk : m = k := by
      apply Fin.ext
      have heq : m.val+2=k.val+2 := by simpa [S.prop,T.prop] using congrArg Finset.card hv
      omega
    subst k
    have hST : S = T := Subtype.ext hv
    subst T
    have hef : e = f := by
      apply Subtype.ext
      simpa only [deflate_inflate] using congrArg (deflate S) hh
    subst f
    rfl

noncomputable def supportEquiv (n : ℕ) : SupportData n ≃ SupportGraphs (n+2) :=
  Equiv.ofBijective (fromSupportData n) ⟨fromSupportData_injective n, fromSupportData_surjective n⟩



/-- Wiseman's exact conjectured correspondence with A052161. -/
theorem a326294 (n : ℕ) : Count (n+2) = Target n + 1 := by
  unfold Count
  rw [← Fintype.card_congr (supportEquiv n)]
  simp only [SupportData, Fintype.card_sum, Fintype.card_unit, Fintype.card_sigma, Fintype.card_prod]
  have hcard (m : ℕ) : Fintype.card (Set.powersetCard (Fin (n+2)) (m+2)) =
      (n+2).choose (m+2) := by
    simpa only [Nat.card_eq_fintype_card, Fintype.card_fin] using Set.powersetCard.card (Fin (n+2)) (m+2)
  simp only [hcard, card_coverGraphs]
  rw [Fin.sum_univ_eq_sum_range (fun m => (n+2).choose (m+2) * CoverCount (m+1))]
  rw [Finset.sum_range_succ']
  simp only [zero_add, CoverCount, mul_one]
  have h : ((n+2).choose 2) +
      (∑ m ∈ Finset.range n, (n+2).choose (m+3) * (4 * 3^m)) = Target n := by
    simpa only [CoverCount] using target_of_covering n
  simp only [show ∀ k : ℕ, k+1+2=k+3 by omega]
  omega

end WisemanA326294

theorem OMA.solution : type_of% @OMA.S_oeis_a326294.main := by
  exact WisemanA326294.a326294
