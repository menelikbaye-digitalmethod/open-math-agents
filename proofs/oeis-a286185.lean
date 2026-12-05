import OMAStatements.S_oeis_a286185
import Mathlib

/-!
Proof of the conjectures of OEIS A286182 (connected induced subgraphs of the Möbius ladder graph).

Method: a vertex set S of a ladder-like graph on n columns (rungs inside a column, edges from column i to
column i + 1 mod n given by a relation) induces a connected subgraph iff S is non-empty and at most one
column i holds a vertex of S with no edge of S into column i + 1 (a break). Encoding S by its word of column
states in Fin 4, the sets are counted by a 48-state transfer matrix (first letter, last letter, linear breaks
capped at 2); the order-6 recurrence is checked on the row vectors by kernel evaluation, and the closed form
and generating function follow from it and the first six values.
-/

namespace OMA.Helpers_a286185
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

namespace T

/-- the next column on the cycle -/
def nxt {n : ℕ} (i : Fin n) : Fin n := ⟨if (i : ℕ) + 1 < n then (i : ℕ) + 1 else 0, by split_ifs <;> omega⟩

/-- the generic ladder-like graph: rungs inside a column, and edges from column i to column nxt i
given by the relation R i -/
def GG (n : ℕ) (R : Fin n → Fin 2 → Fin 2 → Prop) : SimpleGraph (Fin n × Fin 2) where
  Adj p q := p ≠ q ∧ (p.1 = q.1 ∨ (q.1 = nxt p.1 ∧ R p.1 p.2 q.2) ∨ (p.1 = nxt q.1 ∧ R q.1 q.2 p.2))
  symm := by
    constructor
    intro p q h
    obtain ⟨h1, h2⟩ := h
    refine ⟨Ne.symm h1, ?_⟩
    rcases h2 with h | h | h
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
  loopless := by
    constructor
    intro p h
    exact h.1 rfl

variable {n : ℕ} (R : Fin n → Fin 2 → Fin 2 → Prop) (S : Set (Fin n × Fin 2))

def link (i : Fin n) : Prop := ∃ x y, (i, x) ∈ S ∧ (nxt i, y) ∈ S ∧ R i x y

def brk (i : Fin n) : Prop := (∃ x, (i, x) ∈ S) ∧ ¬ link R S i

theorem nxt_iter (i : Fin n) : ∀ D : ℕ, D < n →
    ((nxt^[D] i : Fin n) : ℕ) = if (i : ℕ) + D < n then (i : ℕ) + D else (i : ℕ) + D - n := by
  intro D
  induction D with
  | zero => intro _; simp
  | succ D ih =>
    intro hD
    rw [Function.iterate_succ_apply', show ((nxt (nxt^[D] i) : Fin n) : ℕ) =
      if ((nxt^[D] i : Fin n) : ℕ) + 1 < n then ((nxt^[D] i : Fin n) : ℕ) + 1 else 0 from rfl, ih (by omega)]
    have := i.2
    split_ifs <;> omega

/-- inside a column all vertices of S are reachable from each other -/
theorem col_reach (u v : Fin n × Fin 2) (hu : u ∈ S) (hv : v ∈ S) (h : u.1 = v.1) :
    ((GG n R).induce S).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
  by_cases huv : u = v
  · subst huv; rfl
  · apply SimpleGraph.Adj.reachable
    simp only [SimpleGraph.comap_adj, Function.Embedding.coe_subtype]
    exact ⟨huv, Or.inl h⟩

theorem walk_fwd (u : Fin n × Fin 2) (hu : u ∈ S) :
    ∀ D : ℕ, D < n → (∀ e < D, ¬ brk R S (nxt^[e] u.1)) →
      (∃ x, (nxt^[D] u.1, x) ∈ S) ∧
      ∀ v (hv : v ∈ S), v.1 = nxt^[D] u.1 → ((GG n R).induce S).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
  intro D
  induction D with
  | zero =>
    intro _ _
    exact ⟨⟨u.2, by simpa using hu⟩, fun v hv h => col_reach R S u v hu hv (by simpa using h.symm)⟩
  | succ D ih =>
    intro hD hno
    obtain ⟨hne, hr⟩ := ih (by omega) (fun e he => hno e (by omega))
    have hl : link R S (nxt^[D] u.1) := by
      by_contra h
      exact hno D (by omega) ⟨hne, h⟩
    obtain ⟨x, y, hx, hy, hR⟩ := hl
    rw [Function.iterate_succ_apply']
    refine ⟨⟨y, hy⟩, fun v hv h => ?_⟩
    have r1 := hr _ hx rfl
    have r2 : ((GG n R).induce S).Reachable ⟨(nxt^[D] u.1, x), hx⟩ ⟨(nxt (nxt^[D] u.1), y), hy⟩ := by
      by_cases he : ((nxt^[D] u.1, x) : Fin n × Fin 2) = (nxt (nxt^[D] u.1), y)
      · have : (⟨(nxt^[D] u.1, x), hx⟩ : S) = ⟨(nxt (nxt^[D] u.1), y), hy⟩ := Subtype.ext he
        rw [this]
      · apply SimpleGraph.Adj.reachable
        simp only [SimpleGraph.comap_adj, Function.Embedding.coe_subtype]
        exact ⟨he, Or.inr (Or.inl ⟨rfl, hR⟩)⟩
    exact (r1.trans r2).trans (col_reach R S _ v hy hv h.symm)

theorem conn_of (hne : S.Nonempty) (h1 : ∀ i j, brk R S i → brk R S j → i = j) :
    ((GG n R).induce S).Connected := by
  -- the target vertex
  obtain ⟨w, hw, hz⟩ : ∃ w ∈ S, ∀ c, brk R S c → c = w.1 := by
    by_cases hb : ∃ b, brk R S b
    · obtain ⟨b, hb⟩ := hb
      obtain ⟨x, hx⟩ := hb.1
      exact ⟨(b, x), hx, fun c hc => h1 c b hc hb⟩
    · push Not at hb
      obtain ⟨w, hw⟩ := hne
      exact ⟨w, hw, fun c hc => absurd hc (hb c)⟩
  have key : ∀ u (hu : u ∈ S), ((GG n R).induce S).Reachable ⟨u, hu⟩ ⟨w, hw⟩ := by
    intro u hu
    have hun := u.1.2
    have hwn := w.1.2
    set D := if (u.1 : ℕ) ≤ w.1 then (w.1 : ℕ) - u.1 else (w.1 : ℕ) + n - u.1 with hD
    have hDn : D < n := by simp only [hD]; split_ifs <;> omega
    have hz' : nxt^[D] u.1 = w.1 := by
      apply Fin.ext; rw [nxt_iter u.1 D hDn]; simp only [hD]; split_ifs <;> omega
    have hno : ∀ e < D, ¬ brk R S (nxt^[e] u.1) := by
      intro e he hbe
      have := hz _ hbe
      have h1 := nxt_iter u.1 e (by omega)
      have h2 := congrArg Fin.val this
      rw [h1] at h2
      simp only [hD] at he
      split_ifs at h2 he <;> omega
    exact (walk_fwd R S u hu D hDn hno).2 w hw hz'.symm
  have : Nonempty S := ⟨⟨hne.some, hne.some_mem⟩⟩
  exact ⟨fun p q => (key p.1 p.2).trans (key q.1 q.2).symm⟩

theorem breaks_of (hc : ((GG n R).induce S).Connected) : ∀ i j, brk R S i → brk R S j → i = j := by
  intro b1 b2 hb1 hb2
  by_contra hne
  have hb1n := b1.2
  have hb2n := b2.2
  let off : Fin n → ℕ := fun j => if (b1 : ℕ) ≤ j then (j : ℕ) - b1 else (j : ℕ) + n - b1
  have off_lt : ∀ j, off j < n := fun j => by have := j.2; simp only [off]; split_ifs <;> omega
  have off_inj : ∀ j j', off j = off j' → j = j' := by
    intro j j' h; apply Fin.ext; have := j.2; have := j'.2; simp only [off] at h; split_ifs at h <;> omega
  have off_b1 : off b1 = 0 := by simp [off]
  have off_nxt : ∀ j, off (nxt j) = if off j + 1 < n then off j + 1 else 0 := by
    intro j
    have := j.2
    simp only [off, nxt]
    split_ifs <;> omega
  have hD : 1 ≤ off b2 := by
    by_contra h0
    exact hne (off_inj _ _ (by omega))
  let A : Set (Fin n × Fin 2) := {v | 1 ≤ off v.1 ∧ off v.1 ≤ off b2}
  have closed : ∀ p q : S, ((GG n R).induce S).Adj p q → p.1 ∈ A → q.1 ∈ A := by
    intro p q hpq hp
    simp only [SimpleGraph.comap_adj, Function.Embedding.coe_subtype] at hpq
    obtain ⟨_, h | ⟨h, hR⟩ | ⟨h, hR⟩⟩ := hpq
    · simp only [A, Set.mem_ofPred_eq] at hp ⊢; rw [← h]; exact hp
    · simp only [A, Set.mem_ofPred_eq] at hp ⊢
      rw [h, off_nxt]
      by_cases hlt : off p.1.1 < off b2
      · rw [if_pos (by have := off_lt b2; omega)]; omega
      · exfalso
        have : p.1.1 = b2 := off_inj _ _ (by omega)
        apply hb2.2
        refine ⟨p.1.2, q.1.2, ?_, ?_, ?_⟩
        · rw [← this]; exact p.2
        · rw [← this, ← h]; exact q.2
        · rw [← this]; exact hR
    · simp only [A, Set.mem_ofPred_eq] at hp ⊢
      have e := off_nxt q.1.1
      rw [← h] at e
      by_cases h1 : off p.1.1 = 1
      · exfalso
        have hq0 : off q.1.1 = 0 := by
          split_ifs at e with hh <;> [omega; (have := off_lt q.1.1; omega)]
        have : q.1.1 = b1 := off_inj _ _ (by rw [hq0, off_b1])
        apply hb1.2
        refine ⟨q.1.2, p.1.2, ?_, ?_, ?_⟩
        · rw [← this]; exact q.2
        · rw [← this, ← h]; exact p.2
        · rw [← this]; exact hR
      · split_ifs at e with hh <;> omega
  have reach_closed : ∀ p q : S, ((GG n R).induce S).Reachable p q → p.1 ∈ A → q.1 ∈ A := by
    intro p q hr
    rw [SimpleGraph.reachable_iff_reflTransGen] at hr
    induction hr with
    | refl => exact id
    | tail _ hadj ih => exact fun hp => closed _ _ hadj (ih hp)
  obtain ⟨x2, hx2⟩ := hb2.1
  obtain ⟨x1, hx1⟩ := hb1.1
  have := reach_closed ⟨(b2, x2), hx2⟩ ⟨(b1, x1), hx1⟩ (hc.preconnected _ _) ⟨hD, le_refl _⟩
  simp only [A, Set.mem_ofPred_eq, off_b1] at this
  omega

theorem conn_iff : ((GG n R).induce S).Connected ↔ S.Nonempty ∧ ∀ i j, brk R S i → brk R S j → i = j := by
  constructor
  · intro hc
    refine ⟨?_, breaks_of R S hc⟩
    obtain ⟨v⟩ := hc.nonempty
    exact ⟨v.1, v.2⟩
  · rintro ⟨h1, h2⟩
    exact conn_of R S h1 h2

/-! Words of column states -/

/-- the column state `a` contains the vertex of row `x` -/
def has (a : Fin 4) (x : Fin 2) : Bool := (a : ℕ).testBit x

def setOfWord {n : ℕ} (g : Fin n → Fin 4) : Finset (Fin n × Fin 2) := Finset.univ.filter fun v => has (g v.1) v.2

def wordOfSet {n : ℕ} (S : Finset (Fin n × Fin 2)) : Fin n → Fin 4 :=
  fun i => ⟨(if (i, 0) ∈ S then 1 else 0) + (if (i, 1) ∈ S then 2 else 0), by split_ifs <;> omega⟩

theorem has_wordOfSet {n : ℕ} (S : Finset (Fin n × Fin 2)) (i : Fin n) (x : Fin 2) :
    has (wordOfSet S i) x = decide ((i, x) ∈ S) := by
  unfold has wordOfSet
  by_cases h0 : (i, 0) ∈ S <;> by_cases h1 : (i, 1) ∈ S <;> fin_cases x <;> simp [h0, h1] <;> decide

theorem word_ext (a b : Fin 4) (h : ∀ x, has a x = has b x) : a = b := by
  have h0 := h 0; have h1 := h 1
  revert h0 h1; revert a b; decide

theorem card_sets (P : Finset (Fin n × Fin 2) → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card = (Finset.univ.filter fun g : Fin n → Fin 4 => P (setOfWord g)).card := by
  apply Finset.card_bij' (fun S _ => wordOfSet S) (fun g _ => setOfWord g)
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
    convert hS
    ext v; simp [setOfWord, has_wordOfSet]
  · intro g hg
    simpa using hg
  · intro S _
    ext v; simp [setOfWord, has_wordOfSet]
  · intro g _
    funext i
    apply word_ext
    intro x
    rw [has_wordOfSet]; simp [setOfWord]

section Words
variable (Rl Rw : Fin 2 → Fin 2 → Bool)

def Rof (n : ℕ) : Fin n → Fin 2 → Fin 2 → Prop :=
  fun i x y => (if (i : ℕ) + 1 < n then Rl x y else Rw x y) = true

def sh (Rr : Fin 2 → Fin 2 → Bool) (a b : Fin 4) : Bool :=
  decide (∃ x y, has a x = true ∧ has b y = true ∧ Rr x y = true)

def bk (Rr : Fin 2 → Fin 2 → Bool) (a b : Fin 4) : Bool := decide (a ≠ 0) && !(sh Rr a b)

theorem ne_zero_iff (a : Fin 4) : (∃ x, has a x = true) ↔ a ≠ 0 := by revert a; decide

theorem bk_iff (Rr : Fin 2 → Fin 2 → Bool) (a b : Fin 4) :
    ((∃ x, has a x = true) ∧ ¬ ∃ x y, has a x = true ∧ has b y = true ∧ Rr x y = true) ↔ bk Rr a b = true := by
  simp only [bk, sh, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, ne_zero_iff]

theorem brk_word {n : ℕ} (g : Fin n → Fin 4) (i : Fin n) :
    brk (Rof Rl Rw n) (setOfWord g : Set (Fin n × Fin 2)) i ↔
      bk (if (i : ℕ) + 1 < n then Rl else Rw) (g i) (g (nxt i)) = true := by
  rw [← bk_iff]
  have hR : ∀ x y, Rof Rl Rw n i x y ↔ (if (i : ℕ) + 1 < n then Rl else Rw) x y = true := by
    intro x y; unfold Rof; split_ifs <;> rfl
  unfold brk link
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, setOfWord, hR]

/-- the linear break count of a word -/
def lbw {m : ℕ} (h : Fin (m + 1) → Fin 4) : ℕ := ∑ j : Fin m, if bk Rl (h j.castSucc) (h j.succ) then 1 else 0

theorem nxt_castSucc {m : ℕ} (j : Fin m) : nxt (j.castSucc : Fin (m + 1)) = j.succ := by
  apply Fin.ext; simp [nxt]

theorem nxt_last (m : ℕ) : nxt (Fin.last m) = 0 := by
  apply Fin.ext; simp [nxt]

theorem breaks_word {m : ℕ} (g : Fin (m + 1) → Fin 4) :
    (∀ i j, brk (Rof Rl Rw (m + 1)) (setOfWord g : Set (Fin (m + 1) × Fin 2)) i →
      brk (Rof Rl Rw (m + 1)) (setOfWord g : Set (Fin (m + 1) × Fin 2)) j → i = j) ↔
      lbw Rl g + (if bk Rw (g (Fin.last m)) (g 0) then 1 else 0) ≤ 1 := by
  have e : (Finset.univ.filter fun i : Fin (m + 1) =>
      bk (if (i : ℕ) + 1 < m + 1 then Rl else Rw) (g i) (g (nxt i)) = true).card =
      lbw Rl g + (if bk Rw (g (Fin.last m)) (g 0) then 1 else 0) := by
    rw [Finset.card_filter, Fin.sum_univ_castSucc]
    unfold lbw
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      have hj : ((j.castSucc : Fin (m + 1)) : ℕ) + 1 < m + 1 := by simp
      rw [nxt_castSucc, if_pos hj]
    · have hl : ¬ ((Fin.last m : Fin (m + 1)) : ℕ) + 1 < m + 1 := by simp
      rw [nxt_last, if_neg hl]
  rw [← e, Finset.card_le_one]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, brk_word]
  exact ⟨fun h a ha b hb => h a b ha hb, fun h a b ha hb => h a ha b hb⟩


theorem count_conn (m : ℕ) :
    Nat.card {S : Finset (Fin (m + 1) × Fin 2) //
        ((GG (m + 1) (Rof Rl Rw (m + 1))).induce (S : Set (Fin (m + 1) × Fin 2))).Connected} =
      (Finset.univ.filter fun g : Fin (m + 1) → Fin 4 =>
        (∃ i, g i ≠ 0) ∧ lbw Rl g + (if bk Rw (g (Fin.last m)) (g 0) then 1 else 0) ≤ 1).card := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, card_sets]
  congr 1
  ext g
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [conn_iff, breaks_word]
  apply and_congr_left'
  constructor
  · rintro ⟨v, hv⟩
    simp only [setOfWord, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hv
    exact ⟨v.1, (ne_zero_iff _).mp ⟨v.2, hv⟩⟩
  · rintro ⟨i, hi⟩
    obtain ⟨x, hx⟩ := (ne_zero_iff _).mpr hi
    exact ⟨(i, x), by simp [setOfWord, hx]⟩

/-! transfer matrix over the states (first letter, last letter, linear breaks capped at 2) -/

def dA (i : Fin 48) : Fin 4 := ⟨(i : ℕ) / 12, by omega⟩
def dC (i : Fin 48) : Fin 4 := ⟨(i : ℕ) / 3 % 4, by omega⟩
def dK (i : Fin 48) : ℕ := (i : ℕ) % 3

def enc (a c : Fin 4) (k : ℕ) (hk : k < 3) : Fin 48 := ⟨12 * a + 3 * c + k, by omega⟩

theorem dec_enc (a c : Fin 4) (k : ℕ) (hk : k < 3) :
    dA (enc a c k hk) = a ∧ dC (enc a c k hk) = c ∧ dK (enc a c k hk) = k := by
  refine ⟨Fin.ext ?_, Fin.ext ?_, ?_⟩ <;> simp only [dA, dC, dK, enc] <;> omega

theorem enc_unique (i : Fin 48) (a c : Fin 4) (k : ℕ) (hk : k < 3)
    (h : dA i = a ∧ dC i = c ∧ dK i = k) : i = enc a c k hk := by
  obtain ⟨h1, h2, h3⟩ := h
  have e1 := congrArg Fin.val h1; have e2 := congrArg Fin.val h2
  simp only [dA, dC, dK] at e1 e2 h3
  apply Fin.ext; simp only [enc]; omega

def cntI (m : ℕ) (i : Fin 48) : ℕ :=
  (Finset.univ.filter fun h : Fin (m + 1) → Fin 4 =>
    h 0 = dA i ∧ h (Fin.last m) = dC i ∧ min (lbw Rl h) 2 = dK i).card

def MW (i j : Fin 48) : ℤ :=
  if dA i = dA j ∧ min (dK i + (if bk Rl (dC i) (dC j) then 1 else 0)) 2 = dK j then 1 else 0

theorem collapse48 (a c : Fin 4) (k : ℕ) (hk : k < 3) (X : Fin 48 → ℕ) :
    ∑ i : Fin 48, (if a = dA i ∧ c = dC i ∧ k = dK i then X i else 0) = X (enc a c k hk) := by
  rw [Finset.sum_eq_single (enc a c k hk)]
  · obtain ⟨h1, h2, h3⟩ := dec_enc a c k hk
    rw [if_pos ⟨h1.symm, h2.symm, h3.symm⟩]
  · intro i _ hi
    rw [if_neg]
    rintro ⟨h1, h2, h3⟩
    exact hi (enc_unique i a c k hk ⟨h1.symm, h2.symm, h3.symm⟩)
  · simp

theorem lbw_snoc {m : ℕ} (h : Fin (m + 1) → Fin 4) (d : Fin 4) :
    lbw Rl (Fin.snoc h d : Fin (m + 2) → Fin 4) = lbw Rl h + (if bk Rl (h (Fin.last m)) d then 1 else 0) := by
  unfold lbw
  rw [Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc]
  · rw [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]


def MWn (i j : Fin 48) : ℕ :=
  if dA i = dA j ∧ min (dK i + (if bk Rl (dC i) (dC j) then 1 else 0)) 2 = dK j then 1 else 0

def eh {m : ℕ} (h : Fin (m + 1) → Fin 4) : Fin 48 := enc (h 0) (h (Fin.last m)) (min (lbw Rl h) 2) (by omega)

theorem sumQ {m : ℕ} (h : Fin (m + 1) → Fin 4) (F : Fin 48 → ℕ) :
    ∑ i, F i * (if h 0 = dA i ∧ h (Fin.last m) = dC i ∧ min (lbw Rl h) 2 = dK i then 1 else 0) =
      F (eh Rl h) := by
  rw [Finset.sum_eq_single (eh Rl h)]
  · obtain ⟨e1, e2, e3⟩ := dec_enc (h 0) (h (Fin.last m)) (min (lbw Rl h) 2) (by omega)
    unfold eh
    rw [if_pos ⟨e1.symm, e2.symm, e3.symm⟩, mul_one]
  · intro i _ hi
    rw [if_neg, mul_zero]
    rintro ⟨h1, h2, h3⟩
    exact hi (enc_unique i _ _ _ _ ⟨h1.symm, h2.symm, h3.symm⟩)
  · simp

theorem MWn_eh {m : ℕ} (h : Fin (m + 1) → Fin 4) (j : Fin 48) :
    MWn Rl (eh Rl h) j = if h 0 = dA j ∧ min (lbw Rl h + (if bk Rl (h (Fin.last m)) (dC j) then 1 else 0)) 2 = dK j
      then 1 else 0 := by
  obtain ⟨e1, e2, e3⟩ := dec_enc (h 0) (h (Fin.last m)) (min (lbw Rl h) 2) (by omega)
  unfold MWn eh
  rw [e1, e2, e3]
  have hm : ∀ c, min (min (lbw Rl h) 2 + c) 2 = min (lbw Rl h + c) 2 := fun c => by omega
  rw [hm]

theorem ind_snoc {m : ℕ} (h : Fin (m + 1) → Fin 4) (d : Fin 4) (j : Fin 48) :
    (if (Fin.snoc (α := fun _ => Fin 4) h d) 0 = dA j ∧ (Fin.snoc (α := fun _ => Fin 4) h d) (Fin.last (m + 1)) = dC j ∧
      min (lbw Rl (Fin.snoc (α := fun _ => Fin 4) h d)) 2 = dK j then 1 else 0) =
    if d = dC j then MWn Rl (eh Rl h) j else 0 := by
  have z : (Fin.snoc (α := fun _ => Fin 4) h d) 0 = h 0 := Fin.snoc_castSucc (α := fun _ => Fin 4) (i := 0) ..
  rw [z, Fin.snoc_last, lbw_snoc, MWn_eh]
  by_cases hd : d = dC j
  · subst hd
    rw [if_pos rfl]
    by_cases hc : h 0 = dA j ∧ min (lbw Rl h + (if bk Rl (h (Fin.last m)) (dC j) then 1 else 0)) 2 = dK j
    · rw [if_pos ⟨hc.1, rfl, hc.2⟩, if_pos hc]
    · rw [if_neg hc, if_neg]
      intro hh
      exact hc ⟨hh.1, hh.2.2⟩
  · rw [if_neg hd, if_neg (fun hh => hd hh.2.1)]

theorem cntI_succ (m : ℕ) (j : Fin 48) : cntI Rl (m + 1) j = ∑ i, MWn Rl i j * cntI Rl m i := by
  unfold cntI
  simp only [Finset.card_filter]
  rw [← Fintype.sum_equiv (Fin.snocEquiv fun _ => Fin 4) _ _ (fun _ => rfl), Fintype.sum_prod_type]
  have e : ∀ d : Fin 4, ∀ h : Fin (m + 1) → Fin 4,
      (if (Fin.snocEquiv fun _ => Fin 4) (d, h) 0 = dA j ∧ (Fin.snocEquiv fun _ => Fin 4) (d, h) (Fin.last (m + 1)) = dC j ∧
        min (lbw Rl ((Fin.snocEquiv fun _ => Fin 4) (d, h))) 2 = dK j then 1 else 0) =
      if d = dC j then MWn Rl (eh Rl h) j else 0 := fun d h => ind_snoc Rl h d j
  simp only [e]
  rw [Finset.sum_eq_single (dC j)]
  · simp only [if_true, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun h _ => (sumQ Rl h (fun i => MWn Rl i j)).symm
  · intro d _ hd; simp [hd]
  · simp


theorem cntI_zero (i : Fin 48) : cntI Rl 0 i = if dA i = dC i ∧ dK i = 0 then 1 else 0 := by
  unfold cntI
  have hl : ∀ h : Fin 1 → Fin 4, lbw Rl h = 0 := fun h => by simp [lbw]
  simp only [hl, Fin.last_zero, Nat.zero_min]
  by_cases hc : dA i = dC i ∧ dK i = 0
  · rw [if_pos hc, Finset.card_eq_one]
    refine ⟨fun _ => dA i, ?_⟩
    ext h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, -, -⟩; funext x; obtain rfl : x = 0 := Fin.ext (by have := x.2; omega); exact h1
    · rintro rfl; exact ⟨rfl, hc.1, hc.2.symm⟩
  · rw [if_neg hc, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro h - ⟨h1, h2, h3⟩
    exact hc ⟨h1.symm.trans h2, h3.symm⟩

theorem card_cond (m : ℕ) (Rw : Fin 2 → Fin 2 → Bool) :
    (Finset.univ.filter fun g : Fin (m + 1) → Fin 4 =>
        lbw Rl g + (if bk Rw (g (Fin.last m)) (g 0) then 1 else 0) ≤ 1).card =
      ∑ i, (if min (dK i) 2 + (if bk Rw (dC i) (dA i) then 1 else 0) ≤ 1 then 1 else 0) * cntI Rl m i := by
  unfold cntI
  simp only [Finset.card_filter, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [sumQ Rl h (fun i => if min (dK i) 2 + (if bk Rw (dC i) (dA i) then 1 else 0) ≤ 1 then 1 else 0)]
  obtain ⟨e1, e2, e3⟩ := dec_enc (h 0) (h (Fin.last m)) (min (lbw Rl h) 2) (by omega)
  unfold eh
  rw [e1, e2, e3]
  have hm : ∀ c, (min (min (lbw Rl h) 2) 2 + c ≤ 1) ↔ (lbw Rl h + c ≤ 1) := fun c => by omega
  by_cases hc : lbw Rl h + (if bk Rw (h (Fin.last m)) (h 0) then 1 else 0) ≤ 1
  · rw [if_pos hc, if_pos ((hm _).mpr hc)]
  · rw [if_neg hc, if_neg (fun hh => hc ((hm _).mp hh))]

theorem card_nonzero (m : ℕ) (Rw : Fin 2 → Fin 2 → Bool) (hRw : bk Rw 0 0 = false) :
    (Finset.univ.filter fun g : Fin (m + 1) → Fin 4 =>
        (∃ i, g i ≠ 0) ∧ lbw Rl g + (if bk Rw (g (Fin.last m)) (g 0) then 1 else 0) ≤ 1).card + 1 =
    (Finset.univ.filter fun g : Fin (m + 1) → Fin 4 =>
        lbw Rl g + (if bk Rw (g (Fin.last m)) (g 0) then 1 else 0) ≤ 1).card := by
  rw [← Finset.card_insert_of_notMem (a := fun _ => 0)]
  · congr 1
    ext g
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (rfl | ⟨-, h⟩)
      · have : lbw Rl (fun _ : Fin (m + 1) => (0 : Fin 4)) = 0 := by
          unfold lbw; apply Finset.sum_eq_zero; intro j _; simp [bk]
        simp [this, hRw]
      · exact h
    · intro h
      by_cases hz : ∃ i, g i ≠ 0
      · exact Or.inr ⟨hz, h⟩
      · push Not at hz; exact Or.inl (funext hz)
  · simp

end Words

def Re : Fin 2 → Fin 2 → Bool := fun x y => decide (x = y)

def Rs : Fin 2 → Fin 2 → Bool := fun x y => decide (x ≠ y)

def MZ (i j : Fin 48) : ℤ :=
  if dA i = dA j ∧ min (dK i + (if bk Re (dC i) (dC j) then 1 else 0)) 2 = dK j then 1 else 0

def wL : List ℤ :=
  (List.finRange 48).map fun i => if min (dK i) 2 + (if bk Rs (dC i) (dA i) then 1 else 0) ≤ 1 then 1 else 0

def v0L : List ℤ := (List.finRange 48).map fun i => if dA i = dC i ∧ dK i = 0 then 1 else 0

def u (t : ℕ) : ℤ := ∑ j : Fin 48, wL.getD (j : ℕ) 0 * itF MZ t (fun i => v0L.getD i 0) j

theorem cnt_itF (m : ℕ) (j : Fin 48) : (cntI Re m j : ℤ) = itF MZ m (fun i => v0L.getD i 0) j := by
  induction m generalizing j with
  | zero =>
    rw [cntI_zero, itF, v0L, getD_map_finRange]
    split_ifs <;> simp
  | succ m ih =>
    rw [cntI_succ, itF, stepF]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ih]
    unfold MZ MWn
    split_ifs <;> simp

theorem chk : chkL MZ [1, 2, -5, -4, 11, -6, 1] wL 0 = true := by decide +kernel

theorem u_rec (n : ℕ) : u n + 2 * u (n + 1) - 5 * u (n + 2) - 4 * u (n + 3) + 11 * u (n + 4) - 6 * u (n + 5) +
    u (n + 6) = 0 := by
  have := rec_of_check MZ _ _ 0 chk (fun i => v0L.getD i 0) n
  simp only [List.length, Finset.sum_range_succ, Finset.sum_range_zero, add_zero] at this
  unfold u
  simp only [List.getD_cons_succ, List.getD_cons_zero] at this
  linear_combination this

theorem u_vals : u 0 = 4 ∧ u 1 = 16 ∧ u 2 = 56 ∧ u 3 = 174 ∧ u 4 = 512 ∧ u 5 = 1452 := by
  unfold u
  simp only [← itL_eq]
  decide +kernel

end T

open OMA.S_oeis_a286185

def e (n : ℕ) : Fin n × Fin 2 ≃ Fin (2 * n) := (Equiv.prodComm _ _).trans finProdFinEquiv

theorem e_val {n : ℕ} (p : Fin n × Fin 2) : ((e n p : Fin (2 * n)) : ℕ) = (p.1 : ℕ) + n * (p.2 : ℕ) := rfl

theorem mod1 {n a : ℕ} (h : a < 2 * n) : (a + 1) % (2 * n) = if a + 1 < 2 * n then a + 1 else a + 1 - 2 * n := by
  split_ifs with h1
  · exact Nat.mod_eq_of_lt h1
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

theorem modn {n a : ℕ} (h : a < 2 * n) : (a + n) % (2 * n) = if a + n < 2 * n then a + n else a + n - 2 * n := by
  split_ifs with h1
  · exact Nat.mod_eq_of_lt h1
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

theorem nxt_iff {n : ℕ} (i j : Fin n) : j = T.nxt i ↔ (j : ℕ) = if (i : ℕ) + 1 < n then (i : ℕ) + 1 else 0 := by
  rw [Fin.ext_iff]; rfl

theorem adj_e (n : ℕ) (p q : Fin n × Fin 2) :
    (mobius n).Adj (e n p) (e n q) ↔ (T.GG n (T.Rof T.Re T.Rs n)).Adj p q := by
  have hR : ∀ i x y, T.Rof T.Re T.Rs n i x y ↔ (if (i : ℕ) + 1 < n then x = y else x ≠ y) := by
    intro i x y; unfold T.Rof T.Re T.Rs; split_ifs <;> simp
  show (e n p ≠ e n q ∧ (((e n q : Fin (2 * n)) : ℕ) = (((e n p : Fin (2 * n)) : ℕ) + 1) % (2 * n) ∨
      ((e n p : Fin (2 * n)) : ℕ) = (((e n q : Fin (2 * n)) : ℕ) + 1) % (2 * n) ∨
      ((e n q : Fin (2 * n)) : ℕ) = (((e n p : Fin (2 * n)) : ℕ) + n) % (2 * n) ∨
      ((e n p : Fin (2 * n)) : ℕ) = (((e n q : Fin (2 * n)) : ℕ) + n) % (2 * n))) ↔
    (p ≠ q ∧ (p.1 = q.1 ∨ (q.1 = T.nxt p.1 ∧ T.Rof T.Re T.Rs n p.1 p.2 q.2) ∨
      (p.1 = T.nxt q.1 ∧ T.Rof T.Re T.Rs n q.1 q.2 p.2)))
  rw [(e n).injective.ne_iff, mod1 (e n p).2, mod1 (e n q).2, modn (e n p).2, modn (e n q).2, e_val, e_val,
    hR, hR, nxt_iff, nxt_iff]
  obtain ⟨i, x⟩ := p
  obtain ⟨j, y⟩ := q
  simp only [ne_eq, Prod.mk.injEq, Fin.ext_iff]
  have hi := i.2; have hj := j.2
  fin_cases x <;> fin_cases y <;> simp <;> split_ifs <;> omega

theorem card_e (m : ℕ) : a (m + 1) = Nat.card {S : Finset (Fin (m + 1) × Fin 2) //
    ((T.GG (m + 1) (T.Rof T.Re T.Rs (m + 1))).induce (S : Set (Fin (m + 1) × Fin 2))).Connected} := by
  unfold a
  symm
  apply Nat.card_congr
  refine Equiv.subtypeEquiv (Equiv.finsetCongr (e (m + 1))) ?_
  intro S
  let φ : ((T.GG (m + 1) (T.Rof T.Re T.Rs (m + 1))).induce (S : Set (Fin (m + 1) × Fin 2))) ≃g
      ((mobius (m + 1)).induce ((Equiv.finsetCongr (e (m + 1)) S : Finset (Fin (2 * (m + 1)))) : Set (Fin (2 * (m + 1))))) :=
    { toEquiv := Equiv.subtypeEquiv (e (m + 1)) (fun v => by
        simp [Equiv.finsetCongr_apply])
      map_rel_iff' := by
        intro v w
        simp only [SimpleGraph.comap_adj, Function.Embedding.coe_subtype, Equiv.subtypeEquiv_apply]
        exact adj_e (m + 1) v.1 w.1 }
  exact φ.connected_iff

theorem a_succ (m : ℕ) : (a (m + 1) : ℤ) = T.u m - 1 := by
  have h1 : a (m + 1) + 1 = ∑ i, (if min (T.dK i) 2 + (if T.bk T.Rs (T.dC i) (T.dA i) then 1 else 0) ≤ 1 then 1 else 0) *
      T.cntI T.Re m i := by
    rw [card_e, T.count_conn, T.card_nonzero T.Re m T.Rs (by decide), T.card_cond]
  have h2 : ((a (m + 1) : ℕ) : ℤ) + 1 = T.u m := by
    rw [show ((a (m + 1) : ℕ) : ℤ) + 1 = ((a (m + 1) + 1 : ℕ) : ℤ) by push_cast; ring, h1]
    unfold T.u
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [T.wL, getD_map_finRange, ← T.cnt_itF]
  linarith

theorem a_rec (n : ℕ) (hn : 6 < n) : (a n : ℤ) = 6 * a (n - 1) - 11 * a (n - 2) + 4 * a (n - 3) + 5 * a (n - 4) -
      2 * a (n - 5) - a (n - 6) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 7 := ⟨n - 7, by omega⟩
  simp only [show k + 7 - 1 = (k + 5) + 1 by omega, show k + 7 - 2 = (k + 4) + 1 by omega,
    show k + 7 - 3 = (k + 3) + 1 by omega, show k + 7 - 4 = (k + 2) + 1 by omega,
    show k + 7 - 5 = (k + 1) + 1 by omega, show k + 7 - 6 = k + 1 by omega, show k + 7 = (k + 6) + 1 by omega, a_succ]
  linear_combination T.u_rec k

theorem pell_shift (n : ℕ) : pell (n + 2) = 2 * pell (n + 1) + pell n := rfl
theorem qpell_shift (n : ℕ) : qpell (n + 2) = 2 * qpell (n + 1) + qpell n := rfl

theorem closed (n : ℕ) (hn : 1 ≤ n) : (a n : ℤ) = qpell n + 3 * n * pell n - n - 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    obtain ⟨u0, u1, u2, u3, u4, u5⟩ := T.u_vals
    by_cases hs : n ≤ 6
    · interval_cases n
      · rw [a_succ 0, u0]; decide
      · rw [a_succ 1, u1]; decide
      · rw [a_succ 2, u2]; decide
      · rw [a_succ 3, u3]; decide
      · rw [a_succ 4, u4]; decide
      · rw [a_succ 5, u5]; decide
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 7 := ⟨n - 7, by omega⟩
      rw [a_rec (k + 7) (by omega)]
      simp only [show k + 7 - 1 = k + 6 by omega, show k + 7 - 2 = k + 5 by omega,
        show k + 7 - 3 = k + 4 by omega, show k + 7 - 4 = k + 3 by omega,
        show k + 7 - 5 = k + 2 by omega, show k + 7 - 6 = k + 1 by omega]
      rw [ih (k + 6) (by omega) (by omega), ih (k + 5) (by omega) (by omega), ih (k + 4) (by omega) (by omega),
        ih (k + 3) (by omega) (by omega), ih (k + 2) (by omega) (by omega), ih (k + 1) (by omega) (by omega)]
      have p3 := pell_shift (k + 1); have p4 := pell_shift (k + 2); have p5 := pell_shift (k + 3)
      have p6 := pell_shift (k + 4); have p7 := pell_shift (k + 5)
      have q3 := qpell_shift (k + 1); have q4 := qpell_shift (k + 2); have q5 := qpell_shift (k + 3)
      have q6 := qpell_shift (k + 4); have q7 := qpell_shift (k + 5)
      simp only [show k + 1 + 2 = k + 3 by omega, show k + 2 + 2 = k + 4 by omega, show k + 3 + 2 = k + 5 by omega,
        show k + 4 + 2 = k + 6 by omega, show k + 5 + 2 = k + 7 by omega, show k + 1 + 1 = k + 2 by omega] at p3 p4 p5 p6 p7 q3 q4 q5 q6 q7
      rw [p7, p6, p5, p4, p3, q7, q6, q5, q4, q3]
      push_cast
      ring

theorem binet (n : ℕ) : ((qpell n : ℝ) = (1 + Real.sqrt 2) ^ n + (1 - Real.sqrt 2) ^ n) ∧
    ((qpell (n + 1) : ℝ) = (1 + Real.sqrt 2) ^ (n + 1) + (1 - Real.sqrt 2) ^ (n + 1)) ∧
    ((pell n : ℝ) * (2 * Real.sqrt 2) = (1 + Real.sqrt 2) ^ n - (1 - Real.sqrt 2) ^ n) ∧
    ((pell (n + 1) : ℝ) * (2 * Real.sqrt 2) = (1 + Real.sqrt 2) ^ (n + 1) - (1 - Real.sqrt 2) ^ (n + 1)) := by
  have s2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  induction n with
  | zero => refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [pell, qpell] <;> ring
  | succ n ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    refine ⟨h2, ?_, h4, ?_⟩
    · rw [qpell_shift]; push_cast; rw [h2, h1]; ring_nf; rw [s2]; ring
    · rw [pell_shift]; push_cast; rw [add_mul, mul_assoc, h4, h3]; ring_nf; rw [s2]; ring

theorem real_form (n : ℕ) (hn : 1 ≤ n) : (a n : ℝ) = 1 / 4 * ((1 - Real.sqrt 2) ^ n * (4 - 3 * Real.sqrt 2 * n) +
      (1 + Real.sqrt 2) ^ n * (4 + 3 * Real.sqrt 2 * n)) - 1 - n := by
  have h := closed n hn
  have h' : ((a n : ℤ) : ℝ) = ((qpell n + 3 * n * pell n - n - 1 : ℤ) : ℝ) := by rw [h]
  push_cast at h'
  rw [h']
  obtain ⟨b1, -, b3, -⟩ := binet n
  have s2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  have hp : (pell n : ℝ) = ((1 + Real.sqrt 2) ^ n - (1 - Real.sqrt 2) ^ n) * Real.sqrt 2 / 4 := by
    have h4 : (pell n : ℝ) * 4 = ((1 + Real.sqrt 2) ^ n - (1 - Real.sqrt 2) ^ n) * Real.sqrt 2 := by
      rw [← b3]; linear_combination (-2 * (pell n : ℝ)) * s2
    linear_combination h4 / 4
  rw [b1, hp]
  ring_nf

open PowerSeries in
theorem gf : PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) *
        ((1 - 3 * X + X ^ 2 + X ^ 3) ^ 2) =
      3 * X - 3 * X ^ 2 - 2 * X ^ 3 - 4 * X ^ 4 + 3 * X ^ 5 - X ^ 6 := by
  obtain ⟨u0, u1, u2, u3, u4, u5⟩ := T.u_vals
  have av : ∀ m, ((a (m + 1) : ℤ) : ℚ) = ((T.u m - 1 : ℤ) : ℚ) := fun m => by rw [a_succ]
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℚ, f = fun n => if n = 0 then (0 : ℚ) else (a n : ℚ) := ⟨_, rfl⟩
  have g0 : f 0 = 0 := by simp [hf]
  have g1 : f 1 = 3 := by have := av 0; rw [u0] at this; push_cast at this; rw [hf]; simp only [one_ne_zero, if_false]; rw [this]
  have g2 : f 2 = 15 := by have := av 1; rw [u1] at this; push_cast at this; rw [hf]; simp only [OfNat.ofNat_ne_zero, if_false]; rw [this]
  have g3 : f 3 = 55 := by have := av 2; rw [u2] at this; push_cast at this; rw [hf]; simp only [OfNat.ofNat_ne_zero, if_false]; rw [this]
  have g4 : f 4 = 173 := by have := av 3; rw [u3] at this; push_cast at this; rw [hf]; simp only [OfNat.ofNat_ne_zero, if_false]; rw [this]
  have g5 : f 5 = 511 := by have := av 4; rw [u4] at this; push_cast at this; rw [hf]; simp only [OfNat.ofNat_ne_zero, if_false]; rw [this]
  have g6 : f 6 = 1451 := by have := av 5; rw [u5] at this; push_cast at this; rw [hf]; simp only [OfNat.ofNat_ne_zero, if_false]; rw [this]
  have grec : ∀ k, 7 ≤ k → f k = 6 * f (k - 1) - 11 * f (k - 2) + 4 * f (k - 3) + 5 * f (k - 4) -
      2 * f (k - 5) - f (k - 6) := by
    intro k hk
    rw [hf]; simp only [show k ≠ 0 by omega, show k - 1 ≠ 0 by omega, show k - 2 ≠ 0 by omega,
      show k - 3 ≠ 0 by omega, show k - 4 ≠ 0 by omega, show k - 5 ≠ 0 by omega, show k - 6 ≠ 0 by omega, if_false]
    have := a_rec k (by omega)
    exact_mod_cast this
  rw [← hf]
  clear hf
  set F : PowerSeries ℚ := PowerSeries.mk f with hF
  have hD : F * ((1 - 3 * X + X ^ 2 + X ^ 3) ^ 2) = C (1 : ℚ) * (F * X ^ 0) - C (6 : ℚ) * (F * X ^ 1) +
      C (11 : ℚ) * (F * X ^ 2) - C (4 : ℚ) * (F * X ^ 3) - C (5 : ℚ) * (F * X ^ 4) + C (2 : ℚ) * (F * X ^ 5) +
      C (1 : ℚ) * (F * X ^ 6) := by
    simp only [map_ofNat, map_one]; ring
  have hN : (3 * X - 3 * X ^ 2 - 2 * X ^ 3 - 4 * X ^ 4 + 3 * X ^ 5 - X ^ 6 : PowerSeries ℚ) =
      C (3 : ℚ) * X ^ 1 - C (3 : ℚ) * X ^ 2 - C (2 : ℚ) * X ^ 3 - C (4 : ℚ) * X ^ 4 + C (3 : ℚ) * X ^ 5 -
      C (1 : ℚ) * X ^ 6 := by
    simp only [map_ofNat, map_one]; ring
  rw [hD, hN]
  ext k
  simp only [map_sub, map_add, coeff_C_mul, coeff_mul_X_pow', hF, coeff_mk, Nat.sub_zero]
  rcases Nat.lt_or_ge k 7 with h | h
  · interval_cases k <;> simp [g0, g1, g2, g3, g4, g5, g6] <;> norm_num
  · simp only [show 0 ≤ k by omega, show 1 ≤ k by omega, show 2 ≤ k by omega, show 3 ≤ k by omega,
      show 4 ≤ k by omega, show 5 ≤ k by omega, show 6 ≤ k by omega,
      coeff_C, show k - 1 ≠ 0 by omega, show k - 2 ≠ 0 by omega, show k - 3 ≠ 0 by omega,
      show k - 4 ≠ 0 by omega, show k - 5 ≠ 0 by omega, show k - 6 ≠ 0 by omega, if_true, if_false]
    linear_combination grec k h

end OMA.Helpers_a286185

open OMA.Helpers_a286185 in
theorem OMA.solution : type_of% @OMA.S_oeis_a286185.main :=
  ⟨a_rec, real_form, closed, gf⟩
