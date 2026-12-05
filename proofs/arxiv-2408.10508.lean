import OMAStatements.S_arxiv_2408_10508
import Mathlib

/-- firing indicator -/
def OMA.X {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (τ : V → ℕ) (v : V) : ℤ :=
  if G.degree v ≤ τ v then 1 else 0

/-- neighbour sum -/
def OMA.nb {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → ℤ) (v : V) : ℤ :=
  ∑ w, if G.Adj v w then f w else 0

/-- odometer -/
def OMA.u {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (s : ℕ → V → ℕ)
    (k : ℕ) (v : V) : ℤ :=
  ∑ j ∈ Finset.range k, OMA.X G (s j) v

theorem OMA.nb_symm {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V → ℤ) :
    ∑ v, a v * OMA.nb G b v = ∑ v, b v * OMA.nb G a v := by
  unfold OMA.nb
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
  by_cases h : G.Adj v w
  · rw [if_pos h, if_pos h.symm]; ring
  · rw [if_neg h, if_neg (fun h' => h h'.symm)]; ring

theorem OMA.nb_one {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    OMA.nb G (fun _ => 1) v = (G.degree v : ℤ) := by
  unfold OMA.nb
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter,
    Finset.card_filter]
  push_cast
  rfl

theorem OMA.nb_add {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (f g : V → ℤ)
    (v : V) : OMA.nb G (fun w => f w + g w) v = OMA.nb G f v + OMA.nb G g v := by
  unfold OMA.nb
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  split_ifs <;> simp

theorem OMA.nb_sum {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → ℤ) :
    ∑ v, OMA.nb G f v = ∑ v, (G.degree v : ℤ) * f v := by
  have h := OMA.nb_symm G (fun _ => 1) f
  simp only [one_mul, OMA.nb_one] at h
  rw [h]
  exact Finset.sum_congr rfl fun v _ => mul_comm _ _

theorem OMA.step_cast {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (τ : V → ℕ) (v : V) :
    ((OMA.S_arxiv_2408_10508.step G τ v : ℕ) : ℤ)
      = (τ v : ℤ) - (G.degree v : ℤ) * OMA.X G τ v + OMA.nb G (OMA.X G τ) v := by
  have hcard : (((G.neighborFinset v).filter fun w => G.degree w ≤ τ w).card : ℤ)
      = OMA.nb G (OMA.X G τ) v := by
    unfold OMA.nb OMA.X
    rw [SimpleGraph.neighborFinset_eq_filter, Finset.filter_filter, Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases h1 : G.Adj v w <;> by_cases h2 : G.degree w ≤ τ w <;> simp [h1, h2]
  rw [← hcard]
  unfold OMA.S_arxiv_2408_10508.step OMA.X
  by_cases h : G.degree v ≤ τ v
  · rw [if_pos h, if_pos h, Nat.cast_add, Nat.cast_sub h]; ring
  · rw [if_neg h, if_neg h, Nat.sub_zero, Nat.cast_add]; ring

theorem OMA.step_sum {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (τ : V → ℕ) :
    ∑ v, OMA.S_arxiv_2408_10508.step G τ v = ∑ v, τ v := by
  have h : ((∑ v, OMA.S_arxiv_2408_10508.step G τ v : ℕ) : ℤ) = ((∑ v, τ v : ℕ) : ℤ) := by
    rw [Nat.cast_sum, Nat.cast_sum]
    simp only [OMA.step_cast]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, OMA.nb_sum]
    ring
  exact_mod_cast h

theorem OMA.hR {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : ℕ → V → ℕ) (hs : ∀ k, s (k + 1) = OMA.S_arxiv_2408_10508.step G (s k)) (k : ℕ) (v : V) :
    (s (k + 1) v : ℤ)
      = (s k v : ℤ) - (G.degree v : ℤ) * OMA.X G (s k) v + OMA.nb G (OMA.X G (s k)) v := by
  rw [hs k]; exact OMA.step_cast G (s k) v

theorem OMA.hN {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : ℕ → V → ℕ) (hs : ∀ k, s (k + 1) = OMA.S_arxiv_2408_10508.step G (s k)) (k : ℕ) :
    ∑ v, (s k v : ℤ) = ∑ v, (s 0 v : ℤ) := by
  induction k with
  | zero => rfl
  | succ n ih =>
    rw [← ih]
    have h := OMA.step_sum G (s n)
    rw [← hs n] at h
    exact_mod_cast h

theorem OMA.u_succ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : ℕ → V → ℕ) (k : ℕ) (v : V) :
    OMA.u G s (k + 1) v = OMA.u G s k v + OMA.X G (s k) v := by
  unfold OMA.u; rw [Finset.sum_range_succ]

theorem OMA.nb_u_succ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : ℕ → V → ℕ) (k : ℕ) (v : V) :
    OMA.nb G (OMA.u G s (k + 1)) v = OMA.nb G (OMA.u G s k) v + OMA.nb G (OMA.X G (s k)) v := by
  have h : OMA.u G s (k + 1) = fun w => OMA.u G s k w + OMA.X G (s k) w :=
    funext fun w => OMA.u_succ G s k w
  rw [h, OMA.nb_add]

theorem OMA.hLU {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : ℕ → V → ℕ) (hs : ∀ k, s (k + 1) = OMA.S_arxiv_2408_10508.step G (s k)) (k : ℕ) (v : V) :
    (s k v : ℤ)
      = (s 0 v : ℤ) - (G.degree v : ℤ) * OMA.u G s k v + OMA.nb G (OMA.u G s k) v := by
  induction k with
  | zero => simp [OMA.u, OMA.nb]
  | succ n ih =>
    have h1 := OMA.hR G s hs n v
    rw [OMA.nb_u_succ, OMA.u_succ]
    linear_combination h1 + ih

theorem OMA.hPsi {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : ℕ → V → ℕ) (hs : ∀ k, s (k + 1) = OMA.S_arxiv_2408_10508.step G (s k)) (k : ℕ) :
    ∑ v, OMA.u G s (k + 1) v * ((s 0 v : ℤ) + (s (k + 1) v : ℤ))
      = ∑ v, OMA.u G s k v * ((s 0 v : ℤ) + (s k v : ℤ))
        + ∑ v, OMA.X G (s k) v * ((s k v : ℤ) + (s (k + 1) v : ℤ)) := by
  have hpt : ∀ v, OMA.u G s (k + 1) v * ((s 0 v : ℤ) + (s (k + 1) v : ℤ))
      = OMA.u G s k v * ((s 0 v : ℤ) + (s k v : ℤ))
        + OMA.X G (s k) v * ((s k v : ℤ) + (s (k + 1) v : ℤ))
        + (OMA.u G s k v * OMA.nb G (OMA.X G (s k)) v
            - OMA.X G (s k) v * OMA.nb G (OMA.u G s k) v) := by
    intro v
    have h1 := OMA.hR G s hs k v
    have h2 := OMA.hLU G s hs k v
    rw [OMA.u_succ]
    linear_combination (OMA.u G s k v) * h1 - (OMA.X G (s k) v) * h2
  have hsym := OMA.nb_symm G (OMA.u G s k) (OMA.X G (s k))
  rw [Finset.sum_congr rfl (fun v _ => hpt v), Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, hsym]
  ring

theorem OMA.hTel {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : ℕ → V → ℕ) (hs : ∀ k, s (k + 1) = OMA.S_arxiv_2408_10508.step G (s k)) (n : ℕ) :
    ∑ v, OMA.u G s n v * ((s 0 v : ℤ) + (s n v : ℤ))
      = ∑ k ∈ Finset.range n, ∑ v, OMA.X G (s k) v * ((s k v : ℤ) + (s (k + 1) v : ℤ)) := by
  induction n with
  | zero => simp [OMA.u]
  | succ m ih => rw [Finset.sum_range_succ, ← ih, OMA.hPsi G s hs m]

theorem OMA.harmonic_const {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hc : G.Connected) (f : V → ℤ)
    (hf : ∀ v, (G.degree v : ℤ) * f v = OMA.nb G f v) : ∃ m : ℤ, ∀ v, f v = m := by
  obtain ⟨v0⟩ := hc.nonempty
  obtain ⟨vm, -, hmax⟩ := Finset.exists_max_image Finset.univ f ⟨v0, Finset.mem_univ _⟩
  have stepadj : ∀ a b, G.Adj a b → f a = f vm → f b = f vm := by
    intro a b hab ha
    have h1 : (G.degree a : ℤ) * f a = ∑ w, (if G.Adj a w then f w else 0) := hf a
    have h2 : ∑ w, (if G.Adj a w then (1 : ℤ) else 0) = (G.degree a : ℤ) := OMA.nb_one G a
    have h0 : ∑ w, (if G.Adj a w then (f vm - f w) else 0) = 0 := by
      have e : ∑ w, (if G.Adj a w then (f vm - f w) else 0)
          = f vm * ∑ w, (if G.Adj a w then (1 : ℤ) else 0)
            - ∑ w, (if G.Adj a w then f w else 0) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun w _ => ?_
        split_ifs <;> ring
      rw [e, h2, ← h1, ha]; ring
    have hnn : ∀ w ∈ Finset.univ, 0 ≤ (if G.Adj a w then (f vm - f w) else 0) := by
      intro w _
      split_ifs
      · have := hmax w (Finset.mem_univ _); linarith
      · exact le_rfl
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp h0 b (Finset.mem_univ _)
    rw [if_pos hab] at h3
    linarith
  have key : ∀ a b, G.Reachable a b → f a = f vm → f b = f vm := by
    intro a b hab
    obtain ⟨p⟩ := hab
    induction p with
    | nil => exact id
    | cons hadj _ ih => exact fun h => ih (stepadj _ _ hadj h)
  exact ⟨f vm, fun v => key vm v (hc.preconnected vm v) rfl⟩

theorem OMA.sumlem (q g a c : ℕ → ℤ) (n κ : ℤ)
    (h : ∀ k, q k = (g (k + 1) - g k) + 2 * a k + 2 * c k - n - κ) (T : ℕ) :
    ∑ k ∈ Finset.range T, q k
      = (g T - g 0) + 2 * ∑ k ∈ Finset.range T, a k + 2 * ∑ k ∈ Finset.range T, c k
        - T * n - T * κ := by
  induction T with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih, h t]
    push_cast
    ring

theorem OMA.sumlem2 (q g a : ℕ → ℤ) (n : ℤ)
    (h : ∀ k, q k = (g (k + 1) - g k) + 2 * a k - n) (T : ℕ) :
    ∑ k ∈ Finset.range T, q k
      = (g T - g 0) + 2 * ∑ k ∈ Finset.range T, a k - T * n := by
  induction T with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, h t]
    push_cast
    ring

theorem OMA.pt {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (τ τ' : V → ℕ)
    (v : V) :
    (OMA.X G τ' v + OMA.X G τ v - 1)
        ≤ (OMA.X G τ' v + OMA.X G τ v - 1) * (2 * (τ' v : ℤ) - 2 * (G.degree v : ℤ) + 1)
    ∧ -(OMA.X G τ' v + OMA.X G τ v - 1)
        ≤ (OMA.X G τ' v + OMA.X G τ v - 1) * (2 * (τ' v : ℤ) - 2 * (G.degree v : ℤ) + 1)
    ∧ ((OMA.X G τ' v + OMA.X G τ v - 1) * (2 * (τ' v : ℤ) - 2 * (G.degree v : ℤ) + 1) ≤ 0
        → OMA.X G τ' v + OMA.X G τ v - 1 = 0) := by
  unfold OMA.X
  by_cases h1 : G.degree v ≤ τ' v <;> by_cases h2 : G.degree v ≤ τ v
  · rw [if_pos h1, if_pos h2]
    have h : (G.degree v : ℤ) ≤ τ' v := by exact_mod_cast h1
    refine ⟨by nlinarith, by nlinarith, fun h' => by nlinarith⟩
  · rw [if_pos h1, if_neg h2]
    refine ⟨by norm_num, by norm_num, fun _ => by norm_num⟩
  · rw [if_neg h1, if_pos h2]
    refine ⟨by norm_num, by norm_num, fun _ => by norm_num⟩
  · rw [if_neg h1, if_neg h2]
    have h : (τ' v : ℤ) + 1 ≤ G.degree v := by exact_mod_cast (Nat.lt_of_not_le h1)
    refine ⟨by nlinarith, by nlinarith, fun h' => by nlinarith⟩

def OMA.gk {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (s : ℕ → V → ℕ)
    (k : ℕ) : ℤ :=
  ∑ v, OMA.X G (s k) v * (2 * (s k v : ℤ) + (1 - 2 * (G.degree v : ℤ)))

def OMA.Ak {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (s : ℕ → V → ℕ)
    (k : ℕ) : ℤ :=
  ∑ v, OMA.X G (s k) v * ((s k v : ℤ) + (s (k + 1) v : ℤ))

def OMA.Ck {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (s : ℕ → V → ℕ)
    (k : ℕ) : ℤ :=
  ∑ v, OMA.X G (s k) v * (1 - 2 * (G.degree v : ℤ))

def OMA.Qk {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (s : ℕ → V → ℕ)
    (k : ℕ) : ℤ :=
  ∑ v, (OMA.X G (s (k + 1)) v + OMA.X G (s k) v - 1)
    * (2 * (s (k + 1) v : ℤ) - 2 * (G.degree v : ℤ) + 1)

def OMA.Yk {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (s : ℕ → V → ℕ)
    (k : ℕ) : ℤ :=
  ∑ v, (OMA.X G (s (k + 1)) v + OMA.X G (s k) v - 1)

def OMA.cnt {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (s : ℕ → V → ℕ)
    (k : ℕ) : ℤ :=
  ∑ v, OMA.X G (s k) v

theorem OMA.hq {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : ℕ → V → ℕ) (hs : ∀ k, s (k + 1) = OMA.S_arxiv_2408_10508.step G (s k)) (k : ℕ) :
    OMA.Qk G s k = (OMA.gk G s (k + 1) - OMA.gk G s k) + 2 * OMA.Ak G s k + 2 * OMA.Ck G s k
      - 2 * ∑ v, (s 0 v : ℤ) - ∑ v, (1 - 2 * (G.degree v : ℤ)) := by
  rw [← OMA.hN G s hs (k + 1)]
  unfold OMA.Qk OMA.gk OMA.Ak OMA.Ck
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  ring

theorem OMA.hy {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (s : ℕ → V → ℕ)
    (k : ℕ) :
    OMA.Yk G s k = (OMA.cnt G s (k + 1) - OMA.cnt G s k) + 2 * OMA.cnt G s k
      - (Fintype.card V : ℤ) := by
  have h1 : ∑ _v : V, (1 : ℤ) = (Fintype.card V : ℤ) := by simp
  unfold OMA.Yk OMA.cnt
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, h1]
  ring

theorem OMA.periodic {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hc : G.Connected) (s : ℕ → V → ℕ)
    (hs : ∀ k, s (k + 1) = OMA.S_arxiv_2408_10508.step G (s k))
    (T : ℕ) (hT : 0 < T) (hper : s T = s 0)
    (h1 : 2 * G.edgeFinset.card - Fintype.card V < ∑ v, s 0 v)
    (h2 : ∑ v, s 0 v < 2 * G.edgeFinset.card) :
    s 2 = s 0 ∧ s 1 ≠ s 0 := by
  have hw : ∀ v, (G.degree v : ℤ) * OMA.u G s T v = OMA.nb G (OMA.u G s T) v := by
    intro v
    have h := OMA.hLU G s hs T v
    rw [hper] at h
    linarith
  obtain ⟨m, hm⟩ := OMA.harmonic_const G hc (OMA.u G s T) hw
  have hm' : ∀ v, ∑ k ∈ Finset.range T, OMA.X G (s k) v = m := hm
  have hA : ∑ k ∈ Finset.range T, OMA.Ak G s k = 2 * m * ∑ v, (s 0 v : ℤ) := by
    have h := OMA.hTel G s hs T
    rw [hper] at h
    unfold OMA.Ak
    rw [← h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [hm v]; ring
  have hC : ∑ k ∈ Finset.range T, OMA.Ck G s k = m * ∑ v, (1 - 2 * (G.degree v : ℤ)) := by
    unfold OMA.Ck
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Finset.sum_mul, hm' v]
  have hcnt : ∑ k ∈ Finset.range T, OMA.cnt G s k = m * (Fintype.card V : ℤ) := by
    unfold OMA.cnt
    rw [Finset.sum_comm, Finset.sum_congr rfl (fun v _ => hm' v), Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_comm]
  have hg : OMA.gk G s T = OMA.gk G s 0 := by unfold OMA.gk; rw [hper]
  have hcT : OMA.cnt G s T = OMA.cnt G s 0 := by unfold OMA.cnt; rw [hper]
  have hdeg : ∑ v, (G.degree v : ℤ) = 2 * (G.edgeFinset.card : ℤ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  have hK : ∑ v, (1 - 2 * (G.degree v : ℤ))
      = (Fintype.card V : ℤ) - 2 * (2 * (G.edgeFinset.card : ℤ)) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hdeg]
    simp
  have hNc : ∑ v, (s 0 v : ℤ) = ((∑ v, s 0 v : ℕ) : ℤ) := by rw [Nat.cast_sum]
  have h1z : 2 * (G.edgeFinset.card : ℤ) - (Fintype.card V : ℤ) < ((∑ v, s 0 v : ℕ) : ℤ) := by
    omega
  have h2z : ((∑ v, s 0 v : ℕ) : ℤ) < 2 * (G.edgeFinset.card : ℤ) := by omega
  have hTot := OMA.sumlem (OMA.Qk G s) (OMA.gk G s) (OMA.Ak G s) (OMA.Ck G s) _ _
    (OMA.hq G s hs) T
  have hYs := OMA.sumlem2 (OMA.Yk G s) (OMA.cnt G s) (OMA.cnt G s) _ (OMA.hy G s) T
  rw [hg, hA, hC, hNc, hK] at hTot
  rw [hcT, hcnt] at hYs
  have hle1 : ∑ k ∈ Finset.range T, OMA.Yk G s k ≤ ∑ k ∈ Finset.range T, OMA.Qk G s k := by
    refine Finset.sum_le_sum fun k _ => ?_
    unfold OMA.Yk OMA.Qk
    exact Finset.sum_le_sum fun v _ => (OMA.pt G (s k) (s (k + 1)) v).1
  have hle2 : -∑ k ∈ Finset.range T, OMA.Yk G s k ≤ ∑ k ∈ Finset.range T, OMA.Qk G s k := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    unfold OMA.Yk OMA.Qk
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun v _ => (OMA.pt G (s k) (s (k + 1)) v).2.1
  have hA0 : 2 * m - (T : ℤ) = 0 := by
    rcases lt_trichotomy (2 * m - (T : ℤ)) 0 with h | h | h
    · exfalso
      have hp := mul_pos (neg_pos.mpr h) (sub_pos.mpr h1z)
      nlinarith
    · exact h
    · exfalso
      have hp := mul_pos h (sub_pos.mpr h2z)
      nlinarith
  have hQ0 : ∑ k ∈ Finset.range T, OMA.Qk G s k = 0 := by
    have e : ∑ k ∈ Finset.range T, OMA.Qk G s k
        = (2 * m - (T : ℤ)) * (2 * ((∑ v, s 0 v : ℕ) : ℤ)
            + ((Fintype.card V : ℤ) - 2 * (2 * (G.edgeFinset.card : ℤ)))) := by
      rw [hTot]; ring
    rw [e, hA0, zero_mul]
  have hQnn : ∀ k ∈ Finset.range T, 0 ≤ OMA.Qk G s k := by
    intro k _
    unfold OMA.Qk
    refine Finset.sum_nonneg fun v _ => ?_
    have h := OMA.pt G (s k) (s (k + 1)) v
    linarith [h.1, h.2.1]
  have hQ00 := (Finset.sum_eq_zero_iff_of_nonneg hQnn).mp hQ0 0 (Finset.mem_range.mpr hT)
  have hy : ∀ v, OMA.X G (s 1) v + OMA.X G (s 0) v - 1 = 0 := by
    intro v
    unfold OMA.Qk at hQ00
    have hnn : ∀ w ∈ Finset.univ, 0 ≤ (OMA.X G (s (0 + 1)) w + OMA.X G (s 0) w - 1)
        * (2 * (s (0 + 1) w : ℤ) - 2 * (G.degree w : ℤ) + 1) := by
      intro w _
      have h := OMA.pt G (s 0) (s (0 + 1)) w
      linarith [h.1, h.2.1]
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hQ00 v (Finset.mem_univ _)
    exact (OMA.pt G (s 0) (s (0 + 1)) v).2.2 (le_of_eq h3)
  constructor
  · funext v
    have e1 : (s 2 v : ℤ) = (s 1 v : ℤ) - (G.degree v : ℤ) * OMA.X G (s 1) v
        + OMA.nb G (OMA.X G (s 1)) v := OMA.hR G s hs 1 v
    have e0 : (s 1 v : ℤ) = (s 0 v : ℤ) - (G.degree v : ℤ) * OMA.X G (s 0) v
        + OMA.nb G (OMA.X G (s 0)) v := OMA.hR G s hs 0 v
    have enb : OMA.nb G (OMA.X G (s 0)) v + OMA.nb G (OMA.X G (s 1)) v = (G.degree v : ℤ) := by
      rw [← OMA.nb_add, ← OMA.nb_one G v]
      congr 1
      funext w
      have := hy w
      linarith
    have e2 : (s 2 v : ℤ) = (s 0 v : ℤ) := by
      linear_combination e1 + e0 + enb - (G.degree v : ℤ) * hy v
    exact_mod_cast e2
  · intro h
    obtain ⟨v0⟩ := hc.nonempty
    have h3 := hy v0
    rw [h] at h3
    omega

theorem OMA.solution : type_of% @OMA.S_arxiv_2408_10508.main := by
  intro V _ _ G _ hconn σ h1 h2
  have hsum : ∀ k, ∑ v, (OMA.S_arxiv_2408_10508.step G)^[k] σ v = ∑ v, σ v := by
    intro k
    induction k with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', OMA.step_sum, ih]
  have hfin : (Set.univ.pi fun _ : V => Set.Iic (∑ v, σ v)).Finite :=
    Set.Finite.pi fun _ => Set.finite_Iic _
  have hmem : ∀ k, (OMA.S_arxiv_2408_10508.step G)^[k] σ
      ∈ (Set.univ.pi fun _ : V => Set.Iic (∑ v, σ v)) := by
    intro k
    rw [Set.mem_univ_pi]
    intro v
    rw [Set.mem_Iic, ← hsum k]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
  obtain ⟨a, b, hab, heq⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem
    (f := fun k => (OMA.S_arxiv_2408_10508.step G)^[k] σ) hmem hfin
  have hper : (OMA.S_arxiv_2408_10508.step G)^[b - a] ((OMA.S_arxiv_2408_10508.step G)^[a] σ)
      = (OMA.S_arxiv_2408_10508.step G)^[a] σ := by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hab.le]
    exact heq.symm
  have h1' : 2 * G.edgeFinset.card - Fintype.card V
      < ∑ v, (OMA.S_arxiv_2408_10508.step G)^[a] σ v := by rw [hsum a]; exact h1
  have h2' : ∑ v, (OMA.S_arxiv_2408_10508.step G)^[a] σ v < 2 * G.edgeFinset.card := by
    rw [hsum a]; exact h2
  have key := OMA.periodic G hconn
    (fun k => (OMA.S_arxiv_2408_10508.step G)^[k] ((OMA.S_arxiv_2408_10508.step G)^[a] σ))
    (fun k => Function.iterate_succ_apply' _ _ _) (b - a) (Nat.sub_pos_of_lt hab) hper h1' h2'
  refine ⟨a, ?_, ?_⟩
  · rw [add_comm a 2, Function.iterate_add_apply]; exact key.1
  · rw [add_comm a 1, Function.iterate_add_apply]; exact key.2
