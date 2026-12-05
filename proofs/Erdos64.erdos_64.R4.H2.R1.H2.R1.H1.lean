import OMAReductions.R_Erdos64_erdos_64_R4_H2_R1_H2_R1

/-
Original proof for the pentagon branch.
The list-to-cycle constructors are adapted from the already merged main file
reductions/Erdos64.erdos_64.R4.lean, theorem cycle_of_ring, Apache-2.0.
Source snapshot: eba74e19d7fcf238501c202d304e3f7bc3ea3435.
Source Git blob: b95f27cb00fe32aad7e3e1dc6079854615a4ed93.
All other arguments were developed for this task.
-/

namespace PentagonForcing

open SimpleGraph

structure Data (V : Type) (G : SimpleGraph V) (q : ℕ) where
  c : Fin q → (cycleGraph 5).Copy G
  c_injective : Function.Injective (fun z : Fin q × Fin 5 => c z.1 z.2)
  mate : Fin q × Fin 5 → Fin q × Fin 5
  mate_involutive : Function.Involutive mate
  mate_ring_ne : ∀ z, (mate z).1 ≠ z.1
  mate_ring_injective : ∀ r, Function.Injective (fun i : Fin 5 => (mate (r, i)).1)
  mate_adj : ∀ z, G.Adj (c z.1 z.2) (c (mate z).1 (mate z).2)

def portDistance (i j : Fin 5) : ℕ :=
  if j = i + 1 ∨ j = i + 4 then 1 else 2

structure RingCycle {V : Type} {G : SimpleGraph V} {q : ℕ}
    (D : Data V G q) (r : ℕ) [NeZero r] where
  rings : Fin r ↪ Fin q
  entry : Fin r → Fin 5
  exit : Fin r → Fin 5
  different : ∀ i, entry i ≠ exit i
  linked : ∀ i, D.mate (rings i, exit i) = (rings (i + 1), entry (i + 1))

def RingCycle.shortCount {V : Type} {G : SimpleGraph V} {q r : ℕ}
    {D : Data V G q} [NeZero r] (C : RingCycle D r) : ℕ :=
  (Finset.univ.filter (fun i => portDistance (C.entry i) (C.exit i) = 1)).card

def RingCycle.longCount {V : Type} {G : SimpleGraph V} {q r : ℕ}
    {D : Data V G q} [NeZero r] (C : RingCycle D r) : ℕ :=
  (Finset.univ.filter (fun i => portDistance (C.entry i) (C.exit i) = 2)).card

def turn (i : ℕ) : ℕ := if i % 3 = 2 then 2 else 1

end PentagonForcing

namespace PentagonForcing

theorem two_pow_mod_seven (n : ℕ) :
    2 ^ n % 7 = 1 ∨ 2 ^ n % 7 = 2 ∨ 2 ^ n % 7 = 4 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ, Nat.mul_mod]
    rcases ih with h | h | h <;> rw [h] <;> norm_num

theorem spectrum_interval (s t n : ℕ) (ht : 2 ≤ t)
    (hlo : 2 * s + 3 * t ≤ n) (hhi : n ≤ 5 * s + 4 * t) :
    ∃ j k : ℕ, j ≤ s ∧ k ≤ t ∧ 2 * s + 3 * t + 3 * j + k = n := by
  let d := n - (2 * s + 3 * t)
  by_cases hds : d / 3 ≤ s
  · refine ⟨d / 3, d % 3, hds, ?_, ?_⟩ <;> dsimp [d] at * <;> omega
  · refine ⟨s, d - 3 * s, le_rfl, ?_, ?_⟩ <;> dsimp [d] at * <;> omega

theorem spectrum_power_or_bad (s t : ℕ) (hr : 3 ≤ s + t)
    (hb₁ : 2 * t ≤ s + 4) (hb₂ : s ≤ 2 * t + 3) :
    (s = 3 ∧ t = 0) ∨ (s = 4 ∧ t = 1) ∨
      ∃ a j k : ℕ, 2 ≤ a ∧ j ≤ s ∧ k ≤ t ∧
        2 * s + 3 * t + 3 * j + k = 2 ^ a := by
  by_cases ht : 2 ≤ t
  · right
    right
    let m := 2 * s + 3 * t
    let a := Nat.log 2 (m - 1) + 1
    have hm : 6 ≤ m := by dsimp [m]; omega
    have hprev : 2 ^ Nat.log 2 (m - 1) ≤ m - 1 :=
      Nat.pow_log_le_self 2 (by omega)
    have hnext : m - 1 < 2 ^ a := Nat.lt_pow_succ_log_self (by decide) (m - 1)
    have hlo : m ≤ 2 ^ a := by omega
    have hpow : 2 ^ a = 2 * 2 ^ Nat.log 2 (m - 1) := by
      dsimp [a]
      rw [pow_succ, Nat.mul_comm]
    have ha : 2 ≤ a := by
      by_contra h
      have : a = 0 ∨ a = 1 := by omega
      rcases this with h | h <;> rw [h] at hlo <;> norm_num at hlo <;> omega
    have hhi : 2 ^ a ≤ 5 * s + 4 * t := by
      by_contra hn
      have he : 2 ^ Nat.log 2 (m - 1) = m - 1 := by dsimp [m] at *; omega
      have hmod := two_pow_mod_seven (Nat.log 2 (m - 1))
      rw [he] at hmod
      dsimp [m] at *
      omega
    obtain ⟨j, k, hj, hk, he⟩ := spectrum_interval s t (2 ^ a) ht hlo hhi
    exact ⟨a, j, k, ha, hj, hk, he⟩
  · have ht' : t = 0 ∨ t = 1 := by omega
    rcases ht' with rfl | rfl
    · left
      omega
    · have hs : s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 := by omega
      rcases hs with rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inr ⟨3, 0, 1, by norm_num⟩)
      · exact Or.inr (Or.inr ⟨4, 2, 1, by norm_num⟩)
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inr ⟨4, 1, 0, by norm_num⟩)

theorem spectrum_four (s t : ℕ) (h : s + t = 4) :
    ∃ a j k : ℕ, 2 ≤ a ∧ j ≤ s ∧ k ≤ t ∧
      2 * s + 3 * t + 3 * j + k = 2 ^ a := by
  have hs : s ≤ 4 := by omega
  interval_cases s
  · have : t = 4 := by omega
    subst t
    exact ⟨4, 0, 4, by norm_num⟩
  · have : t = 3 := by omega
    subst t
    exact ⟨4, 1, 2, by norm_num⟩
  · have : t = 2 := by omega
    subst t
    exact ⟨4, 2, 0, by norm_num⟩
  · have : t = 1 := by omega
    subst t
    exact ⟨4, 2, 1, by norm_num⟩
  · have : t = 0 := by omega
    subst t
    exact ⟨3, 0, 0, by norm_num⟩

theorem turn_count (j n : ℕ) :
    (∑ i ∈ Finset.range n, if turn (j + i) = 2 then 1 else 0) =
      (j + n) / 3 - j / 3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [turn]
    split_ifs <;> omega

theorem RingCycle.count_sum {V : Type} {G : SimpleGraph V} {q r : ℕ}
    {D : Data V G q} [NeZero r] (C : RingCycle D r) :
    C.shortCount + C.longCount = r := by
  classical
  unfold RingCycle.shortCount RingCycle.longCount
  rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
  calc
    _ = ∑ _i : Fin r, (1 : ℕ) := by
      apply Finset.sum_congr rfl
      intro i hi
      unfold portDistance
      split_ifs <;> norm_num at *
    _ = r := by simp

theorem RingCycle.balance_of_turns {V : Type} {G : SimpleGraph V} {q r : ℕ}
    {D : Data V G q} [NeZero r] (C : RingCycle D r) (j : ℕ)
    (h : ∀ i : Fin r, i ≠ 0 →
      portDistance (C.entry i) (C.exit i) = turn (j + i.val)) :
    2 * C.longCount ≤ C.shortCount + 4 ∧
      C.shortCount ≤ 2 * C.longCount + 3 := by
  classical
  have hs := C.count_sum
  cases r with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
    let e := if portDistance (C.entry 0) (C.exit 0) = 2 then 1 else 0
    have he : e ≤ 1 := by dsimp [e]; split_ifs <;> omega
    have hc : C.longCount = e + ((j + 1 + n) / 3 - (j + 1) / 3) := by
      unfold RingCycle.longCount
      rw [Finset.card_filter, Fin.sum_univ_succ]
      change e + (∑ i : Fin n,
        if portDistance (C.entry i.succ) (C.exit i.succ) = 2 then 1 else 0) = _
      congr 1
      calc
        _ = ∑ i : Fin n, if turn (j + 1 + i.val) = 2 then 1 else 0 := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [h i.succ (Fin.succ_ne_zero i)]
          have heq : j + i.succ.val = j + 1 + i.val := by simp; omega
          rw [heq]
        _ = ∑ i ∈ Finset.range n, if turn (j + 1 + i) = 2 then 1 else 0 :=
          Fin.sum_univ_eq_sum_range
            (fun i : ℕ => if turn (j + 1 + i) = 2 then (1 : ℕ) else 0) n
        _ = _ := turn_count (j + 1) n
    omega

end PentagonForcing

namespace PentagonForcing

open SimpleGraph

structure Chain {V : Type} {G : SimpleGraph V} {q : ℕ}
    (D : Data V G q) (n : ℕ) where
  p : ℕ → Fin q × Fin 5
  e : ℕ → Fin 5
  rings_injective : ∀ i, i ≤ n → ∀ j, j ≤ n → (p i).1 = (p j).1 → i = j
  linked : ∀ i, i < n → D.mate ((p i).1, e i) = p (i + 1)
  different : ∀ i, i < n → (p i).2 ≠ e i
  turns : ∀ i, i < n → portDistance (p i).2 (e i) = turn i

theorem Chain.order_bound {V : Type} {G : SimpleGraph V} {q n : ℕ}
    {D : Data V G q} (P : Chain D n) : n + 1 ≤ q := by
  let f : Fin (n + 1) → Fin q := fun i => (P.p i).1
  have hf : Function.Injective f := by
    intro i j h
    apply Fin.ext
    exact P.rings_injective i (by omega) j (by omega) h
  have h := Fintype.card_le_of_injective f hf
  simpa only [Fintype.card_fin] using h

def Chain.extend {V : Type} {G : SimpleGraph V} {q n : ℕ}
    {D : Data V G q} (P : Chain D n) (out : Fin 5)
    (hd : (P.p n).2 ≠ out)
    (ht : portDistance (P.p n).2 out = turn n)
    (hf : ∀ i, i ≤ n → (D.mate ((P.p n).1, out)).1 ≠ (P.p i).1) :
    Chain D (n + 1) where
  p i := if i = n + 1 then D.mate ((P.p n).1, out) else P.p i
  e i := if i = n then out else P.e i
  rings_injective := by
    intro i hi j hj heq
    by_cases hin : i = n + 1
    · subst i
      by_cases hjn : j = n + 1
      · exact hjn.symm
      · simp only [if_neg hjn] at heq
        exact (hf j (by omega) heq).elim
    · by_cases hjn : j = n + 1
      · subst j
        simp only [if_neg hin] at heq
        exact (hf i (by omega) heq.symm).elim
      · simp only [if_neg hin, if_neg hjn] at heq
        exact P.rings_injective i (by omega) j (by omega) heq
  linked := by
    intro i hi
    by_cases hin : i = n
    · subst i
      simp
    · have hin' : i < n := by omega
      simp only [if_neg hin, if_neg (show i ≠ n + 1 by omega),
        if_neg (show i + 1 ≠ n + 1 by omega)]
      exact P.linked i hin'
  different := by
    intro i hi
    by_cases hin : i = n
    · subst i
      simpa [show n ≠ n + 1 by omega] using hd
    · simp only [if_neg hin, if_neg (show i ≠ n + 1 by omega)]
      exact P.different i (by omega)
  turns := by
    intro i hi
    by_cases hin : i = n
    · subst i
      simpa [show n ≠ n + 1 by omega] using ht
    · simp only [if_neg hin, if_neg (show i ≠ n + 1 by omega)]
      exact P.turns i (by omega)

theorem maximal_chain {V : Type} {G : SimpleGraph V} {q : ℕ}
    (D : Data V G q) (hq : 0 < q) :
    ∃ n, ∃ P : Chain D n, ∀ out : Fin 5,
      (P.p n).2 ≠ out → portDistance (P.p n).2 out = turn n →
      ∃ j, j ≤ n ∧ (D.mate ((P.p n).1, out)).1 = (P.p j).1 := by
  classical
  have hzero : Nonempty (Chain D 0) := by
    refine ⟨{ p := fun _ => (⟨0, hq⟩, 0)
              e := fun _ => 0
              rings_injective := ?_
              linked := ?_
              different := ?_
              turns := ?_ }⟩
    · intro i hi j hj _
      omega
    · intro i hi
      omega
    · intro i hi
      omega
    · intro i hi
      omega
  let n := Nat.findGreatest (fun n => Nonempty (Chain D n)) q
  have hn : Nonempty (Chain D n) := by
    exact Nat.findGreatest_spec (P := fun k => Nonempty (Chain D k)) (Nat.zero_le q) hzero
  obtain ⟨P⟩ := hn
  refine ⟨n, P, ?_⟩
  intro out hd ht
  by_contra h
  have hf : ∀ i, i ≤ n → (D.mate ((P.p n).1, out)).1 ≠ (P.p i).1 := by
    intro i hi he
    exact h ⟨i, hi, he⟩
  let P' := P.extend out hd ht hf
  have hb := P'.order_bound
  have hg : n + 1 ≤ n := Nat.le_findGreatest (by omega) (show Nonempty (Chain D (n + 1)) from ⟨P'⟩)
  omega

theorem two_departures (a : Fin 5) (n : ℕ) :
    ∃ b c : Fin 5, b ≠ c ∧ a ≠ b ∧ a ≠ c ∧
      portDistance a b = turn n ∧ portDistance a c = turn n := by
  unfold turn
  by_cases h : n % 3 = 2
  · simp only [if_pos h]
    refine ⟨a + 2, a + 3, ?_⟩
    have hf : ∀ a : Fin 5, a + 2 ≠ a + 3 ∧ a ≠ a + 2 ∧ a ≠ a + 3 ∧
        portDistance a (a + 2) = 2 ∧ portDistance a (a + 3) = 2 := by decide
    exact hf a
  · simp only [if_neg h]
    refine ⟨a + 1, a + 4, ?_⟩
    have hf : ∀ a : Fin 5, a + 1 ≠ a + 4 ∧ a ≠ a + 1 ∧ a ≠ a + 4 ∧
        portDistance a (a + 1) = 1 ∧ portDistance a (a + 4) = 1 := by decide
    exact hf a

end PentagonForcing

namespace PentagonForcing

open SimpleGraph

theorem Chain.return_gap {V : Type} {G : SimpleGraph V} {q n : ℕ}
    {D : Data V G q} (P : Chain D n) (out : Fin 5)
    (hd : (P.p n).2 ≠ out) {j : ℕ} (hj : j ≤ n)
    (hr : (D.mate ((P.p n).1, out)).1 = (P.p j).1) : j + 2 ≤ n := by
  have hne : j ≠ n := by
    intro h
    subst j
    exact D.mate_ring_ne _ hr
  have hn : j < n := by omega
  have hnot : j + 1 ≠ n := by
    intro h
    have hlink := P.linked j hn
    rw [h] at hlink
    have hinv : D.mate (P.p n) = ((P.p j).1, P.e j) := by
      rw [← hlink]
      exact D.mate_involutive _
    have he : (D.mate ((P.p n).1, out)).1 =
        (D.mate ((P.p n).1, (P.p n).2)).1 := by
      simpa only [Prod.eta, hinv] using hr
    have ho := D.mate_ring_injective (P.p n).1 he
    exact hd ho.symm
  omega

private theorem fin_next_val {r : ℕ} [NeZero r] (i : Fin r)
    (h : i.val + 1 < r) : (i + 1).val = i.val + 1 := by
  exact Fin.val_add_one_of_lt' h

private theorem fin_next_zero {r : ℕ} [NeZero r] (i : Fin r)
    (h : i.val + 1 = r) : i + 1 = 0 := by
  apply Fin.ext
  simp only [Fin.val_zero, Fin.val_add]
  rw [Fin.val_one']
  have hr : 0 < r := NeZero.pos r
  by_cases hr1 : r = 1
  · subst r
    simp
  · have h1 : 1 % r = 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1, h, Nat.mod_self]

private theorem fin_next_nonzero {r : ℕ} [NeZero r] (i : Fin r)
    (h : i.val + 1 < r) : i + 1 ≠ 0 := by
  intro he
  have hv := congrArg Fin.val he
  rw [fin_next_val i h] at hv
  simp only [Fin.val_zero] at hv
  omega

def Chain.returnCycle {V : Type} {G : SimpleGraph V} {q n : ℕ}
    {D : Data V G q} (P : Chain D n) (out : Fin 5)
    (hd : (P.p n).2 ≠ out) (j : ℕ) (hj : j + 2 ≤ n)
    (hr : (D.mate ((P.p n).1, out)).1 = (P.p j).1) :
    RingCycle D (n - j + 1) where
  rings :=
    { toFun := fun i => (P.p (j + i.val)).1
      inj' := by
        intro i l he
        apply Fin.ext
        have h := P.rings_injective (j + i.val) (by omega)
          (j + l.val) (by omega) he
        omega }
  entry i := if i = 0 then (D.mate ((P.p n).1, out)).2 else (P.p (j + i.val)).2
  exit i := if i.val + 1 = n - j + 1 then out else P.e (j + i.val)
  different := by
    intro i
    by_cases hi : i = 0
    · subst i
      change (D.mate ((P.p n).1, out)).2 ≠
        (if 0 + 1 = n - j + 1 then out else P.e j)
      rw [if_neg (by omega)]
      intro he
      have hy : D.mate ((P.p n).1, out) = ((P.p j).1, P.e j) := by
        exact Prod.ext hr he
      have hlink := P.linked j (by omega)
      have hinv := D.mate_involutive ((P.p n).1, out)
      rw [hy, hlink] at hinv
      have heq : n = j + 1 := P.rings_injective n (by omega) (j + 1) (by omega)
        (congrArg Prod.fst hinv).symm
      omega
    · simp only [if_neg hi]
      by_cases hl : i.val + 1 = n - j + 1
      · rw [if_pos hl]
        have hiv : j + i.val = n := by omega
        simpa only [hiv] using hd
      · rw [if_neg hl]
        exact P.different (j + i.val) (by omega)
  linked := by
    intro i
    change D.mate ((P.p (j + i.val)).1,
      if i.val + 1 = n - j + 1 then out else P.e (j + i.val)) =
      ((P.p (j + (i + 1).val)).1,
        if i + 1 = 0 then (D.mate ((P.p n).1, out)).2 else (P.p (j + (i + 1).val)).2)
    by_cases hl : i.val + 1 = n - j + 1
    · have hnxt : i + 1 = 0 := fin_next_zero i hl
      simp only [if_pos hl, hnxt, Fin.val_zero, Nat.add_zero, ite_true]
      have hiv : j + i.val = n := by omega
      rw [hiv]
      exact Prod.ext hr rfl
    · have hil : i.val + 1 < n - j + 1 := by omega
      have hnxt : i + 1 ≠ 0 := fin_next_nonzero i hil
      have hiv := fin_next_val i hil
      simp only [if_neg hl, if_neg hnxt, hiv]
      simpa only [Nat.add_assoc] using P.linked (j + i.val) (by omega)

theorem Chain.returnCycle_turns {V : Type} {G : SimpleGraph V} {q n : ℕ}
    {D : Data V G q} (P : Chain D n) (out : Fin 5)
    (hd : (P.p n).2 ≠ out) (ht : portDistance (P.p n).2 out = turn n)
    (j : ℕ) (hj : j + 2 ≤ n)
    (hr : (D.mate ((P.p n).1, out)).1 = (P.p j).1) :
    ∀ i : Fin (n - j + 1), i ≠ 0 →
      portDistance ((P.returnCycle out hd j hj hr).entry i)
        ((P.returnCycle out hd j hj hr).exit i) = turn (j + i.val) := by
  intro i hi
  change portDistance (if i = 0 then _ else _) (if i.val + 1 = n - j + 1 then _ else _) = _
  rw [if_neg hi]
  by_cases hl : i.val + 1 = n - j + 1
  · rw [if_pos hl]
    have hiv : j + i.val = n := by omega
    simpa only [hiv] using ht
  · rw [if_neg hl]
    exact P.turns (j + i.val) (by omega)


def Chain.returnSquare {V : Type} {G : SimpleGraph V} {q n : ℕ}
    {D : Data V G q} (P : Chain D n) (hn : 4 ≤ n) (b c : Fin 5) (hbc : b ≠ c)
    (hb : (D.mate ((P.p n).1, b)).1 = (P.p (n - 2)).1)
    (hc : (D.mate ((P.p n).1, c)).1 = (P.p (n - 4)).1) : RingCycle D 4 := by
  let yb := D.mate ((P.p n).1, b)
  let yc := D.mate ((P.p n).1, c)
  have link2 : D.mate (P.p (n - 2)) = ((P.p (n - 3)).1, P.e (n - 3)) := by
    have h := P.linked (n - 3) (by omega)
    rw [show n - 3 + 1 = n - 2 by omega] at h
    rw [← h]
    exact D.mate_involutive _
  have link3 : D.mate (P.p (n - 3)) = ((P.p (n - 4)).1, P.e (n - 4)) := by
    have h := P.linked (n - 4) (by omega)
    rw [show n - 4 + 1 = n - 3 by omega] at h
    rw [← h]
    exact D.mate_involutive _
  have db : yb.2 ≠ (P.p (n - 2)).2 := by
    intro h
    have he : yb = P.p (n - 2) := Prod.ext hb h
    have hi := D.mate_involutive ((P.p n).1, b)
    change D.mate yb = _ at hi
    rw [he, link2] at hi
    have hi' := congrArg (fun z : Fin q × Fin 5 => z.1) hi
    have heq := P.rings_injective (n - 3) (by omega) n (by omega) hi'
    omega
  have dc : P.e (n - 4) ≠ yc.2 := by
    intro h
    have he : yc = ((P.p (n - 4)).1, P.e (n - 4)) := Prod.ext hc h.symm
    have hi := D.mate_involutive ((P.p n).1, c)
    change D.mate yc = _ at hi
    rw [he, P.linked (n - 4) (by omega)] at hi
    have hi' := congrArg (fun z : Fin q × Fin 5 => z.1) hi
    have heq := P.rings_injective (n - 4 + 1) (by omega) n (by omega) hi'
    omega
  let idx : Fin 4 → ℕ := ![n, n - 2, n - 3, n - 4]
  have hidx : ∀ i, idx i ≤ n := by
    intro i
    fin_cases i <;> simp [idx]
  have hinj : Function.Injective (fun i : Fin 4 => (P.p (idx i)).1) := by
    intro i l he
    have h := P.rings_injective (idx i) (hidx i) (idx l) (hidx l) he
    fin_cases i <;> fin_cases l <;> simp [idx] at h ⊢ <;> omega
  refine
    { rings := ⟨fun i => (P.p (idx i)).1, hinj⟩
      entry := ![c, yb.2, P.e (n - 3), P.e (n - 4)]
      exit := ![b, (P.p (n - 2)).2, (P.p (n - 3)).2, yc.2]
      different := ?_
      linked := ?_ }
  · intro i
    fin_cases i
    · simpa using hbc.symm
    · simpa using db
    · simpa using (P.different (n - 3) (by omega)).symm
    · simpa using dc
  · intro i
    fin_cases i
    · change D.mate ((P.p n).1, b) = ((P.p (n - 2)).1, yb.2)
      exact Prod.ext hb rfl
    · change D.mate ((P.p (n - 2)).1, (P.p (n - 2)).2) =
        ((P.p (n - 3)).1, P.e (n - 3))
      exact link2
    · change D.mate ((P.p (n - 3)).1, (P.p (n - 3)).2) =
        ((P.p (n - 4)).1, P.e (n - 4))
      exact link3
    · change D.mate ((P.p (n - 4)).1, yc.2) = ((P.p n).1, c)
      have he : yc = ((P.p (n - 4)).1, yc.2) := Prod.ext hc rfl
      rw [← he]
      exact D.mate_involutive _

end PentagonForcing

namespace PentagonForcing

open SimpleGraph

theorem force_from_cycle_tests {V : Type} {G : SimpleGraph V} {q : ℕ}
    (D : Data V G q) (hq : 0 < q)
    (hreturn : ∀ (r : ℕ) [NeZero r] (C : RingCycle D r), 3 ≤ r →
      (∃ j : ℕ, ∀ i : Fin r, i ≠ 0 →
        portDistance (C.entry i) (C.exit i) = turn (j + i.val)) →
      r = 3 ∨ r = 5 ∨ ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ G)
    (hsquare : ∀ _C : RingCycle D 4,
      ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ G) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ G := by
  obtain ⟨n, P, hm⟩ := maximal_chain D hq
  obtain ⟨b, c, hbc, hdb, hdc, htb, htc⟩ := two_departures (P.p n).2 n
  obtain ⟨j, hj, hb⟩ := hm b hdb htb
  obtain ⟨l, hl, hc⟩ := hm c hdc htc
  have hjn := P.return_gap b hdb hj hb
  have hln := P.return_gap c hdc hl hc
  have hjl : j ≠ l := by
    intro he
    have heq : (D.mate ((P.p n).1, b)).1 = (D.mate ((P.p n).1, c)).1 := by
      rw [hb, hc, he]
    exact hbc (D.mate_ring_injective (P.p n).1 heq)
  have hCb := hreturn (n - j + 1) (P.returnCycle b hdb j hjn hb) (by omega)
    ⟨j, P.returnCycle_turns b hdb htb j hjn hb⟩
  have hCc := hreturn (n - l + 1) (P.returnCycle c hdc l hln hc) (by omega)
    ⟨l, P.returnCycle_turns c hdc htc l hln hc⟩
  rcases hCb with hb3 | hb5 | hgoal
  · rcases hCc with hc3 | hc5 | hgoal
    · omega
    · have hn : 4 ≤ n := by omega
      have hje : j = n - 2 := by omega
      have hle : l = n - 4 := by omega
      apply hsquare (P.returnSquare hn b c hbc _ _)
      · simpa only [hje] using hb
      · simpa only [hle] using hc
    · exact hgoal
  · rcases hCc with hc3 | hc5 | hgoal
    · have hn : 4 ≤ n := by omega
      have hje : j = n - 4 := by omega
      have hle : l = n - 2 := by omega
      apply hsquare (P.returnSquare hn c b hbc.symm _ _)
      · simpa only [hle] using hc
      · simpa only [hje] using hb
    · omega
    · exact hgoal
  · exact hgoal

end PentagonForcing

namespace PentagonForcing

open SimpleGraph

theorem force_from_spectrum {V : Type} {G : SimpleGraph V} {q : ℕ}
    (D : Data V G q) (hq : 0 < q)
    (hlift : ∀ (r : ℕ) [NeZero r] (C : RingCycle D r), 3 ≤ r →
      ∀ j k : ℕ, j ≤ C.shortCount → k ≤ C.longCount →
        cycleGraph (2 * C.shortCount + 3 * C.longCount + 3 * j + k) ⊑ G) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ G := by
  apply force_from_cycle_tests D hq
  · intro r _ C hr hturns
    obtain ⟨j, hturns⟩ := hturns
    have hs := C.count_sum
    obtain ⟨hb₁, hb₂⟩ := C.balance_of_turns j hturns
    rcases spectrum_power_or_bad C.shortCount C.longCount (by omega) hb₁ hb₂ with
      hbad | hbad | hgood
    · left
      omega
    · right
      left
      omega
    · right
      right
      obtain ⟨a, u, v, ha, hu, hv, he⟩ := hgood
      refine ⟨a, ha, ?_⟩
      rw [← he]
      exact hlift r C hr u v hu hv
  · intro C
    obtain ⟨a, u, v, ha, hu, hv, he⟩ := spectrum_four C.shortCount C.longCount C.count_sum
    refine ⟨a, ha, ?_⟩
    rw [← he]
    exact hlift 4 C (by decide) u v hu hv

end PentagonForcing

namespace PentagonForcing

open SimpleGraph

def portArc (a b : Fin 5) (long : Bool) : List (Fin 5) :=
  if b = a + 1 then
    if long then [a, a + 4, a + 3, a + 2, b] else [a, b]
  else if b = a + 4 then
    if long then [a, a + 1, a + 2, a + 3, b] else [a, b]
  else if b = a + 2 then
    if long then [a, a + 4, a + 3, b] else [a, a + 1, b]
  else
    if long then [a, a + 1, a + 2, b] else [a, a + 4, b]

theorem portArc_properties :
    ∀ (a b : Fin 5) (long : Bool), a ≠ b →
      (portArc a b long).Nodup ∧
      (portArc a b long).IsChain (cycleGraph 5).Adj ∧
      (portArc a b long).head? = some a ∧
      (portArc a b long).getLast? = some b ∧
      (portArc a b long).length =
        if portDistance a b = 1 then (if long then 5 else 2)
        else (if long then 4 else 3) := by
  decide

private theorem head_flatten_nonempty {α : Type*} (L : List (List α))
    (hn : ∀ l ∈ L, l ≠ []) :
    L.flatten.head? = L.head?.bind List.head? := by
  cases L with
  | nil => simp
  | cons l L =>
    have hl : l ≠ [] := hn l (by simp)
    simp [List.flatten_cons, List.head?_append_of_ne_nil _ hl]

private theorem last_flatten_nonempty {α : Type*} (L : List (List α))
    (hn : ∀ l ∈ L, l ≠ []) :
    L.flatten.getLast? = L.getLast?.bind List.getLast? := by
  induction L with
  | nil => simp
  | cons l L ih =>
    cases L with
    | nil => simp
    | cons m L =>
      have hm : m ≠ [] := hn m (by simp)
      have htail : (m :: L).flatten ≠ [] := by
        change m ++ L.flatten ≠ []
        intro h
        exact hm (List.append_eq_nil_iff.mp h).1
      have hi := ih (fun t ht => hn t (by simp [ht]))
      rw [List.flatten_cons, List.getLast?_append_of_ne_nil _ htail,
        List.getLast?_cons_cons]
      exact hi

/- This ring constructor is adapted from the merged main reduction
   reductions/Erdos64.erdos_64.R4.lean, theorem cycle_of_ring, Apache-2.0. -/
private theorem cycle_of_ring {V : Type*} (G : SimpleGraph V) (l : List V)
    (large : 3 ≤ l.length) (distinct : l.Nodup) (path : l.IsChain G.Adj)
    (close : ∀ h : l ≠ [], G.Adj (l.getLast h) (l.head h)) : cycleGraph l.length ⊑ G := by
  let : NeZero l.length := ⟨by omega⟩
  have pos : 1 < l.length := by omega
  have next (i : Fin l.length) : G.Adj (l.get i) (l.get (i+1)) := by
    have val : (i+1 : Fin l.length).val = (i.val+1) % l.length := by
      rw [Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt pos]
    by_cases inside : i.val+1 < l.length
    · have eq : (i+1 : Fin l.length).val = i.val+1 := val.trans (Nat.mod_eq_of_lt inside)
      simpa only [List.get_eq_getElem,eq] using path.getElem i.val inside
    · have last : i.val=l.length-1 := by omega
      have start : (i+1 : Fin l.length).val = 0 := by rw [val,show i.val+1=l.length by omega,Nat.mod_self]
      have h := close (List.length_pos_iff.mp (by omega))
      simpa only [List.get_eq_getElem,last,start,List.head_eq_getElem,List.getLast_eq_getElem] using h
  refine ⟨⟨⟨l.get,?_⟩,distinct.injective_get⟩⟩
  intro i j adj
  have diff : i-j=1 ∨ j-i=1 := by
    simpa only [Fin.ext_iff,Fin.val_one',Nat.mod_eq_of_lt pos] using cycleGraph_adj'.mp adj
  rcases diff with h | h
  · have eq : i=j+1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp h
    simpa only [eq] using (next j).symm
  · have eq : j=i+1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp h
    simpa only [eq] using next i

private theorem block_cycle {V : Type} {G : SimpleGraph V} {r : ℕ} [NeZero r]
    (f : Fin r → List V) (a b : Fin r → V)
    (hnd : ∀ i, (f i).Nodup) (hc : ∀ i, (f i).IsChain G.Adj)
    (hh : ∀ i, (f i).head? = some (a i))
    (hl : ∀ i, (f i).getLast? = some (b i))
    (hd : ∀ i j, i ≠ j → List.Disjoint (f i) (f j))
    (he : ∀ i, G.Adj (b i) (a (i + 1)))
    (hlarge : 3 ≤ ∑ i, (f i).length) :
    cycleGraph (∑ i, (f i).length) ⊑ G := by
  classical
  let L := List.ofFn f
  have hfne (i : Fin r) : f i ≠ [] := by
    intro h
    have h' := hh i
    simp [h] at h'
  have hnonempty : ∀ l ∈ L, l ≠ [] := by
    intro l h
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp h
    exact hfne i
  have hnil : [] ∉ L := by
    intro h
    exact hnonempty [] h rfl
  have hdistinct : L.flatten.Nodup := by
    apply List.nodup_flatten.mpr
    constructor
    · intro l h
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp h
      exact hnd i
    · apply List.pairwise_ofFn.mpr
      intro i j hij
      exact hd i j (ne_of_lt hij)
  have hchain : L.flatten.IsChain G.Adj := by
    apply (List.isChain_flatten hnil).mpr
    constructor
    · intro l h
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp h
      exact hc i
    · apply List.isChain_ofFn.mpr
      intro i hi x hx y hy
      have hin : i < r := by omega
      have hnext : ((⟨i, hin⟩ : Fin r) + 1) = ⟨i + 1, hi⟩ := by
        apply Fin.ext
        exact Fin.val_add_one_of_lt' hi
      rw [hl] at hx
      rw [hh] at hy
      simp only [Option.mem_some_iff] at hx hy
      subst x
      subst y
      simpa only [hnext] using he ⟨i, hin⟩
  have hLne : L ≠ [] := by
    intro h
    exact NeZero.ne r (List.ofFn_eq_nil_iff.mp h)
  let last : Fin r := ⟨r - 1, Nat.sub_one_lt (NeZero.ne r)⟩
  have hfirst : L.flatten.head? = some (a 0) := by
    rw [head_flatten_nonempty L hnonempty, List.head?_eq_some_head hLne]
    simp only [L, List.head_ofFn, Option.bind_some]
    exact hh 0
  have hlast : L.flatten.getLast? = some (b last) := by
    rw [last_flatten_nonempty L hnonempty, List.getLast?_eq_some_getLast hLne]
    simp only [L, List.getLast_ofFn, Option.bind_some]
    exact hl last
  have hnextlast : last + 1 = 0 := by
    apply Fin.ext
    simp only [Fin.val_zero, Fin.val_add, Fin.val_one', last]
    have hr : 0 < r := NeZero.pos r
    by_cases hr1 : r = 1
    · subst r
      simp
    · have h1 : 1 % r = 1 := Nat.mod_eq_of_lt (by omega)
      rw [h1, Nat.sub_add_cancel (by omega), Nat.mod_self]
  have hlen : L.flatten.length = ∑ i, (f i).length := by
    simp only [L, List.length_flatten, List.map_ofFn, List.sum_ofFn, Function.comp_def]
  have hcyc := cycle_of_ring G L.flatten (by omega) hdistinct hchain (by
    intro h
    have hfst : L.flatten.head h = a 0 := by
      apply Option.some.inj
      rw [← List.head?_eq_some_head h]
      exact hfirst
    have hlst : L.flatten.getLast h = b last := by
      apply Option.some.inj
      rw [← List.getLast?_eq_some_getLast h]
      exact hlast
    rw [hfst, hlst]
    simpa only [hnextlast] using he last)
  rw [hlen] at hcyc
  exact hcyc

theorem lift_spectrum {V : Type} {G : SimpleGraph V} {q r : ℕ} [NeZero r]
    (D : Data V G q) (C : RingCycle D r) (hr : 3 ≤ r)
    (j k : ℕ) (hj : j ≤ C.shortCount) (hk : k ≤ C.longCount) :
    cycleGraph (2 * C.shortCount + 3 * C.longCount + 3 * j + k) ⊑ G := by
  classical
  let S : Finset (Fin r) := Finset.univ.filter
    (fun i => portDistance (C.entry i) (C.exit i) = 1)
  let T : Finset (Fin r) := Finset.univ.filter
    (fun i => portDistance (C.entry i) (C.exit i) = 2)
  obtain ⟨J, hJS, hJ⟩ := Finset.exists_subset_card_eq (show j ≤ S.card from hj)
  obtain ⟨K, hKT, hK⟩ := Finset.exists_subset_card_eq (show k ≤ T.card from hk)
  let long : Fin r → Bool := fun i => decide (i ∈ J ∨ i ∈ K)
  let f : Fin r → List V := fun i =>
    (portArc (C.entry i) (C.exit i) (long i)).map (D.c (C.rings i))
  have hp (i : Fin r) := portArc_properties (C.entry i) (C.exit i) (long i) (C.different i)
  have hdist (i : Fin r) : portDistance (C.entry i) (C.exit i) = 1 ∨
      portDistance (C.entry i) (C.exit i) = 2 := by
    unfold portDistance
    split <;> simp
  have hJdist (i : Fin r) (hi : i ∈ J) : portDistance (C.entry i) (C.exit i) = 1 :=
    (Finset.mem_filter.mp (hJS hi)).2
  have hKdist (i : Fin r) (hi : i ∈ K) : portDistance (C.entry i) (C.exit i) = 2 :=
    (Finset.mem_filter.mp (hKT hi)).2
  have hlen (i : Fin r) :
      (f i).length =
        (if i ∈ S then 2 else 0) + (if i ∈ T then 3 else 0) +
        (if i ∈ J then 3 else 0) + (if i ∈ K then 1 else 0) := by
    dsimp only [f]
    rw [List.length_map, (hp i).2.2.2.2]
    by_cases hiJ : i ∈ J <;> by_cases hiK : i ∈ K
    · have hjd := hJdist i hiJ
      have hkd := hKdist i hiK
      omega
    · have hjd := hJdist i hiJ
      simp [long, S, T, hiJ, hiK, hjd]
    · have hkd := hKdist i hiK
      simp [long, S, T, hiJ, hiK, hkd]
    · rcases hdist i with h | h <;> simp [long, S, T, hiJ, hiK, h]
  have htotal : (∑ i, (f i).length) =
      2 * C.shortCount + 3 * C.longCount + 3 * j + k := by
    simp_rw [hlen, Finset.sum_add_distrib]
    simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    have hfilter (A : Finset (Fin r)) : Finset.univ.filter (fun i => i ∈ A) = A := by
      ext i
      simp
    simp only [hfilter, Finset.sum_const, smul_eq_mul, hJ, hK]
    change S.card * 2 + T.card * 3 + j * 3 + k * 1 =
      2 * S.card + 3 * T.card + 3 * j + k
    omega
  have htwo (i : Fin r) : 2 ≤ (f i).length := by
    dsimp only [f]
    rw [List.length_map, (hp i).2.2.2.2]
    split <;> split <;> omega
  have hlarge : 3 ≤ ∑ i, (f i).length := by
    have hs := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin r)))
      (fun i _ => htwo i)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hs
    omega
  have hcyc := block_cycle f (fun i => D.c (C.rings i) (C.entry i))
    (fun i => D.c (C.rings i) (C.exit i))
    (fun i => (hp i).1.map (D.c (C.rings i)).injective)
    (fun i => List.isChain_map_of_isChain (D.c (C.rings i))
      (fun _ _ h => (D.c (C.rings i)).toHom.map_rel h) (hp i).2.1)
    (by intro i; dsimp only [f]; rw [List.head?_map, (hp i).2.2.1]; rfl)
    (by intro i; dsimp only [f]; rw [List.getLast?_map, (hp i).2.2.2.1]; rfl)
    (by
      intro i l hil
      apply List.disjoint_left.mpr
      intro x hx hy
      obtain ⟨u, _, hu⟩ := List.mem_map.mp hx
      obtain ⟨v, _, hv⟩ := List.mem_map.mp hy
      have hz : (C.rings i, u) = (C.rings l, v) := D.c_injective
        (show D.c (C.rings i) u = D.c (C.rings l) v from hu.trans hv.symm)
      exact hil (C.rings.injective (congrArg Prod.fst hz)))
    (by
      intro i
      have h := D.mate_adj (C.rings i, C.exit i)
      rw [C.linked i] at h
      exact h)
    hlarge
  rw [htotal] at hcyc
  exact hcyc

end PentagonForcing

namespace PentagonForcing

open SimpleGraph

theorem Data.exists_power_cycle {V : Type} {G : SimpleGraph V} {q : ℕ}
    (D : Data V G q) (hq : 0 < q) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ G := by
  apply force_from_spectrum D hq
  intro r _ C hr j k hj hk
  exact lift_spectrum D C hr j k hj hk

end PentagonForcing

/-
Original structural argument for the pentagon branch.
The list-to-cycle constructor is reused from reductions/Erdos64.erdos_64.R4.lean,
merged main commit eba74e19d7fcf238501c202d304e3f7bc3ea3435, licensed Apache-2.0.
-/

namespace PentagonStructure

open SimpleGraph Finset Function
open scoped Classical

lemma neighbors_complete {V : Type} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {v a b c x : V} (degree : G.degree v = 3)
    (va : G.Adj v a) (vb : G.Adj v b) (vc : G.Adj v c)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (vx : G.Adj v x) :
    x = a ∨ x = b ∨ x = c := by
  classical
  have sub : ({a,b,c} : Finset V) ⊆ G.neighborFinset v := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> exact (G.mem_neighborFinset ..).mpr (by assumption)
  have eq : ({a,b,c} : Finset V) = G.neighborFinset v :=
    eq_of_subset_of_card_le sub (by simp [G.card_neighborFinset_eq_degree, degree, ab, ac, bc])
  have mem : x ∈ ({a,b,c} : Finset V) := eq ▸ (G.mem_neighborFinset ..).mpr vx
  simpa only [mem_insert,mem_singleton] using mem

lemma ring_step {V : Type} {G : SimpleGraph V} (c : (cycleGraph 5).Copy G) (i : Fin 5) :
    G.Adj (c i) (c (i+1)) :=
  c.toHom.map_adj (by decide +revert)

lemma ring_prev {V : Type} {G : SimpleGraph V} (c : (cycleGraph 5).Copy G) (i : Fin 5) :
    G.Adj (c i) (c (i+4)) :=
  c.toHom.map_adj (by decide +revert)

lemma cycle_of_ring {V : Type} (G : SimpleGraph V) (l : List V)
    (large : 3 ≤ l.length) (distinct : l.Nodup) (path : l.IsChain G.Adj)
    (close : ∀ h : l ≠ [], G.Adj (l.getLast h) (l.head h)) : cycleGraph l.length ⊑ G := by
  let : NeZero l.length := ⟨by omega⟩
  have pos : 1 < l.length := by omega
  have next (i : Fin l.length) : G.Adj (l.get i) (l.get (i+1)) := by
    have val : (i+1 : Fin l.length).val = (i.val+1) % l.length := by
      rw [Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt pos]
    by_cases inside : i.val+1 < l.length
    · have eq : (i+1 : Fin l.length).val = i.val+1 := val.trans (Nat.mod_eq_of_lt inside)
      simpa only [List.get_eq_getElem,eq] using path.getElem i.val inside
    · have last : i.val=l.length-1 := by omega
      have start : (i+1 : Fin l.length).val = 0 := by rw [val,show i.val+1=l.length by omega,Nat.mod_self]
      have h := close (List.length_pos_iff.mp (by omega))
      simpa only [List.get_eq_getElem,last,start,List.head_eq_getElem,List.getLast_eq_getElem] using h
  refine ⟨⟨⟨l.get,?_⟩,distinct.injective_get⟩⟩
  intro i j adj
  have diff : i-j=1 ∨ j-i=1 := by
    simpa only [Fin.ext_iff,Fin.val_one',Nat.mod_eq_of_lt pos] using cycleGraph_adj'.mp adj
  rcases diff with h | h
  · have eq : i=j+1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp h
    simpa only [eq] using (next j).symm
  · have eq : j=i+1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp h
    simpa only [eq] using next i

lemma common_unique {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (pair : ∀ a b : V, a ≠ b → ((G.neighborFinset a) ∩ G.neighborFinset b).card ≤ 1)
    {a b x y : V} (ab : a ≠ b)
    (ax : G.Adj a x) (bx : G.Adj b x) (ay : G.Adj a y) (by' : G.Adj b y) : x = y := by
  apply card_le_one_iff.mp (pair a b ab)
  · exact mem_inter.mpr ⟨(G.mem_neighborFinset ..).mpr ax, (G.mem_neighborFinset ..).mpr bx⟩
  · exact mem_inter.mpr ⟨(G.mem_neighborFinset ..).mpr ay, (G.mem_neighborFinset ..).mpr by'⟩

structure Collar {V : Type} {G : SimpleGraph V} (c : (cycleGraph 5).Copy G) where
  w : Fin 5 ↪ V
  apart : ∀ i j, c i ≠ w j
  adj : ∀ i, G.Adj (c i) (w i)
  unique : ∀ i j : Fin 5, G.Adj (w i) (w (i+2)) → G.Adj (w j) (w (j+2)) → i=j

lemma collar_neighbors {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (degree : ∀ v, G.degree v=3) {c : (cycleGraph 5).Copy G} (W : Collar c)
    (i : Fin 5) {x : V} (h : G.Adj (c i) x) :
    x=c (i+1) ∨ x=c (i+4) ∨ x=W.w i := by
  exact neighbors_complete (degree _) (ring_step c i) (ring_prev c i) (W.adj i)
    (c.injective.ne ((show ∀ i : Fin 5, i+1 ≠ i+4 by decide) i)) (W.apart _ _) (W.apart _ _) h

lemma spoke_only {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (degree : ∀ v, G.degree v=3) {c : (cycleGraph 5).Copy G} (W : Collar c)
    {i j : Fin 5} (h : G.Adj (W.w i) (c j)) : j=i := by
  rcases collar_neighbors degree W j h.symm with h|h|h
  · exact (W.apart _ _ h.symm).elim
  · exact (W.apart _ _ h.symm).elim
  · exact (W.w.injective h).symm

lemma range_five {V : Type} (f : Fin 5 → V) :
    Set.range f = {f 0,f 1,f 2,f 3,f 4} := by
  ext x
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i,rfl⟩
    fin_cases i <;> simp
  · rintro (rfl|rfl|rfl|rfl|rfl)
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩
    · exact ⟨4,rfl⟩

def partner {V : Type} {G : SimpleGraph V} (c : (cycleGraph 5).Copy G)
    (w : Fin 5 ↪ V) (i : Fin 5) : Set V :=
  {c i,c (i+1),c (i+2),w i,w (i+2)}

lemma oriented_overlap {V : Type} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (degree : ∀ v, G.degree v=3)
    (no8 : ¬cycleGraph 8 ⊑ G) {c d : (cycleGraph 5).Copy G} (W : Collar c)
    (h0 : d 0=c 0) (h1 : d 1=c 1) :
    Set.range d=Set.range c ∨
      ∃ i : Fin 5, G.Adj (W.w i) (W.w (i+2)) ∧ Set.range d=partner c W.w i := by
  have h2 : d 2=c 2 ∨ d 2=W.w 1 := by
    have hd := ring_step d 1
    rw [h1] at hd
    rcases collar_neighbors degree W 1 hd with h|h|h
    · exact Or.inl h
    · have he : (2 : Fin 5)=0 := d.injective (h.trans h0.symm)
      contradiction
    · exact Or.inr h
  have h4 : d 4=c 4 ∨ d 4=W.w 0 := by
    have hd := ring_prev d 0
    rw [h0] at hd
    rcases collar_neighbors degree W 0 hd with h|h|h
    · have he : (4 : Fin 5)=1 := d.injective (h.trans h1.symm)
      contradiction
    · exact Or.inl h
    · exact Or.inr h
  rcases h2 with h2|h2 <;> rcases h4 with h4|h4
  · have h3 : d 3=c 3 := by
      have hd := ring_step d 2
      rw [h2] at hd
      rcases collar_neighbors degree W 2 hd with h|h|h
      · exact h
      · have he : (3 : Fin 5)=1 := d.injective (h.trans h1.symm)
        contradiction
      · change d 3 = W.w 2 at h
        have he : (4 : Fin 5)=2 := spoke_only degree W (by simpa [h,h4] using ring_step d 3)
        contradiction
    left
    simp only [range_five, h0,h1,h2,h3,h4]
  · have h3 : d 3=W.w 2 := by
      have hd := ring_step d 2
      rw [h2] at hd
      rcases collar_neighbors degree W 2 hd with h|h|h
      · change d 3 = c 3 at h
        have he : (3 : Fin 5)=0 := spoke_only degree W (by simpa [h,h4] using (ring_step d 3).symm)
        contradiction
      · have he : (3 : Fin 5)=1 := d.injective (h.trans h1.symm)
        contradiction
      · exact h
    right
    refine ⟨0,?_,?_⟩
    · simpa [h3,h4] using (ring_step d 3).symm
    · ext x
      simp only [range_five, h0,h1,h2,h3,h4, partner, Set.mem_insert_iff, Set.mem_singleton_iff]
      norm_num
      tauto
  · have h3 : d 3=W.w 4 := by
      have hd : G.Adj (d 4) (d 3) := (ring_step d 3).symm
      rw [h4] at hd
      rcases collar_neighbors degree W 4 hd with h|h|h
      · have he : (3 : Fin 5)=0 := d.injective (h.trans h0.symm)
        contradiction
      · have he : (3 : Fin 5)=1 := spoke_only degree W (by simpa [h,h2] using ring_step d 2)
        contradiction
      · exact h
    right
    refine ⟨4,?_,?_⟩
    · simpa [h2,h3] using (ring_step d 2).symm
    · ext x
      simp only [range_five, h0,h1,h2,h3,h4, partner, Set.mem_insert_iff, Set.mem_singleton_iff]

      tauto
  · exfalso
    have hc : ∀ i : Fin 5, d 3≠c i := by
      intro i hi
      have e0 : i=0 := spoke_only degree W (by simpa [hi,h4] using (ring_step d 3).symm)
      have e1 : i=1 := spoke_only degree W (by simpa [hi,h2] using ring_step d 2)
      have : (0 : Fin 5)=1 := e0.symm.trans e1
      contradiction
    have hw0 : d 3≠W.w 0 := by
      intro h
      have he : (3 : Fin 5)=4 := d.injective (h.trans h4.symm)
      contradiction
    have hw1 : d 3≠W.w 1 := by
      intro h
      have he : (3 : Fin 5)=2 := d.injective (h.trans h2.symm)
      contradiction
    apply no8
    apply cycle_of_ring G [d 3,W.w 0,c 0,c 4,c 3,c 2,c 1,W.w 1] (by simp)
    · simp only [List.nodup_cons,List.mem_cons,List.mem_nil_iff,or_false,not_or,
        not_false_eq_true,List.nodup_nil,and_true]
      repeat' constructor
      all_goals first
        | exact hc _
        | exact hw0
        | exact hw1
        | exact W.apart _ _
        | exact (W.apart _ _).symm
        | exact c.injective.ne (by decide)
        | exact W.w.injective.ne (by decide)
    · have a := ring_prev c 0
      have b : G.Adj (c 4) (c 3) := (ring_step c 3).symm
      have e : G.Adj (c 3) (c 2) := (ring_step c 2).symm
      have f : G.Adj (c 2) (c 1) := (ring_step c 1).symm
      norm_num at a b e f
      have z : G.Adj (d 3) (W.w 0) := by simpa [h4] using ring_step d 3
      simp [z,(W.adj 0).symm,a,b,e,f,W.adj 1]
    · intro h
      simpa [h2] using ring_step d 2

def reindex {V : Type} {G : SimpleGraph V} (c : (cycleGraph 5).Copy G)
    (i : Fin 5) (rev : Bool) : (cycleGraph 5).Copy G :=
  ⟨⟨fun j => c (if rev then i-j else i+j), fun {a b} h => c.toHom.map_adj
    ((show ∀ (i a b : Fin 5) (rev : Bool), (cycleGraph 5).Adj a b →
      (cycleGraph 5).Adj (if rev then i-a else i+a) (if rev then i-b else i+b) by decide)
        i a b rev h)⟩,
    fun {a b} h => (show ∀ (i : Fin 5) (rev : Bool),
      Injective (fun j : Fin 5 => if rev then i-j else i+j) by decide) i rev (c.injective h)⟩

lemma range_reindex {V : Type} {G : SimpleGraph V} (c : (cycleGraph 5).Copy G)
    (i : Fin 5) (rev : Bool) : Set.range (reindex c i rev) = Set.range c := by
  have onto : Surjective (fun j : Fin 5 => if rev then i-j else i+j) :=
    (show ∀ (i : Fin 5) (rev : Bool),
      Surjective (fun j : Fin 5 => if rev then i-j else i+j) by decide) i rev
  ext x
  constructor
  · rintro ⟨j,rfl⟩
    exact ⟨if rev then i-j else i+j,rfl⟩
  · rintro ⟨j,rfl⟩
    obtain ⟨k,hk⟩ := onto j
    exact ⟨k,congrArg c hk⟩

def Collar.rotate {V : Type} {G : SimpleGraph V} {c : (cycleGraph 5).Copy G}
    (W : Collar c) (i : Fin 5) : Collar (reindex c i false) where
  w := ⟨fun j => W.w (i+j), fun {_ _} h => add_left_cancel (W.w.injective h)⟩
  apart := fun _ _ => W.apart _ _
  adj := fun j => W.adj (i+j)
  unique := by
    intro a b ha hb
    change G.Adj (W.w (i+a)) (W.w (i+(a+2))) at ha
    change G.Adj (W.w (i+b)) (W.w (i+(b+2))) at hb
    apply add_left_cancel (a := i)
    exact W.unique (i+a) (i+b) (by simpa only [add_assoc] using ha)
      (by simpa only [add_assoc] using hb)

lemma shared_oriented_edge {V : Type} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (degree : ∀ v, G.degree v=3)
    {c d : (cycleGraph 5).Copy G} (W : Collar c) (meet : ∃ i j, c i=d j) :
    ∃ (i j : Fin 5) (rev : Bool),
      reindex d j rev 0=reindex c i false 0 ∧
      reindex d j rev 1=reindex c i false 1 := by
  obtain ⟨i,j,hij⟩ := meet
  have hn : G.Adj (c i) (d (j+1)) := by simpa only [hij] using ring_step d j
  have hp : G.Adj (c i) (d (j+4)) := by simpa only [hij] using ring_prev d j
  have back : ∀ i : Fin 5, i+4+1=i := by decide
  have prev : ∀ i : Fin 5, i-1=i+4 := by decide
  rcases collar_neighbors degree W i hn with hn|hn|hn
  · refine ⟨i,j,false,?_,?_⟩
    · simpa [reindex] using hij.symm
    · exact hn
  · refine ⟨i+4,j+1,true,?_,?_⟩
    · simpa [reindex] using hn
    · simpa [reindex,back] using hij.symm
  · rcases collar_neighbors degree W i hp with hp|hp|hp
    · refine ⟨i,j,true,?_,?_⟩
      · simpa [reindex] using hij.symm
      · change d (j-1)=c (i+1)
        rw [prev]
        exact hp
    · refine ⟨i+4,j+4,false,?_,?_⟩
      · simpa [reindex] using hp
      · simpa [reindex,back] using hij.symm
    · have he := d.injective (hn.trans hp.symm)
      exact ((show ∀ j : Fin 5, j+1≠j+4 by decide) j he).elim

lemma overlap_classification {V : Type} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (degree : ∀ v, G.degree v=3)
    (no8 : ¬cycleGraph 8 ⊑ G) {c d : (cycleGraph 5).Copy G}
    (W : Collar c) (meet : ∃ i j, c i=d j) :
    Set.range d=Set.range c ∨
      ∃ i : Fin 5, G.Adj (W.w i) (W.w (i+2)) ∧ Set.range d=partner c W.w i := by
  obtain ⟨i,j,rev,h0,h1⟩ := shared_oriented_edge degree W meet
  rcases oriented_overlap degree no8 (W.rotate i) h0 h1 with same|⟨k,hk,heq⟩
  · left
    simpa only [range_reindex] using same
  · right
    refine ⟨i+k,?_,?_⟩
    · change G.Adj (W.w (i+k)) (W.w (i+(k+2))) at hk
      simpa only [add_assoc] using hk
    · rw [range_reindex] at heq
      rw [heq]
      change {c (i+k),c (i+(k+1)),c (i+(k+2)),W.w (i+k),W.w (i+(k+2))} =
        {c (i+k),c (i+k+1),c (i+k+2),W.w (i+k),W.w (i+k+2)}
      simp only [add_assoc]

lemma thin {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (degree : ∀ v, G.degree v=3) (no8 : ¬cycleGraph 8 ⊑ G)
    (collars : ∀ c : (cycleGraph 5).Copy G, Nonempty (Collar c)) :
    ∀ c d e : (cycleGraph 5).Copy G,
      (∃ i j, c i=d j) → (∃ i j, c i=e j) →
      Set.range c≠Set.range d → Set.range c≠Set.range e → Set.range d=Set.range e := by
  intro c d e hd he nd ne
  obtain ⟨W⟩ := collars c
  rcases overlap_classification degree no8 W hd with h|⟨i,hi,di⟩
  · exact (nd h.symm).elim
  rcases overlap_classification degree no8 W he with h|⟨j,hj,ej⟩
  · exact (ne h.symm).elim
  have h := W.unique i j hi hj
  exact di.trans (h ▸ ej.symm)

end PentagonStructure

namespace PentagonStructure

open SimpleGraph

theorem copy_range_eq_of_subset {V : Type} {G : SimpleGraph V}
    (c d : (cycleGraph 5).Copy G) (h : Set.range c ⊆ Set.range d) :
    Set.range c = Set.range d := by
  classical
  apply Set.eq_of_subset_of_card_le h
  rw [Set.card_range_of_injective (f := c) c.injective,
    Set.card_range_of_injective (f := d) d.injective]

theorem unique_of_thin {V : Type} {G : SimpleGraph V}
    (vt : ∀ x y : V, ∃ g : G ≃g G, g x = y)
    (thin : ∀ c d e : (cycleGraph 5).Copy G,
      (∃ i j, c i = d j) → (∃ i j, c i = e j) →
      Set.range c ≠ Set.range d → Set.range c ≠ Set.range e →
      Set.range d = Set.range e) :
    ∀ c d : (cycleGraph 5).Copy G,
      (∃ i j, c i = d j) → Set.range c = Set.range d := by
  classical
  intro c d hmeet
  by_contra hne
  have hsub : ¬ Set.range c ⊆ Set.range d := by
    intro hs
    exact hne (copy_range_eq_of_subset c d hs)
  obtain ⟨x, hx, hxd⟩ := Set.not_subset.mp hsub
  obtain ⟨a, ha⟩ := hx
  have at_x : ∀ e : (cycleGraph 5).Copy G,
      (∃ i, e i = x) → Set.range e = Set.range c := by
    intro e he
    by_contra hneq
    obtain ⟨b, hb⟩ := he
    have heq := thin c d e hmeet ⟨a, b, ha.trans hb.symm⟩ hne (Ne.symm hneq)
    apply hxd
    rw [heq]
    exact ⟨b, hb⟩
  obtain ⟨i, j, hij⟩ := hmeet
  obtain ⟨g, hg⟩ := vt (c i) x
  let c' : (cycleGraph 5).Copy G := g.toCopy.comp c
  let d' : (cycleGraph 5).Copy G := g.toCopy.comp d
  have hc' : c' i = x := hg
  have hd' : d' j = x := by
    change g (d j) = x
    rw [← hij]
    exact hg
  have heq : Set.range c' = Set.range d' :=
    (at_x c' ⟨i, hc'⟩).trans (at_x d' ⟨j, hd'⟩).symm
  apply hne
  ext y
  constructor
  · rintro ⟨u, rfl⟩
    have hm : g (c u) ∈ Set.range c' := ⟨u, rfl⟩
    rw [heq] at hm
    obtain ⟨v, hv⟩ := hm
    exact ⟨v, g.injective hv⟩
  · rintro ⟨v, rfl⟩
    have hm : g (d v) ∈ Set.range d' := ⟨v, rfl⟩
    rw [← heq] at hm
    obtain ⟨u, hu⟩ := hm
    exact ⟨u, g.injective hu⟩

end PentagonStructure

namespace PentagonForcing

open SimpleGraph

/- The list copy constructor is adapted from the merged main reduction
   reductions/Erdos64.erdos_64.R4.lean, theorem cycle_of_ring, Apache-2.0. -/
private theorem list_cycle_range {V : Type*} (G : SimpleGraph V) (l : List V)
    (large : 3 ≤ l.length) (distinct : l.Nodup) (path : l.IsChain G.Adj)
    (close : ∀ h : l ≠ [], G.Adj (l.getLast h) (l.head h)) : ∃ c : (cycleGraph l.length).Copy G, Set.range c = {x | x ∈ l} := by
  let : NeZero l.length := ⟨by omega⟩
  have pos : 1 < l.length := by omega
  have next (i : Fin l.length) : G.Adj (l.get i) (l.get (i+1)) := by
    have val : (i+1 : Fin l.length).val = (i.val+1) % l.length := by
      rw [Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt pos]
    by_cases inside : i.val+1 < l.length
    · have eq : (i+1 : Fin l.length).val = i.val+1 := val.trans (Nat.mod_eq_of_lt inside)
      simpa only [List.get_eq_getElem,eq] using path.getElem i.val inside
    · have last : i.val=l.length-1 := by omega
      have start : (i+1 : Fin l.length).val = 0 := by rw [val,show i.val+1=l.length by omega,Nat.mod_self]
      have h := close (List.length_pos_iff.mp (by omega))
      simpa only [List.get_eq_getElem,last,start,List.head_eq_getElem,List.getLast_eq_getElem] using h
  have hmap : ∀ i j, (cycleGraph l.length).Adj i j → G.Adj (l.get i) (l.get j) := by
    intro i j adj
    have diff : i-j=1 ∨ j-i=1 := by
      simpa only [Fin.ext_iff,Fin.val_one',Nat.mod_eq_of_lt pos] using cycleGraph_adj'.mp adj
    rcases diff with h | h
    · have eq : i=j+1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp h
      simpa only [eq] using (next j).symm
    · have eq : j=i+1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp h
      simpa only [eq] using next i
  refine ⟨⟨⟨l.get, fun h => hmap _ _ h⟩, distinct.injective_get⟩, ?_⟩
  ext x
  change (∃ i : Fin l.length, l.get i = x) ↔ x ∈ l
  exact List.mem_iff_get.symm

private theorem join_two_arcs {V : Type} {G : SimpleGraph V}
    (c d : (cycleGraph 5).Copy G) (i j a b : Fin 5)
    (hij : i ≠ j) (hab : a ≠ b)
    (hdisj : ∀ u v, c u ≠ d v)
    (hca : G.Adj (c i) (d a)) (hcb : G.Adj (c j) (d b))
    (sw tw : Bool) :
    ∃ e : (cycleGraph ((portArc i j sw).length + (portArc b a tw).length)).Copy G,
      c i ∈ Set.range e ∧ d a ∈ Set.range e := by
  let lc := (portArc i j sw).map c
  let ld := (portArc b a tw).map d
  have pc := portArc_properties i j sw hij
  have pd := portArc_properties b a tw hab.symm
  have hcfirst : lc.head? = some (c i) := by
    simp only [lc, List.head?_map, pc.2.2.1, Option.map_some]
  have hclast : lc.getLast? = some (c j) := by
    simp only [lc, List.getLast?_map, pc.2.2.2.1, Option.map_some]
  have hdfirst : ld.head? = some (d b) := by
    simp only [ld, List.head?_map, pd.2.2.1, Option.map_some]
  have hdlast : ld.getLast? = some (d a) := by
    simp only [ld, List.getLast?_map, pd.2.2.2.1, Option.map_some]
  have hcne : lc ≠ [] := by intro h; simp [h] at hcfirst
  have hdne : ld ≠ [] := by intro h; simp [h] at hdfirst
  have hlenC : 2 ≤ lc.length := by
    simp only [lc, List.length_map, pc.2.2.2.2]
    split <;> split <;> omega
  have hlenD : 2 ≤ ld.length := by
    simp only [ld, List.length_map, pd.2.2.2.2]
    split <;> split <;> omega
  have hnd : (lc ++ ld).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨pc.1.map c.injective, pd.1.map d.injective, ?_⟩
    intro x hx y hy hxy
    obtain ⟨u, _, hu⟩ := List.mem_map.mp hx
    obtain ⟨v, _, hv⟩ := List.mem_map.mp hy
    exact hdisj u v (hu.trans (hxy.trans hv.symm))
  have hch : (lc ++ ld).IsChain G.Adj := by
    apply List.IsChain.append
      (List.isChain_map_of_isChain c (fun _ _ h => c.toHom.map_rel h) pc.2.1)
      (List.isChain_map_of_isChain d (fun _ _ h => d.toHom.map_rel h) pd.2.1)
    intro x hx y hy
    rw [hclast] at hx
    rw [hdfirst] at hy
    simp only [Option.mem_some_iff] at hx hy
    subst x
    subst y
    exact hcb
  have hclose : ∀ h : lc ++ ld ≠ [], G.Adj ((lc ++ ld).getLast h) ((lc ++ ld).head h) := by
    intro h
    have hfst : (lc ++ ld).head h = c i := by
      apply Option.some.inj
      rw [← List.head?_eq_some_head h, List.head?_append_of_ne_nil _ hcne, hcfirst]
    have hlst : (lc ++ ld).getLast h = d a := by
      apply Option.some.inj
      rw [← List.getLast?_eq_some_getLast h, List.getLast?_append_of_ne_nil _ hdne, hdlast]
    rw [hfst, hlst]
    exact hca.symm
  obtain ⟨e, he⟩ := list_cycle_range G (lc ++ ld)
    (by simp only [List.length_append]; omega) hnd hch hclose
  have hout : ∃ e : (cycleGraph (lc ++ ld).length).Copy G,
      c i ∈ Set.range e ∧ d a ∈ Set.range e := by
    refine ⟨e, ?_, ?_⟩
    · rw [he]
      exact List.mem_append_left _ (List.mem_of_mem_head? (by rw [hcfirst]; simp))
    · rw [he]
      exact List.mem_append_right _ (List.mem_of_mem_getLast? (by rw [hdlast]; simp))
  have hlength : (lc ++ ld).length = (portArc i j sw).length + (portArc b a tw).length := by
    change ((portArc i j sw).map c ++ (portArc b a tw).map d).length = _
    rw [List.length_append, List.length_map, List.length_map]
  rw [hlength] at hout
  exact hout

private theorem pentagon_ports : ∀ a : Fin 5, a + 1 ≠ a + 4 ∧
    (cycleGraph 5).Adj a (a + 1) ∧ (cycleGraph 5).Adj a (a + 4) := by
  decide

theorem pentagon_separation {V : Type} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hdeg : ∀ x, G.degree x = 3)
    (h4 : ¬ cycleGraph 4 ⊑ G) (h8 : ¬ cycleGraph 8 ⊑ G)
    (unique : ∀ c d : (cycleGraph 5).Copy G,
      (∃ i j, c i = d j) → Set.range c = Set.range d) :
    ∀ c d : (cycleGraph 5).Copy G, Set.range c ≠ Set.range d →
      ∀ i j a b : Fin 5, G.Adj (c i) (d a) → G.Adj (c j) (d b) → i = j := by
  classical
  intro c d hne i j a b hca hcb
  by_contra hij
  have hdisj : ∀ u v, c u ≠ d v := by
    intro u v he
    exact hne (unique c d ⟨u, v, he⟩)
  have hci : c i ≠ c j := fun h => hij (c.injective h)
  have hab : a ≠ b := by
    intro he
    subst b
    have hports : a + 1 ≠ a + 4 := (pentagon_ports a).1
    have hdp : d (a + 1) ≠ d (a + 4) := fun h => hports (d.injective h)
    have hd1 : G.Adj (d a) (d (a + 1)) :=
      d.toHom.map_rel (pentagon_ports a).2.1
    have hd4 : G.Adj (d a) (d (a + 4)) :=
      d.toHom.map_rel (pentagon_ports a).2.2
    have hcard : ({c i, c j, d (a + 1), d (a + 4)} : Finset V).card = 4 := by
      simp [hci, hdisj, hdp]
    have hsub : ({c i, c j, d (a + 1), d (a + 4)} : Finset V) ⊆ G.neighborFinset (d a) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (G.mem_neighborFinset _ _).mpr hca.symm
      · exact (G.mem_neighborFinset _ _).mpr hcb.symm
      · exact (G.mem_neighborFinset _ _).mpr hd1
      · exact (G.mem_neighborFinset _ _).mpr hd4
    have hc := Finset.card_le_card hsub
    rw [hcard, G.card_neighborFinset_eq_degree, hdeg] at hc
    omega
  have hcross : ¬ ∃ e : (cycleGraph 5).Copy G, c i ∈ Set.range e ∧ d a ∈ Set.range e := by
    rintro ⟨e, ⟨u, hu⟩, ⟨v, hv⟩⟩
    have he := unique c e ⟨i, u, hu.symm⟩
    have hm : d a ∈ Set.range c := by
      rw [he]
      exact ⟨v, hv⟩
    obtain ⟨w, hw⟩ := hm
    exact hdisj w a hw
  by_cases hc1 : portDistance i j = 1
  · by_cases hd1 : portDistance b a = 1
    · have hh := join_two_arcs c d i j a b hij hab hdisj hca hcb false false
      have hlength : (portArc i j false).length + (portArc b a false).length = 4 := by
        rw [(portArc_properties i j false hij).2.2.2.2,
          (portArc_properties b a false hab.symm).2.2.2.2]
        simp [hc1, hd1]
      rw [hlength] at hh
      obtain ⟨e, _, _⟩ := hh
      exact h4 ⟨e⟩
    · have hh := join_two_arcs c d i j a b hij hab hdisj hca hcb false false
      have hlength : (portArc i j false).length + (portArc b a false).length = 5 := by
        rw [(portArc_properties i j false hij).2.2.2.2,
          (portArc_properties b a false hab.symm).2.2.2.2]
        simp [hc1, hd1]
      rw [hlength] at hh
      exact hcross hh
  · by_cases hd1 : portDistance b a = 1
    · have hh := join_two_arcs c d i j a b hij hab hdisj hca hcb false false
      have hlength : (portArc i j false).length + (portArc b a false).length = 5 := by
        rw [(portArc_properties i j false hij).2.2.2.2,
          (portArc_properties b a false hab.symm).2.2.2.2]
        simp [hc1, hd1]
      rw [hlength] at hh
      exact hcross hh
    · have hh := join_two_arcs c d i j a b hij hab hdisj hca hcb true true
      have hlength : (portArc i j true).length + (portArc b a true).length = 8 := by
        rw [(portArc_properties i j true hij).2.2.2.2,
          (portArc_properties b a true hab.symm).2.2.2.2]
        simp [hc1, hd1]
      rw [hlength] at hh
      obtain ⟨e, _, _⟩ := hh
      exact h8 ⟨e⟩

end PentagonForcing

namespace PentagonForcing

open SimpleGraph

private theorem degree_three_neighbors {V : Type} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {v a b c x : V} (hd : G.degree v = 3)
    (ha : G.Adj v a) (hb : G.Adj v b) (hc : G.Adj v c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hx : G.Adj v x) :
    x = a ∨ x = b ∨ x = c := by
  classical
  have hsub : ({a, b, c} : Finset V) ⊆ G.neighborFinset v := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl <;>
      exact (G.mem_neighborFinset ..).mpr (by assumption)
  have he : ({a, b, c} : Finset V) = G.neighborFinset v :=
    Finset.eq_of_subset_of_card_le hsub
      (by simp [G.card_neighborFinset_eq_degree, hd, hab, hac, hbc])
  have hx' : x ∈ ({a, b, c} : Finset V) := he ▸ (G.mem_neighborFinset ..).mpr hx
  simpa only [Finset.mem_insert, Finset.mem_singleton] using hx'

theorem finite_data_of_unique {V : Type} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hne : Nonempty V)
    (degree : ∀ v, G.degree v = 3)
    (every : ∀ v : V, ∃ c : (cycleGraph 5).Copy G, c 0 = v)
    (unique : ∀ c d : (cycleGraph 5).Copy G,
      (∃ i j : Fin 5, c i = d j) → Set.range c = Set.range d)
    (sep : ∀ c d : (cycleGraph 5).Copy G, Set.range c ≠ Set.range d →
      ∀ i j a b : Fin 5, G.Adj (c i) (d a) → G.Adj (c j) (d b) → i = j)
    (collar : ∀ c : (cycleGraph 5).Copy G, ∃ w : Fin 5 ↪ V,
      (∀ i j : Fin 5, c i ≠ w j) ∧ (∀ i : Fin 5, G.Adj (c i) (w i))) :
    ∃ q : ℕ, 0 < q ∧ Nonempty (Data V G q) := by
  classical
  let Q := {S : Set V // ∃ c : (cycleGraph 5).Copy G, Set.range c = S}
  let : Fintype Q := Fintype.ofFinite Q
  let q := Fintype.card Q
  let e : Fin q ≃ Q := (Fintype.equivFin Q).symm
  let c (r : Fin q) : (cycleGraph 5).Copy G := Classical.choose (e r).property
  have hc (r : Fin q) : Set.range (c r) = (e r).val :=
    Classical.choose_spec (e r).property
  let f : Fin q × Fin 5 → V := fun z => c z.1 z.2
  have hinj : Function.Injective f := by
    rintro ⟨r, i⟩ ⟨s, j⟩ h
    have hrange : Set.range (c r) = Set.range (c s) := unique _ _ ⟨i, j, h⟩
    have hrs : r = s := e.injective (Subtype.ext ((hc r).symm.trans (hrange.trans (hc s))))
    subst s
    have hij : i = j := (c r).injective h
    exact Prod.ext rfl hij
  have hsurj : Function.Surjective f := by
    intro v
    obtain ⟨cv, hv⟩ := every v
    let S : Q := ⟨Set.range cv, cv, rfl⟩
    let r := e.symm S
    have hrange : Set.range (c r) = Set.range cv := by
      rw [hc]
      change (e (e.symm S)).val = S.val
      rw [e.apply_symm_apply]
    have hmem : v ∈ Set.range (c r) := by
      rw [hrange]
      exact ⟨0, hv⟩
    obtain ⟨i, hi⟩ := hmem
    exact ⟨(r, i), hi⟩
  let F : (Fin q × Fin 5) ≃ V := Equiv.ofBijective f ⟨hinj, hsurj⟩
  have hq : 0 < q := by
    obtain ⟨v⟩ := hne
    obtain ⟨cv, hv⟩ := every v
    exact Fintype.card_pos_iff.mpr ⟨⟨Set.range cv, cv, rfl⟩⟩
  choose w hwsep hwadj using fun r : Fin q => collar (c r)
  let mate : Fin q × Fin 5 → Fin q × Fin 5 := fun z => F.symm (w z.1 z.2)
  have hmate (z : Fin q × Fin 5) : f (mate z) = w z.1 z.2 := F.apply_symm_apply _
  have hmate_ne (z : Fin q × Fin 5) : (mate z).1 ≠ z.1 := by
    intro hr
    have he := hmate z
    change c (mate z).1 (mate z).2 = w z.1 z.2 at he
    rw [hr] at he
    exact hwsep z.1 (mate z).2 z.2 he
  have hmate_adj (z : Fin q × Fin 5) : G.Adj (f z) (f (mate z)) := by
    rw [hmate]
    exact hwadj z.1 z.2
  have hfin : ∀ i : Fin 5, (cycleGraph 5).Adj i (i + 1) ∧
      (cycleGraph 5).Adj i (i + 4) ∧ i + 1 ≠ i + 4 := by decide
  have hmate_inv : Function.Involutive mate := by
    intro z
    apply hinj
    rw [hmate]
    have hadj : G.Adj (c (mate z).1 (mate z).2) (f z) := (hmate_adj z).symm
    have hstep : G.Adj (c (mate z).1 (mate z).2)
        (c (mate z).1 ((mate z).2 + 1)) :=
      (c (mate z).1).toHom.map_adj (hfin _).1
    have hprev : G.Adj (c (mate z).1 (mate z).2)
        (c (mate z).1 ((mate z).2 + 4)) :=
      (c (mate z).1).toHom.map_adj (hfin _).2.1
    have hdis : c (mate z).1 ((mate z).2 + 1) ≠ c (mate z).1 ((mate z).2 + 4) :=
      (c (mate z).1).injective.ne (hfin _).2.2
    rcases degree_three_neighbors (degree _) hstep hprev (hwadj (mate z).1 (mate z).2)
      hdis (hwsep _ _ _) (hwsep _ _ _) hadj with he | he | he
    · have hp : z = ((mate z).1, (mate z).2 + 1) := hinj he
      exact (hmate_ne z (congrArg Prod.fst hp).symm).elim
    · have hp : z = ((mate z).1, (mate z).2 + 4) := hinj he
      exact (hmate_ne z (congrArg Prod.fst hp).symm).elim
    · exact he.symm
  have hmate_rinj (r : Fin q) : Function.Injective (fun i : Fin 5 => (mate (r, i)).1) := by
    intro i j he
    let s := (mate (r, i)).1
    have hrs : r ≠ s := (hmate_ne (r, i)).symm
    have hrange : Set.range (c r) ≠ Set.range (c s) := by
      intro hrange
      exact hrs (e.injective (Subtype.ext ((hc r).symm.trans (hrange.trans (hc s)))))
    apply sep (c r) (c s) hrange i j (mate (r, i)).2 (mate (r, j)).2
    · exact hmate_adj (r, i)
    · have hj := hmate_adj (r, j)
      change G.Adj (c r j) (c (mate (r, j)).1 (mate (r, j)).2) at hj
      simpa only [← he] using hj
  exact ⟨q, hq, ⟨{
    c := c
    c_injective := hinj
    mate := mate
    mate_involutive := hmate_inv
    mate_ring_ne := hmate_ne
    mate_ring_injective := hmate_rinj
    mate_adj := hmate_adj }⟩⟩

end PentagonForcing

namespace PentagonForcing

open SimpleGraph

theorem pentagon_branch {V : Type} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hne : Nonempty V)
    (degree : ∀ v, G.degree v = 3)
    (transitive : ∀ x y : V, ∃ g : G ≃g G, g x = y)
    (no4 : ¬ cycleGraph 4 ⊑ G) (no8 : ¬ cycleGraph 8 ⊑ G)
    (every : ∀ v : V, ∃ c : (cycleGraph 5).Copy G, c 0 = v)
    (collars : ∀ c : (cycleGraph 5).Copy G,
      Nonempty (PentagonStructure.Collar c)) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ G := by
  have unique := PentagonStructure.unique_of_thin transitive
    (PentagonStructure.thin degree no8 collars)
  have separated := pentagon_separation degree no4 no8 unique
  have collar : ∀ c : (cycleGraph 5).Copy G, ∃ w : Fin 5 ↪ V,
      (∀ i j : Fin 5, c i ≠ w j) ∧ (∀ i : Fin 5, G.Adj (c i) (w i)) := by
    intro c
    obtain ⟨W⟩ := collars c
    exact ⟨W.w, W.apart, W.adj⟩
  obtain ⟨q, hq, ⟨D⟩⟩ := finite_data_of_unique hne degree every unique separated collar
  exact D.exists_power_cycle hq

end PentagonForcing

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R4_H2_R1_H2_R1.H1 := by
  classical
  intro V G _ _ _ _ degree transitive _ _ _ no4 _ no8 _ every collar _ order _ _ _
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  apply PentagonForcing.pentagon_branch hne degree transitive no4 no8 every
  intro c
  obtain ⟨w, apart, adj, _, diagonal, _⟩ := collar c
  exact ⟨⟨w, apart, adj, diagonal⟩⟩
