import OMAStatements.S_oeis_a391632
import Mathlib

/-! Proof of A391632 g.f.: mutual-visibility sets of And(n) are counted by closed walks of a
five-state automaton (unique closed run), so a(n) = trace(Az^(3n-1)) for n >= 2, and
Az * q(Az^3) = 0 gives the recurrence. -/

namespace A391632P

open Finset OMA.S_oeis_a391632

def dl (q : Fin 5) (b : Bool) : Option (Fin 5) :=
  if b then ![some 1, some 2, none, some 1, some 2] q else ![some 0, some 0, some 3, some 4, some 0] q

theorem path {R : Type*} [CommSemiring R] {Q : Type*} [Fintype Q] [DecidableEq Q]
    (A : Matrix Q Q R) : ∀ (L : ℕ) (a b : Q), (A ^ L) a b =
      ∑ f : Fin (L + 1) → Q, if f 0 = a ∧ f (Fin.last L) = b then
        ∏ i : Fin L, A (f i.castSucc) (f i.succ) else 0 := by
  intro L
  induction L with
  | zero =>
    intro a b
    rw [pow_zero, Matrix.one_apply, Finset.sum_eq_single (fun _ => a)]
    · by_cases h : a = b <;> simp [h]
    · intro f _ hf; rw [if_neg]; rintro ⟨h1, -⟩; apply hf; funext i
      rw [Fin.fin_one_eq_zero i]; exact h1
    · simp
  | succ L ih =>
    intro a b
    rw [pow_succ', Matrix.mul_apply]
    simp_rw [ih]
    rw [← (Fin.consEquiv fun _ => Q).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, Fin.cons_zero]
    symm
    rw [Finset.sum_eq_single a]
    · simp only [Finset.mul_sum]
      symm
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [Finset.sum_eq_single (g 0)]
      · rw [Fin.prod_univ_succ]
        have h1 : ∀ i : Fin L, (Fin.cons a g : Fin (L+2) → Q) i.succ.castSucc = g i.castSucc := by
          intro i; rw [← Fin.succ_castSucc, Fin.cons_succ]
        have h2 : (Fin.cons a g : Fin (L+2) → Q) (Fin.last (L+1)) = g (Fin.last L) := by
          rw [← Fin.succ_last, Fin.cons_succ]
        simp only [h1, h2, Fin.cons_succ, Fin.castSucc_zero, Fin.cons_zero, true_and]
        by_cases hb : g (Fin.last L) = b
        · simp [hb]
        · simp [hb]
      · intro c _ hc; simp [Ne.symm hc]
      · simp
    · intro x _ hx; simp [hx]
    · simp

theorem cyc {R : Type*} [CommSemiring R] {Q : Type*} [Fintype Q] [DecidableEq Q]
    (A : Matrix Q Q R) (L : ℕ) :
    ∑ s : Fin (L + 1) → Q, ∏ p : Fin (L + 1), A (s p) (s (p + 1)) = Matrix.trace (A ^ (L + 1)) := by
  rw [Matrix.trace, pow_succ]
  simp only [Matrix.diag_apply, Matrix.mul_apply, path, Finset.sum_mul]
  symm
  conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_eq_single (s 0), Finset.sum_eq_single (s (Fin.last L))]
  · simp only [and_self, if_true]
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.coeSucc_eq_succ, Fin.last_add_one]
  · intro c _ hc; simp [Ne.symm hc]
  · simp
  · intro c _ hc
    refine Finset.sum_eq_zero fun b _ => ?_
    simp [Ne.symm hc]
  · simp

def Az : Matrix (Fin 5) (Fin 5) ℤ := fun a c => if dl a false = some c ∨ dl a true = some c then 1 else 0

def M3 : Matrix (Fin 5) (Fin 5) ℤ := Matrix.of ![![3, 2, 1, 1, 0], ![2, 2, 1, 0, 1], ![2, 0, 2, 0, 0], ![2, 2, 0, 2, 0], ![2, 2, 1, 0, 1]]

theorem hM3 : Az ^ 3 = M3 := by decide

theorem hQ : Az * ((Az ^ 3) ^ 4 - 10 • (Az ^ 3) ^ 3 + 29 • (Az ^ 3) ^ 2 - 32 • Az ^ 3 + 8 • (1 : Matrix (Fin 5) (Fin 5) ℤ)) = 0 := by
  rw [hM3]; decide

theorem rec4 (m : ℕ) : Matrix.trace (Az ^ (3 * (m + 4) + 2)) = 10 * Matrix.trace (Az ^ (3 * (m + 3) + 2))
    - 29 * Matrix.trace (Az ^ (3 * (m + 2) + 2)) + 32 * Matrix.trace (Az ^ (3 * (m + 1) + 2))
    - 8 * Matrix.trace (Az ^ (3 * m + 2)) := by
  have h := congrArg (fun X => Matrix.trace (Az ^ (3 * m + 1) * X)) hQ
  simp only [mul_sub, mul_add, mul_smul_comm, ← pow_mul, ← pow_succ', ← pow_add, mul_one, Matrix.trace_sub,
    Matrix.trace_add, Matrix.trace_smul, mul_zero, Matrix.trace_zero] at h
  simp only [nsmul_eq_mul, ← pow_succ] at h
  rw [show 3 * (m + 4) + 2 = 3 * m + 1 + (3 * 4 + 1) by ring, show 3 * (m + 3) + 2 = 3 * m + 1 + (3 * 3 + 1) by ring,
    show 3 * (m + 2) + 2 = 3 * m + 1 + (3 * 2 + 1) by ring, show 3 * (m + 1) + 2 = 3 * m + 1 + (3 + 1) by ring,
    show 3 * m + 2 = 3 * m + 1 + 1 by ring]
  push_cast at h
  linear_combination h

variable {N : ℕ}


def Qc (w : ZMod N → Bool) : Prop :=
  ∀ (u : ZMod N) (k : ℕ), 3 * k + 2 < N → w u = true → w (u + ((3 * k + 2 : ℕ) : ZMod N)) = true →
    ∃ j ≤ k, w (u + ((3 * j + 1 : ℕ) : ZMod N)) = false

def Lab (w : ZMod N → Bool) (s : ZMod N → Fin 5) : Prop := ∀ p, dl (s p) (w p) = some (s (p + 1))

theorem dA1 : ∀ a b c : Fin 5, dl a true = some b → dl b true = some c → c = 2 := by decide
theorem dA2 : ∀ (b : Bool) (c : Fin 5), dl 2 b = some c → b = false ∧ c = 3 := by decide
theorem dA3 : ∀ (x : Bool) (d e : Fin 5), dl 3 x = some d → dl d true = some e → e = 2 := by decide

theorem lab_Q (w : ZMod N → Bool) (s : ZMod N → Fin 5) (hl : Lab w s) : Qc w := by
  intro u k _ hu hv
  by_contra hne
  have hw : ∀ j ≤ k, w (u + ((3 * j + 1 : ℕ) : ZMod N)) = true := fun j hj => by
    by_contra h; exact hne ⟨j, hj, by simpa using h⟩
  have key : ∀ j ≤ k, s (u + ((3 * j + 2 : ℕ) : ZMod N)) = 2 := by
    intro j
    induction j with
    | zero =>
      intro _
      have h0 := hl u
      rw [hu] at h0
      have h1 := hl (u + 1)
      have hw0 := hw 0 (Nat.zero_le _)
      rw [show u + ((3 * 0 + 1 : ℕ) : ZMod N) = u + 1 by push_cast; ring] at hw0
      rw [hw0] at h1
      rw [show u + ((3 * 0 + 2 : ℕ) : ZMod N) = u + 1 + 1 by push_cast; ring]
      exact dA1 _ _ _ h0 h1
    | succ j ih =>
      intro hj
      have e := ih (by omega)
      set p := u + ((3 * j + 2 : ℕ) : ZMod N) with hp
      have h0 := hl p
      rw [e] at h0
      obtain ⟨-, h0'⟩ := dA2 _ _ h0
      have h1 := hl (p + 1)
      rw [h0'] at h1
      have h2 := hl (p + 1 + 1)
      have hw1 := hw (j + 1) hj
      rw [show u + ((3 * (j + 1) + 1 : ℕ) : ZMod N) = p + 1 + 1 by rw [hp]; push_cast; ring] at hw1
      rw [hw1] at h2
      rw [show u + ((3 * (j + 1) + 2 : ℕ) : ZMod N) = p + 1 + 1 + 1 by rw [hp]; push_cast; ring]
      exact dA3 _ _ _ h1 h2
  have := hl (u + ((3 * k + 2 : ℕ) : ZMod N))
  rw [key k le_rfl, hv] at this
  simp [dl] at this



def armed (w : ZMod N → Bool) (p : ZMod N) : Prop :=
  ∃ k : ℕ, w (p - ((3 * k + 1 : ℕ) : ZMod N)) = true ∧ w (p - ((3 * k + 2 : ℕ) : ZMod N)) = true ∧
    ∀ j < k, w (p - ((3 * j + 1 : ℕ) : ZMod N)) = true ∧ w (p - ((3 * j + 2 : ℕ) : ZMod N)) = false ∧
      w (p - ((3 * j + 3 : ℕ) : ZMod N)) = false

theorem F1 (w : ZMod N → Bool) (p : ZMod N) : armed w (p + 1) ↔
    w p = true ∧ (w (p - 1) = true ∨ (w (p - 1) = false ∧ w (p - 2) = false ∧ armed w (p - 2))) := by
  constructor
  · rintro ⟨k, h1, h2, h3⟩
    cases k with
    | zero =>
      rw [show p + 1 - ((3 * 0 + 1 : ℕ) : ZMod N) = p by push_cast; ring] at h1
      rw [show p + 1 - ((3 * 0 + 2 : ℕ) : ZMod N) = p - 1 by push_cast; ring] at h2
      exact ⟨h1, Or.inl h2⟩
    | succ k =>
      obtain ⟨g1, g2, g3⟩ := h3 0 (Nat.succ_pos _)
      rw [show p + 1 - ((3 * 0 + 1 : ℕ) : ZMod N) = p by push_cast; ring] at g1
      rw [show p + 1 - ((3 * 0 + 2 : ℕ) : ZMod N) = p - 1 by push_cast; ring] at g2
      rw [show p + 1 - ((3 * 0 + 3 : ℕ) : ZMod N) = p - 2 by push_cast; ring] at g3
      refine ⟨g1, Or.inr ⟨g2, g3, k, ?_, ?_, ?_⟩⟩
      · rw [show p - 2 - ((3 * k + 1 : ℕ) : ZMod N) = p + 1 - ((3 * (k + 1) + 1 : ℕ) : ZMod N) by
          push_cast; ring]; exact h1
      · rw [show p - 2 - ((3 * k + 2 : ℕ) : ZMod N) = p + 1 - ((3 * (k + 1) + 2 : ℕ) : ZMod N) by
          push_cast; ring]; exact h2
      · intro j hj
        obtain ⟨e1, e2, e3⟩ := h3 (j + 1) (by omega)
        refine ⟨?_, ?_, ?_⟩
        · rw [show p - 2 - ((3 * j + 1 : ℕ) : ZMod N) = p + 1 - ((3 * (j + 1) + 1 : ℕ) : ZMod N) by
            push_cast; ring]; exact e1
        · rw [show p - 2 - ((3 * j + 2 : ℕ) : ZMod N) = p + 1 - ((3 * (j + 1) + 2 : ℕ) : ZMod N) by
            push_cast; ring]; exact e2
        · rw [show p - 2 - ((3 * j + 3 : ℕ) : ZMod N) = p + 1 - ((3 * (j + 1) + 3 : ℕ) : ZMod N) by
            push_cast; ring]; exact e3
  · rintro ⟨g0, g | ⟨g1, g2, k, h1, h2, h3⟩⟩
    · refine ⟨0, ?_, ?_, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
      · rw [show p + 1 - ((3 * 0 + 1 : ℕ) : ZMod N) = p by push_cast; ring]; exact g0
      · rw [show p + 1 - ((3 * 0 + 2 : ℕ) : ZMod N) = p - 1 by push_cast; ring]; exact g
    · refine ⟨k + 1, ?_, ?_, ?_⟩
      · rw [show p + 1 - ((3 * (k + 1) + 1 : ℕ) : ZMod N) = p - 2 - ((3 * k + 1 : ℕ) : ZMod N) by
          push_cast; ring]; exact h1
      · rw [show p + 1 - ((3 * (k + 1) + 2 : ℕ) : ZMod N) = p - 2 - ((3 * k + 2 : ℕ) : ZMod N) by
          push_cast; ring]; exact h2
      · intro j hj
        cases j with
        | zero =>
          refine ⟨?_, ?_, ?_⟩
          · rw [show p + 1 - ((3 * 0 + 1 : ℕ) : ZMod N) = p by push_cast; ring]; exact g0
          · rw [show p + 1 - ((3 * 0 + 2 : ℕ) : ZMod N) = p - 1 by push_cast; ring]; exact g1
          · rw [show p + 1 - ((3 * 0 + 3 : ℕ) : ZMod N) = p - 2 by push_cast; ring]; exact g2
        | succ j =>
          obtain ⟨e1, e2, e3⟩ := h3 j (by omega)
          refine ⟨?_, ?_, ?_⟩
          · rw [show p + 1 - ((3 * (j + 1) + 1 : ℕ) : ZMod N) = p - 2 - ((3 * j + 1 : ℕ) : ZMod N) by
              push_cast; ring]; exact e1
          · rw [show p + 1 - ((3 * (j + 1) + 2 : ℕ) : ZMod N) = p - 2 - ((3 * j + 2 : ℕ) : ZMod N) by
              push_cast; ring]; exact e2
          · rw [show p + 1 - ((3 * (j + 1) + 3 : ℕ) : ZMod N) = p - 2 - ((3 * j + 3 : ℕ) : ZMod N) by
              push_cast; ring]; exact e3

theorem F2 (w : ZMod N → Bool) (p : ZMod N) (h : armed w p) : w (p - 1) = true := by
  obtain ⟨k, h1, h2, h3⟩ := h
  cases k with
  | zero => rw [show p - ((3 * 0 + 1 : ℕ) : ZMod N) = p - 1 by push_cast; ring] at h1; exact h1
  | succ k =>
    have := (h3 0 (Nat.succ_pos _)).1
    rw [show p - ((3 * 0 + 1 : ℕ) : ZMod N) = p - 1 by push_cast; ring] at this; exact this

theorem F3 [NeZero N] (m : ℕ) (hN : N = 3 * m + 2) (hm : 1 ≤ m) (w : ZMod N → Bool) (hQ : Qc w)
    (p : ZMod N) (h : armed w p) : w p = false := by
  by_contra hp
  simp only [Bool.not_eq_false] at hp
  have hz : ((3 * m + 2 : ℕ) : ZMod N) = 0 := by rw [← hN]; exact ZMod.natCast_self N
  have hw1 := F2 w p h
  obtain ⟨k, h1, h2, h3⟩ := h
  rcases lt_trichotomy k m with hk | hk | hk
  · obtain ⟨j, hj, hj'⟩ := hQ (p - ((3 * k + 2 : ℕ) : ZMod N)) k (by omega) h2
      (by rw [sub_add_cancel]; exact hp)
    obtain ⟨i, rfl⟩ : ∃ i, k = j + i := ⟨k - j, by omega⟩
    rw [show p - ((3 * (j + i) + 2 : ℕ) : ZMod N) + ((3 * j + 1 : ℕ) : ZMod N)
      = p - ((3 * i + 1 : ℕ) : ZMod N) by push_cast; ring] at hj'
    rcases Nat.lt_or_ge i (j + i) with hi | hi
    · rw [(h3 i hi).1] at hj'; exact absurd hj' (by simp)
    · obtain rfl : j = 0 := by omega
      simp only [zero_add] at h1
      rw [h1] at hj'; exact absurd hj' (by simp)
  · subst hk
    rw [show p - ((3 * k + 1 : ℕ) : ZMod N) = p + 1 - ((3 * k + 2 : ℕ) : ZMod N) by push_cast; ring,
      hz, sub_zero] at h1
    obtain ⟨j, hj, hj'⟩ := hQ (p - 1) 0 (by omega) hw1
      (by rw [show p - 1 + ((3 * 0 + 2 : ℕ) : ZMod N) = p + 1 by push_cast; ring]; exact h1)
    obtain rfl : j = 0 := by omega
    rw [show p - 1 + ((3 * 0 + 1 : ℕ) : ZMod N) = p by push_cast; ring, hp] at hj'
    exact absurd hj' (by simp)
  · have := (h3 m hk).2.1
    rw [hz, sub_zero, hp] at this
    exact absurd this (by simp)

theorem core : ∀ A0 A1 A2 b0 b1 b2 : Bool, (A0 → b1) → (A1 → b2) → (A0 → b0 = false) →
    (A1 → b1 = false) → (A2 → b2 = false) →
    dl (if A0 then 2 else if b1 then 1 else if A1 then 3 else if A2 && !b2 then 4 else 0) b0 =
      some (if (b0 && (b1 || (!b1 && !b2 && A2))) then 2 else if b0 then 1 else if A0 then 3 else
        if A1 && !b1 then 4 else 0) := by decide

open Classical in
noncomputable def st (w : ZMod N → Bool) (p : ZMod N) : Fin 5 :=
  if decide (armed w p) then 2 else if w (p - 1) then 1 else if decide (armed w (p - 1)) then 3 else
    if decide (armed w (p - 2)) && !w (p - 2) then 4 else 0

theorem Q_lab [NeZero N] (m : ℕ) (hN : N = 3 * m + 2) (hm : 1 ≤ m) (w : ZMod N → Bool) (hQ : Qc w) :
    Lab w (st w) := by
  classical
  intro p
  have e1 : p + 1 - 1 = p := by ring
  have e2 : p + 1 - 2 = p - 1 := by ring
  have e3 : p - 1 - 1 = p - 2 := by ring
  have hf1 := F1 w p
  have g0 := F2 w p
  have g1 := F2 w (p - 1)
  rw [e3] at g1
  have k0 := F3 m hN hm w hQ p
  have k1 := F3 m hN hm w hQ (p - 1)
  have k2 := F3 m hN hm w hQ (p - 2)
  have hc := core (decide (armed w p)) (decide (armed w (p - 1))) (decide (armed w (p - 2)))
    (w p) (w (p - 1)) (w (p - 2)) (by simpa using g0) (by simpa using g1) (by simpa using k0)
    (by simpa using k1) (by simpa using k2)
  unfold st
  rw [e1, e2]
  convert hc using 3
  rw [hf1]
  cases w p <;> cases w (p - 1) <;> cases w (p - 2) <;> simp



def cls (a b : Fin 5) : ℕ :=
  if (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) then 0 else if (a = 0 ∧ b = 3) ∨ (a = 3 ∧ b = 0) then 1
  else if (a = 0 ∧ b = 4) ∨ (a = 4 ∧ b = 0) then 2 else 3

theorem Lc1 : ∀ (a b a' b' a'' b'' : Fin 5) (x y : Bool), dl a x = some a' → dl b x = some b' →
    dl a' y = some a'' → dl b' y = some b'' → a'' ≠ b'' → cls a'' b'' < 3 := by decide

theorem Lc2 : ∀ (a b a' b' : Fin 5) (x : Bool), cls a b < 3 → dl a x = some a' → dl b x = some b' →
    a' ≠ b' → cls a' b' = (cls a b + 1) % 3 := by decide

theorem lab_uniq [NeZero N] (m : ℕ) (hN : N = 3 * m + 2) (w : ZMod N → Bool) (s t : ZMod N → Fin 5)
    (hs : Lab w s) (ht : Lab w t) : s = t := by
  have prop : ∀ p, s p = t p → ∀ i : ℕ, s (p + i) = t (p + i) := by
    intro p hp i
    induction i with
    | zero => simpa using hp
    | succ i ih =>
      have a1 := hs (p + i)
      have a2 := ht (p + i)
      rw [ih, a2] at a1
      push_cast
      rw [← add_assoc]
      exact (Option.some_injective _ a1).symm
  by_contra hne
  have hall : ∀ p, s p ≠ t p := by
    intro p hp
    apply hne
    funext q
    have := prop p hp (q - p).val
    rwa [ZMod.natCast_zmod_val, add_sub_cancel] at this
  have hc : ∀ p, cls (s p) (t p) < 3 := by
    intro p
    have := Lc1 _ _ _ _ _ _ _ _ (hs (p - 2)) (ht (p - 2)) (hs (p - 2 + 1)) (ht (p - 2 + 1))
    rw [show p - 2 + 1 + 1 = p by ring] at this
    exact this (hall p)
  have step : ∀ p, cls (s (p + 1)) (t (p + 1)) = (cls (s p) (t p) + 1) % 3 := fun p =>
    Lc2 _ _ _ _ _ (hc p) (hs p) (ht p) (hall (p + 1))
  have iter : ∀ i : ℕ, cls (s (0 + i)) (t (0 + i)) = (cls (s 0) (t 0) + i) % 3 := by
    intro i
    induction i with
    | zero => simp [Nat.mod_eq_of_lt (hc 0)]
    | succ i ih =>
      push_cast
      rw [← add_assoc, step, ih]
      omega
  have := iter N
  rw [ZMod.natCast_self, add_zero] at this
  have := hc 0
  omega



theorem dist_two {V : Type*} (G : SimpleGraph V) {u v w : V} (huv : u ≠ v) (hn : ¬ G.Adj u v)
    (h1 : G.Adj u w) (h2 : G.Adj w v) : G.dist u v = 2 := by
  let p : G.Walk u v := .cons h1 (.cons h2 .nil)
  have hle := SimpleGraph.dist_le p
  have h0 : G.dist u v ≠ 0 := fun h => huv ((p.reachable.dist_eq_zero_iff).1 h)
  have h1' : G.dist u v ≠ 1 := fun h => hn (SimpleGraph.dist_eq_one_iff_adj.1 h)
  simp [p] at hle
  omega

theorem mv_iff {V : Type*} (G : SimpleGraph V) (S : Finset V)
    (hd : ∀ u v, u ≠ v → ¬ G.Adj u v → ∃ w, G.Adj u w ∧ G.Adj w v) :
    IsMutualVisibilitySet G S ↔
      ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ G.Adj u v → ∃ w, w ∉ S ∧ G.Adj u w ∧ G.Adj w v := by
  constructor
  · intro h u hu v hv huv hn
    obtain ⟨w0, hw1, hw2⟩ := hd u v huv hn
    obtain ⟨p, hl, hi⟩ := h u hu v hv huv
    rw [dist_two G huv hn hw1 hw2] at hl
    cases p with
    | nil => simp at hl
    | cons h1 p' =>
      cases p' with
      | nil => simp at hl
      | cons h2 p'' =>
        cases p'' with
        | nil => exact ⟨_, hi _ (by simp), h1, h2⟩
        | cons h3 q => simp at hl
  · intro h u hu v hv huv
    by_cases ha : G.Adj u v
    · refine ⟨.cons ha .nil, ?_, ?_⟩
      · rw [SimpleGraph.dist_eq_one_iff_adj.2 ha]; rfl
      · simp
    · obtain ⟨w, hw, h1, h2⟩ := h u hu v hv huv ha
      refine ⟨.cons h1 (.cons h2 .nil), ?_, ?_⟩
      · rw [dist_two G huv ha h1 h2]; rfl
      · simpa using hw



def Ga (N : ℕ) : SimpleGraph (ZMod N) := SimpleGraph.fromRel fun u v => (v - u).val % 3 = 1

theorem val_neg' [NeZero N] (a : ZMod N) (h : a ≠ 0) : (-a).val = N - a.val := by
  haveI : NeZero a := ⟨h⟩
  exact ZMod.val_neg_of_ne_zero a

theorem adj_iff [NeZero N] (m : ℕ) (hN : N = 3 * m + 2) (u v : ZMod N) :
    (Ga N).Adj u v ↔ u ≠ v ∧ (v - u).val % 3 = 1 := by
  rw [Ga, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨h, h1 | h1⟩
    · exact ⟨h, h1⟩
    · refine ⟨h, ?_⟩
      have hne : v - u ≠ 0 := sub_ne_zero.2 (Ne.symm h)
      rw [show u - v = -(v - u) by ring, val_neg' _ hne] at h1
      have := ZMod.val_lt (v - u)
      omega
  · rintro ⟨h, h1⟩; exact ⟨h, Or.inl h1⟩

theorem val_cast_lt [NeZero N] {x : ℕ} (hx : x < N) : ((x : ℕ) : ZMod N).val = x := by
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hx]

theorem case2 [NeZero N] (m : ℕ) (hN : N = 3 * m + 2) (S : Finset (ZMod N))
    (hQ : Qc (fun p => decide (p ∈ S))) (u v : ZMod N) (hu : u ∈ S) (hv : v ∈ S)
    (hd : (v - u).val % 3 = 2) : ∃ w, w ∉ S ∧ (Ga N).Adj u w ∧ (Ga N).Adj w v := by
  obtain ⟨k, hk⟩ : ∃ k, (v - u).val = 3 * k + 2 := ⟨(v - u).val / 3, by omega⟩
  have hlt := ZMod.val_lt (v - u)
  have hv' : v = u + ((3 * k + 2 : ℕ) : ZMod N) := by
    rw [← hk, ZMod.natCast_zmod_val]; ring
  obtain ⟨j, hj, hj'⟩ := hQ u k (by omega) (by simpa using hu) (by rw [← hv']; simpa using hv)
  refine ⟨u + ((3 * j + 1 : ℕ) : ZMod N), by simpa using hj', ?_, ?_⟩
  · rw [adj_iff m hN, add_sub_cancel_left, val_cast_lt (by omega)]
    refine ⟨fun h => ?_, by omega⟩
    have : ((3 * j + 1 : ℕ) : ZMod N) = 0 := by
      have := congrArg (· - u) h; simpa using this.symm
    have := congrArg ZMod.val this
    rw [val_cast_lt (by omega), ZMod.val_zero] at this; omega
  · have e : v - (u + ((3 * j + 1 : ℕ) : ZMod N)) = ((3 * (k - j) + 1 : ℕ) : ZMod N) := by
      rw [hv']; rw [show 3 * k + 2 = (3 * (k - j) + 1) + (3 * j + 1) by omega]; push_cast; ring
    rw [adj_iff m hN, e, val_cast_lt (by omega)]
    refine ⟨fun h => ?_, by omega⟩
    have : ((3 * (k - j) + 1 : ℕ) : ZMod N) = 0 := by rw [← e, h, sub_self]
    have := congrArg ZMod.val this
    rw [val_cast_lt (by omega), ZMod.val_zero] at this; omega

theorem pc_iff [NeZero N] (m : ℕ) (hN : N = 3 * m + 2) (S : Finset (ZMod N)) :
    (∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ (Ga N).Adj u v → ∃ w, w ∉ S ∧ (Ga N).Adj u w ∧ (Ga N).Adj w v) ↔
      Qc (fun p => decide (p ∈ S)) := by
  constructor
  · intro h u k hk hu hv
    simp only [decide_eq_true_eq] at hu hv
    set v := u + ((3 * k + 2 : ℕ) : ZMod N) with hvdef
    have hvu : v - u = ((3 * k + 2 : ℕ) : ZMod N) := by rw [hvdef]; ring
    have hval : (v - u).val = 3 * k + 2 := by rw [hvu, val_cast_lt hk]
    have huv : u ≠ v := by
      intro h'; rw [h', sub_self, ZMod.val_zero] at hval; omega
    have hn : ¬ (Ga N).Adj u v := by
      rw [adj_iff m hN]; rintro ⟨-, h'⟩; omega
    obtain ⟨w, hw, h1, h2⟩ := h u hu v hv huv hn
    rw [adj_iff m hN] at h1 h2
    set x := (w - u).val with hx
    have hxlt := ZMod.val_lt (w - u)
    have hwx : w = u + (x : ZMod N) := by rw [hx, ZMod.natCast_zmod_val]; ring
    have hxk : x < 3 * k + 2 := by
      by_contra hc
      have hne : x ≠ 3 * k + 2 := by omega
      have e : v - w = ((3 * k + 2 + N - x : ℕ) : ZMod N) := by
        rw [hwx, hvdef, Nat.cast_sub (by omega)]; push_cast; rw [ZMod.natCast_self]; ring
      rw [e, val_cast_lt (by omega)] at h2
      omega
    refine ⟨x / 3, by omega, ?_⟩
    rw [show 3 * (x / 3) + 1 = x by omega, ← hwx]
    simpa using hw
  · intro hQ u hu v hv huv hn
    have hd0 : (v - u) ≠ 0 := sub_ne_zero.2 (Ne.symm huv)
    have hv0 : (v - u).val ≠ 0 := fun h => hd0 ((ZMod.val_eq_zero _).1 h)
    have hlt := ZMod.val_lt (v - u)
    have h1 : (v - u).val % 3 ≠ 1 := fun h => hn ((adj_iff m hN u v).2 ⟨huv, h⟩)
    rcases (by omega : (v - u).val % 3 = 2 ∨ (v - u).val % 3 = 0) with h2 | h0
    · exact case2 m hN S hQ u v hu hv h2
    · have e : (u - v).val = N - (v - u).val := by
        rw [show u - v = -(v - u) by ring, val_neg' _ hd0]
      obtain ⟨w, hw, a1, a2⟩ := case2 m hN S hQ v u hv hu (by omega)
      exact ⟨w, hw, a2.symm, a1.symm⟩


theorem wOf_lem : ∀ (a b : Fin 5) (x : Bool), dl a x = some b → x = decide (b = 1 ∨ b = 2) := by decide

def wOf (s : ZMod N → Fin 5) (p : ZMod N) : Bool := decide (s (p + 1) = 1 ∨ s (p + 1) = 2)

theorem diam2 [NeZero N] (m : ℕ) (hN : N = 3 * m + 2) (u v : ZMod N) (hd : (v - u).val % 3 = 2) :
    ∃ w, (Ga N).Adj u w ∧ (Ga N).Adj w v := by
  have hlt := ZMod.val_lt (v - u)
  set d := (v - u).val with hdd
  have hv : v = u + (d : ZMod N) := by rw [hdd, ZMod.natCast_zmod_val]; ring
  refine ⟨u + ((1 : ℕ) : ZMod N), ?_, ?_⟩
  · rw [adj_iff m hN, add_sub_cancel_left, val_cast_lt (by omega)]
    refine ⟨fun h => ?_, by omega⟩
    have : ((1 : ℕ) : ZMod N) = 0 := by
      have := congrArg (· - u) h; simpa using this.symm
    have := congrArg ZMod.val this
    rw [val_cast_lt (by omega), ZMod.val_zero] at this; omega
  · have e : v - (u + ((1 : ℕ) : ZMod N)) = ((d - 1 : ℕ) : ZMod N) := by
      rw [hv, Nat.cast_sub (by omega)]; ring
    rw [adj_iff m hN, e, val_cast_lt (by omega)]
    refine ⟨fun h => ?_, by omega⟩
    have : ((d - 1 : ℕ) : ZMod N) = 0 := by rw [← e, h, sub_self]
    have := congrArg ZMod.val this
    rw [val_cast_lt (by omega), ZMod.val_zero] at this; omega

theorem diam [NeZero N] (m : ℕ) (hN : N = 3 * m + 2) (u v : ZMod N) (huv : u ≠ v)
    (hn : ¬ (Ga N).Adj u v) : ∃ w, (Ga N).Adj u w ∧ (Ga N).Adj w v := by
  have hd0 : (v - u) ≠ 0 := sub_ne_zero.2 (Ne.symm huv)
  have hv0 : (v - u).val ≠ 0 := fun h => hd0 ((ZMod.val_eq_zero _).1 h)
  have hlt := ZMod.val_lt (v - u)
  have h1 : (v - u).val % 3 ≠ 1 := fun h => hn ((adj_iff m hN u v).2 ⟨huv, h⟩)
  rcases (by omega : (v - u).val % 3 = 2 ∨ (v - u).val % 3 = 0) with h2 | h0
  · exact diam2 m hN u v h2
  · have e : (u - v).val = N - (v - u).val := by
      rw [show u - v = -(v - u) by ring, val_neg' _ hd0]
    obtain ⟨w, a1, a2⟩ := diam2 m hN v u (by omega)
    exact ⟨w, a2.symm, a1.symm⟩

theorem mv_Q [NeZero N] (m : ℕ) (hN : N = 3 * m + 2) (S : Finset (ZMod N)) :
    IsMutualVisibilitySet (Ga N) S ↔ Qc (fun p => decide (p ∈ S)) := by
  rw [mv_iff (Ga N) S (diam m hN), pc_iff m hN]

open Classical in
theorem count [NeZero N] (m : ℕ) (hN : N = 3 * m + 2) (hm : 1 ≤ m) :
    ((Finset.univ.filter fun S : Finset (ZMod N) => IsMutualVisibilitySet (Ga N) S).card : ℤ) =
      ∑ s : ZMod N → Fin 5, ∏ p, Az (s p) (s (p + 1)) := by
  classical
  have hlw : ∀ (w : ZMod N → Bool) s, Lab w s → w = wOf s := by
    intro w s hl; funext p; exact wOf_lem _ _ _ (hl p)
  have hEl : ∀ s : ZMod N → Fin 5, (∀ p, dl (s p) false = some (s (p + 1)) ∨ dl (s p) true = some (s (p + 1))) →
      Lab (wOf s) s := by
    intro s h p
    rcases h p with h' | h'
    · have := wOf_lem _ _ _ h'; unfold wOf; rw [← this]; exact h'
    · have := wOf_lem _ _ _ h'; unfold wOf; rw [← this]; exact h'
  have hlE : ∀ (w : ZMod N → Bool) s, Lab w s →
      ∀ p, dl (s p) false = some (s (p + 1)) ∨ dl (s p) true = some (s (p + 1)) := by
    intro w s hl p
    have := hl p
    cases hw : w p
    · rw [hw] at this; exact Or.inl this
    · rw [hw] at this; exact Or.inr this
  let i : (ZMod N → Fin 5) → Finset (ZMod N) := fun s => Finset.univ.filter fun p => wOf s p = true
  have hi : ∀ s, (fun p => decide (p ∈ i s)) = wOf s := by
    intro s; funext p; simp [i]
  have hcard : (Finset.univ.filter fun s : ZMod N → Fin 5 =>
      ∀ p, dl (s p) false = some (s (p + 1)) ∨ dl (s p) true = some (s (p + 1))).card =
      (Finset.univ.filter fun S : Finset (ZMod N) => IsMutualVisibilitySet (Ga N) S).card := by
    apply Finset.card_nbij i
    · intro s hs
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hs ⊢
      rw [mv_Q m hN, hi]
      exact lab_Q _ _ (hEl s hs)
    · intro s hs t ht hst
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hs ht
      have e : wOf s = wOf t := by rw [← hi s, ← hi t, hst]
      have h1 := hEl s hs
      have h2 := hEl t ht
      rw [e] at h1
      exact lab_uniq m hN _ _ _ h1 h2
    · intro S hS
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hS
      rw [mv_Q m hN] at hS
      have hl := Q_lab m hN hm _ hS
      refine ⟨st (fun p => decide (p ∈ S)), ?_, ?_⟩
      · simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
        exact hlE _ _ hl
      · have := hlw _ _ hl
        ext p
        have hp := congrFun this p
        simp only [i, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← hp]; simp
  rw [← hcard, Finset.natCast_card_filter]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [Az]
  rw [Fintype.prod_boole]

theorem trace_eq (k : ℕ) : ∑ s : ZMod (k + 1) → Fin 5, ∏ p, Az (s p) (s (p + 1)) =
    Matrix.trace (Az ^ (k + 1)) := cyc Az k

open Classical in
theorem cnt_fin (k : ℕ) :
    (Finset.univ.filter fun S : Finset (Fin (k + 1)) => IsMutualVisibilitySet
      (SimpleGraph.fromRel fun u v : Fin (k + 1) => (v - u).val % 3 = 1) S).card =
    (Finset.univ.filter fun S : Finset (ZMod (k + 1)) => IsMutualVisibilitySet (Ga (k + 1)) S).card := rfl

theorem a_eq (n : ℕ) (hn : 2 ≤ n) : (a n : ℤ) = Matrix.trace (Az ^ (3 * n - 1)) := by
  classical
  obtain ⟨k, hk⟩ : ∃ k, 3 * n - 1 = k + 1 := ⟨3 * n - 2, by omega⟩
  have key : ∀ N (hN : N = k + 1),
      ((Finset.univ.filter fun S : Finset (Fin N) => IsMutualVisibilitySet
        (SimpleGraph.fromRel fun u v : Fin N => (v - u).val % 3 = 1) S).card : ℤ) =
      Matrix.trace (Az ^ N) := by
    intro N hN
    subst hN
    rw [cnt_fin, count (n - 1) (by omega) (by omega), trace_eq]
  rw [← key _ hk]
  unfold a andrasfai
  congr 2

theorem a_one : a 1 = 4 := by
  classical
  unfold a
  rw [Finset.filter_true_of_mem]
  · simp
  · intro S _ u _ v _ huv
    have h : ∀ u v : Fin 2, u ≠ v → (u ≠ v ∧ ((v - u).val % 3 = 1 ∨ (u - v).val % 3 = 1)) := by
      decide
    have hadj : (andrasfai 1).Adj u v := by
      rw [andrasfai, SimpleGraph.fromRel_adj]; exact h u v huv
    exact ⟨hadj.toWalk, by rw [SimpleGraph.dist_eq_one_iff_adj.2 hadj]; rfl, by simp⟩

theorem tr_small (j : ℕ) : Matrix.trace (Az ^ (3 * j + 2)) = Matrix.trace (M3 ^ j * Az ^ 2) := by
  rw [pow_add, pow_mul, hM3]

theorem gf : (1 - 10 * PowerSeries.X + 29 * PowerSeries.X ^ 2 - 32 * PowerSeries.X ^ 3 +
      8 * PowerSeries.X ^ 4 : PowerSeries ℤ) *
        PowerSeries.mk (fun n => if n = 0 then 0 else (a n : ℤ)) =
      PowerSeries.X * (4 - 19 * PowerSeries.X + 33 * PowerSeries.X ^ 2 - 40 * PowerSeries.X ^ 3 +
        8 * PowerSeries.X ^ 4) := by
  set b : ℕ → ℤ := fun n => if n = 0 then 0 else (a n : ℤ) with hbdef
  have hb : ∀ n, 2 ≤ n → b n = Matrix.trace (Az ^ (3 * n - 1)) := by
    intro n hn; simp only [hbdef]; rw [if_neg (by omega)]; exact a_eq n hn
  have hb0 : b 0 = 0 := by simp [hbdef]
  have hb1 : b 1 = 4 := by simp [hbdef, a_one]
  have hb2 : b 2 = 21 := by rw [hb 2 le_rfl, show 3 * 2 - 1 = 3 * 1 + 2 by rfl, tr_small]; decide
  have hb3 : b 3 = 127 := by rw [hb 3 (by omega), show 3 * 3 - 1 = 3 * 2 + 2 by rfl, tr_small]; decide
  have hb4 : b 4 = 749 := by rw [hb 4 (by omega), show 3 * 4 - 1 = 3 * 3 + 2 by rfl, tr_small]; decide
  have hb5 : b 5 = 4455 := by rw [hb 5 (by omega), show 3 * 5 - 1 = 3 * 4 + 2 by rfl, tr_small]; decide
  set F := PowerSeries.mk b with hF
  have hL : (1 - 10 * PowerSeries.X + 29 * PowerSeries.X ^ 2 - 32 * PowerSeries.X ^ 3 +
      8 * PowerSeries.X ^ 4 : PowerSeries ℤ) * F = F - (10 : ℤ) • (PowerSeries.X ^ 1 * F) +
      (29 : ℤ) • (PowerSeries.X ^ 2 * F) - (32 : ℤ) • (PowerSeries.X ^ 3 * F) +
      (8 : ℤ) • (PowerSeries.X ^ 4 * F) := by
    simp only [zsmul_eq_mul, pow_one]; push_cast; ring
  have hR : (PowerSeries.X * (4 - 19 * PowerSeries.X + 33 * PowerSeries.X ^ 2 - 40 * PowerSeries.X ^ 3 +
      8 * PowerSeries.X ^ 4) : PowerSeries ℤ) = (4 : ℤ) • PowerSeries.X ^ 1 - (19 : ℤ) • PowerSeries.X ^ 2 +
      (33 : ℤ) • PowerSeries.X ^ 3 - (40 : ℤ) • PowerSeries.X ^ 4 + (8 : ℤ) • PowerSeries.X ^ 5 := by
    simp only [zsmul_eq_mul, pow_one]; push_cast; ring
  rw [hL, hR]
  ext k
  simp only [map_add, map_sub, map_zsmul, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow,
    hF, PowerSeries.coeff_mk, smul_eq_mul]
  rcases Nat.lt_or_ge k 6 with hk | hk
  · interval_cases k <;> simp [hb0, hb1, hb2, hb3, hb4, hb5]
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 6 := ⟨k - 6, by omega⟩
    rw [if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    rw [hb _ (by omega), hb _ (by omega), hb _ (by omega), hb _ (by omega), hb _ (by omega)]
    have := rec4 (j + 1)
    rw [show 3 * (j + 6) - 1 = 3 * (j + 1 + 4) + 2 by omega, show 3 * (j + 6 - 1) - 1 = 3 * (j + 1 + 3) + 2 by omega,
      show 3 * (j + 6 - 2) - 1 = 3 * (j + 1 + 2) + 2 by omega, show 3 * (j + 6 - 3) - 1 = 3 * (j + 1 + 1) + 2 by omega,
      show 3 * (j + 6 - 4) - 1 = 3 * (j + 1) + 2 by omega]
    linarith

end A391632P

theorem OMA.solution : type_of% @OMA.S_oeis_a391632.main := A391632P.gf
