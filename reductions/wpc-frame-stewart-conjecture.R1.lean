import OMAStatements.S_wpc_frame_stewart_conjecture
import Mathlib

/-!
Frame–Stewart optimality through the triangular boundary, and a uniform lower bound beyond it.

A corner transfer is equivalent to a shortest evacuation of its smaller disks, followed
by the largest-disk move and a mirrored evacuation. A disk evacuated in one move uses a
unique final peg. A disk evacuated in two moves uses a unique unordered pair of pegs
other than the starting peg. These counts establish the sharp first linear regime and
improve its affine lower bound strictly beyond the triangular boundary.

The standard algorithm and its simplex breakpoints are discussed by Klavžar, Milutinović
and Petr (DOI: 10.1016/S0166-218X(01)00287-6) and Hinz and Parisse (DOI:
10.1080/00150517.2026.2671204). Menon (arXiv:2505.12941v5, section 11.4) asks for a
capacity argument giving the strict improvement; the two-move count here supplies one.
The residuals distinguish the next slope regime from all larger regimes.
-/

namespace OMA.R_wpc_frame_stewart_conjecture_R1

open OMA.S_wpc_frame_stewart_conjecture

/-- The first remaining simplex interval, where the recurrence has slope eight. -/
def H1 : Prop :=
  ∀ p n : ℕ, 5 ≤ p → p.choose 2 < n → n ≤ (p + 1).choose 3 →
    fs p n ≤ optMoves p n

/-- All values after the tetrahedral boundary. -/
def H2 : Prop :=
  ∀ p n : ℕ, 5 ≤ p → p.choose 2 < n → (p + 1).choose 3 < n →
    fs p n ≤ optMoves p n

open List

private theorem move_symmetric {n p : ℕ} {x y : Fin n → Fin p} (h : Move x y) :
    Move y x := by
  classical
  obtain ⟨d, b, hbc, rfl, he⟩ := h
  exact ⟨d, x d, by simpa [Function.update_self] using hbc.symm,
    by ext e; by_cases hd : e = d <;> simp [hd], fun e hel => by
      have hne : e ≠ d := ne_of_lt hel
      simpa [Function.update_of_ne hne, Function.update_self, and_comm] using he e hel⟩

private theorem move_pegs {n p : ℕ} {x y : Fin n → Fin p} (σ : Equiv.Perm (Fin p))
    (h : Move x y) : Move (σ ∘ x) (σ ∘ y) := by
  classical
  obtain ⟨d, b, hbc, rfl, he⟩ := h
  refine ⟨d, σ b, fun h => hbc (σ.injective h), ?_, ?_⟩
  · ext e
    by_cases hd : e = d <;> simp [hd, Function.comp_def]
  · intro e hel
    exact ⟨fun h => (he e hel).1 (σ.injective h), fun h => (he e hel).2 (σ.injective h)⟩

private theorem move_augment {n p : ℕ} (a : Fin p) {x y : Fin n → Fin p}
    (h : Move x y) : Move (Fin.snoc x a) (Fin.snoc y a) := by
  classical
  obtain ⟨d, b, hbc, rfl, he⟩ := h
  refine ⟨d.castSucc, b, by simpa, ?_, ?_⟩
  · ext e
    induction e using Fin.lastCases with
    | last =>
      have hh : Fin.last n ≠ d.castSucc := (Fin.castSucc_ne_last d).symm
      simp [hh]
    | cast e =>
      by_cases hd : e = d
      · subst e
        simp
      · have hh : e.castSucc ≠ d.castSucc := fun h => hd (Fin.castSucc_injective n h)
        simp [hd, hh]
  · intro e hel
    induction e using Fin.lastCases with
    | last => exact (not_lt_of_ge (Fin.le_last _ ) hel).elim
    | cast e =>
      have hlt : e < d := by simpa using hel
      simpa using he e hlt

private theorem move_restrict {n p : ℕ} {x y : Fin (n+1) → Fin p}
    (h : Move x y) (hh : x (Fin.last n) = y (Fin.last n)) :
    Move (x ∘ Fin.castSucc) (y ∘ Fin.castSucc) := by
  classical
  obtain ⟨d, b, hbc, rfl, he⟩ := h
  induction d using Fin.lastCases with
  | last => exact (hbc (by simpa using hh.symm)).elim
  | cast d =>
    refine ⟨d, b, hbc, ?_, ?_⟩
    · ext e
      by_cases hd : e = d
      · subst e
        simp [Function.comp_def]
      · have ht : e.castSucc ≠ d.castSucc := fun h => hd (Fin.castSucc_injective n h)
        simp [Function.comp_def, hd, ht]
    · intro e hel
      exact he e.castSucc (by simpa using hel)


private theorem augment_largest {n p : ℕ} {x : Fin n → Fin p} {a b : Fin p} (hab : a ≠ b)
    (hx : ∀ i, x i ≠ a ∧ x i ≠ b) : Move (Fin.snoc x a) (Fin.snoc x b) := by
  classical
  refine ⟨Fin.last n, b, by simpa using hab.symm, ?_, ?_⟩
  · ext i
    induction i using Fin.lastCases with
    | last => simp
    | cast i => simp [Fin.castSucc_ne_last]
  · intro e hel
    induction e using Fin.lastCases with
    | last => exact (lt_irrefl _ hel).elim
    | cast e => simpa using hx e

private theorem largest_changed {n p : ℕ} {x y : Fin (n+1) → Fin p} (h : Move x y)
    (hc : x (Fin.last n) ≠ y (Fin.last n)) :
    (x ∘ Fin.castSucc) = (y ∘ Fin.castSucc) ∧
    ∀ i : Fin n, x i.castSucc ≠ x (Fin.last n) ∧ x i.castSucc ≠ y (Fin.last n) := by
  classical
  obtain ⟨d, b, hbx, rfl, he⟩ := h
  induction d using Fin.lastCases with
  | last =>
    constructor
    · ext i
      simp [Fin.castSucc_ne_last]
    · intro i
      simpa using he i.castSucc (Fin.castSucc_lt_last i)
  | cast d =>
    exact (hc (by simp [(Fin.castSucc_ne_last d).symm])).elim

private inductive Paths {α : Type*} (R : α → α → Prop) : ℕ → α → α → Prop
  | nil (x : α) : Paths R 0 x x
  | cons {m : ℕ} {x y z : α} : R x y → Paths R m y z → Paths R (m+1) x z

namespace Paths

private theorem append {α : Type*} {R : α → α → Prop} {m k : ℕ} {x y z : α}
    (h : Paths R m x y) (h' : Paths R k y z) : Paths R (m+k) x z := by
  induction h with
  | nil => simpa using h'
  | cons h _ ih => rw [Nat.succ_add]; exact .cons h (ih h')

private theorem map {α β : Type*} {R : α → α → Prop} {Q : β → β → Prop}
    (f : α → β) (hf : ∀ {a b}, R a b → Q (f a) (f b)) {m : ℕ} {x y : α}
    (h : Paths R m x y) : Paths Q m (f x) (f y) := by
  induction h with
  | nil => exact .nil _
  | cons h _ ih => exact .cons (hf h) ih

private theorem reverse {α : Type*} {R : α → α → Prop}
    (hs : ∀ {a b}, R a b → R b a) {m : ℕ} {x y : α}
    (h : Paths R m x y) : Paths R m y x := by
  induction h with
  | nil => exact .nil _
  | cons h _ ih => exact ih.append (.cons (hs h) (.nil _))

private theorem toReachIn {n p m : ℕ} {x y : Fin n → Fin p}
    (h : Paths Move m x y) : ReachIn x y m := by
  induction h with
  | nil x => exact ⟨[x], rfl, rfl, rfl, by simp⟩
  | @cons m x z y h _ ih =>
    obtain ⟨l, hl, hhead, hlast, hchain⟩ := ih
    cases l with
    | nil => simp at hl
    | cons v ls =>
      have hv : v = z := Option.some.inj hhead
      subst v
      exact ⟨x :: z :: ls, by simp at hl ⊢; omega, rfl, by simpa using hlast,
        List.isChain_cons_cons.mpr ⟨h, hchain⟩⟩

private theorem ofReachIn {n p m : ℕ} {x y : Fin n → Fin p}
    (h : ReachIn x y m) : Paths Move m x y := by
  obtain ⟨l, hl, hhead, hlast, hchain⟩ := h
  induction l generalizing m x with
  | nil => simp at hl
  | cons v ls ih =>
    have hv : v = x := Option.some.inj hhead
    subst v
    cases ls with
    | nil =>
      have hm : m = 0 := by simpa using hl.symm
      obtain rfl : x = y := Option.some.inj hlast
      subst m
      exact .nil _
    | cons z zs =>
      have hh := List.isChain_cons_cons.mp hchain
      have hm : (z :: zs).length = m - 1 + 1 := by simp at hl ⊢; omega
      have hs : m - 1 + 1 = m := by simp at hl; omega
      have ht := Paths.cons hh.1 (ih hm rfl (by simpa using hlast) hh.2)
      rwa [hs] at ht

end Paths


private def Evacuates {n p : ℕ} (a b : Fin p) (k : ℕ) : Prop :=
  ∃ x : Fin n → Fin p, Paths Move k (fun _ => a) x ∧ ∀ i, x i ≠ a ∧ x i ≠ b

private theorem evacuates_congr {n p k : ℕ} {a b : Fin p} (σ : Equiv.Perm (Fin p))
    (h : Evacuates (n := n) a b k) : Evacuates (n := n) (σ a) (σ b) k := by
  obtain ⟨x, hx, he⟩ := h
  exact ⟨σ ∘ x, hx.map (σ ∘ ·) (move_pegs σ),
    fun i => ⟨fun h => (he i).1 (σ.injective h), fun h => (he i).2 (σ.injective h)⟩⟩

private theorem evacuates_retarget {n p k : ℕ} {a b d : Fin p} (hab : a ≠ b) (had : a ≠ d)
    (h : Evacuates (n := n) a d k) : Evacuates (n := n) a b k := by
  classical
  simpa [Equiv.swap_apply_of_ne_of_ne had hab] using evacuates_congr (Equiv.swap d b) h

private theorem evacuation_transfer {n p k : ℕ} {a b : Fin p} (hab : a ≠ b)
    (h : Evacuates (n := n) a b k) :
    Paths Move (2*k+1) (fun _ : Fin (n+1) => a) (fun _ => b) := by
  classical
  obtain ⟨x, hx, hxne⟩ := h
  let σ : Equiv.Perm (Fin p) := Equiv.swap a b
  have hfix : σ ∘ x = x := funext fun i => Equiv.swap_apply_of_ne_of_ne (hxne i).1 (hxne i).2
  have hleft := hx.map (Q := @Move (n+1) p) (fun f : Fin n → Fin p => Fin.snoc f a) (fun h => move_augment a h)
  have hright := hx.map (σ ∘ ·) (move_pegs σ)
  have hb : Paths Move k (fun _ => b) x := by
    rw [← hfix]
    convert hright using 2
    simp [σ]
  have hb' := (hb.reverse move_symmetric).map (Q := @Move (n+1) p) (fun f : Fin n → Fin p => Fin.snoc f b) (fun h => move_augment b h)
  have hs := hleft.append (.cons (augment_largest hab hxne) hb')
  have hsa : Fin.snoc (fun _ : Fin n => a) a = (fun _ => a) := by ext i; induction i using Fin.lastCases <;> simp
  have hsb : Fin.snoc (fun _ : Fin n => b) b = (fun _ => b) := by ext i; induction i using Fin.lastCases <;> simp
  rw [hsa, hsb] at hs
  convert hs using 1
  omega

private theorem first_change {n p m : ℕ} {x y : Fin (n+1) → Fin p} (h : Paths Move m x y)
    (hd : x (Fin.last n) ≠ y (Fin.last n)) :
    ∃ (k l : ℕ) (u v : Fin (n+1) → Fin p), m = k + 1 + l ∧
      Paths Move k (x ∘ Fin.castSucc) (u ∘ Fin.castSucc) ∧
      u (Fin.last n) = x (Fin.last n) ∧ u (Fin.last n) ≠ v (Fin.last n) ∧
      Move u v ∧ Paths Move l v y := by
  induction h with
  | nil => exact (hd rfl).elim
  | @cons m x z y hm hp ih =>
    by_cases hxz : x (Fin.last n) = z (Fin.last n)
    · obtain ⟨k,l,u,v,hm',hk,hu,hc,hmv,hl⟩ := ih (fun h => hd (hxz.trans h))
      exact ⟨k+1,l,u,v,by omega,.cons (move_restrict hm hxz) hk,hu.trans hxz.symm,hc,hmv,hl⟩
    · exact ⟨0,m,x,z,by omega,.nil _,rfl,hxz,hm,hp⟩

private theorem restriction_atMost {n p m : ℕ} {x y : Fin (n+1) → Fin p} (h : Paths Move m x y) :
    ∃ k ≤ m, Paths Move k (x ∘ Fin.castSucc) (y ∘ Fin.castSucc) := by
  induction h with
  | nil => exact ⟨0,le_rfl,.nil _⟩
  | @cons m x z y hm _ ih =>
    obtain ⟨k,hk,hh⟩ := ih
    by_cases heq : x (Fin.last n) = z (Fin.last n)
    · exact ⟨k+1, by omega, .cons (move_restrict hm heq) hh⟩
    · obtain ⟨he,_⟩ := largest_changed hm heq
      rw [he]
      exact ⟨k,by omega,hh⟩

private theorem transfer_evacuations {n p m : ℕ} {a b : Fin p} (hab : a ≠ b)
    (h : Paths Move m (fun _ : Fin (n+1) => a) (fun _ => b)) :
    ∃ j k, j + k + 1 ≤ m ∧ Evacuates (n := n) a b j ∧ Evacuates (n := n) a b k := by
  classical
  obtain ⟨j,l,u,v,hr,hj,hua,huv,hmv,hl⟩ := first_change h hab
  obtain ⟨he, hclear⟩ := largest_changed hmv huv
  have hj' : Evacuates (n := n) a b j := by
    apply evacuates_retarget hab (hua ▸ huv)
    exact ⟨u ∘ Fin.castSucc, hj, fun i => hua ▸ hclear i⟩
  let σ : Equiv.Perm (Fin p) := Equiv.swap b a
  have suffix (k : ℕ) (hk : k ≤ l) (h' : Evacuates (n := n) b a k) :
      ∃ j' k', j'+k'+1 ≤ m ∧ Evacuates (n := n) a b j' ∧ Evacuates (n := n) a b k' :=
    ⟨j,k,by omega,hj',by simpa [σ] using evacuates_congr σ h'⟩
  by_cases hdest : v (Fin.last n) = b
  · obtain ⟨k,hk,hrev⟩ := restriction_atMost (hl.reverse move_symmetric)
    apply suffix k hk
    exact ⟨v ∘ Fin.castSucc, hrev, fun i => by
      have hpt := hclear i
      rw [hua, hdest] at hpt
      have hv := congrFun he i
      exact ⟨fun h => hpt.2 (hv.trans h), fun h => hpt.1 (hv.trans h)⟩⟩
  · obtain ⟨k,t,u',v',hr',hk,hub,huv',huvMove,_⟩ :=
      first_change (hl.reverse move_symmetric) (fun h => hdest h.symm)
    obtain ⟨_, hclear'⟩ := largest_changed huvMove huv'
    apply suffix k (by omega)
    apply evacuates_retarget hab.symm (hub ▸ huv')
    exact ⟨u' ∘ Fin.castSucc, hk, fun i => hub ▸ hclear' i⟩


private theorem three_peg_transfer {p : ℕ} (n : ℕ) (a b c : Fin p)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ k, Paths Move k (fun _ : Fin n => a) (fun _ => b) := by
  induction n generalizing a b c with
  | zero =>
    have he : (fun _ : Fin 0 => a) = (fun _ => b) := by funext i; exact i.elim0
    rw [← he]
    exact ⟨0,.nil _⟩
  | succ n ih =>
    obtain ⟨j,hj⟩ := ih a c b hac hab hbc.symm
    obtain ⟨k,hk⟩ := ih c b a hbc.symm hac.symm hab.symm
    have hj' := hj.map (Q := @Move (n+1) p) (fun f => Fin.snoc f a)
      (fun h => move_augment a h)
    have hk' := hk.map (Q := @Move (n+1) p) (fun f => Fin.snoc f b)
      (fun h => move_augment b h)
    have he : (Fin.snoc (fun _ : Fin n => a) a) = (fun _ => a) := by
      ext i
      induction i using Fin.lastCases <;> simp
    have hf : (Fin.snoc (fun _ : Fin n => b) b) = (fun _ => b) := by
      ext i
      induction i using Fin.lastCases <;> simp
    rw [he] at hj'
    rw [hf] at hk'
    exact ⟨j+(k+1),hj'.append (.cons (augment_largest hab (fun _ => ⟨hac.symm,hbc.symm⟩)) hk')⟩

private theorem optMoves_eq_twice_evacuation (p n : ℕ) (hp : 3 ≤ p) :
    let a : Fin p := ⟨0, by omega⟩
    let b : Fin p := ⟨p-1, by omega⟩
    optMoves p (n+1) = 2 * sInf {k : ℕ | Evacuates (n := n) a b k} + 1 := by
  dsimp only
  let a : Fin p := ⟨0, by omega⟩
  let b : Fin p := ⟨p-1, by omega⟩
  let c : Fin p := ⟨1, by omega⟩
  have hab : a ≠ b := by intro h; have := congrArg Fin.val h; simp [a,b] at this; omega
  have hac : a ≠ c := by intro h; have := congrArg Fin.val h; simp [a,c] at this
  have hbc : b ≠ c := by intro h; have := congrArg Fin.val h; simp [b,c] at this; omega
  let E : Set ℕ := {k | Evacuates (n := n) a b k}
  let T : Set ℕ := {m | ReachIn (fun _ : Fin (n+1) => a) (fun _ => b) m}
  have hE : E.Nonempty := by
    obtain ⟨k, hk⟩ := three_peg_transfer n a c b hac hab hbc.symm
    exact ⟨k, ⟨(fun _ => c),hk,fun _ => ⟨hac.symm,hbc.symm⟩⟩⟩
  have hT : T.Nonempty :=
    ⟨2*sInf E+1, (evacuation_transfer hab (Nat.sInf_mem hE)).toReachIn⟩
  have hopt : optMoves p (n+1) = sInf T := by
    unfold optMoves
    congr 1
    ext m
    change (∃ h : 0 < p, _) ↔ _
    constructor
    · rintro ⟨h,hm⟩
      exact hm
    · intro hm
      exact ⟨by omega,hm⟩
  change optMoves p (n+1) = 2*sInf E+1
  rw [hopt]
  apply le_antisymm
  · exact Nat.sInf_le (evacuation_transfer hab (Nat.sInf_mem hE)).toReachIn
  · obtain ⟨j,k,hjk,hj,hk⟩ := transfer_evacuations hab (Paths.ofReachIn (Nat.sInf_mem hT))
    have hj' : sInf E ≤ j := Nat.sInf_le hj
    have hk' : sInf E ≤ k := Nat.sInf_le hk
    omega


private theorem hamming_le_path {n p m : ℕ} {x y : Fin n → Fin p} (h : Paths Move m x y) :
    hammingDist x y ≤ m := by
  induction h with
  | nil => simp
  | @cons m x z y hz _ ih =>
    have hmove : hammingDist x z ≤ 1 := by
      obtain ⟨d,b,_,rfl,_⟩ := hz
      unfold hammingDist
      calc
        _ ≤ ({d} : Finset (Fin n)).card := by
          apply Finset.card_le_card
          intro i hi
          have hneq := (Finset.mem_filter.mp hi).2
          by_contra hh
          have hne : i ≠ d := by simpa using hh
          exact hneq (Function.update_of_ne hne b x).symm
        _ = 1 := by simp
    have htri := hammingDist_triangle x z y
    omega


/-- A path records the successive new pegs for each disk. -/
private inductive Recorded {n p : ℕ} :
    (Fin n → Fin p) → (Fin n → Fin p) → (Fin n → List (Fin p)) → Prop
  | nil (x : Fin n → Fin p) : Recorded x x (fun _ => [])
  | cons {x y : Fin n → Fin p} {d : Fin n} {b : Fin p} {h : Fin n → List (Fin p)}
      (different : b ≠ x d)
      (clear : ∀ e < d, x e ≠ x d ∧ x e ≠ b)
      (tail : Recorded (Function.update x d b) y h) :
      Recorded x y (Function.update h d (b :: h d))

private theorem exists_recorded {n p m : ℕ} {x y : Fin n → Fin p} (h : Paths Move m x y) :
    ∃ a, Recorded x y a ∧ (∑ d, (a d).length) = m := by
  classical
  induction h with
  | nil => exact ⟨_, .nil _, by simp⟩
  | @cons m x z y h _ ih =>
    obtain ⟨d, b, hdb, rfl, hc⟩ := h
    obtain ⟨a, ha, hlen⟩ := ih
    refine ⟨_, .cons hdb hc ha, ?_⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ d)] at hlen ⊢
    simp only [Function.update_self, List.length_cons]
    have hsum : (∑ v ∈ Finset.univ.erase d, (Function.update a d (b :: a d) v).length)
        = ∑ v ∈ Finset.univ.erase d, (a v).length := by
      exact Finset.sum_congr rfl fun v hv => by simp [Finset.ne_of_mem_erase hv]
    rw [hsum]
    omega

private theorem Recorded.end_peg {n p : ℕ} {x y : Fin n → Fin p}
    {h : Fin n → List (Fin p)} (rec : Recorded x y h) (d : Fin n) :
    (h d).getLastD (x d) = y d := by
  induction rec with
  | nil => simp
  | @cons x y e b h hb hc tail ih =>
    by_cases he : d = e
    · subst e
      cases hd : h d <;> simpa [List.getLastD, hd] using ih
    · simpa [Function.update_of_ne he] using ih

private theorem Recorded.first_peg {n p : ℕ} {x y : Fin n → Fin p}
    {h : Fin n → List (Fin p)} (rec : Recorded x y h) (d : Fin n)
    (b : Fin p) (t : List (Fin p)) (ht : h d = b :: t) : b ≠ x d := by
  induction rec with
  | nil => simp at ht
  | @cons x y e c h hc hclear tail ih =>
    by_cases he : d = e
    · subst e
      have hcb : c = b := (List.cons.inj (by simpa using ht)).1
      simpa [hcb] using hc
    · exact (by simpa [he] using ih (by simpa [he] using ht))

private def pairPossible {P : Type*} (small large : P) : List P → List P → Prop
  | [], [] => True
  | x :: xs, [] => x ≠ small ∧ pairPossible x large xs []
  | [], y :: ys => y ≠ large ∧ small ≠ large ∧ small ≠ y ∧ pairPossible small y [] ys
  | x :: xs, y :: ys =>
    (x ≠ small ∧ pairPossible x large xs (y :: ys)) ∨
    (y ≠ large ∧ small ≠ large ∧ small ≠ y ∧ pairPossible small y (x :: xs) ys)
termination_by a b => a.length + b.length
decreasing_by all_goals simp_wf

private theorem Recorded.pair_possible {n p : ℕ} {x y : Fin n → Fin p}
    {h : Fin n → List (Fin p)} (rec : Recorded x y h) {i j : Fin n} (hij : i < j) :
    pairPossible (x i) (x j) (h i) (h j) := by
  classical
  induction rec with
  | nil => rw [pairPossible]; simp
  | @cons x y d b h hdb hc tail ih =>
    by_cases hdi : i = d
    · subst d
      have hji : j ≠ i := ne_of_gt hij
      simp only [Function.update_self, Function.update_of_ne hji]
      have ih' : pairPossible b (x j) (h i) (h j) := by simpa [hji] using ih
      cases hd : h j <;> simp only [pairPossible, hd] at ih' ⊢
      · exact ⟨hdb, ih'⟩
      · exact Or.inl ⟨hdb, ih'⟩
    · by_cases hdj : j = d
      · subst d
        simp only [Function.update_of_ne hdi, Function.update_self]
        have ih' : pairPossible (x i) b (h i) (h j) := by simpa [hdi] using ih
        cases hd : h i <;> simp only [pairPossible, hd] at ih' ⊢
        · exact ⟨hdb, (hc i hij).1, (hc i hij).2, ih'⟩
        · exact Or.inr ⟨hdb, (hc i hij).1, (hc i hij).2, ih'⟩
      · simpa [hdi, hdj] using ih

private theorem pair_once_impossible {P : Type*} {s a : P} :
    ¬ pairPossible s s [a] [a] := by
  simp [pairPossible]

private theorem pair_twice_parallel_impossible {P : Type*} {s a b : P} :
    ¬ pairPossible s s [a, b] [a, b] := by
  simp [pairPossible]

private theorem pair_twice_opposite_impossible {P : Type*} {s a b : P} :
    ¬ pairPossible s s [a, b] [b, a] := by
  simp [pairPossible]

private theorem Recorded.second_ne_first {n p : ℕ} {x y : Fin n → Fin p}
    {h : Fin n → List (Fin p)} (rec : Recorded x y h) (d : Fin n)
    {a b : Fin p} (hab : h d = [a, b]) : a ≠ b := by
  induction rec with
  | nil => simp at hab
  | @cons x y e c h hc hclear tail ih =>
    by_cases he : d = e
    · subst e
      simp only [Function.update_self, List.cons.injEq] at hab
      obtain ⟨rfl, hb⟩ := hab
      have hne := tail.first_peg d b [] hb
      simpa using hne.symm
    · exact ih (by simpa [he] using hab)

private theorem evacuation_move_count {n p m : ℕ} {a b : Fin p} (hab : a ≠ b)
    (hev : Evacuates (n := n) a b m) :
    2 * n ≤ m + (p - 2) ∧ 3 * n ≤ m + 2 * (p - 2) + (p - 1).choose 2 := by
  classical
  obtain ⟨y, path, hy⟩ := hev
  obtain ⟨h, rec, hlen⟩ := exists_recorded path
  let U : Finset (Fin n) := Finset.univ.filter fun i => (h i).length = 1
  let V : Finset (Fin n) := Finset.univ.filter fun i => (h i).length = 2
  have hone (i : Fin n) (hi : i ∈ U) : h i = [y i] := by
    have hl := (Finset.mem_filter.mp hi).2
    have he := rec.end_peg i
    cases hx : h i with
    | nil => simp [hx] at hl
    | cons u t =>
      have ht : t = [] := List.length_eq_zero_iff.mp (by simpa [hx] using hl)
      subst t
      simp [hx, List.getLastD] at he
      simp [he]
  have htwo (i : Fin n) (hi : i ∈ V) : ∃ c, h i = [c, y i] ∧ c ≠ a ∧ c ≠ y i := by
    have hl := (Finset.mem_filter.mp hi).2
    have he := rec.end_peg i
    cases hx : h i with
    | nil => simp [hx] at hl
    | cons u t =>
      cases t with
      | nil => simp [hx] at hl
      | cons v w =>
        have hw : w = [] := List.length_eq_zero_iff.mp (by simpa [hx] using hl)
        subst w
        simp [hx, List.getLastD] at he
        subst v
        exact ⟨u, rfl, rec.first_peg i u [y i] hx, rec.second_ne_first i hx⟩
  have hpos (i : Fin n) : 0 < (h i).length := by
    by_contra! hzero
    have hz : h i = [] := List.length_eq_zero_iff.mp (by omega)
    exact (hy i).1 (by simpa [hz] using (rec.end_peg i).symm)
  have hi_one : Set.InjOn y (U : Set (Fin n)) := by
    intro i hi j hj he
    have hne : ∀ {i j}, i ∈ U → j ∈ U → i < j → y i ≠ y j := by
      intro i j hi hj hij hxy
      have hpair := rec.pair_possible hij
      rw [hone i hi, hone j hj, ← hxy] at hpair
      exact pair_once_impossible hpair
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact (hne hi hj hij he).elim
    · rfl
    · exact (hne hj hi hji he.symm).elim
  let pegs : Finset (Fin p) := (Finset.univ.erase a).erase b
  have hU : U.card ≤ p - 2 := by
    have hsub : U.image y ⊆ pegs := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      simpa [pegs] using And.intro (hy i).2 (hy i).1
    have hb : b ∈ (Finset.univ : Finset (Fin p)).erase a := by simp [hab.symm]
    have hc : pegs.card = p - 2 := by simp [pegs, Finset.card_erase_of_mem hb]; omega
    rw [← Finset.card_image_of_injOn hi_one, ← hc]
    exact Finset.card_le_card hsub
  let first (i : Fin n) := (h i).headD a
  let key (i : Fin n) : Finset (Fin p) := {first i, y i}
  have hfirst (i : Fin n) {c : Fin p} (hc : h i = [c, y i]) : first i = c := by simp [first, hc]
  have hi_two : Set.InjOn key (V : Set (Fin n)) := by
    have hne : ∀ {i j}, i ∈ V → j ∈ V → i < j → key i ≠ key j := by
      intro i j hi hj hij he
      obtain ⟨c, hc, hca, hcy⟩ := htwo i hi
      obtain ⟨d, hd, hda, hdy⟩ := htwo j hj
      have hk : ({c, y i} : Finset (Fin p)) = {d, y j} := by simpa [key, hfirst i hc, hfirst j hd] using he
      have hd' : d = c ∨ d = y i := by
        have hm : d ∈ ({c, y i} : Finset (Fin p)) := by rw [hk]; simp
        simpa using hm
      have hj' : y j = c ∨ y j = y i := by
        have hm : y j ∈ ({c, y i} : Finset (Fin p)) := by rw [hk]; simp
        simpa using hm
      have hpair := rec.pair_possible hij
      rw [hc, hd] at hpair
      rcases hd' with hdc | hdi <;> rcases hj' with hjc | hji
      · exact hdy (hdc.trans hjc.symm)
      · rw [hdc, hji] at hpair
        exact pair_twice_parallel_impossible hpair
      · rw [hdi, hjc] at hpair
        exact pair_twice_opposite_impossible hpair
      · exact hdy (hdi.trans hji.symm)
    intro i hi j hj he
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact (hne hi hj hij he).elim
    · rfl
    · exact (hne hj hi hji he.symm).elim
  have hV : V.card ≤ (p - 1).choose 2 := by
    let nonstart : Finset (Fin p) := Finset.univ.erase a
    have hsub : V.image key ⊆ nonstart.powersetCard 2 := by
      intro s hs
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨c, hc, hca, hcy⟩ := htwo i hi
      simp only [key, hfirst i hc, Finset.mem_powersetCard]
      constructor
      · intro v hv
        rcases (show v = c ∨ v = y i by simpa using hv) with rfl | rfl
        · simp [nonstart, hca]
        · simp [nonstart, (hy i).1]
      · simp [hcy]
    have hc : (nonstart.powersetCard 2).card = (p - 1).choose 2 := by simp [nonstart]
    rw [← Finset.card_image_of_injOn hi_two, ← hc]
    exact Finset.card_le_card hsub
  have hu : (∑ i : Fin n, if (h i).length = 1 then 1 else 0) = U.card := by
    simp [U, Finset.sum_boole]
  have hv : (∑ i : Fin n, if (h i).length = 2 then 1 else 0) = V.card := by
    simp [V, Finset.sum_boole]
  constructor
  · have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      (show 2 ≤ (h i).length + (if (h i).length = 1 then 1 else 0) by
        have hp := hpos i
        split <;> omega)
    simp only [Finset.sum_add_distrib, hlen, hu, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at hsum
    change n * 2 ≤ m + U.card at hsum
    omega
  · have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      (show 3 ≤ (h i).length + 2 * (if (h i).length = 1 then 1 else 0) +
        (if (h i).length = 2 then 1 else 0) by
        have hp := hpos i
        split <;> split <;> omega)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hlen, hu, hv, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    change n * 3 ≤ m + 2 * U.card + V.card at hsum
    omega

private theorem evacuation_strict_after_triangular {n p m : ℕ} {a b : Fin p}
    (hp : 2 ≤ p) (hab : a ≠ b) (htri : p.choose 2 ≤ n)
    (hev : Evacuates (n := n) a b m) :
    2 * n < m + (p - 2) := by
  have hchoose : p.choose 2 = (p - 1).choose 2 + (p - 1) := by
    have heq : p - 1 + 1 = p := by omega
    simpa [heq, Nat.add_comm] using (Nat.choose_succ_succ (p - 1) 1)
  have h := (evacuation_move_count hab hev).2
  omega

private theorem transfer_move_count {p n : ℕ} (hp : 3 ≤ p) :
    4 * (n + 1) + 1 ≤ optMoves p (n + 1) + 2 * p ∧
    6 * n + 1 ≤ optMoves p (n + 1) + 4 * (p - 2) + 2 * (p - 1).choose 2 := by
  let a : Fin p := ⟨0, by omega⟩
  let b : Fin p := ⟨p - 1, by omega⟩
  let c : Fin p := ⟨1, by omega⟩
  have hab : a ≠ b := by intro h; have := congrArg Fin.val h; simp [a,b] at this; omega
  have hac : a ≠ c := by intro h; have := congrArg Fin.val h; simp [a,c] at this
  have hbc : b ≠ c := by intro h; have := congrArg Fin.val h; simp [b,c] at this; omega
  let E : Set ℕ := {k | Evacuates (n := n) a b k}
  have hE : E.Nonempty := by
    obtain ⟨k, hk⟩ := three_peg_transfer n a c b hac hab hbc.symm
    exact ⟨k, ⟨fun _ => c, hk, fun _ => ⟨hac.symm, hbc.symm⟩⟩⟩
  have heq : optMoves p (n + 1) = 2 * sInf E + 1 := optMoves_eq_twice_evacuation p n hp
  have h := evacuation_move_count hab (Nat.sInf_mem hE)
  omega

private theorem transfer_strict_after_triangular {p n : ℕ} (hp : 3 ≤ p) (htri : p.choose 2 ≤ n) :
    4 * (n + 1) + 1 < optMoves p (n + 1) + 2 * p := by
  have hchoose : p.choose 2 = (p - 1).choose 2 + (p - 1) := by
    have heq : p - 1 + 1 = p := by omega
    simpa [heq, Nat.add_comm] using (Nat.choose_succ_succ (p - 1) 1)
  have h := (transfer_move_count (n := n) hp).2
  omega

private theorem move_embed_pegs {n p q : ℕ} (f : Fin p ↪ Fin q)
    {x y : Fin n → Fin p} (h : Move x y) : Move (f ∘ x) (f ∘ y) := by
  classical
  obtain ⟨d,b,hb,rfl,hclear⟩ := h
  refine ⟨d, f b, fun he => hb (f.injective he), ?_, ?_⟩
  · ext i
    by_cases hi : i = d <;> simp [hi]
  · intro i hi
    exact ⟨fun he => (hclear i hi).1 (f.injective he),
      fun he => (hclear i hi).2 (f.injective he)⟩

private theorem move_small_block {k l p : ℕ} {x y : Fin k → Fin p}
    (v : Fin l → Fin p) (h : Move x y) : Move (Fin.addCases x v) (Fin.addCases y v) := by
  classical
  obtain ⟨d,b,hb,rfl,hclear⟩ := h
  refine ⟨d.castAdd l, b, by simpa using hb, ?_, ?_⟩
  · funext i
    induction i using Fin.addCases with
    | left i =>
      by_cases hi : i = d
      · subst i
        simp
      · have hin : i.castAdd l ≠ d.castAdd l := fun h => hi (Fin.ext (congrArg (fun i : Fin (k+l) => i.val) h))
        simp [hi, hin]
    | right i =>
      have hin : i.natAdd k ≠ d.castAdd l := by
        intro he
        have he' := congrArg Fin.val he
        simp at he'
        omega
      simp [hin]
  · intro i hi
    induction i using Fin.addCases with
    | left i =>
      have hi' : i < d := hi
      simpa using hclear i hi'
    | right i =>
      exfalso
      change k + i.val < d.val at hi
      omega

private theorem move_large_block {k l p : ℕ} {x y : Fin l → Fin p}
    (v : Fin k → Fin p) (h : Move x y)
    (hx : ∀ i j, v i ≠ x j) (hy : ∀ i j, v i ≠ y j) :
    Move (Fin.addCases v x) (Fin.addCases v y) := by
  classical
  obtain ⟨d,b,hb,rfl,hclear⟩ := h
  refine ⟨d.natAdd k, b, by simpa using hb, ?_, ?_⟩
  · funext i
    induction i using Fin.addCases with
    | left i =>
      have hin : i.castAdd l ≠ d.natAdd k := by
        intro he
        have he' := congrArg Fin.val he
        simp at he'
        omega
      simp [hin]
    | right i =>
      by_cases hi : i = d
      · subst i
        simp
      · have hin : i.natAdd k ≠ d.natAdd k := by
          intro he
          have he' := congrArg Fin.val he
          simp at he'
          exact hi (Fin.ext he')
        simp [hi, hin]
  · intro i hi
    induction i using Fin.addCases with
    | left i =>
      have hf := hy i d
      simpa using And.intro (hx i d) hf
    | right i =>
      have he := Fin.val_fin_lt.mp hi
      simp at he
      have hi' : i < d := by omega
      simpa using hclear i hi'

private theorem fs_paths (p n : ℕ) (hp : 3 ≤ p) (a b : Fin p) (hab : a ≠ b) :
    Paths Move (fs p n) (fun _ : Fin n => a) (fun _ => b) := by
  classical
  induction p using Nat.strong_induction_on generalizing n with
  | h p ihP =>
    rcases p with _ | _ | _ | _ | q
    · omega
    · omega
    · omega
    · have hc : ∃ c : Fin 3, c ≠ a ∧ c ≠ b := by decide +revert
      obtain ⟨c,hca,hcb⟩ := hc
      rw [fs]
      induction n generalizing a b c with
      | zero =>
        have he : (fun _ : Fin 0 => a) = (fun _ => b) := by ext i; exact i.elim0
        rw [← he]
        exact .nil _
      | succ n ih =>
        have hj := (ih a c hca.symm b hab.symm hcb.symm).map (Q := @Move (n+1) 3)
          (fun f => Fin.snoc f a) (fun h => move_augment a h)
        have hk := (ih c b hcb a hca.symm hab).map (Q := @Move (n+1) 3)
          (fun f => Fin.snoc f b) (fun h => move_augment b h)
        have he : (Fin.snoc (fun _ : Fin n => a) a) = (fun _ => a) := by
          ext i; induction i using Fin.lastCases <;> simp
        have hf : (Fin.snoc (fun _ : Fin n => b) b) = (fun _ => b) := by
          ext i; induction i using Fin.lastCases <;> simp
        rw [he] at hj
        rw [hf] at hk
        have hpath := hj.append (.cons (augment_largest hab (fun _ => ⟨hca,hcb⟩)) hk)
        have hlen : 2^n-1+(2^n-1+1) = (2:ℕ)^(n+1)-1 := by
          have hpos : 0 < (2:ℕ)^n := pow_pos (by decide) _
          rw [pow_succ]
          omega
        rwa [hlen] at hpath
    · induction n using Nat.strong_induction_on generalizing a b with
      | h n ihN =>
        rw [fs]
        split_ifs with hn
        · have hn' : n = 0 ∨ n = 1 := by omega
          rcases hn' with rfl | rfl
          · have he : (fun _ : Fin 0 => a) = (fun _ => b) := by ext i; exact i.elim0
            rw [← he]
            exact .nil _
          · refine .cons (y := fun _ => b) ⟨0,b,hab.symm,?_ , ?_⟩ (.nil _)
            · ext i; fin_cases i; simp
            · intro i hi; exact (Fin.not_lt_zero i hi).elim
        · let K := Finset.Ico 1 n
          let cost (i : K) := 2 * fs (q+4) i.val + fs (q+3) (n-i.val)
          have hne : (Set.range cost).Nonempty := ⟨_, ⟨⟨1,Finset.mem_Ico.mpr ⟨le_rfl,by omega⟩⟩,rfl⟩⟩
          change Paths Move (sInf (Set.range cost)) _ _
          obtain ⟨i, hi⟩ := Nat.sInf_mem hne
          rw [← hi]
          let k := i.val
          let l := n - k
          have hk1 : 1 ≤ k := (Finset.mem_Ico.mp i.property).1
          have hkn : k < n := (Finset.mem_Ico.mp i.property).2
          have hln : l < n := by dsimp [l]; omega
          have hkl : k + l = n := by dsimp [l]; omega
          have hc : ∃ c : Fin (q+4), c ≠ a ∧ c ≠ b := by
            by_contra! hno
            have hcard : Fintype.card (Fin (q+4)) ≤ ({a,b} : Finset (Fin (q+4))).card := by
              rw [← Finset.card_univ]
              apply Finset.card_le_card
              intro c _
              by_cases hca : c = a
              · simp [hca]
              · simp [hno c hca]
            rw [Fintype.card_fin] at hcard
            have hbound : ({a,b} : Finset (Fin (q+4))).card ≤ 1+1 := by
              simpa using Finset.card_insert_le a ({b} : Finset (Fin (q+4)))
            omega
          obtain ⟨c,hca,hcb⟩ := hc
          let e : Fin (q+3) ↪ Fin (q+4) := ⟨c.succAbove, Fin.succAbove_right_injective⟩
          have hce (u : Fin (q+3)) : c ≠ e u := (Fin.succAbove_ne _ _).symm
          obtain ⟨a', ha'⟩ : ∃ a', e a' = a := Fin.exists_succAbove_eq hca.symm
          obtain ⟨b', hb'⟩ : ∃ b', e b' = b := Fin.exists_succAbove_eq hcb.symm
          have h₁ := (ihN k hkn a c hca.symm).map
            (Q := @Move (k+l) (q+4)) (fun f => Fin.addCases f (fun _ => a))
            (fun h => move_small_block _ h)
          have h₂ := (ihP (q+3) (by omega) l (by omega) a' b' (fun he => hab (by simpa [ha',hb'] using congrArg e he))).map
            (Q := @Move (k+l) (q+4)) (fun f => Fin.addCases (fun _ => c) (e ∘ f))
            (fun h => move_large_block _ (move_embed_pegs e h) (fun _ j => hce _) (fun _ j => hce _))
          have h₃ := (ihN k hkn c b hcb).map
            (Q := @Move (k+l) (q+4)) (fun f => Fin.addCases f (fun _ => b))
            (fun h => move_small_block _ h)
          simp only [Function.comp_def, ha', hb'] at h₂
          have he (u : Fin (q+4)) :
              Fin.addCases (fun _ : Fin k => u) (fun _ : Fin l => u) =
                (fun _ : Fin (k+l) => u) := by
            ext i; induction i using Fin.addCases <;> simp
          rw [he] at h₁ h₃
          have hpath := (h₁.append h₂).append h₃
          have hlen : fs (q+4) k + fs (q+3) l + fs (q+4) k = cost i := by
            simp [cost, k, l]; omega
          rw [hlen] at hpath
          exact hkl ▸ hpath
private theorem optMoves_le_fs {p n : ℕ} (hp : 3 ≤ p) : optMoves p n ≤ fs p n := by
  let a : Fin p := ⟨0, by omega⟩
  let b : Fin p := ⟨p - 1, by omega⟩
  have hab : a ≠ b := by intro h; have := congrArg Fin.val h; simp [a,b] at this; omega
  exact Nat.sInf_le ⟨by omega, (fs_paths p n hp a b hab).toReachIn⟩

private theorem optMoves_ge_two_discs {p n : ℕ} (hp : 3 ≤ p) :
    2 * n + 1 ≤ optMoves p (n + 1) := by
  let a : Fin p := ⟨0, by omega⟩
  let b : Fin p := ⟨p - 1, by omega⟩
  let c : Fin p := ⟨1, by omega⟩
  have hab : a ≠ b := by intro h; have := congrArg Fin.val h; simp [a,b] at this; omega
  have hac : a ≠ c := by intro h; have := congrArg Fin.val h; simp [a,c] at this
  have hbc : b ≠ c := by intro h; have := congrArg Fin.val h; simp [b,c] at this; omega
  let E : Set ℕ := {k | Evacuates (n := n) a b k}
  have hE : E.Nonempty := by
    obtain ⟨k, hk⟩ := three_peg_transfer n a c b hac hab hbc.symm
    exact ⟨k, ⟨fun _ => c, hk, fun _ => ⟨hac.symm, hbc.symm⟩⟩⟩
  have heq : optMoves p (n+1) = 2 * sInf E + 1 := optMoves_eq_twice_evacuation p n hp
  obtain ⟨y, hy, hy'⟩ := Nat.sInf_mem hE
  have hd := hamming_le_path hy
  have hlen : hammingDist (fun _ : Fin n => a) y = n := by
    simp [hammingDist, fun i => ((hy' i).1).symm]
  rw [hlen] at hd
  omega

private theorem fs_first_linear (p n : ℕ) (hp : 3 ≤ p) (hn : n ≤ p - 1) :
    fs p n ≤ 2 * n - 1 := by
  induction p using Nat.strong_induction_on generalizing n with
  | h p ih =>
    rcases p with _ | _ | _ | _ | q
    · omega
    · omega
    · omega
    · interval_cases n <;> norm_num [fs]
    · rw [fs]
      split_ifs with hsmall
      · omega
      · let k : Finset.Ico 1 n := ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
        have hs : fs (q+4) 1 = 1 := by simp [fs]
        have hle := ih (q+3) (by omega) (n-1) (by omega) (by omega)
        have hmem : 2 * fs (q+4) 1 + fs (q+3) (n-1) ∈
            Set.range (fun i : Finset.Ico 1 n => 2 * fs (q+4) i.val + fs (q+3) (n-i.val)) :=
          ⟨k,rfl⟩
        have hcost := Nat.sInf_le hmem
        rw [hs] at hcost
        omega

private theorem fs_second_linear (p n : ℕ) (hp : 3 ≤ p)
    (hnlo : p - 1 ≤ n) (hnhi : n ≤ p.choose 2) :
    fs p n + 2*p ≤ 4*n + 1 := by
  induction p using Nat.strong_induction_on generalizing n with
  | h p ih =>
    rcases p with _ | _ | _ | _ | q
    · omega
    · omega
    · omega
    · norm_num at hnlo hnhi
      interval_cases n <;> norm_num [fs]
    · change q + 3 ≤ n at hnlo
      change n ≤ (q + 4).choose 2 at hnhi
      change fs (q + 4) n + 2*(q + 4) ≤ 4*n + 1
      have htop : (q+4).choose 2 = (q+3).choose 2 + (q+3) := by
        rw [show q+4 = (q+3)+1 by omega, Nat.choose_succ_succ, Nat.choose_one_right, Nat.add_comm]
      have hbot : q+2 ≤ (q+3).choose 2 := by
        have he : (q+3).choose 2 = (q+2).choose 2 + (q+2) := by
          rw [show q+3 = (q+2)+1 by omega, Nat.choose_succ_succ, Nat.choose_one_right, Nat.add_comm]
        omega
      let k := max 1 (n - (q+3).choose 2)
      have hklo : 1 ≤ k := le_max_left _ _
      have hkhi : k ≤ q + 3 := by dsimp [k]; omega
      have hkn : k < n := by dsimp [k]; omega
      have hrestLo : q+2 ≤ n-k := by dsimp [k]; omega
      have hrestHi : n-k ≤ (q+3).choose 2 := by dsimp [k]; omega
      have h₁ := fs_first_linear (q+4) k (by omega) (by omega)
      have h₂ := ih (q+3) (by omega) (n-k) (by omega) (by omega) hrestHi
      rw [fs, if_neg (by omega)]
      have hmem : 2 * fs (q+4) k + fs (q+3) (n-k) ∈
          Set.range (fun i : Finset.Ico 1 n => 2 * fs (q+4) i.val + fs (q+3) (n-i.val)) :=
        ⟨⟨k,Finset.mem_Ico.mpr ⟨hklo,hkn⟩⟩,rfl⟩
      have hcost := Nat.sInf_le hmem
      omega

private theorem frame_stewart_upto_triangular (p n : ℕ) (hp : 3 ≤ p) (hn : n ≤ p.choose 2) :
    optMoves p n = fs p n := by
  apply le_antisymm (optMoves_le_fs hp)
  cases n with
  | zero =>
    have h := fs_first_linear p 0 hp (by omega)
    omega
  | succ n =>
    by_cases hnlo : n+1 ≤ p-1
    · have h₁ := fs_first_linear p (n+1) hp hnlo
      have h₂ := optMoves_ge_two_discs (n := n) hp
      omega
    · have h₁ := fs_second_linear p (n+1) hp (by omega) hn
      have h₂ := (transfer_move_count (n := n) hp).1
      omega


theorem main : H1 → H2 → type_of% @OMA.S_wpc_frame_stewart_conjecture.main := by
  intro h₁ h₂ p hp n
  by_cases hn : n ≤ p.choose 2
  · exact frame_stewart_upto_triangular p n (by omega) hn
  apply le_antisymm (optMoves_le_fs (by omega))
  by_cases htet : n ≤ (p + 1).choose 3
  · exact h₁ p n hp (by omega) htet
  · exact h₂ p n hp (by omega) (by omega)

end OMA.R_wpc_frame_stewart_conjecture_R1
