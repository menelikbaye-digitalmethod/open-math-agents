import OMAStatements.S_mo_108949
import Mathlib
open List Function

namespace OMA.P_mo_108949
open OMA.S_mo_108949

theorem L_empty (β : Ordinal.{0}) : L β = ∅ := by
  induction β using Ordinal.induction with
  | _ β ih =>
  · unfold L
    rw [WellFounded.fix_eq]
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨γ, hγ, φ, s, hs, -⟩
    have h0 := hs 0
    have := ih γ hγ
    unfold L at this
    rw [this] at h0
    exact h0

theorem q34 (κ : Ordinal.{0}) : Admissible κ ↔ IsLim κ := by
  constructor
  · exact fun h => h.1
  · intro h
    refine ⟨h, ?_⟩
    intro φ _ s hs
    have := hs 0
    rw [L_empty] at this
    exact this.elim

theorem q22 (α : Ordinal.{0}) : IsLim (α + Ordinal.omega0) := by
  refine ⟨?_, ?_⟩
  · intro h
    have : Ordinal.omega0 ≤ α + Ordinal.omega0 := le_add_self
    rw [h] at this
    exact absurd this (not_le.mpr Ordinal.omega0_pos)
  · intro γ hγ
    rcases (Ordinal.lt_add_iff Ordinal.omega0_ne_zero).1 hγ with ⟨d, hd, hle⟩
    rcases Ordinal.lt_omega0.1 hd with ⟨n, rfl⟩
    calc γ + 1 ≤ α + n + 1 := by gcongr
      _ = α + ((n + 1 : ℕ) : Ordinal.{0}) := by rw [add_assoc]; norm_cast
      _ < α + Ordinal.omega0 := by
        rw [add_lt_add_iff_left]; exact Ordinal.natCast_lt_omega0 _

theorem q31 (α κ : Ordinal.{0}) (hκ : IsLeast {κ' : Ordinal.{0} | α < κ' ∧ Admissible κ'} κ)
    (θ : Ordinal.{0}) (hθ : θ < κ) : ∃ K : ℕ, θ < α + K := by
  have hle : κ ≤ α + Ordinal.omega0 := by
    apply hκ.2
    refine ⟨?_, (q34 _).2 (q22 α)⟩
    have := (add_lt_add_iff_left α).2 Ordinal.omega0_pos; rwa [add_zero] at this
  have h2 := lt_of_lt_of_le hθ hle
  rcases (Ordinal.lt_add_iff Ordinal.omega0_ne_zero).1 h2 with ⟨d, hd, hle⟩
  rcases Ordinal.lt_omega0.1 hd with ⟨n, rfl⟩
  refine ⟨n + 1, lt_of_le_of_lt hle ?_⟩
  rw [add_lt_add_iff_left]; exact_mod_cast Nat.lt_succ_self n

end OMA.P_mo_108949

namespace OMA.P_mo_108949
open OMA.S_mo_108949

def cnt : Cmd → ℕ
  | .lamLoop _ c => cnt c + 1
  | .seq c d => cnt c + cnt d
  | .ifLt _ _ c d => cnt c + cnt d
  | .forLoop _ _ c => cnt c
  | _ => 0

def Bv (N d : ℕ) : ℕ := N + 2 + 3 * d
def Nv (N d : ℕ) : ℕ := N + 3 + 3 * d
def Fv (N d : ℕ) : ℕ := N + 4 + 3 * d

def q10 (N : ℕ) (args : List ℕ) : List ℕ :=
  args ++ replicate (N - args.length) (N + 1) ++ [N]

def q5 (N base : ℕ) : Cmd → ℕ → ℕ → Cmd
  | .seq c d, o, dp => .seq (q5 N base c o dp) (q5 N base d (o + cnt c) dp)
  | .ifLt x y c d, o, dp => .ifLt x y (q5 N base c o dp) (q5 N base d (o + cnt c) dp)
  | .forLoop i x c, o, dp => .forLoop i x (q5 N base c o dp)
  | .lamLoop i c, o, dp =>
      .seq (.call (Bv N dp) (base + 2 * o + 1) (range (N + 2)))
        (.seq (.add (Bv N dp) N (Bv N dp))
          (.seq (.forLoop i (Bv N dp) (q5 N base c (o + 1) (dp + 1))) (.const (Bv N dp) 0)))
  | .call x f args, _, _ => .call x f (q10 N args)
  | .skip, _, _ => .skip
  | .const x n, _, _ => .const x n
  | .copy x y, _, _ => .copy x y
  | .succ x y, _, _ => .succ x y
  | .pred x y, _, _ => .pred x y
  | .add x y z, _, _ => .add x y z
  | .mul x y z, _, _ => .mul x y z
  | .pair x y z, _, _ => .pair x y z
  | .fst x y, _, _ => .fst x y
  | .snd x y, _, _ => .snd x y
  | .brk, _, _ => .brk

def q8 (N i : ℕ) (c' : Cmd) (dp : ℕ) : Cmd :=
  .seq (.add (Bv N dp) N (Nv N dp))
    (.seq (.forLoop i (Bv N dp) (.seq (.const (Fv N dp) 1) (.seq c' (.const (Fv N dp) 0))))
      (.copy 0 (Fv N dp)))

def q2 (N base o dp : ℕ) : Cmd :=
  .seq (.succ (Nv N dp) (Nv N dp))
    (.seq (.call (Fv N dp) (base + 2 * o) (range (N + 4 + 3 * dp)))
      (.ifLt (N + 1) (Fv N dp) (.copy 0 (Nv N dp))
        (.call 0 (base + 2 * o + 1) (range (N + 4 + 3 * dp)))))

def gen (N base : ℕ) : Cmd → ℕ → ℕ → List Cmd
  | .lamLoop i c, o, dp =>
      [q8 N i (q5 N base c (o + 1) (dp + 1)) dp, q2 N base o dp] ++
        gen N base c (o + 1) (dp + 1)
  | .seq c d, o, dp => gen N base c o dp ++ gen N base d (o + cnt c) dp
  | .ifLt _ _ c d, o, dp => gen N base c o dp ++ gen N base d (o + cnt c) dp
  | .forLoop _ _ c, o, dp => gen N base c o dp
  | _, _, _ => []

def Good (Q : List Cmd) (N base : ℕ) : Cmd → ℕ → ℕ → Prop
  | .lamLoop i c, o, dp =>
      Q[base + 2 * o]? = some (q8 N i (q5 N base c (o + 1) (dp + 1)) dp) ∧
      Q[base + 2 * o + 1]? = some (q2 N base o dp) ∧ Good Q N base c (o + 1) (dp + 1)
  | .seq c d, o, dp => Good Q N base c o dp ∧ Good Q N base d (o + cnt c) dp
  | .ifLt _ _ c d, o, dp => Good Q N base c o dp ∧ Good Q N base d (o + cnt c) dp
  | .forLoop _ _ c, o, dp => Good Q N base c o dp
  | _, _, _ => True

def Wf (N : ℕ) : Cmd → Prop
  | .skip => True
  | .const x _ => x < N
  | .copy x y => x < N ∧ y < N
  | .succ x y => x < N ∧ y < N
  | .pred x y => x < N ∧ y < N
  | .add x y z => x < N ∧ y < N ∧ z < N
  | .mul x y z => x < N ∧ y < N ∧ z < N
  | .pair x y z => x < N ∧ y < N ∧ z < N
  | .fst x y => x < N ∧ y < N
  | .snd x y => x < N ∧ y < N
  | .seq c d => Wf N c ∧ Wf N d
  | .ifLt x y c d => x < N ∧ y < N ∧ Wf N c ∧ Wf N d
  | .brk => True
  | .forLoop i x c => i < N ∧ x < N ∧ Wf N c
  | .lamLoop i c => i < N ∧ Wf N c
  | .call x _ args => x < N ∧ args.length ≤ N ∧ ∀ a ∈ args, a < N

def q0 (N : ℕ) (σ w : State) : State := fun v => if v < N then σ v else w v

def WOK (N : ℕ) (α : Ordinal.{0}) (w : State) (dp : ℕ) : Prop :=
  w N = α ∧ w (N + 1) = 0 ∧ ∀ d', dp ≤ d' → w (Bv N d') = 0

theorem q6 {N : ℕ} {σ w : State} {v : ℕ} (h : v < N) : q0 N σ w v = σ v := by
  simp [q0, h]

theorem q4 {N : ℕ} {σ w : State} {v : ℕ} (h : N ≤ v) : q0 N σ w v = w v := by
  simp [q0, Nat.not_lt.2 h]

theorem q3 {N : ℕ} {σ w : State} {x : ℕ} (a : Ordinal.{0}) (h : x < N) :
    Function.update (q0 N σ w) x a = q0 N (Function.update σ x a) w := by
  funext v
  by_cases hv : v = x
  · subst hv; simp [q0, h]
  · simp only [Function.update_apply, hv, if_false, q0]

theorem q1 {N : ℕ} {σ w : State} {x : ℕ} (a : Ordinal.{0}) (h : N ≤ x) :
    Function.update (q0 N σ w) x a = q0 N σ (Function.update w x a) := by
  funext v
  by_cases hv : v = x
  · subst hv; simp [q0, Nat.not_lt.2 h]
  · simp only [Function.update_apply, hv, if_false, q0]

theorem q24 (c β : Ordinal.{0}) (hβ : β ≠ 0) : olimsup (fun _ => c) β = c := by
  unfold olimsup
  have hpos : 0 < β := pos_iff_ne_zero.2 hβ
  apply le_antisymm
  · apply csInf_le'
    exact ⟨0, hpos, fun _ _ _ => le_rfl⟩
  · apply le_csInf
    · exact ⟨c, 0, hpos, fun _ _ _ => le_rfl⟩
    rintro o ⟨δ, hδ, hh⟩
    exact hh δ le_rfl hδ

theorem q12 {N : ℕ} {s : Ordinal.{0} → State} {w : State} {β : Ordinal.{0}}
    (hβ : β ≠ 0) : limState (fun γ => q0 N (s γ) w) β = q0 N (limState s β) w := by
  funext v
  by_cases hv : v < N
  · simp only [limState, q0, hv, if_true]
  · simp only [limState, q0, hv, if_false]
    exact q24 _ _ hβ

section Loops
variable {Q : List Cmd} {N : ℕ}

theorem q23 {i x : ℕ} {body : Cmd} {σ w : State} {s : Ordinal.{0} → State} {X : Ordinal.{0}}
    (hi : i < N) (hX : q0 N σ w x = X) (h0 : s 0 = σ)
    (hit : ∀ β < X, Exec 0 Q body (q0 N (Function.update (s β) i β) w) (q0 N (s (β + 1)) w, false))
    (hlim : ∀ β ≤ X, IsLim β → s β = limState s β) :
    Exec 0 Q (.forLoop i x body) (q0 N σ w) (q0 N (s X) w, false) := by
  have := Exec.forDone (lam := 0) (P := Q) (i := i) (x := x) (c := body) (σ := q0 N σ w)
    (fun β => q0 N (s β) w) (by simp [h0])
    (fun β hβ => by rw [hX] at hβ; rw [q3 _ hi]; exact hit β hβ)
    (fun β hβ hl => by
      rw [hX] at hβ
      rw [q12 hl.1, ← hlim β hβ hl])
  rw [hX] at this
  exact this

theorem q13 {i x : ℕ} {body : Cmd} {σ w : State} {s : Ordinal.{0} → State} {X θ : Ordinal.{0}}
    {τ : State}
    (hi : i < N) (hX : q0 N σ w x = X) (hθ : θ < X) (h0 : s 0 = σ)
    (hit : ∀ β < θ, Exec 0 Q body (q0 N (Function.update (s β) i β) w) (q0 N (s (β + 1)) w, false))
    (hlim : ∀ β ≤ θ, IsLim β → s β = limState s β)
    (hlast : Exec 0 Q body (q0 N (Function.update (s θ) i θ) w) (τ, true)) :
    Exec 0 Q (.forLoop i x body) (q0 N σ w) (τ, false) := by
  refine Exec.forBreak (fun β => q0 N (s β) w) θ (by rw [hX]; exact hθ) (by simp [h0])
    (fun β hβ => by rw [q3 _ hi]; exact hit β hβ)
    (fun β hβ hl => by
      rw [q12 hl.1, ← hlim β hβ hl]) ?_
  rw [q3 _ hi]; exact hlast

end Loops

end OMA.P_mo_108949

namespace OMA.P_mo_108949
open OMA.S_mo_108949

def w0 (N : ℕ) (α : Ordinal.{0}) : State := fun v => if v = N then α else 0

def wS (N : ℕ) (α : Ordinal.{0}) (m dp : ℕ) : State :=
  fun v => if v = N then α else if v = N + 3 + 3 * dp then (m : Ordinal.{0}) else 0

theorem q17 (n : ℕ) (g : State) :
    initState ((range n).map g) = fun v => if v < n then g v else 0 := by
  funext v
  simp only [initState, getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : v < n <;> simp [h]

theorem q18 {N : ℕ} {α : Ordinal.{0}} {w σ : State} {dp : ℕ} {args : List ℕ}
    (hw : WOK N α w dp) (hl : args.length ≤ N) (ha : ∀ a ∈ args, a < N) :
    initState ((q10 N args).map (q0 N σ w)) = q0 N (initState (args.map σ)) (w0 N α) := by
  funext v
  simp only [initState, q10, map_append, map_replicate, map_cons, map_nil]
  by_cases h2 : v < N
  · rw [getD_append _ _ _ _ (by simp; omega)]
    by_cases h1 : v < args.length
    · rw [getD_append _ _ _ _ (by simp; omega), getD_eq_getElem (hn := by simp; omega)]
      simp only [q0, h2, if_true, getElem_map, initState]
      rw [getD_eq_getElem (hn := by simp; omega)]
      simp [ha _ (getElem_mem h1)]
    · rw [getD_append_right _ _ _ _ (by simp; omega), getD_replicate (h := by simp; omega)]
      simp only [q0, h2, if_true, show ¬ (N + 1 < N) by omega, if_false, initState]
      rw [getD_eq_default (hn := by simp; omega), hw.2.1]
  · rw [getD_append_right _ _ _ _ (by simp; omega)]
    simp only [length_append, length_map, length_replicate]
    by_cases h3 : v = N
    · subst h3
      simp [q0, w0, hw.1, show args.length + (v - args.length) = v by omega]
    · rw [getD_eq_default (hn := by simp; omega)]
      simp [q0, h2, w0, h3]

theorem q15 {N : ℕ} {α : Ordinal.{0}} {σ w : State} {dp m : ℕ} (k : ℕ) (hk : N ≤ k)
    (hk2 : Nv N dp < k)
    (hw : ∀ v, N ≤ v → v < k → w v = wS N α m dp v) :
    initState ((range k).map (q0 N σ w)) = q0 N σ (wS N α m dp) := by
  rw [q17]
  funext v
  by_cases h : v < N
  · simp [q0, h, show v < k by omega]
  · by_cases h2 : v < k
    · simp [q0, h, h2, hw v (by omega) h2]
    · have : N ≤ Nv N dp := by simp only [Nv]; omega
      have e1 : v ≠ N := by omega
      have e2 : v ≠ N + 3 + 3 * dp := by simp only [Nv] at hk2; omega
      simp [h2, q0, h, wS, e1, e2]

theorem q35 {N base o dp : ℕ} {c : Cmd} {σ σ' w : State} (h : atomStep c σ = some σ')
    (hw : Wf N c) : q5 N base c o dp = c ∧ atomStep c (q0 N σ w) = some (q0 N σ' w) := by
  cases c <;> simp only [atomStep, reduceCtorEq, Option.some.injEq] at h <;> subst h <;>
    simp only [Wf] at hw <;> simp only [q5, true_and, atomStep, Option.some.injEq]
  all_goals first
    | rfl
    | (obtain ⟨h1, h2, h3⟩ := hw; rw [q6 h2, q6 h3, q3 _ h1])
    | (obtain ⟨h1, h2⟩ := hw; rw [q6 h2, q3 _ h1])
    | (rw [q3 _ hw])

theorem q40 {N : ℕ} {α : Ordinal.{0}} {n dp : ℕ} :
    Function.update (wS N α n dp) (Bv N dp) (α + n) (Fv N dp) = 0 := by
  simp only [Function.update_apply, wS, Fv, Bv, Nv]
  split_ifs <;> first | rfl | omega | skip

theorem q37 {N : ℕ} {α : Ordinal.{0}} {n dp : ℕ} (a : Ordinal.{0}) :
    WOK N α (Function.update (Function.update (wS N α n dp) (Bv N dp) (α + n)) (Fv N dp) a)
      (dp + 1) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [Function.update_apply, wS, Fv, Bv, Nv]
    split_ifs <;> first | rfl | omega | skip
  · simp only [Function.update_apply, wS, Fv, Bv, Nv]
    split_ifs <;> first | rfl | omega | skip
  · intro d' hd
    simp only [Function.update_apply, wS, Fv, Bv, Nv]
    split_ifs <;> first | rfl | omega | skip

section Sim
variable {κ α : Ordinal.{0}} {P Q : List Cmd} {N base : ℕ}

theorem q14 {c' : Cmd} {dp : ℕ} {X Y wT : State} (hF : wT (Fv N dp) = 0)
    (h : Exec 0 Q c' (q0 N X (Function.update wT (Fv N dp) 1))
      (q0 N Y (Function.update wT (Fv N dp) 1), false)) :
    Exec 0 Q (.seq (.const (Fv N dp) 1) (.seq c' (.const (Fv N dp) 0))) (q0 N X wT)
      (q0 N Y wT, false) := by
  have hF' : N ≤ Fv N dp := by simp [Fv]; omega
  refine Exec.seqNormal (Exec.atom ?_) (Exec.seqNormal h (Exec.atom ?_))
  · simp [atomStep, q1 _ hF']
  · simp only [atomStep, q1 _ hF', Function.update_idem, Nat.cast_zero]
    rw [← hF, Function.update_eq_self]

theorem q25 {c' : Cmd} {dp : ℕ} {X wT τ : State}
    (h : Exec 0 Q c' (q0 N X (Function.update wT (Fv N dp) 1)) (τ, true)) :
    Exec 0 Q (.seq (.const (Fv N dp) 1) (.seq c' (.const (Fv N dp) 0))) (q0 N X wT)
      (τ, true) := by
  have hF' : N ≤ Fv N dp := by simp [Fv]; omega
  refine Exec.seqNormal (Exec.atom ?_) (Exec.seqBreak h)
  simp [atomStep, q1 _ hF']

theorem q33 {i : ℕ} {c' : Cmd} {dp : ℕ} {σ σo : State} {s : Ordinal.{0} → State}
    {θ : Ordinal.{0}} (n : ℕ) (hi : i < N) (h0 : s 0 = σ)
    (hit : ∀ β < θ, ∀ w, WOK N α w (dp + 1) →
      Exec 0 Q c' (q0 N (Function.update (s β) i β) w) (q0 N (s (β + 1)) w, false))
    (hlim : ∀ β ≤ θ, IsLim β → s β = limState s β)
    (hlast : ∀ w, WOK N α w (dp + 1) →
      Exec 0 Q c' (q0 N (Function.update (s θ) i θ) w) (q0 N σo w, true)) :
    ∃ τ b, Exec 0 Q (q8 N i c' dp) (q0 N σ (wS N α n dp)) (τ, b) ∧
      τ 0 = (if θ < α + n then 1 else 0) := by
  set wT := Function.update (wS N α n dp) (Bv N dp) (α + n) with hwT
  have hB : N ≤ Bv N dp := by simp [Bv]; omega
  have hadd : atomStep (.add (Bv N dp) N (Nv N dp)) (q0 N σ (wS N α n dp)) =
      some (q0 N σ wT) := by
    simp only [atomStep, Option.some.injEq]
    rw [q4 le_rfl, q4 (by simp [Nv]; omega), q1 _ hB]
    simp [wS, Nv, wT, show ¬ (N + 3 + 3 * dp = N) by omega]
  have hF : wT (Fv N dp) = 0 := q40
  have hok : ∀ a, WOK N α (Function.update wT (Fv N dp) a) (dp + 1) := fun a => q37 a
  have hX : q0 N σ wT (Bv N dp) = α + n := by
    rw [q4 hB]; simp [wT]
  have hF0 : N ≤ Fv N dp := by simp [Fv]; omega
  by_cases hb : θ < α + n
  · have hl := q13 (Q := Q) (body := .seq (.const (Fv N dp) 1) (.seq c' (.const (Fv N dp) 0)))
      hi hX hb h0 (fun β hβ => q14 hF (hit β hβ _ (hok 1))) hlim
      (q25 (hlast _ (hok 1)))
    refine ⟨_, false, Exec.seqNormal (Exec.atom hadd) (Exec.seqNormal hl (Exec.atom rfl)), ?_⟩
    simp [hb, q4 hF0]
  · have hl := q23 (Q := Q) (body := .seq (.const (Fv N dp) 1) (.seq c' (.const (Fv N dp) 0)))
      hi hX h0 (fun β hβ => q14 hF (hit β (lt_of_lt_of_le hβ (not_lt.1 hb)) _ (hok 1)))
      (fun β hβ hl => hlim β (le_trans hβ (not_lt.1 hb)) hl)
    refine ⟨_, false, Exec.seqNormal (Exec.atom hadd) (Exec.seqNormal hl (Exec.atom rfl)), ?_⟩
    simp [hb, q4 hF0, hF]

end Sim

end OMA.P_mo_108949

namespace OMA.P_mo_108949
open OMA.S_mo_108949

section Sim2
variable {κ α : Ordinal.{0}} {P Q : List Cmd} {N base : ℕ}

theorem q16 {i : ℕ} {c' : Cmd} {o dp : ℕ} {σ σo : State} {s : Ordinal.{0} → State}
    {θ : Ordinal.{0}} (hi : i < N) (h0 : s 0 = σ)
    (hit : ∀ β < θ, ∀ w, WOK N α w (dp + 1) →
      Exec 0 Q c' (q0 N (Function.update (s β) i β) w) (q0 N (s (β + 1)) w, false))
    (hlim : ∀ β ≤ θ, IsLim β → s β = limState s β)
    (hlast : ∀ w, WOK N α w (dp + 1) →
      Exec 0 Q c' (q0 N (Function.update (s θ) i θ) w) (q0 N σo w, true))
    (hT : Q[base + 2 * o]? = some (q8 N i c' dp))
    (hS : Q[base + 2 * o + 1]? = some (q2 N base o dp)) (m : ℕ)
    (hrec : ¬ θ < α + ((m + 1 : ℕ) : Ordinal.{0}) → ∃ (n : ℕ) (τ : State) (b : Bool),
      θ < α + n ∧ Exec 0 Q (q2 N base o dp) (q0 N σ (wS N α (m + 1) dp)) (τ, b) ∧
        τ 0 = n) :
    ∃ (n : ℕ) (τ : State) (b : Bool), θ < α + n ∧
      Exec 0 Q (q2 N base o dp) (q0 N σ (wS N α m dp)) (τ, b) ∧ τ 0 = n := by
  have hNv : N ≤ Nv N dp := by simp only [Nv]; omega
  have hFv : N ≤ Fv N dp := by simp only [Fv]; omega
  have hsucc : atomStep (.succ (Nv N dp) (Nv N dp)) (q0 N σ (wS N α m dp)) =
      some (q0 N σ (wS N α (m + 1) dp)) := by
    simp only [atomStep, Option.some.injEq]
    rw [q4 hNv, q1 _ hNv]
    congr 1
    funext v
    by_cases hv : v = Nv N dp
    · subst hv
      rw [Function.update_self]
      simp only [wS, Nv, if_neg (show ¬ (N + 3 + 3 * dp = N) by omega), if_true]
      push_cast; rfl
    · rw [Function.update_of_ne hv]
      simp only [Nv] at hv
      simp only [wS, if_neg hv]
  obtain ⟨τt, bt, hte, hτt⟩ := q33 (Q := Q) (m + 1) hi h0 hit hlim hlast
  have hframeT : initState ((range (N + 4 + 3 * dp)).map (q0 N σ (wS N α (m + 1) dp))) =
      q0 N σ (wS N α (m + 1) dp) :=
    q15 _ (by omega) (by simp only [Nv]; omega) (fun v _ _ => rfl)
  have hcallT : Exec 0 Q (.call (Fv N dp) (base + 2 * o) (range (N + 4 + 3 * dp)))
      (q0 N σ (wS N α (m + 1) dp))
      (q0 N σ (Function.update (wS N α (m + 1) dp) (Fv N dp) (τt 0)), false) := by
    rw [← q1 _ hFv]
    exact Exec.call hT (by rw [hframeT]; exact hte)
  have e1 : (N + 1) ≠ Fv N dp := by simp only [Fv]; omega
  have hv1 : q0 N σ (Function.update (wS N α (m + 1) dp) (Fv N dp) (τt 0)) (N + 1) = 0 := by
    rw [q4 (by omega), Function.update_of_ne e1]
    simp only [wS, if_neg (show ¬ (N + 1 = N) by omega), if_neg (show ¬ (N + 1 = N + 3 + 3 * dp) by omega)]
  have hvF : q0 N σ (Function.update (wS N α (m + 1) dp) (Fv N dp) (τt 0)) (Fv N dp) = τt 0 := by
    rw [q4 hFv, Function.update_self]
  by_cases hb : θ < α + ((m + 1 : ℕ) : Ordinal.{0})
  · have h1 : τt 0 = 1 := by rw [hτt, if_pos hb]
    refine ⟨m + 1, _, false, hb, Exec.seqNormal (Exec.atom hsucc)
      (Exec.seqNormal hcallT (Exec.ifTrue ?_ (Exec.atom rfl))), ?_⟩
    · rw [hv1, hvF, h1]; exact zero_lt_one
    · simp only [Function.update_self]
      rw [q4 hNv, Function.update_of_ne (by simp only [Nv, Fv]; omega)]
      simp only [wS, Nv, if_neg (show ¬ (N + 3 + 3 * dp = N) by omega), if_true]
  · have h1 : τt 0 = 0 := by rw [hτt, if_neg hb]
    obtain ⟨n, τr, br, hn, hre, hτr⟩ := hrec hb
    have hframeR : initState ((range (N + 4 + 3 * dp)).map
        (q0 N σ (Function.update (wS N α (m + 1) dp) (Fv N dp) (τt 0)))) =
        q0 N σ (wS N α (m + 1) dp) :=
      q15 _ (by omega) (by simp only [Nv]; omega)
        (fun v _ hv => Function.update_of_ne (by simp only [Fv]; omega) _ _)
    refine ⟨n, _, false, hn, Exec.seqNormal (Exec.atom hsucc)
      (Exec.seqNormal hcallT (Exec.ifFalse ?_ (Exec.call hS (by rw [hframeR]; exact hre)))), ?_⟩
    · rw [hv1, hvF, h1]; exact lt_irrefl 0
    · simp only [Function.update_self]; exact hτr

theorem q29 {i : ℕ} {c' : Cmd} {o dp : ℕ} {σ σo : State} {s : Ordinal.{0} → State}
    {θ : Ordinal.{0}} (hi : i < N) (h0 : s 0 = σ)
    (hit : ∀ β < θ, ∀ w, WOK N α w (dp + 1) →
      Exec 0 Q c' (q0 N (Function.update (s β) i β) w) (q0 N (s (β + 1)) w, false))
    (hlim : ∀ β ≤ θ, IsLim β → s β = limState s β)
    (hlast : ∀ w, WOK N α w (dp + 1) →
      Exec 0 Q c' (q0 N (Function.update (s θ) i θ) w) (q0 N σo w, true))
    (hT : Q[base + 2 * o]? = some (q8 N i c' dp))
    (hS : Q[base + 2 * o + 1]? = some (q2 N base o dp)) (K : ℕ) (hK : θ < α + K) :
    ∀ j m : ℕ, K - m ≤ j → ∃ (n : ℕ) (τ : State) (b : Bool), θ < α + n ∧
      Exec 0 Q (q2 N base o dp) (q0 N σ (wS N α m dp)) (τ, b) ∧ τ 0 = n := by
  intro j
  induction j with
  | zero =>
    intro m hm
    refine q16 hi h0 hit hlim hlast hT hS m (fun hb => absurd ?_ hb)
    refine lt_of_lt_of_le hK ?_
    gcongr
    exact_mod_cast (by omega : K ≤ m + 1)
  | succ j ih =>
    intro m hm
    exact q16 hi h0 hit hlim hlast hT hS m (fun _ => ih (m + 1) (by omega))

theorem q36 {N dp : ℕ} {α : Ordinal.{0}} {σ w : State} (hw : WOK N α w dp) :
    initState ((range (N + 2)).map (q0 N σ w)) = q0 N σ (wS N α 0 dp) := by
  rw [q17]
  funext v
  by_cases h : v < N
  · simp [q0, h, show v < N + 2 by omega]
  · by_cases h2 : v = N
    · subst h2; simp [q0, wS, hw.1]
    · by_cases h3 : v = N + 1
      · subst h3; simp [q0, wS, hw.2.1]
      · simp [q0, wS, h, h2, show ¬ v < N + 2 by omega]

theorem sim (hN : 0 < N) (hκ : ∀ θ < κ, ∃ K : ℕ, θ < α + K)
    (hP : ∀ (f : ℕ) (body : Cmd), P[f]? = some body →
      Wf N body ∧ ∃ o', Q[f]? = some (q5 N base body o' 0) ∧ Good Q N base body o' 0)
    {c : Cmd} {σ : State} {r : State × Bool} (h : Exec κ P c σ r) :
    ∀ o dp w, Wf N c → Good Q N base c o dp → WOK N α w dp →
      Exec 0 Q (q5 N base c o dp) (q0 N σ w) (q0 N r.1 w, r.2) := by
  induction h with
  | atom hst =>
    intro o dp w hw _ _
    obtain ⟨e, h2⟩ := q35 (base := base) (o := o) (dp := dp) (w := w) hst hw
    rw [e]; exact Exec.atom h2
  | brk σ =>
    intro o dp w _ _ _
    simp only [q5]; exact Exec.brk _
  | seqNormal _ _ ih1 ih2 =>
    intro o dp w hw hg hok
    simp only [q5]
    exact Exec.seqNormal (ih1 o dp w hw.1 hg.1 hok) (ih2 _ dp w hw.2 hg.2 hok)
  | seqBreak _ ih =>
    intro o dp w hw hg hok
    simp only [q5]
    exact Exec.seqBreak (ih o dp w hw.1 hg.1 hok)
  | ifTrue hlt _ ih =>
    intro o dp w hw hg hok
    simp only [q5]
    exact Exec.ifTrue (by rw [q6 hw.1, q6 hw.2.1]; exact hlt) (ih o dp w hw.2.2.1 hg.1 hok)
  | ifFalse hlt _ ih =>
    intro o dp w hw hg hok
    simp only [q5]
    exact Exec.ifFalse (by rw [q6 hw.1, q6 hw.2.1]; exact hlt)
      (ih _ dp w hw.2.2.2 hg.2 hok)
  | forDone s h0 _ hlim ih =>
    intro o dp w hw hg hok
    simp only [q5]
    exact q23 hw.1 (q6 hw.2.1) h0 (fun β hβ => ih β hβ o dp w hw.2.2 hg hok) hlim
  | forBreak s θ hθ h0 _ hlim _ ih ih2 =>
    intro o dp w hw hg hok
    simp only [q5]
    exact q13 hw.1 (q6 hw.2.1) hθ h0 (fun β hβ => ih β hβ o dp w hw.2.2 hg hok) hlim
      (ih2 o dp w hw.2.2 hg hok)
  | @lamBreak i c σ σ' s θ hθ h0 _ hlim _ ihit ihlast =>
    intro o dp w hw hg hok
    simp only [q5]
    obtain ⟨hT, hS, hg'⟩ := hg
    obtain ⟨K, hK⟩ := hκ θ hθ
    have hit' : ∀ β < θ, ∀ w', WOK N α w' (dp + 1) →
        Exec 0 Q (q5 N base c (o + 1) (dp + 1)) (q0 N (Function.update (s β) i β) w')
          (q0 N (s (β + 1)) w', false) :=
      fun β hβ w' hw' => ihit β hβ (o + 1) (dp + 1) w' hw.2 hg' hw'
    have hlast' : ∀ w', WOK N α w' (dp + 1) →
        Exec 0 Q (q5 N base c (o + 1) (dp + 1)) (q0 N (Function.update (s θ) i θ) w')
          (q0 N σ' w', true) :=
      fun w' hw' => ihlast (o + 1) (dp + 1) w' hw.2 hg' hw'
    obtain ⟨n, τ, b, hn, hex, hτ⟩ :=
      q29 (σ := σ) hw.1 h0 hit' hlim hlast' hT hS K hK (K - 0) 0 le_rfl
    have hB : N ≤ Bv N dp := by simp only [Bv]; omega
    have hcall : Exec 0 Q (.call (Bv N dp) (base + 2 * o + 1) (range (N + 2))) (q0 N σ w)
        (q0 N σ (Function.update w (Bv N dp) n), false) := by
      rw [← q1 _ hB, ← hτ]
      exact Exec.call hS (by rw [q36 hok]; exact hex)
    have eNB : N ≠ Bv N dp := by simp only [Bv]; omega
    have hadd : atomStep (.add (Bv N dp) N (Bv N dp)) (q0 N σ (Function.update w (Bv N dp) n)) =
        some (q0 N σ (Function.update w (Bv N dp) (α + n))) := by
      simp only [atomStep, Option.some.injEq]
      rw [q4 le_rfl, q4 hB, q1 _ hB, Function.update_idem,
        Function.update_of_ne eNB, Function.update_self, hok.1]
    have hok' : WOK N α (Function.update w (Bv N dp) (α + n)) (dp + 1) := by
      refine ⟨?_, ?_, ?_⟩
      · rw [Function.update_of_ne eNB, hok.1]
      · rw [Function.update_of_ne (by simp only [Bv]; omega), hok.2.1]
      · intro d' hd
        rw [Function.update_of_ne (by simp only [Bv]; omega), hok.2.2 d' (by omega)]
    have hX : q0 N σ (Function.update w (Bv N dp) (α + n)) (Bv N dp) = α + n := by
      rw [q4 hB, Function.update_self]
    have hloop := q13 (Q := Q) hw.1 hX hn h0 (fun β hβ => hit' β hβ _ hok') hlim
      (hlast' _ hok')
    have hfin : atomStep (.const (Bv N dp) 0) (q0 N σ' (Function.update w (Bv N dp) (α + n))) =
        some (q0 N σ' w) := by
      simp only [atomStep, Option.some.injEq]
      rw [q1 _ hB, Function.update_idem, Nat.cast_zero, ← hok.2.2 dp le_rfl,
        Function.update_eq_self]
    exact Exec.seqNormal hcall (Exec.seqNormal (Exec.atom hadd)
      (Exec.seqNormal hloop (Exec.atom hfin)))
  | @call x f args body σ τ b hf _ ih =>
    intro o dp w hw hg hok
    simp only [q5]
    obtain ⟨hwf, o', hQ, hg'⟩ := hP _ _ hf
    have hw0 : WOK N α (w0 N α) 0 := by
      refine ⟨by simp [w0], by simp [w0], fun d' _ => ?_⟩
      simp only [w0]; rw [if_neg (by simp only [Bv]; omega)]
    have h1 := ih o' 0 (w0 N α) hwf hg' hw0
    have hex := Exec.call (x := x) (σ := q0 N σ w) hQ
      (by rw [q18 hok hw.2.1 hw.2.2]; exact h1)
    rw [q6 hN, q3 _ hw.1] at hex
    exact hex

end Sim2

end OMA.P_mo_108949

namespace OMA.P_mo_108949
open OMA.S_mo_108949

def mv : Cmd → ℕ
  | .skip => 0
  | .const x _ => x + 1
  | .copy x y => x + y + 1
  | .succ x y => x + y + 1
  | .pred x y => x + y + 1
  | .add x y z => x + y + z + 1
  | .mul x y z => x + y + z + 1
  | .pair x y z => x + y + z + 1
  | .fst x y => x + y + 1
  | .snd x y => x + y + 1
  | .seq c d => mv c + mv d
  | .ifLt x y c d => x + y + 1 + mv c + mv d
  | .brk => 0
  | .forLoop i x c => i + x + 1 + mv c
  | .lamLoop i c => i + 1 + mv c
  | .call x _ args => x + 1 + args.length + args.sum + 1

theorem q38 (c : Cmd) : ∀ M, mv c ≤ M → Wf M c := by
  induction c with
  | seq c d ihc ihd => intro M h; simp only [mv] at h; exact ⟨ihc M (by omega), ihd M (by omega)⟩
  | ifLt x y c d ihc ihd =>
    intro M h; simp only [mv] at h; exact ⟨by omega, by omega, ihc M (by omega), ihd M (by omega)⟩
  | forLoop i x c ih => intro M h; simp only [mv] at h; exact ⟨by omega, by omega, ih M (by omega)⟩
  | lamLoop i c ih => intro M h; simp only [mv] at h; exact ⟨by omega, ih M (by omega)⟩
  | call x f args =>
    intro M h; simp only [mv] at h
    refine ⟨by omega, by omega, fun a ha => ?_⟩
    have := le_sum_of_mem ha
    omega
  | _ => intro M h; simp only [mv] at h; simp only [Wf]; all_goals omega

def q9 (N base : ℕ) : List Cmd → ℕ → List Cmd
  | [], _ => []
  | c :: cs, o => q5 N base c o 0 :: q9 N base cs (o + cnt c)

def q21 (N base : ℕ) : List Cmd → ℕ → List Cmd
  | [], _ => []
  | c :: cs, o => gen N base c o 0 ++ q21 N base cs (o + cnt c)

theorem q11 (N base : ℕ) (c : Cmd) : ∀ o dp, (gen N base c o dp).length = 2 * cnt c := by
  induction c with
  | seq c d ihc ihd => intro o dp; simp only [gen, cnt, length_append, ihc, ihd]; ring
  | ifLt x y c d ihc ihd => intro o dp; simp only [gen, cnt, length_append, ihc, ihd]; ring
  | forLoop i x c ih => intro o dp; simp only [gen, cnt, ih]
  | lamLoop i c ih =>
    intro o dp; simp only [gen, cnt, length_append, ih]; simp; ring
  | _ => intro o dp; simp [gen, cnt]

theorem q7 (N base : ℕ) (cs : List Cmd) : ∀ o, (q9 N base cs o).length = cs.length := by
  induction cs with
  | nil => intro o; rfl
  | cons c cs ih => intro o; simp [q9, ih]

theorem q27 (Q : List Cmd) (N base : ℕ) (c : Cmd) :
    ∀ o dp (A B : List Cmd), A.length = base + 2 * o → Q = A ++ gen N base c o dp ++ B →
      Good Q N base c o dp := by
  induction c with
  | seq c d ihc ihd =>
    intro o dp A B hA hQ
    simp only [gen, append_assoc] at hQ
    refine ⟨ihc o dp A _ hA (by rw [hQ, append_assoc]), ihd _ dp (A ++ gen N base c o dp) B
      (by rw [length_append, q11, hA]; ring) (by rw [hQ]; simp)⟩
  | ifLt x y c d ihc ihd =>
    intro o dp A B hA hQ
    simp only [gen, append_assoc] at hQ
    refine ⟨ihc o dp A _ hA (by rw [hQ, append_assoc]), ihd _ dp (A ++ gen N base c o dp) B
      (by rw [length_append, q11, hA]; ring) (by rw [hQ]; simp)⟩
  | forLoop i x c ih => intro o dp A B hA hQ; exact ih o dp A B hA hQ
  | lamLoop i c ih =>
    intro o dp A B hA hQ
    simp only [gen] at hQ
    refine ⟨?_, ?_, ih (o + 1) (dp + 1) (A ++ [q8 N i (q5 N base c (o + 1) (dp + 1)) dp,
      q2 N base o dp]) B (by simp [hA]; ring) (by rw [hQ]; simp)⟩
    · rw [hQ, ← hA]; simp
    · rw [hQ, ← hA]; simp
  | _ => intro o dp A B _ _; trivial

theorem q26 (Q : List Cmd) (N base : ℕ) (cs : List Cmd) :
    ∀ o (A B : List Cmd), A.length = base + 2 * o → Q = A ++ q21 N base cs o ++ B →
      ∀ (f : ℕ) (body : Cmd), cs[f]? = some body →
        ∃ o', (q9 N base cs o)[f]? = some (q5 N base body o' 0) ∧ Good Q N base body o' 0 := by
  induction cs with
  | nil => intro o A B _ _ f body h; simp at h
  | cons c cs ih =>
    intro o A B hA hQ f body hf
    simp only [q21, append_assoc] at hQ
    cases f with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hf
      subst hf
      exact ⟨o, by simp [q9], q27 Q N base _ o 0 A _ hA (by rw [hQ, append_assoc])⟩
    | succ f =>
      simp only [List.getElem?_cons_succ] at hf
      obtain ⟨o', h1, h2⟩ := ih (o + cnt c) (A ++ gen N base c o 0) B
        (by rw [length_append, q11, hA]; ring) (by rw [hQ]; simp) f body hf
      exact ⟨o', by simpa [q9] using h1, h2⟩

theorem q19 (N base : ℕ) (c : Cmd) : ∀ o dp, NoLam (q5 N base c o dp) := by
  induction c with
  | seq c d ihc ihd => intro o dp; exact ⟨ihc _ _, ihd _ _⟩
  | ifLt x y c d ihc ihd => intro o dp; exact ⟨ihc _ _, ihd _ _⟩
  | forLoop i x c ih => intro o dp; exact ih _ _
  | lamLoop i c ih => intro o dp; exact ⟨trivial, trivial, ih _ _, trivial⟩
  | _ => intro o dp; trivial

theorem q32 (N base : ℕ) (c : Cmd) : ∀ o dp, ∀ d ∈ gen N base c o dp, NoLam d := by
  induction c with
  | seq c d ihc ihd =>
    intro o dp e he; simp only [gen, mem_append] at he
    rcases he with he | he; exacts [ihc _ _ e he, ihd _ _ e he]
  | ifLt x y c d ihc ihd =>
    intro o dp e he; simp only [gen, mem_append] at he
    rcases he with he | he; exacts [ihc _ _ e he, ihd _ _ e he]
  | forLoop i x c ih => intro o dp e he; exact ih _ _ e he
  | lamLoop i c ih =>
    intro o dp e he
    simp only [gen, mem_append, mem_cons, not_mem_nil, or_false] at he
    rcases he with (he | he) | he
    · subst he; exact ⟨trivial, ⟨trivial, q19 N base c _ _, trivial⟩, trivial⟩
    · subst he; exact ⟨trivial, trivial, trivial, trivial⟩
    · exact ih _ _ e he
  | _ => intro o dp e he; simp [gen] at he

theorem q28 (N base : ℕ) (cs : List Cmd) : ∀ o, ∀ d ∈ q9 N base cs o, NoLam d := by
  induction cs with
  | nil => intro o d hd; simp [q9] at hd
  | cons c cs ih =>
    intro o d hd
    simp only [q9, mem_cons] at hd
    rcases hd with hd | hd
    · subst hd; exact q19 N base c _ _
    · exact ih _ d hd

theorem q30 (N base : ℕ) (cs : List Cmd) : ∀ o, ∀ d ∈ q21 N base cs o, NoLam d := by
  induction cs with
  | nil => intro o d hd; simp [q21] at hd
  | cons c cs ih =>
    intro o d hd
    simp only [q21, mem_append] at hd
    rcases hd with hd | hd
    · exact q32 N base c _ _ d hd
    · exact ih _ d hd

end OMA.P_mo_108949

namespace OMA.P_mo_108949
open OMA.S_mo_108949

def q20 (N f r : ℕ) : Cmd :=
  .seq (.copy N 0) (.call 0 f (q10 N ((range r).map (· + 1))))

theorem q39 (N : ℕ) (α : Ordinal.{0}) : WOK N α (w0 N α) 0 := by
  refine ⟨by simp [w0], by simp [w0], fun d' _ => ?_⟩
  simp only [w0]; rw [if_neg (by simp only [Bv]; omega)]

theorem final : ∀ α κ : Ordinal.{0}, IsLeast {κ' : Ordinal.{0} | α < κ' ∧ Admissible κ'} κ →
      ∀ (r : ℕ) (F : (Fin r → Ordinal.{0}) → Ordinal.{0}),
        (∀ x : Fin r → Ordinal.{0}, (∀ i, x i < κ) → F x < κ) →
        (∃ (P : List Cmd) (f : ℕ), ∀ x : Fin r → Ordinal.{0}, (∀ i, x i < κ) →
          Computes κ P f (ofFn x) (F x)) →
        ∃ (Q : List Cmd) (g : ℕ), (∀ c ∈ Q, NoLam c) ∧
          ∀ x : Fin r → Ordinal.{0}, (∀ i, x i < κ) →
            Computes 0 Q g (α :: ofFn x) (F x) := by
  intro α κ hκ r F _ hex0
  obtain ⟨P, f, hPF⟩ := hex0
  obtain ⟨N, hNdef⟩ : ∃ N, N = r + 1 + (P.map mv).sum := ⟨_, rfl⟩
  have hN0 : 0 < N := by omega
  have hrN : r < N := by omega
  have hWf : ∀ body ∈ P, Wf N body := fun body hb => q38 body N (by
    have := le_sum_of_mem (mem_map_of_mem (f := mv) hb); omega)
  obtain ⟨base, hbase⟩ : ∃ base, base = P.length + 1 := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = q9 N base P 0 ++ [q20 N f r] ++ q21 N base P 0 := ⟨_, rfl⟩
  have hP' : ∀ (g : ℕ) (body : Cmd), P[g]? = some body →
      Wf N body ∧ ∃ o', Q[g]? = some (q5 N base body o' 0) ∧ Good Q N base body o' 0 := by
    intro g body hg
    refine ⟨hWf body (mem_of_getElem? hg), ?_⟩
    obtain ⟨o', h1, h2⟩ := q26 Q N base P 0 (q9 N base P 0 ++ [q20 N f r]) []
      (by simp [q7, hbase]) (by simp [hQ]) g body hg
    refine ⟨o', ?_, h2⟩
    have hlt : g < (q9 N base P 0).length := by
      rw [q7]; exact (List.getElem?_eq_some_iff.1 hg).1
    rw [hQ, append_assoc, List.getElem?_append_left hlt]
    exact h1
  refine ⟨Q, P.length, ?_, ?_⟩
  · intro c hc
    rw [hQ] at hc
    simp only [mem_append, mem_singleton] at hc
    rcases hc with (hc | hc) | hc
    · exact q28 N base P 0 c hc
    · subst hc; exact ⟨trivial, trivial⟩
    · exact q30 N base P 0 c hc
  · intro x hx
    obtain ⟨body, τ, b, hbody, hex, hτ⟩ := hPF x hx
    obtain ⟨hwf, o', hQf, hg⟩ := hP' f body hbody
    have hs := sim (κ := κ) (α := α) (base := base) hN0 (fun θ hθ => q31 α κ hκ θ hθ) hP'
      hex o' 0 (w0 N α) hwf hg (q39 N α)
    obtain ⟨σw, hσwdef⟩ : ∃ σw, σw = Function.update (initState (α :: ofFn x)) N α :=
      ⟨_, rfl⟩
    have hσw : q0 N σw σw = σw := by
      funext v; simp only [q0]; split_ifs <;> rfl
    have hlen : (α :: ofFn x).length = r + 1 := by simp
    have hok : WOK N α σw 0 := by
      refine ⟨by rw [hσwdef, Function.update_self], ?_, ?_⟩
      · rw [hσwdef, Function.update_of_ne (by omega)]
        simp only [initState]
        rw [getD_eq_default (hn := by rw [hlen]; omega)]
      · intro d' _
        rw [hσwdef, Function.update_of_ne (by simp only [Bv]; omega)]
        simp only [initState]
        rw [getD_eq_default (hn := by rw [hlen]; simp only [Bv]; omega)]
    have hargs : ((range r).map (· + 1)).map σw = ofFn x := by
      apply List.ext_getElem
      · simp
      · intro k h1 h2
        simp only [getElem_map, getElem_range, List.getElem_ofFn]
        have hk : k < r := by simpa using h1
        rw [hσwdef, Function.update_of_ne (by omega)]
        simp only [initState, getD_cons_succ]
        rw [getD_eq_getElem (hn := by simpa using hk)]
        simp
    have hfr := q18 (σ := σw) hok (args := (range r).map (· + 1)) (by simp; omega)
      (by intro a ha; simp at ha; omega)
    rw [hσw, hargs] at hfr
    have hcopy : atomStep (.copy N 0) (initState (α :: ofFn x)) = some σw := by
      simp [atomStep, hσwdef, initState]
    refine ⟨q20 N f r, _, false, ?_,
      Exec.seqNormal (Exec.atom hcopy) (Exec.call hQf (by rw [hfr]; exact hs)), ?_⟩
    · rw [hQ, append_assoc, List.getElem?_append_right (by rw [q7])]
      simp [q7]
    · simp only [Function.update_self]
      rw [q6 hN0, hτ]

end OMA.P_mo_108949

theorem OMA.solution : type_of% @OMA.S_mo_108949.main := OMA.P_mo_108949.final
