import OMAStatements.S_mo_488758
import Mathlib

/-!
MathOverflow 488758. Pumping. Only finitely many terms have all values distinct along every
root-to-leaf path (`np_finite`), so the infinite class of `m` contains a term
`t = C₁[C₂[u]]` with `C₂` a nonempty one-hole context and `C₂[u]`, `u` of equal value
(`not_np`). The terms `C₁[C₂^j[u]]` all have value `m` and lengths `L + j D` with `D ≥ 1`.
In `N = Multiplicative (ZMod (2 D))` with `y = ofAdd 1`, the value of a term is its length
mod `2 D`, so even and odd `j` give two distinct values, each taken infinitely often.
-/

namespace OMA.P488758

open OMA.S_mo_488758

/-- One-hole contexts in the free magma on one generator. -/
inductive Ctx
  | hole : Ctx
  | left : Ctx → FreeMagma Unit → Ctx
  | right : FreeMagma Unit → Ctx → Ctx

/-- Plug a term into the hole. -/
def plug : Ctx → FreeMagma Unit → FreeMagma Unit
  | Ctx.hole, w => w
  | Ctx.left C r, w => plug C w * r
  | Ctx.right l C, w => l * plug C w

/-- Number of leaves of a context (outside the hole). -/
def clen : Ctx → ℕ
  | Ctx.hole => 0
  | Ctx.left C r => clen C + r.length
  | Ctx.right l C => l.length + clen C

theorem clen_pos : ∀ C : Ctx, C ≠ Ctx.hole → 0 < clen C
  | Ctx.hole, h => absurd rfl h
  | Ctx.left C r, _ => by have := FreeMagma.length_pos r; simp only [clen]; omega
  | Ctx.right l C, _ => by have := FreeMagma.length_pos l; simp only [clen]; omega

theorem length_mul (a b : FreeMagma Unit) : (a * b).length = a.length + b.length := rfl

theorem length_plug (C : Ctx) (w : FreeMagma Unit) :
    (plug C w).length = clen C + w.length := by
  induction C with
  | hole => simp [plug, clen]
  | left C r ih => rw [plug, length_mul, ih, clen]; omega
  | right l C ih => rw [plug, length_mul, ih, clen]; omega

/-- Iterate a context. -/
def iter (C : Ctx) (u : FreeMagma Unit) : ℕ → FreeMagma Unit
  | 0 => u
  | j + 1 => plug C (iter C u j)

theorem length_iter (C : Ctx) (u : FreeMagma Unit) :
    ∀ j, (iter C u j).length = u.length + j * clen C
  | 0 => by simp [iter]
  | j + 1 => by rw [iter, length_plug, length_iter C u j, Nat.succ_mul]; omega

section

variable {M : Type} [Mul M] (x : M)

theorem eval_mul (a b : FreeMagma Unit) : eval x (a * b) = eval x a * eval x b := by
  simp [eval]

theorem eval_of (u : Unit) : eval x (FreeMagma.of u) = x := rfl

theorem plug_congr (C : Ctx) {w w' : FreeMagma Unit} (h : eval x w = eval x w') :
    eval x (plug C w) = eval x (plug C w') := by
  induction C with
  | hole => exact h
  | left C r ih => simp only [plug, eval_mul, ih]
  | right l C ih => simp only [plug, eval_mul, ih]

theorem eval_iter (C : Ctx) (u : FreeMagma Unit) (he : eval x (plug C u) = eval x u) :
    ∀ j, eval x (iter C u j) = eval x u
  | 0 => rfl
  | j + 1 => by rw [iter, plug_congr x C (eval_iter C u he j), he]

/-- No value in `A`, and no value repeated, along any root-to-leaf path. -/
def NP [DecidableEq M] : Finset M → FreeMagma Unit → Prop
  | A, FreeMagma.of _ => x ∉ A
  | A, l * r => eval x (l * r) ∉ A ∧ NP (insert (eval x (l * r)) A) l ∧
      NP (insert (eval x (l * r)) A) r

/-- A pumpable decomposition. -/
def Pump (t : FreeMagma Unit) : Prop :=
  ∃ C₁ C₂ u, C₂ ≠ Ctx.hole ∧ t = plug C₁ (plug C₂ u) ∧ eval x (plug C₂ u) = eval x u

theorem not_np [DecidableEq M] (t : FreeMagma Unit) :
    ∀ A : Finset M, ¬ NP x A t → Pump x t ∨ ∃ C u, t = plug C u ∧ eval x u ∈ A := by
  induction t with
  | ih1 u =>
    intro A h
    right
    refine ⟨Ctx.hole, FreeMagma.of u, rfl, ?_⟩
    simpa [NP, eval_of] using h
  | ih2 l r ihl ihr =>
    intro A h
    by_cases hv : eval x (l * r) ∈ A
    · exact Or.inr ⟨Ctx.hole, l * r, rfl, hv⟩
    have h2 : ¬ NP x (insert (eval x (l * r)) A) l ∨ ¬ NP x (insert (eval x (l * r)) A) r := by
      simp only [NP] at h
      tauto
    rcases h2 with hl | hr
    · rcases ihl _ hl with ⟨C₁, C₂, u, hC, rfl, he⟩ | ⟨C, u, rfl, hu⟩
      · exact Or.inl ⟨Ctx.left C₁ r, C₂, u, hC, rfl, he⟩
      · rcases Finset.mem_insert.1 hu with hu | hu
        · exact Or.inl ⟨Ctx.hole, Ctx.left C r, u, fun h => Ctx.noConfusion h, rfl, hu.symm⟩
        · exact Or.inr ⟨Ctx.left C r, u, rfl, hu⟩
    · rcases ihr _ hr with ⟨C₁, C₂, u, hC, rfl, he⟩ | ⟨C, u, rfl, hu⟩
      · exact Or.inl ⟨Ctx.right l C₁, C₂, u, hC, rfl, he⟩
      · rcases Finset.mem_insert.1 hu with hu | hu
        · exact Or.inl ⟨Ctx.hole, Ctx.right l C, u, fun h => Ctx.noConfusion h, rfl, hu.symm⟩
        · exact Or.inr ⟨Ctx.right l C, u, rfl, hu⟩

theorem np_finite [Fintype M] [DecidableEq M] :
    ∀ n, ∀ A : Finset M, Fintype.card M - A.card = n → {t | NP x A t}.Finite := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro A hA
    have hsub : {t | NP x A t} ⊆ {FreeMagma.of ()} ∪
        ⋃ a : {a : M // a ∉ A}, Set.image2 (· * ·) {l | NP x (insert a.1 A) l}
          {r | NP x (insert a.1 A) r} := by
      intro t ht
      cases t with
      | of u => exact Or.inl rfl
      | mul l r =>
        obtain ⟨h1, h2, h3⟩ := ht
        refine Or.inr (Set.mem_iUnion.2 ⟨⟨eval x (l * r), h1⟩, ?_⟩)
        exact ⟨l, h2, r, h3, rfl⟩
    refine Set.Finite.subset (Set.Finite.union (Set.finite_singleton _)
      (Set.finite_iUnion fun a => Set.Finite.image2 _ ?_ ?_)) hsub
    all_goals
      have h1 := Finset.card_insert_of_notMem a.2
      have h2 := Finset.card_le_univ (insert a.1 A)
      exact ih _ (by omega) _ rfl

end

theorem eval_zmod (k : ℕ) (t : FreeMagma Unit) :
    eval (Multiplicative.ofAdd (1 : ZMod k)) t = Multiplicative.ofAdd (t.length : ZMod k) := by
  induction t with
  | ih1 u => simp [eval_of]
  | ih2 l r ihl ihr =>
    rw [eval_mul, ihl, ihr, length_mul, Nat.cast_add, ofAdd_add]

theorem cast_eq_iff (k a b : ℕ) :
    (Multiplicative.ofAdd (a : ZMod k)) = Multiplicative.ofAdd (b : ZMod k) ↔ a % k = b % k := by
  rw [EmbeddingLike.apply_eq_iff_eq, ZMod.natCast_eq_natCast_iff']

end OMA.P488758

open OMA.P488758 OMA.S_mo_488758 in
theorem OMA.solution : type_of% @OMA.S_mo_488758.main := by
  intro M _ _ x m hinf
  classical
  have := Fintype.ofFinite M
  have hfin : {t | NP x ∅ t}.Finite := np_finite x _ ∅ rfl
  obtain ⟨t, ht, hnp⟩ := (hinf.sdiff hfin).nonempty
  rcases not_np x t ∅ hnp with ⟨C₁, C₂, u, hC, rfl, he⟩ | ⟨C, u, -, hu⟩
  swap
  · simp at hu
  have hD := clen_pos C₂ hC
  set D := clen C₂ with hDdef
  have : NeZero (2 * D) := ⟨by omega⟩
  let s : ℕ → FreeMagma Unit := fun j => plug C₁ (iter C₂ u j)
  have hs_eval : ∀ j, eval x (s j) = m := fun j =>
    (plug_congr x C₁ ((eval_iter x C₂ u he j).trans he.symm)).trans ht
  have hs_len : ∀ j, (s j).length = clen C₁ + u.length + j * D := fun j => by
    simp only [s, length_plug, length_iter, ← hDdef]; omega
  set L := clen C₁ + u.length
  let y : Multiplicative (ZMod (2 * D)) := Multiplicative.ofAdd 1
  have hy : ∀ i j, eval y (s i) = eval y (s j) ↔ (L + i * D) % (2 * D) = (L + j * D) % (2 * D) := by
    intro i j
    rw [eval_zmod, eval_zmod, cast_eq_iff, hs_len, hs_len]
  have hinj : ∀ c, Function.Injective fun j => s (2 * j + c) := by
    intro c i j h
    have h' := congrArg FreeMagma.length h
    simp only [hs_len] at h'
    have := Nat.eq_of_mul_eq_mul_right hD (Nat.add_left_cancel h')
    omega
  have hmem : ∀ c j, eval y (s (2 * j + c)) = eval y (s c) := by
    intro c j
    rw [hy]
    rw [show L + (2 * j + c) * D = (L + c * D) + j * (2 * D) by ring, Nat.add_mul_mod_self_right]
  refine ⟨Multiplicative (ZMod (2 * D)), inferInstance, inferInstance, y, eval y (s 0),
    eval y (s 1), ?_, ?_, ?_⟩
  · rw [Ne, hy]
    intro h
    have h2 : L % (2 * D) = (L + D) % (2 * D) := by simpa using h
    have h3 := (Nat.modEq_iff_dvd' (Nat.le_add_right L D)).1 h2
    rw [Nat.add_sub_cancel_left] at h3
    have := Nat.le_of_dvd hD h3
    omega
  all_goals
    refine Set.infinite_of_injective_forall_mem (hinj _) fun j => ⟨hs_eval _, hmem _ j⟩
