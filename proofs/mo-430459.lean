import OMAStatements.S_mo_430459
import Mathlib
open OMA.S_mo_430459
private def allv (i : ℕ) (p : F) := F.neg (.ex i (.neg p))
private def imp (p q : F) := F.neg (.conj p (.neg q))
private def disj (p q : F) := F.neg (.conj (.neg p) (.neg q))
private def bound : F → ℕ
| .eqv i j | .mem i j => max i j + 1
| .neg p => bound p
| .conj p q => max (bound p) (bound q)
| .ex i p => max (i+1) (bound p)
private theorem loc {U : Type} (m : U → U → Prop) (p : F) (v w : ℕ → U) (h : ∀ i, i < bound p → v i = w i) : Sat m v p ↔ Sat m w p := by
  induction p generalizing v w with
  | eqv i j => simp only [Sat]; rw [h i (by simp only [bound]; omega), h j (by simp only [bound]; omega)]
  | mem i j => simp only [Sat]; rw [h i (by simp only [bound]; omega), h j (by simp only [bound]; omega)]
  | neg p ih => exact not_congr (ih _ _ h)
  | conj p q a b => simp only [bound] at h; exact and_congr (a _ _ (fun i hi => h i (by omega))) (b _ _ (fun i hi => h i (by omega)))
  | ex j p ih => simp only [bound] at h; apply exists_congr; intro z; apply ih; intro i hi; by_cases e : i = j <;> simp [e, Function.update_of_ne, h i (by omega)]

private def guardF (p : F) (n : ℕ) := F.ex 0 (.conj p (.ex n (.conj (.eqv n 0) (allv 0 (imp p (.eqv 0 n))))))
private def tot (p : F) := let g := guardF p (bound p + 3); disj (.conj g p) (.conj (.neg g) (.eqv 0 2))
private theorem sg {U : Type} (m : U → U → Prop) (p : F) (v : ℕ → U) (x y : U) : Sat m (Env v x y) (guardF p (bound p + 3)) ↔ ∃! z, GraphSat p m v x z := by
  classical
  let n := bound p + 3
  have aux (a b c : U) : Sat m (Function.update (Function.update (Function.update (Env v x y) 0 a) n b) 0 c) p ↔ GraphSat p m v x c := by
    apply loc; intro i hi; have hn : i ≠ n := by dsimp [n]; omega
    by_cases e : i = 0 <;> simp [Env, e, Function.update_of_ne, hn]
  change Sat m (Env v x y) (guardF p n) ↔ _
  have hn : n ≠ 0 := by dsimp [n]; omega
  simp only [guardF, allv, imp, Sat, not_exists, not_and, Classical.not_not, Function.update_self, Function.update_of_ne hn, Function.update_of_ne (Ne.symm hn), aux]
  simp [GraphSat, Env, ExistsUnique, Function.update_idem]
private theorem st {U : Type} (m : U → U → Prop) (p : F) (v : ℕ → U) (x y : U) : GraphSat (tot p) m v x y ↔ ((∃! z, GraphSat p m v x z) ∧ GraphSat p m v x y) ∨ (¬(∃! z, GraphSat p m v x z) ∧ y = v 2) := by
  classical
  change Sat m (Env v x y) (tot p) ↔ _
  simp only [tot, disj, Sat, sg]
  have h0 : Env v x y 0 = y := by simp [Env]
  have h2 : Env v x y 2 = v 2 := by simp [Env, Function.update_of_ne]
  rw [h0,h2]; change (¬ (¬ (_ ∧ GraphSat p m v x y) ∧ ¬ _)) ↔ _
  tauto

theorem OMA.solution : type_of% @OMA.S_mo_430459.main := by
  classical
  intro U _ m; constructor
  · intro H p v h
    have ab : Absolute (tot p) := by
      intro V _ r w x; by_cases e : ∃! z, GraphSat p r w x z
      · obtain ⟨a, ha, hu⟩ := e
        exact ⟨a, (st ..).2 (.inl ⟨⟨a,ha,hu⟩,ha⟩), fun b hb => hu b (by rcases (st ..).1 hb with k|k; exact k.2; exact False.elim (k.1 ⟨a,ha,hu⟩))⟩
      · exact ⟨w 2, (st ..).2 (.inr ⟨e,rfl⟩), fun b hb => by rcases (st ..).1 hb with k|k; exact False.elim (e k.1); exact k.2⟩
    obtain ⟨B,hB⟩ := H _ ab v (fun x _ => ab U m v x)
    refine ⟨B, fun x hx => ?_⟩
    obtain ⟨y,hy,k⟩ := hB x hx
    exact ⟨y,hy,by rcases (st ..).1 k with t|t; exact t.2; exact False.elim (t.1 (h x hx))⟩
  · exact fun H p _ => H p
