import Mathlib
/-! # “Cut-off” of the Adams exact couple
https://mathoverflow.net/questions/136258

In unshifted grading D(s,t) = π_t(X^s), E(s,t) = π_t(K^s). Extend the tower constantly below filtration zero, with zero cofibre groups.
-/
namespace OMA.S_mo_136258
abbrev next : ℤ → ℤ
  | .ofNat n => .ofNat (n+1)
  | .negSucc 0 => 0
  | .negSucc (n+1) => .negSucc n
abbrev Dx (D : ℕ → ℤ → Type) (s : ℤ) := D s.toNat
abbrev Ex (E : ℕ → ℤ → Type) : ℤ → ℤ → Type
  | .ofNat n => E n
  | .negSucc _ => fun _ => PUnit
instance eGroup (E : ℕ → ℤ → Type) [∀ n t, AddCommGroup (E n t)] (s t : ℤ) : AddCommGroup (Ex E s t) := by cases s <;> dsimp [Ex] <;> infer_instance
abbrev Exact {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] (f : A →+ B) (g : B →+ C) := f.range = g.ker
theorem main : ∀ (D E : ℕ → ℤ → Type) [∀ s t, AddCommGroup (D s t)] [∀ s t, AddCommGroup (E s t)]
    (i : ∀ s t, D (s+1) t →+ D s t) (j : ∀ s t, D s t →+ E s t) (k : ∀ s t, E s t →+ D (s+1) (t-1)),
    (∀ s t, Exact (i s t) (j s t) ∧ Exact (j s t) (k s t) ∧ Exact (k s t) (i s (t-1))) →
    ∃ (I : ∀ s t, Dx D (next s) t →+ Dx D s t) (J : ∀ s t, Dx D s t →+ Ex E s t) (K : ∀ s t, Ex E s t →+ Dx D (next s) (t-1)),
    (∀ s t, I (.ofNat s) t = i s t ∧ J (.ofNat s) t = j s t ∧ K (.ofNat s) t = k s t) ∧
    (∀ t, I (.negSucc 0) t = AddMonoidHom.id _) ∧ (∀ n t, I (.negSucc (n+1)) t = AddMonoidHom.id _) ∧
    (∀ s t, Exact (I s t) (J s t) ∧ Exact (J s t) (K s t) ∧ Exact (K s t) (I s (t-1))) := by sorry
end OMA.S_mo_136258
