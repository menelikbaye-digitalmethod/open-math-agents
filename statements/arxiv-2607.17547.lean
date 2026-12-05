import Mathlib

namespace OMA.S_arxiv_2607_17547

def IsLatinSquare (n : ℕ) (L : Fin n → Fin n → Fin n) : Prop :=
  (∀ r : Fin n, Function.Bijective (L r)) ∧
  (∀ c : Fin n, Function.Bijective (fun r : Fin n => L r c))

def IsTransversal (n : ℕ) (L : Fin n → Fin n → Fin n) (T : Fin n → Fin n) : Prop :=
  Function.Bijective T ∧ Function.Bijective (fun r : Fin n => L r (T r))

def IsDominantTransversal (n : ℕ) (L : Fin n → Fin n → Fin n) (T : Fin n → Fin n) : Prop :=
  IsTransversal n L T ∧
  ∀ T' : Fin n → Fin n, IsTransversal n L T' → ∃ r : Fin n, T r = T' r

def IsDiagonallyCyclic (n : ℕ) (hn : 0 < n) (L : Fin n → Fin n → Fin n) : Prop :=
  ∀ r c : Fin n,
    L ⟨(r.val + 1) % n, Nat.mod_lt _ hn⟩ ⟨(c.val + 1) % n, Nat.mod_lt _ hn⟩ =
      ⟨((L r c).val + 1) % n, Nat.mod_lt _ hn⟩

theorem main :
    (∀ n : ℕ, (n = 5 ∨ n = 7 ∨ (8 ≤ n ∧ n % 4 ≠ 3)) →
      ∃ L : Fin n → Fin n → Fin n, IsLatinSquare n L ∧
        ∃ T : Fin n → Fin n, IsDominantTransversal n L T) ∧
    (∀ (G : Type) [Group G] [Fintype G], 1 < Fintype.card G →
      ∀ T : G → G, Function.Bijective T → Function.Bijective (fun x : G => x * T x) →
        ∃ T' : G → G, Function.Bijective T' ∧ Function.Bijective (fun x : G => x * T' x) ∧
          ∀ x : G, T x ≠ T' x) ∧
    (∀ (n : ℕ) (hn : 1 < n) (L : Fin n → Fin n → Fin n),
      IsLatinSquare n L → IsDiagonallyCyclic n (Nat.lt_trans Nat.zero_lt_one hn) L →
        ∀ T : Fin n → Fin n, ¬ IsDominantTransversal n L T) := by
  sorry

end OMA.S_arxiv_2607_17547
