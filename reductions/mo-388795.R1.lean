import OMAStatements.S_mo_388795

/-!
# A reduction of the prime-count inequality in MathOverflow 388795

Short intervals can be attacked by sieving the polynomial values in one
period. The reduction uses the symmetry of the prefix inequality to cover
intervals close to the origin with the same short-interval bound.
-/

namespace OMA.R_mo_388795_R1

open OMA.S_mo_388795

/-- Every interval of at most 48 positive indices has at most as many prime
values as the initial interval of the same length. -/
def H1 : Prop := ∀ a L : ℕ, 1 ≤ a → 1 ≤ L → L ≤ 48 →
  C a (a + L - 1) ≤ C 1 L

/-- Subadditivity of the prime-counting prefix when both lengths are large.
Commutativity permits the smaller length to be listed first. -/
def H2 : Prop := ∀ u v : ℕ, 49 ≤ u → u ≤ v →
  C 1 (u + v) ≤ C 1 u + C 1 v

lemma prefix_add (u v : ℕ) :
    C 1 (u + v) = C 1 u + C (u + 1) (u + v) := by
  classical
  have intervals : Finset.Icc 1 (u + v) =
      Finset.Icc 1 u ∪ Finset.Icc (u + 1) (u + v) := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  unfold C
  rw [intervals, Finset.filter_union, Finset.card_union_of_disjoint]
  apply Finset.disjoint_left.mpr
  intro n h₁ h₂
  simp only [Finset.mem_filter, Finset.mem_Icc] at h₁ h₂
  omega

lemma prefix_short (short : H1) (u v : ℕ) (hv : v ≤ 48) :
    C 1 (u + v) ≤ C 1 u + C 1 v := by
  cases v with
  | zero => simp [C]
  | succ v =>
    have endpoint : u + 1 + (v + 1) - 1 = u + (v + 1) := by omega
    have h := short (u + 1) (v + 1) (by omega) (by omega) hv
    rw [endpoint] at h
    rw [prefix_add]
    omega

theorem main : H1 → H2 → type_of% @OMA.S_mo_388795.main := by
  intro short large a b ha hab
  have ordered (u v : ℕ) (huv : u ≤ v) :
      C 1 (u + v) ≤ C 1 u + C 1 v := by
    by_cases hu : u ≤ 48
    · simpa only [Nat.add_comm v u, Nat.add_comm (C 1 v) (C 1 u)] using prefix_short short v u hu
    · exact large u v (by omega) huv
  let u := a - 1
  let v := b - a + 1
  have hs : C 1 (u + v) ≤ C 1 u + C 1 v := by
    rcases le_total u v with h | h
    · exact ordered u v h
    · simpa only [Nat.add_comm v u, Nat.add_comm (C 1 v) (C 1 u)] using ordered v u h
  rw [prefix_add] at hs
  have start : u + 1 = a := by dsimp [u]; omega
  have finish : u + v = b := by dsimp [u,v]; omega
  rw [start, finish] at hs
  exact Nat.le_of_add_le_add_left hs

end OMA.R_mo_388795_R1
