import FormalConjectures.Kourovka.«20_51»

/-! Weakens R1: the Frobenius kernel may be any cyclic group ℤ/N on which an element u of order d
acts fixed-point-freely (1 - u^i a unit for 0 < i < d), not only ℤ/q with q prime, and d need not
be prime. For prime t this is implied by R1.H1. Composite t reduce to prime t by direct products
with cyclic groups of odd order, as in R1. -/

-- Credit: @shakayami
namespace OMA.R_Kourovka_20_51_kourovka_20_51_R2

/-- Every prime `t > 3` can be written as `d + (N - 1)/d`, where `d > 1` and `N > 1` are odd and
some `u ∈ ℤ/N` satisfies `u ^ d = 1` with `1 - u ^ i` a unit for `0 < i < d`. -/
def H1 : Prop := ∀ t : ℕ, t.Prime → 3 < t →
  ∃ d N : ℕ, ∃ u : ZMod N, 1 < d ∧ Odd d ∧ 1 < N ∧ Odd N ∧ u ^ d = 1 ∧
    (∀ i : ℕ, 0 < i → i < d → IsUnit (1 - u ^ i)) ∧ d + (N - 1) / d = t

/-- The Frobenius group `ℤ/N ⋊ C_d` (generator of `C_d` acting as multiplication by `u`) is a
nonabelian group of odd order with `d + (N - 1)/d` conjugacy classes. -/
def H2 : Prop := ∀ d N : ℕ, ∀ u : ZMod N, 1 < d → Odd d → 1 < N → Odd N → u ^ d = 1 →
  (∀ i : ℕ, 0 < i → i < d → IsUnit (1 - u ^ i)) →
  ∃ (G : Type) (_ : Group G), Finite G ∧ (∃ a b : G, a * b ≠ b * a) ∧
    Odd (Nat.card G) ∧ Nat.card (ConjClasses G) = d + (N - 1) / d

private theorem extend {s n : ℕ} (hn : Odd n)
    (hs : ∃ (G : Type) (_ : Group G), Finite G ∧ (∃ a b : G, a*b ≠ b*a) ∧
      Odd (Nat.card G) ∧ Nat.card (ConjClasses G) = s) :
    ∃ (G : Type) (_ : Group G), Finite G ∧ (∃ a b : G, a*b ≠ b*a) ∧
      Odd (Nat.card G) ∧ Nat.card (ConjClasses G) = s*n := by
  obtain ⟨G, inst, fin, ⟨a,b,hab⟩, hodd, hclasses⟩ := hs
  let : NeZero n := ⟨by obtain ⟨k,h⟩ := hn; omega⟩
  let C := Multiplicative (ZMod n)
  have hc : Nat.card C = n := by change Nat.card (ZMod n) = n; simp [Nat.card_eq_fintype_card]
  refine ⟨G × C, inferInstance, inferInstance, ⟨(a,1),(b,1),fun e => hab (congrArg Prod.fst e)⟩,
    by rw [Nat.card_prod, hc]; exact hodd.mul hn, ?_⟩
  have he := commProb_prod G C
  have hone : commProb C = 1 := commProb_eq_one_iff.mpr inferInstance
  rw [hone, mul_one, commProb_def', commProb_def', Nat.card_prod, hc, hclasses] at he
  have hg : (Nat.card G : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt Finite.card_pos)
  have hq : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  push_cast at he
  field_simp [hg,hq] at he
  rw [Nat.mul_comm s n]
  exact_mod_cast he

/-- `u = 7` in `ℤ/19` has order 3 and acts fixed-point-freely, giving `9 = 3 + 18/3`. -/
private theorem nine_units : ∀ i : ℕ, 0 < i → i < 3 → IsUnit (1 - (7 : ZMod 19) ^ i) := by
  intro i hi hi3
  interval_cases i
  · exact ⟨⟨13, 3, by decide, by decide⟩, by decide⟩
  · exact ⟨⟨9, 17, by decide, by decide⟩, by decide⟩

theorem main : H1 → H2 → type_of% @Kourovka.«20.51».kourovka_20_51 := by
  intro harith hgroup t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro ht ho
    by_cases hp : t.Prime
    · obtain ⟨d, N, u, hd, hdo, hN, hNo, hu, hunit, rfl⟩ := harith t hp ht
      exact hgroup d N u hd hdo hN hNo hu hunit
    obtain ⟨a,b,ha,hb,hab⟩ := (Nat.not_prime_iff_exists_mul_eq (by omega)).mp hp
    have oddab : Odd a ∧ Odd b := Nat.odd_mul.mp (hab ▸ ho)
    by_cases hA : 3 < a
    · rw [← hab]
      exact extend oddab.2 (ih a ha hA oddab.1)
    by_cases hB : 3 < b
    · rw [← hab, Nat.mul_comm]
      exact extend oddab.1 (ih b hb hB oddab.2)
    obtain ⟨i,hi⟩ := oddab.1
    obtain ⟨j,hj⟩ := oddab.2
    have ea : a = 1 ∨ a = 3 := by omega
    have eb : b = 1 ∨ b = 3 := by omega
    have a3 : a = 3 := ea.resolve_left (by intro e; rw [e, one_mul] at hab; omega)
    have b3 : b = 3 := eb.resolve_left (by intro e; rw [e, mul_one] at hab; omega)
    rw [← hab, a3, b3]
    exact hgroup 3 19 7 (by decide) (by decide) (by decide) (by decide) (by decide) nine_units

end OMA.R_Kourovka_20_51_kourovka_20_51_R2
