import OMAStatements.S_oeis_a284230

namespace OMA.A284230

open OMA.S_oeis_a284230 SimpleGraph

/-- The edges of layer m are indexed by their smaller horizontal coordinate. -/
theorem layerIsTree (m : ℕ) : (pathGraph (m + 1)).IsTree := by
  let edge (i : Fin m) : (pathGraph (m + 1)).edgeSet :=
    ⟨s(i.castSucc, i.succ), pathGraph_adj.mpr (Or.inl rfl)⟩
  have bij : Function.Bijective edge := by
    constructor
    · intro i j h
      have h' : s(i.castSucc, i.succ) = s(j.castSucc, j.succ) := congrArg Subtype.val h
      rcases Sym2.eq_iff.mp h' with ⟨a, b⟩ | ⟨a, b⟩
      · have ha := congrArg Fin.val a
        exact Fin.ext ha
      · have ha := congrArg Fin.val a
        have hb := congrArg Fin.val b
        simp at ha hb
        omega
    · rintro ⟨e, he⟩
      induction e using Sym2.inductionOn with
      | hf u v =>
        rcases pathGraph_adj.mp he with h | h
        · change u.val + 1 = v.val at h
          have hv := v.isLt
          exact ⟨⟨u.val, by omega⟩, Subtype.ext (Sym2.eq_iff.mpr (Or.inl ⟨rfl, Fin.ext h⟩))⟩
        · change v.val + 1 = u.val at h
          have hu := u.isLt
          exact ⟨⟨v.val, by omega⟩, Subtype.ext (Sym2.eq_iff.mpr (Or.inr ⟨rfl, Fin.ext h⟩))⟩
  exact isTree_iff_connected_and_card.mpr ⟨pathGraph_connected m, by
    rw [← Nat.card_congr (Equiv.ofBijective edge bij)]
    simp⟩

theorem segmentCard (k : ℕ) (x z : Fin (k+1)) : Nat.card (Segment k x z) = 1 := by
  have tree := layerIsTree k
  obtain ⟨p, hp, _⟩ := tree.existsUnique_path x z
  exact Nat.card_eq_one_iff_unique.mpr ⟨tree.isAcyclic.subsingleton_path x z, ⟨p, hp⟩⟩

/-- North departures are indexed by their horizontal coordinate. -/
def northExitEquiv (k : ℕ) :
    {x : Fin (k + 1) // x.val ≤ k - x.val} ≃ Fin (k / 2 + 1) where
  toFun x := ⟨x.val.val, by have := x.property; have := x.val.isLt; omega⟩
  invFun i := ⟨⟨i.val, by have := i.isLt; omega⟩, by have := i.isLt; dsimp; omega⟩
  left_inv _ := rfl
  right_inv _ := rfl

def eastExitEquiv (k : ℕ) :
    {x : Fin (k + 1) // k - x.val ≤ x.val} ≃ Fin (k / 2 + 1) where
  toFun x := ⟨k - x.val.val, by have := x.property; have := x.val.isLt; omega⟩
  invFun i := ⟨⟨k - i.val, by omega⟩, by have := i.isLt; dsimp; omega⟩
  left_inv x := by
    apply Subtype.ext
    apply Fin.ext
    have := x.val.isLt
    dsimp
    omega
  right_inv i := by
    apply Fin.ext
    have := i.isLt
    dsimp
    omega

theorem card_axial (k : ℕ) : Nat.card (Axial k) = (k + 1) + (k + 1) % 2 := by
  let e := Equiv.sumCongr (northExitEquiv k) (eastExitEquiv k)
  change Nat.card (_ ⊕ _) = _
  rw [Nat.card_congr e, Nat.card_sum, Nat.card_fin]
  omega

/-- The count shared by all endpoints of a layer. -/
def b : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | k+2 => (k+2 + (k+2)%2) * b (k+1) + (k+1) * b k

instance axialFintype (k : ℕ) : Fintype (Axial k) := by
  unfold Axial
  infer_instance

theorem walkFinite : ∀ k (z : Fin (k+1)), Finite (WalkTo k z) := by
  let (k : ℕ) (x z : Fin (k+1)) : Finite (Segment k x z) :=
    Nat.finite_of_card_ne_zero (by rw [segmentCard]; decide)
  intro k
  induction k using Nat.twoStepInduction with
  | zero => intro z; change Finite (Segment 0 0 z); infer_instance
  | one =>
    intro z
    simp only [WalkTo]
    infer_instance
  | more k h₀ h₁ =>
    intro z
    let (x : Fin (k+1)) := h₀ x
    let (x : Fin (k+2)) := h₁ x
    rw [WalkTo]
    infer_instance

theorem walkCard :
    ∀ k (z : Fin (k+1)), Nat.card (WalkTo k z) = b k := by
  let (k : ℕ) (x z : Fin (k+1)) : Finite (Segment k x z) :=
    Nat.finite_of_card_ne_zero (by rw [segmentCard]; decide)
  let (k : ℕ) (z : Fin (k+1)) := walkFinite k z
  intro k
  induction k using Nat.twoStepInduction with
  | zero => intro z; exact segmentCard 0 0 z
  | one =>
    intro z
    simp only [WalkTo, Nat.card_sigma, Nat.card_prod, segmentCard, mul_one,
      Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card, card_axial]
    rfl
  | more k h₀ h₁ =>
    intro z
    rw [WalkTo, Nat.card_sum]
    simp only [Nat.card_sigma, Nat.card_prod, segmentCard, mul_one, h₀, h₁,
      Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card,
      card_axial, Nat.card_fin, b]

theorem b_step (j : ℕ) : (b (j+2) : ℤ) =
    ((j : ℤ) + 2 + ((j+2)%2 : ℕ)) * b (j+1) + ((j : ℤ)+1) * b j := by
  exact_mod_cast (show b (j+2) = (j+2+(j+2)%2)*b (j+1)+(j+1)*b j from by rw [b])

theorem b_order_four (n : ℕ) (hn : 4 ≤ n) :
    (b n : ℤ) - b (n-1) + (-(n : ℤ)^2 - n + 3) * b (n-2) +
      (-(n : ℤ) + 2) * b (n-3) + ((n : ℤ)-2) * ((n : ℤ)-3) * b (n-4) = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  change (b (k+4) : ℤ) - b (k+3) + (-((k : ℤ)+4)^2 - ((k : ℤ)+4) + 3) * b (k+2) +
    (-((k : ℤ)+4) + 2) * b (k+1) + (((k : ℤ)+4)-2) * (((k : ℤ)+4)-3) * b k = 0
  have h₂ : (k+2)%2 = k%2 := by omega
  have h₃ : ((k+1)+2)%2 = 1-k%2 := by omega
  have h₄ : ((k+2)+2)%2 = k%2 := by omega
  rw [b_step (k+2), b_step (k+1), b_step k]
  change _ = (0 : ℤ)
  rcases Nat.mod_two_eq_zero_or_one k with hp | hp <;>
    simp only [h₂, h₃, h₄, hp, Nat.reduceSub, Nat.cast_add, Nat.cast_ofNat,
      Nat.cast_one, Nat.cast_zero] <;> ring

end OMA.A284230

open OMA.S_oeis_a284230 OMA.A284230

theorem OMA.solution : type_of% @OMA.S_oeis_a284230.main := by
  intro n hn
  simpa only [a, walkCard] using b_order_four n hn
