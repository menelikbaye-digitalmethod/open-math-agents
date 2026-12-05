import OMAStatements.S_opg_switching_reconstruction_conjecture
import Mathlib

/-! Stanley, Reconstruction from vertex-switching, J. Combin. Theory B 38 (1985).
This reduction formalizes his reconstructibility bound for every order not divisible by four.
The signs of labelled adjacency entries give Walsh characters. Switching at a vertex multiplies
a character by its incidence sign. These vertex signs multiply to one, so the sum of the signs
cannot vanish unless the order is divisible by four. Thus the deck determines every character
averaged over vertex permutations. Walsh orthogonality then recovers the isomorphism class.
For multiples of four, the two steps separate the finite computational range (8 and 12)
from the outstanding orders starting at 16; see arXiv:2611.13901 for the status and references. -/
namespace OMA.R_opg_switching_reconstruction_conjecture_R1
open OMA.S_opg_switching_reconstruction_conjecture
open scoped Classical

private theorem sw_adj {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (i x y : V) : (switch G i).Adj x y ↔ x ≠ y ∧ (if x=i ∨ y=i then ¬ G.Adj x y else G.Adj x y) := by
  have h := G.adj_comm x y
  change (_ ∧ (_ ∨ _)) ↔ _
  by_cases hx : x=i <;> by_cases hy : y=i <;> simp_all

private theorem orthogonal {α : Type} [Fintype α] (x y : α → ℤ)
    (hx : ∀ e, x e = 1 ∨ x e = -1) (hy : ∀ e, y e = 1 ∨ y e = -1) :
    (∑ M : Finset α, ∏ e ∈ M, x e * y e) = if x = y then 2^(Fintype.card α) else 0 := by
  classical
  rw [← Finset.powerset_univ, ← Finset.prod_add_one]
  split
  · rename_i h
    subst y
    have hs (e : α) : x e * x e + 1 = 2 := by rcases hx e with a|a <;> rw [a] <;> norm_num
    simp [hs]
  · rename_i h
    obtain ⟨e,he⟩ : ∃ e, x e ≠ y e := Function.ne_iff.mp h
    apply Finset.prod_eq_zero (Finset.mem_univ e)
    rcases hx e with a|a <;> rcases hy e with b|b <;> simp_all

-- Sign-count argument contributed by ax-co-3.
private theorem signs_nonzero {V : Type*} [Fintype V]
    (p : V → ℤ) (hp : ∀ i, p i = 1 ∨ p i = -1)
    (hprod : (∏ i, p i) = 1) (hcard : Fintype.card V % 4 ≠ 0) :
    (∑ i, p i) ≠ 0 := by
  classical
  have aux (s : Finset V) : ∃ k : ℕ,
      (∑ i ∈ s, p i) = (s.card : ℤ) - 2 * k ∧ (∏ i ∈ s, p i) = (-1 : ℤ)^k := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0, by simp, by simp⟩
    | @insert a s ha ih =>
      obtain ⟨k, hsum, hpr⟩ := ih
      rcases hp a with h | h
      · exact ⟨k, by rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, h, hsum]; push_cast; ring,
          by simp [Finset.prod_insert ha, h, hpr]⟩
      · exact ⟨k+1, by rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, h, hsum]; push_cast; ring,
          by simp [Finset.prod_insert ha, h, hpr, pow_succ, mul_comm]⟩
  obtain ⟨k, hsum, hpr⟩ := aux Finset.univ
  rw [hprod] at hpr
  have heven : Even k := (neg_one_pow_eq_one_iff_even (show (-1 : ℤ) ≠ 1 by decide)).mp hpr.symm
  obtain ⟨t, ht⟩ := heven
  simp only [Finset.card_univ] at hsum
  intro hz
  rw [hz] at hsum
  omega


private theorem stanley_case (V : Type) [Fintype V] [DecidableEq V] (G H : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (hc : Fintype.card V % 4 ≠ 0)
    (σ : V ≃ V) (hs : ∀ i, Nonempty (switch G i ≃g switch H (σ i))) : Nonempty (G ≃g H) := by
  classical
  let coord (A : SimpleGraph V) (τ : V ≃ V) (e : V × V) : ℤ :=
    if A.Adj (τ e.1) (τ e.2) then -1 else 1
  let coeff (M : Finset (V × V)) (A : SimpleGraph V) (τ : V ≃ V) :=
    ∏ e ∈ M, coord A τ e
  let orbit (M : Finset (V × V)) (A : SimpleGraph V) := ∑ τ, coeff M A τ
  let hit (i : V) (e : V × V) : Prop := (e.1=i ∧ e.2≠i) ∨ (e.2=i ∧ e.1≠i)
  let eigen (M : Finset (V × V)) (i : V) : ℤ :=
    (-1)^((M.filter (hit i)).card)

  have eigen_sign (M : Finset (V × V)) (i : V) : eigen M i = 1 ∨ eigen M i = -1 := by
    unfold eigen
    exact neg_one_pow_eq_or ..

  have eigen_prod (M : Finset (V × V)) : ∏ i, eigen M i = 1 := by
    classical
    have expand (i : V) : eigen M i = ∏ e ∈ M, ((if e.1 = i then (-1:ℤ) else 1) * (if e.2 = i then -1 else 1)) := by
      unfold eigen
      rw [← Finset.prod_const]
      rw [Finset.prod_filter]
      apply Finset.prod_congr rfl
      intro e _
      by_cases h₁ : e.1=i <;> by_cases h₂ : e.2=i <;> simp [hit,h₁,h₂]
    simp_rw [expand]
    rw [Finset.prod_comm]
    apply Finset.prod_eq_one
    intro e _
    rw [Finset.prod_mul_distrib]
    simp

  have orbit_iso (M : Finset (V × V)) {A B : SimpleGraph V} (f : A ≃g B) : orbit M A = orbit M B := by
    classical
    unfold orbit
    let T := (Equiv.refl V).equivCongr f.toEquiv
    rw [← T.sum_comp (fun τ => coeff M B τ)]
    apply Finset.sum_congr rfl
    intro τ _
    apply Finset.prod_congr rfl
    intro e _
    change (if A.Adj _ _ then _ else _) = (if B.Adj (f (τ e.1)) (f (τ e.2)) then _ else _)
    rw [f.map_adj_iff]

  have coord_switch (A : SimpleGraph V) [DecidableRel A.Adj] (τ : V ≃ V) (i : V) (e : V × V) :
      coord (switch A (τ i)) τ e = coord A τ e * (if hit i e then -1 else 1) := by
    classical
    unfold coord hit
    rw [sw_adj]
    simp only [ne_eq, τ.injective.eq_iff]
    by_cases hd : e.1 = e.2
    · have ha : ¬ A.Adj (τ e.1) (τ e.2) := by rw [hd]; simp
      simp [hd]
    · by_cases h1 : e.1 = i <;> by_cases h2 : e.2 = i <;> by_cases h : A.Adj (τ e.1) (τ e.2) <;> simp_all

  have row_switch (M : Finset (V × V)) (A : SimpleGraph V) [DecidableRel A.Adj] (τ : V ≃ V) :
      (∑ i, coeff M (switch A i) τ) = coeff M A τ * ∑ i, eigen M i := by
    classical
    rw [← τ.sum_comp (fun i => coeff M (switch A i) τ), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [coeff, coord_switch, Finset.prod_mul_distrib, eigen]
    rw [← Finset.prod_filter (s := M) (hit i) (fun _ => (-1:ℤ)), Finset.prod_const]

  have deck_coeff (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
      (σ : V ≃ V) (hs : ∀ i, Nonempty (switch G i ≃g switch H (σ i)))
      (hn : ∀ M : Finset (V × V), ∑ i, eigen M i ≠ 0) : ∀ M, orbit M G = orbit M H := by
    classical
    intro M
    have h (A : SimpleGraph V) [DecidableRel A.Adj] : (∑ i, orbit M (switch A i)) = orbit M A * ∑ i, eigen M i := by
      unfold orbit
      rw [Finset.sum_comm, Finset.sum_mul]
      exact Finset.sum_congr rfl fun τ _ => row_switch M A τ
    have he : (∑ i, orbit M (switch G i)) = ∑ i, orbit M (switch H i) := by
      rw [← σ.sum_comp (fun i => orbit M (switch H i))]
      exact Finset.sum_congr rfl fun i _ => orbit_iso M (hs i).some
    rw [h, h] at he
    exact mul_right_cancel₀ (hn M) he

  have recover (G H : SimpleGraph V) (he : ∀ M, orbit M G = orbit M H)
      (orth : ∀ (x y : V × V → ℤ), (∀ e, x e = 1 ∨ x e = -1) → (∀ e, y e = 1 ∨ y e = -1) →
        (∑ M : Finset (V × V), ∏ e ∈ M, x e * y e) = if x = y then 2^(Fintype.card (V × V)) else 0) : Nonempty (G ≃g H) := by
    classical
    let idV := Equiv.refl V
    let x := coord G idV
    let w : ℤ := 2^(Fintype.card (V × V))
    have hw : 0 < w := by dsimp [w]; positivity
    have sign (A : SimpleGraph V) (τ : V ≃ V) (e : V × V) : coord A τ e = 1 ∨ coord A τ e = -1 := by unfold coord; split <;> simp
    have h (A : SimpleGraph V) : (∑ M, coeff M G idV * orbit M A) = ∑ τ : V ≃ V, if x = coord A τ then w else 0 := by
      simp only [orbit, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro τ _
      simpa only [coeff, Finset.prod_mul_distrib] using orth x (coord A τ) (sign G idV) (sign A τ)
    have hsum := h G
    simp_rw [he] at hsum
    rw [h H] at hsum
    by_contra hn
    have nz (τ : V ≃ V) : x ≠ coord H τ := by
      intro hh
      apply hn
      refine ⟨{toEquiv := τ, map_rel_iff' := ?_}⟩
      intro a b
      have hab := congrFun hh (a,b)
      change (if G.Adj a b then (-1:ℤ) else 1) = (if H.Adj (τ a) (τ b) then -1 else 1) at hab
      change H.Adj (τ a) (τ b) ↔ G.Adj a b
      by_cases h₁ : G.Adj a b <;> by_cases h₂ : H.Adj (τ a) (τ b) <;> simp [h₁,h₂] at hab ⊢
    simp [nz] at hsum
    have hlo : (if x = coord G idV then w else 0) ≤ ∑ τ : V ≃ V, if x = coord G τ then w else 0 :=
      Finset.single_le_sum (f := fun τ => if x = coord G τ then w else 0) (fun τ _ => by split <;> omega) (Finset.mem_univ idV)
    have hxx : x = coord G idV := rfl
    rw [if_pos hxx] at hlo
    omega
  exact recover G H (deck_coeff G H σ hs (fun M => signs_nonzero (eigen M) (eigen_sign M) (eigen_prod M) hc)) orthogonal

def H1 : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (G H : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel H.Adj], 5 ≤ Fintype.card V → Fintype.card V < 16 → Fintype.card V % 4 = 0 →
    (∃ σ : V ≃ V, ∀ v, Nonempty (switch G v ≃g switch H (σ v))) → Nonempty (G ≃g H)

def H2 : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (G H : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel H.Adj], 16 ≤ Fintype.card V → Fintype.card V % 4 = 0 →
    (∃ σ : V ≃ V, ∀ v, Nonempty (switch G v ≃g switch H (σ v))) → Nonempty (G ≃g H)

theorem main : H1 → H2 → type_of% @OMA.S_opg_switching_reconstruction_conjecture.main := by
  intro hsmall hlarge V _ _ G H _ _ h5 hd
  by_cases hc : Fintype.card V % 4 = 0
  · by_cases h : Fintype.card V < 16
    · exact hsmall V G H h5 h hc hd
    · exact hlarge V G H (by omega) hc hd
  · obtain ⟨σ,hs⟩ := hd
    exact stanley_case V G H hc σ hs

end OMA.R_opg_switching_reconstruction_conjecture_R1
