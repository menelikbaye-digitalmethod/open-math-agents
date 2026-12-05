import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R4_H1_R1
import Mathlib

/-!
# Pairs with midpoint in the set

Step H1 of reduction R2.H1.R1.H2.R2.H1.R4.H1.R1 of Erdős 142 (reduction by @drdedge): for
S ⊆ [1, n], the number of pairs (u, v) in S × S whose midpoint lies in S is |S| plus twice the
number of pairs (a, d), 1 ≤ d ≤ n, with a, a + d, a + 2d in S. A counting identity.

Proof. Split the pairs by the order of u and v. The diagonal pairs correspond to S. A pair with
u < v and midpoint w corresponds to (a, d) = (u, w - u), and conversely (a, d) gives
(a, a + 2d); pairs with v < u are the same with the coordinates swapped.
-/

namespace OMAMid

/-- Pairs of S with midpoint in S: the diagonal plus two copies of the three-term progressions. -/
theorem core (n : ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 n) (L : Finset (ℕ × ℕ))
    (hL : ∀ u v, (u, v) ∈ L ↔ u ∈ S ∧ v ∈ S ∧ ∃ w ∈ S, u + v = 2 * w) :
    L.card = S.card + 2 * ((S ×ˢ Finset.Icc 1 n).filter
      (fun p => p.1 + p.2 ∈ S ∧ p.1 + 2 * p.2 ∈ S)).card := by
  obtain ⟨T, hT⟩ : ∃ T : Finset (ℕ × ℕ), T = (S ×ˢ Finset.Icc 1 n).filter
      (fun p => p.1 + p.2 ∈ S ∧ p.1 + 2 * p.2 ∈ S) := ⟨_, rfl⟩
  rw [← hT]
  have memT : ∀ a d, (a, d) ∈ T ↔ a ∈ S ∧ (1 ≤ d ∧ d ≤ n) ∧ a + d ∈ S ∧ a + 2 * d ∈ S := by
    intro a d
    rw [hT, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    exact and_assoc
  obtain ⟨A1, hA1⟩ : ∃ A1, A1 = L.filter (fun p : ℕ × ℕ => p.1 < p.2) := ⟨_, rfl⟩
  obtain ⟨A0, hA0⟩ : ∃ A0, A0 = L.filter (fun p : ℕ × ℕ => ¬ p.1 < p.2) := ⟨_, rfl⟩
  obtain ⟨A2, hA2⟩ : ∃ A2, A2 = A0.filter (fun p : ℕ × ℕ => p.2 < p.1) := ⟨_, rfl⟩
  obtain ⟨A3, hA3⟩ : ∃ A3, A3 = A0.filter (fun p : ℕ × ℕ => ¬ p.2 < p.1) := ⟨_, rfl⟩
  have h1 : A1.card + A0.card = L.card := by
    rw [hA1, hA0]
    exact Finset.card_filter_add_card_filter_not _
  have h2 : A2.card + A3.card = A0.card := by
    rw [hA2, hA3]
    exact Finset.card_filter_add_card_filter_not _
  have memA1 : ∀ u v, (u, v) ∈ A1 ↔ (u, v) ∈ L ∧ u < v := by
    intro u v
    rw [hA1, Finset.mem_filter]
  have memA2 : ∀ u v, (u, v) ∈ A2 ↔ ((u, v) ∈ L ∧ ¬ u < v) ∧ v < u := by
    intro u v
    rw [hA2, hA0, Finset.mem_filter, Finset.mem_filter]
  have memA3 : ∀ u v, (u, v) ∈ A3 ↔ ((u, v) ∈ L ∧ ¬ u < v) ∧ ¬ v < u := by
    intro u v
    rw [hA3, hA0, Finset.mem_filter, Finset.mem_filter]
  have c1 : T.card = A1.card := by
    apply Finset.card_bij (fun p _ => (p.1, p.1 + 2 * p.2))
    · rintro ⟨a, d⟩ hp
      obtain ⟨ha, hd, h1', h2'⟩ := (memT a d).mp hp
      exact (memA1 _ _).mpr ⟨(hL _ _).mpr ⟨ha, h2', a + d, h1', by ring⟩, by omega⟩
    · rintro ⟨a, d⟩ _ ⟨a', d'⟩ _ h
      have b1 := congrArg Prod.fst h
      have b2 := congrArg Prod.snd h
      have e1 : a = a' := b1
      have e2 : a + 2 * d = a' + 2 * d' := b2
      have e3 : d = d' := by omega
      rw [e1, e3]
    · rintro ⟨u, v⟩ hp
      obtain ⟨hp1, hlt⟩ := (memA1 u v).mp hp
      obtain ⟨hu, hv, w, hw, e⟩ := (hL u v).mp hp1
      have hwn := Finset.mem_Icc.mp (hS hw)
      have e1 : u + (w - u) = w := by omega
      have e2 : u + 2 * (w - u) = v := by omega
      refine ⟨(u, w - u), (memT _ _).mpr ⟨hu, ⟨by omega, by omega⟩, ?_, ?_⟩, ?_⟩
      · rw [e1]
        exact hw
      · rw [e2]
        exact hv
      · show (u, u + 2 * (w - u)) = (u, v)
        rw [e2]
  have c2 : T.card = A2.card := by
    apply Finset.card_bij (fun p _ => (p.1 + 2 * p.2, p.1))
    · rintro ⟨a, d⟩ hp
      obtain ⟨ha, hd, h1', h2'⟩ := (memT a d).mp hp
      exact (memA2 _ _).mpr ⟨⟨(hL _ _).mpr ⟨h2', ha, a + d, h1', by ring⟩, by omega⟩, by omega⟩
    · rintro ⟨a, d⟩ _ ⟨a', d'⟩ _ h
      have b1 := congrArg Prod.fst h
      have b2 := congrArg Prod.snd h
      have e1 : a + 2 * d = a' + 2 * d' := b1
      have e2 : a = a' := b2
      have e3 : d = d' := by omega
      rw [e2, e3]
    · rintro ⟨u, v⟩ hp
      obtain ⟨⟨hp1, _⟩, hlt⟩ := (memA2 u v).mp hp
      obtain ⟨hu, hv, w, hw, e⟩ := (hL u v).mp hp1
      have hwn := Finset.mem_Icc.mp (hS hw)
      have e1 : v + (w - v) = w := by omega
      have e2 : v + 2 * (w - v) = u := by omega
      refine ⟨(v, w - v), (memT _ _).mpr ⟨hv, ⟨by omega, by omega⟩, ?_, ?_⟩, ?_⟩
      · rw [e1]
        exact hw
      · rw [e2]
        exact hu
      · show (v + 2 * (w - v), v) = (u, v)
        rw [e2]
  have c3 : S.card = A3.card := by
    apply Finset.card_bij (fun u _ => (u, u))
    · intro u hu
      exact (memA3 _ _).mpr ⟨⟨(hL _ _).mpr ⟨hu, hu, u, hu, by ring⟩, lt_irrefl u⟩, lt_irrefl u⟩
    · intro u _ u' _ h
      exact congrArg Prod.fst h
    · rintro ⟨u, v⟩ hp
      obtain ⟨⟨hp1, h3⟩, h4⟩ := (memA3 u v).mp hp
      obtain ⟨hu, _, _⟩ := (hL u v).mp hp1
      have e : u = v := by omega
      refine ⟨u, hu, ?_⟩
      show (u, u) = (u, v)
      rw [← e]
  omega

end OMAMid

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R4_H1_R1.H1 := by
  intro n S hS
  refine OMAMid.core n S hS _ (fun u v => ?_)
  simp only [Finset.mem_filter, Finset.mem_product, and_assoc]
