import OMAStatements.S_arxiv_2610_33975
import Mathlib

open OMA.S_arxiv_2610_33975

namespace X2D

open OMA.S_arxiv_2610_33975 Finset

def pj : Fin 12 → Fin 5 → Fin 12 :=
  ![![2, 5, 7, 3, 1], ![0, 3, 8, 4, 2], ![0, 5, 6, 4, 1], ![1, 0, 7, 11, 8], ![2, 1, 8, 9, 6],
    ![0, 2, 6, 10, 7], ![4, 9, 10, 5, 2], ![0, 3, 11, 10, 5], ![3, 11, 9, 4, 1],
    ![4, 6, 10, 11, 8], ![5, 7, 11, 9, 6], ![3, 8, 9, 10, 7]]

def pk : Fin 12 → Fin 5 → Fin 5 :=
  ![![0, 0, 0, 1, 0], ![4, 0, 4, 1, 4], ![0, 1, 4, 0, 4], ![1, 3, 1, 0, 0], ![3, 3, 3, 0, 0],
    ![1, 1, 3, 0, 4], ![4, 1, 4, 2, 2], ![2, 2, 4, 1, 4], ![4, 1, 4, 2, 2], ![3, 1, 3, 2, 2],
    ![3, 3, 3, 2, 2], ![3, 1, 3, 2, 2]]

def pt (p : Fin 12 × Fin 5) : Fin 12 × Fin 5 := (pj p.1 p.2, pk p.1 p.2)

theorem pt_spec : ∀ p : Fin 12 × Fin 5,
    p ≠ pt p ∧ edge p.1 p.2 = edge (pt p).1 (pt p).2 ∧ pt (pt p) = p := by
  decide +kernel

theorem flip (o : Fin 12 → Fin 5 → Bool) (h : IsOwnership o) (p : Fin 12 × Fin 5) :
    o (pt p).1 (pt p).2 = !o p.1 p.2 := by
  obtain ⟨h1, h2, -⟩ := pt_spec p
  have := h p.1 p.2 (pt p).1 (pt p).2 h1 h2
  cases hx : o p.1 p.2 <;> cases hy : o (pt p).1 (pt p).2 <;> simp_all

theorem card_true (o : Fin 12 → Fin 5 → Bool) (h : IsOwnership o) :
    (univ.filter fun p : Fin 12 × Fin 5 => o p.1 p.2 = true).card = 30 := by
  have e : (univ.filter fun p : Fin 12 × Fin 5 => o p.1 p.2 = true).card =
      (univ.filter fun p : Fin 12 × Fin 5 => ¬ o p.1 p.2 = true).card := by
    apply Finset.card_nbij' pt pt
    · intro p hp
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hp ⊢
      rw [flip o h, hp]; decide
    · intro p hp
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hp ⊢
      rw [flip o h]; simpa using hp
    · intro p _; exact (pt_spec p).2.2
    · intro p _; exact (pt_spec p).2.2
  have s := Finset.card_filter_add_card_filter_not
    (s := (univ : Finset (Fin 12 × Fin 5))) (fun p : Fin 12 × Fin 5 => o p.1 p.2 = true)
  simp only [card_univ, Fintype.card_prod, Fintype.card_fin] at s
  omega

theorem card_prod (q : Fin 12 → Fin 5 → Prop) [∀ j k, Decidable (q j k)] :
    (univ.filter fun p : Fin 12 × Fin 5 => q p.1 p.2).card =
      ∑ j, (univ.filter fun k => q j k).card := by
  simp only [Finset.card_filter, Fintype.sum_prod_type]

theorem face_lem : ∀ b : Fin 5 → Bool, (univ.filter fun k => b k = true).card ≤
    (univ.filter fun k => b k = true ∧ b (k + 1) = true).card + 2 := by
  decide

theorem face_lem' : ∀ b : Fin 5 → Bool, (univ.filter fun k => ¬ b k = true).card ≤
    (univ.filter fun k => b k = false ∧ b (k + 1) = false).card + 2 := by
  decide

theorem lower (o : Fin 12 → Fin 5 → Bool) (h : IsOwnership o) :
    6 ≤ posPairs o ∧ 6 ≤ negPairs o := by
  have t := card_true o h
  have s := Finset.card_filter_add_card_filter_not
    (s := (univ : Finset (Fin 12 × Fin 5))) (fun p : Fin 12 × Fin 5 => o p.1 p.2 = true)
  simp only [card_univ, Fintype.card_prod, Fintype.card_fin] at s
  have t' : (univ.filter fun p : Fin 12 × Fin 5 => ¬ o p.1 p.2 = true).card = 30 := by omega
  rw [card_prod (fun j k => o j k = true)] at t
  rw [card_prod (fun j k => ¬ o j k = true)] at t'
  unfold posPairs negPairs
  rw [card_prod (fun j k => o j k = true ∧ o j (k + 1) = true),
    card_prod (fun j k => o j k = false ∧ o j (k + 1) = false)]
  have a1 : ∑ j, (univ.filter fun k => o j k = true).card ≤
      ∑ j, ((univ.filter fun k => o j k = true ∧ o j (k + 1) = true).card + 2) :=
    Finset.sum_le_sum fun j _ => face_lem (o j)
  have a2 : ∑ j, (univ.filter fun k => ¬ o j k = true).card ≤
      ∑ j, ((univ.filter fun k => o j k = false ∧ o j (k + 1) = false).card + 2) :=
    Finset.sum_le_sum fun j _ => face_lem' (o j)
  rw [Finset.sum_add_distrib] at a1 a2
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at a1 a2
  omega

def own : Fin 12 → Fin 5 → Bool :=
  ![![false, true, true, false, true], ![false, true, false, false, true],
    ![true, false, true, true, false], ![false, true, false, true, true],
    ![false, true, true, false, true], ![false, true, false, true, false],
    ![false, true, false, true, false], ![false, true, true, false, true],
    ![false, false, true, false, true], ![true, false, false, true, false],
    ![false, true, false, true, true], ![false, true, false, true, false]]

theorem own_ok : IsOwnership own := by
  unfold IsOwnership
  decide +kernel

end X2D

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_33975.main := by
  refine ⟨X2D.lower, X2D.own, X2D.own_ok, ?_, ?_⟩ <;> decide
