import OMAStatements.S_mo_378207

namespace OMA.P_mo_378207

open OMA.S_mo_378207

lemma cost_eq {n m : ℕ} (X : Fin m → Fin n → Bool) (part : Fin m → Bool)
    (c : Bool → Fin n → Bool) :
    cost X part c =
      ∑ j : Fin n,
        (mismatches X part j false (c false j) + mismatches X part j true (c true j)) := by
  unfold cost dist mismatches
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases part i
  · by_cases h : X i j = c false j <;> simp [h]
  · by_cases h : X i j = c true j <;> simp [h]

lemma minorityCost_le_cost {n m : ℕ} (X : Fin m → Fin n → Bool) (part : Fin m → Bool)
    (c : Bool → Fin n → Bool) :
    minorityCost X part ≤ cost X part c := by
  rw [minorityCost, cost_eq]
  refine Finset.sum_le_sum fun j _ => Nat.add_le_add ?_ ?_
  · cases c false j
    · exact min_le_left _ _
    · exact min_le_right _ _
  · cases c true j
    · exact min_le_left _ _
    · exact min_le_right _ _

lemma exists_cost_eq_minorityCost {n m : ℕ} (X : Fin m → Fin n → Bool) (part : Fin m → Bool) :
    ∃ c, cost X part c = minorityCost X part := by
  refine ⟨fun b j =>
    if mismatches X part j b false ≤ mismatches X part j b true then false else true, ?_⟩
  rw [cost_eq, minorityCost]
  refine Finset.sum_congr rfl fun j _ => congrArg₂ (· + ·) ?_ ?_
  · split_ifs with h
    · exact (min_eq_left h).symm
    · exact (min_eq_right (Nat.le_of_not_le h)).symm
  · split_ifs with h
    · exact (min_eq_left h).symm
    · exact (min_eq_right (Nat.le_of_not_le h)).symm

def exX : Fin 5 → Fin 5 → Bool
  | 1, 3 | 1, 4 => true
  | 2, 1 | 2, 3 => true
  | 3, 0 | 3, 3 => true
  | 4, 0 | 4, 1 | 4, 2 => true
  | _, _ => false

def exY : Fin 5 → Fin 5 → Bool
  | 1, 2 | 1, 3 => true
  | 2, 0 | 2, 3 => true
  | 3, 0 | 3, 2 => true
  | 4, 0 | 4, 1 | 4, 4 => true
  | _, _ => false

def exPart : Fin 5 → Bool
  | 4 => true
  | _ => false

def exC : Bool → Fin 5 → Bool
  | false, 3 => true
  | true, 0 | true, 1 | true, 2 => true
  | _, _ => false

def mkPart (b0 b1 b2 b3 b4 : Bool) : Fin 5 → Bool
  | 0 => b0
  | 1 => b1
  | 2 => b2
  | 3 => b3
  | 4 => b4

lemma part_eq_mkPart (p : Fin 5 → Bool) : p = mkPart (p 0) (p 1) (p 2) (p 3) (p 4) := by
  funext i
  match i with
  | 0 | 1 | 2 | 3 | 4 => rfl

lemma exY_minorityCost_gt_four :
    ∀ b0 b1 b2 b3 b4 : Bool, 4 < minorityCost exY (mkPart b0 b1 b2 b3 b4) := by
  decide

lemma part2 :
    ∃ (n m : ℕ) (X Y : Fin m → Fin n → Bool),
      Function.Injective X ∧ Function.Injective Y ∧
      (∀ i k, dist (X i) (X k) = dist (Y i) (Y k)) ∧
      ∃ part c, Function.Surjective part ∧ ∀ part' c', cost X part c < cost Y part' c' := by
  refine ⟨5, 5, exX, exY, ?_, ?_, ?_, exPart, exC, ?_, ?_⟩
  · intro i k h
    have h' : ∀ j, exX i j = exX k j := congrFun h
    revert i k h'
    decide
  · intro i k h
    have h' : ∀ j, exY i j = exY k j := congrFun h
    revert i k h'
    decide
  · decide
  · intro b
    cases b
    · exact ⟨0, rfl⟩
    · exact ⟨4, rfl⟩
  · intro part' c'
    have hcost : cost exX exPart exC = 4 := by decide
    have hmin : 4 < minorityCost exY part' := by
      rw [part_eq_mkPart part']
      exact exY_minorityCost_gt_four (part' 0) (part' 1) (part' 2) (part' 3) (part' 4)
    exact hcost ▸ lt_of_lt_of_le hmin (minorityCost_le_cost exY part' c')

end OMA.P_mo_378207

theorem OMA.solution : type_of% @OMA.S_mo_378207.main :=
  ⟨fun _ _ X part =>
    ⟨OMA.P_mo_378207.exists_cost_eq_minorityCost X part,
      OMA.P_mo_378207.minorityCost_le_cost X part⟩,
    OMA.P_mo_378207.part2⟩
