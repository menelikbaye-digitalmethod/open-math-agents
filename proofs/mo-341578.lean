import OMAStatements.S_mo_341578

open scoped BigOperators
open OMA.S_mo_341578

namespace OMA.Mo341578

private def cheap (a b : Fin 4) : Bool :=
  (a == 0 && b == 3) || (a == 1 && b == 0) ||
  (a == 2 && (b == 0 || b == 1)) || (a == 3 && (b == 1 || b == 2))

private def tariff (a b : Fin 4) : ℕ := if cheap a b then 1 else 100

private def witness : Fin 10 → Fin 4 := ![0,3,1,0,3,2,0,3,2,1]

private def occ (u v a b : Fin 4) : ℕ :=
  if (a = u ∧ b = v) ∨ (a = v ∧ b = u) then 1 else 0

private def atVertex (u a : Fin 4) : ℕ := if a = u then 1 else 0

private theorem cert0 : ∀ a b : Fin 4, cheap a b = true →
    atVertex 0 a = occ 3 0 a b ∧ occ 0 1 a b + occ 0 2 a b ≤ atVertex 0 b := by
  decide +kernel

private theorem cert2 : ∀ a b : Fin 4, cheap a b = true →
    atVertex 2 b = occ 3 2 a b ∧ occ 2 0 a b + occ 2 1 a b ≤ atVertex 2 a := by
  decide +kernel

private theorem balance {m : ℕ} (w : Fin (m+1) → Fin 4) (a : Fin 4) :
    (∑ i, atVertex a (target w i)) = ∑ i, atVertex a (w i) := by
  let e : Equiv.Perm (Fin (m+1)) := Equiv.addRight 1
  exact Equiv.sum_comp e (fun i => atVertex a (w i))

private theorem counts {m : ℕ} (w : Fin (m+1) → Fin 4) (u v : Fin 4) :
    count w u v = ∑ i, occ u v (w i) (target w i) := by
  simp only [count, occ, Finset.card_filter]

private def rcost (a b : Fin 4) : ℝ := ↑(tariff a b)

private def ncost {m : ℕ} (w : Fin (m+1) → Fin 4) : ℕ :=
  ∑ i, tariff (w i) (target w i)

private theorem cost_eq {m : ℕ} (w : Fin (m+1) → Fin 4) : cost rcost w = ↑(ncost w) := by
  simp [cost, rcost, ncost]

end OMA.Mo341578

open OMA.Mo341578 in
/-- A 10-step cheap tour of `K₄`; every cheap covering tour repeats both edges `03` and `23`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_341578.main) := by
  intro h
  classical
  have hpos : ∀ u v : Fin 4, u ≠ v → 0 < rcost u v := by
    intro u v _
    have ht : 0 < tariff u v := by unfold tariff; split <;> decide
    change (0 : ℝ) < (tariff u v : ℝ)
    exact_mod_cast ht
  have good : tour witness := by unfold tour count target; decide +kernel
  have cheap10 : ncost witness = 10 := by decide +kernel
  let P (k : ℕ) := ∃ (l : ℕ) (alt : Fin (l+1) → Fin 4), tour alt ∧ ncost alt = k
  have hex : ∃ k, P k := ⟨10, 9, witness, good, cheap10⟩
  obtain ⟨m, w, hw, heq⟩ := Nat.find_spec hex
  have hopt (l : ℕ) (alt : Fin (l+1) → Fin 4) (ha : tour alt) :
      cost rcost w ≤ cost rcost alt := by
    rw [cost_eq, cost_eq, heq]
    exact_mod_cast Nat.find_min' hex (show P (ncost alt) from ⟨l, alt, ha, rfl⟩)
  have hm := h 4 (by decide) ⟨2, by decide⟩ rcost hpos m w hw hopt
  have hc : ncost w ≤ 10 := by
    rw [heq]
    exact Nat.find_min' hex ⟨9, witness, good, cheap10⟩
  have hall (i : Fin (m+1)) : cheap (w i) (target w i) = true := by
    by_contra hne
    have hf : cheap (w i) (target w i) = false := Bool.eq_false_iff.mpr hne
    have ht : tariff (w i) (target w i) = 100 := by simp [tariff, hf]
    have hi : tariff (w i) (target w i) ≤ ncost w := by
      apply Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  have h01 := hw.2 0 1 (by decide)
  have h02 := hw.2 0 2 (by decide)
  have h20 := hw.2 2 0 (by decide)
  have h21 := hw.2 2 1 (by decide)
  have out0 : (∑ i, atVertex 0 (w i)) = count w 3 0 := by
    rw [counts]
    exact Finset.sum_congr rfl (fun i _ => (cert0 _ _ (hall i)).1)
  have in0 : count w 0 1 + count w 0 2 ≤ ∑ i, atVertex 0 (target w i) := by
    rw [counts, counts, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun i _ => (cert0 _ _ (hall i)).2)
  have in2 : (∑ i, atVertex 2 (target w i)) = count w 3 2 := by
    rw [counts]
    exact Finset.sum_congr rfl (fun i _ => (cert2 _ _ (hall i)).1)
  have out2 : count w 2 0 + count w 2 1 ≤ ∑ i, atVertex 2 (w i) := by
    rw [counts, counts, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun i _ => (cert2 _ _ (hall i)).2)
  have hb0 := balance w 0
  have hb2 := balance w 2
  have h30 : 1 < count w 3 0 := by omega
  have h32 : 1 < count w 3 2 := by omega
  obtain ⟨p, _, hp⟩ := hm.1 3
  have h0 := hp 0 ⟨by decide, h30⟩
  have h2 := hp 2 ⟨by decide, h32⟩
  exact (show (0 : Fin 4) ≠ 2 by decide) (h0.trans h2.symm)
