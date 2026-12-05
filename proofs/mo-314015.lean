import OMAStatements.S_mo_314015
import Mathlib

open OMA.S_mo_314015

private def masks : Fin 4 → Fin 3 → Bool :=
  ![![false, false, false], ![true, true, false], ![true, false, true], ![false, true, true]]

private noncomputable def fail {n : ℕ} (w : Fin n → ℝ) (s : Bool) : Finset (Fin n → Bool) :=
  Finset.univ.filter fun x => sideSum w s x < 1

private theorem fcard {n : ℕ} (w : Fin n → ℝ) (s : Bool) (p : Fin n → Fin 3)
    (hw : ∀ i, 0 ≤ w i) (hp : ∀ j, ∑ i, (if p i = j then w i else 0) = 1) :
    4 * (fail w s).card ≤ Fintype.card (Fin n → Bool) := by
  have hdiff : ∀ u v : Fin 4, u ≠ v →
      ∃ i j : Fin 3, i ≠ j ∧ masks u i ≠ masks v i ∧ masks u j ≠ masks v j := by decide +kernel
  let fl (z : Fin 4 × ↥(fail w s)) (l : Fin n) := z.2.1 l ^^ masks z.1 (p l)
  simpa using Fintype.card_le_of_injective fl fun ⟨u, x⟩ ⟨v, y⟩ he => by
    by_cases huv : u = v
    · subst huv; refine Prod.ext rfl (Subtype.ext (funext fun l => ?_))
      have h := congrFun he l
      change (x.1 l ^^ masks u (p l)) = (y.1 l ^^ masks u (p l)) at h
      cases hx : x.1 l <;> cases hy : y.1 l <;> cases hm : masks u (p l) <;> simp_all
    · exfalso
      obtain ⟨i, j, hij, hi, hj⟩ := hdiff u v huv
      have h2 : 2 ≤ sideSum w s x.1 + sideSum w s y.1 := by
        have htwo : (∑ l, if p l = i then w l else 0) + (∑ l, if p l = j then w l else 0) = 2 := by
          rw [hp, hp]; norm_num
        rw [sideSum, sideSum, ← Finset.sum_add_distrib, ← htwo, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun l _ => ?_
        have h := congrFun he l
        change (x.1 l ^^ masks u (p l)) = (y.1 l ^^ masks v (p l)) at h
        by_cases hli : p l = i
        · have hlj : p l ≠ j := hli ▸ hij
          rw [hli] at h
          cases s <;> cases hx : x.1 l <;> cases hy : y.1 l <;> cases hu : masks u i <;>
            cases hv : masks v i <;> simp_all
        · by_cases hlj : p l = j
          · rw [hlj] at h
            cases s <;> cases hx : x.1 l <;> cases hy : y.1 l <;> cases hu : masks u j <;>
              cases hv : masks v j <;> simp_all
          · simp only [hli, hlj, ite_false, add_zero]
            have := hw l; split_ifs <;> linarith
      linarith [(Finset.mem_filter.mp x.2).2, (Finset.mem_filter.mp y.2).2]

theorem OMA.solution : type_of% @OMA.S_mo_314015.main := by
  intro n w hw _ hp
  let b (j : Fin 4) := fail (w j) (desiredSide j)
  have hc (j : Fin 4) : 4 * (b j).card ≤ Fintype.card (Fin n → Bool) :=
    let ⟨p, hpj⟩ := hp j; fcard _ _ p (fun i => (hw j i).le) hpj
  have hint : 0 < (b 0 ∩ b 1).card := Finset.card_pos.mpr ⟨fun _ => false, by
    simp [b, fail, sideSum, desiredSide]⟩
  have hlt : ((b 0 ∪ b 1) ∪ (b 2 ∪ b 3)).card < (Finset.univ : Finset (Fin n → Bool)).card := by
    have := hc 0; have := hc 1; have := hc 2; have := hc 3
    have := Finset.card_union_add_card_inter (b 0) (b 1)
    have := Finset.card_union_le (b 2) (b 3)
    have := Finset.card_union_le (b 0 ∪ b 1) (b 2 ∪ b 3)
    rw [Finset.card_univ]; omega
  obtain ⟨x, _, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨x, fun j => le_of_not_gt fun hj => hx ?_⟩
  have hm : x ∈ b j := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
  fin_cases j <;> simp only [Finset.mem_union] <;> tauto
