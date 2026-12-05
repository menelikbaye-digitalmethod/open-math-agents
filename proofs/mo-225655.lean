import OMAStatements.S_mo_225655
import Mathlib

open OMA.S_mo_225655 Filter Topology

private lemma nd {K : Type} (b : K → ℝ) (hb0 : ∀ k, 0 < b k) (hb1 : ∀ k, b k ≤ 1 / 2)
    (hs : HasSum b 1) (hd : distributes K) : False := by
  have hp (c : ℕ → K) : HasProd (fun i => b (c i)) 0 :=
    tendsto_order.2 ⟨fun _ ha => .of_forall fun _ => ha.trans_le (Finset.prod_nonneg fun i _ => (hb0 _).le),
      fun ε hε => by
        obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
        filter_upwards [eventually_ge_atTop (Finset.range N)] with s hsN
        calc ∏ i ∈ s, b (c i) ≤ ∏ i ∈ s, (1 / 2 : ℝ) := by
              gcongr with i
              · exact fun j _ => (hb0 (c j)).le
              · exact hb1 (c i)
          _ = (1 / 2 : ℝ) ^ s.card := Finset.prod_const _
          _ ≤ (1 / 2 : ℝ) ^ N := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by simpa using Finset.card_le_card hsN)
          _ < ε := hN⟩
  exact one_ne_zero (hd (fun _ => b) (fun _ => 1) (fun _ => 0) 1 0 (fun _ => hb0) (fun _ => hs) hp hasProd_one hasSum_zero)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_225655.main) := by
  rintro (h | h)
  · exact nd (fun k => 1 / 2 / 2 ^ k) (fun _ => by positivity)
      (fun _ => div_le_self (by norm_num) (one_le_pow₀ (by norm_num))) (hasSum_geometric_two' 1) h
  · exact nd (fun _ : Fin 2 => 1 / 2) (fun _ => by norm_num) (fun _ => le_rfl)
      (by convert hasSum_fintype (fun _ : Fin 2 => (1 / 2 : ℝ)); norm_num) (h 2)
