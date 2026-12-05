import OMAStatements.S_oeis_a362070

namespace OMA.S_oeis_a362070

open Finset

private theorem inf_eq_of_certificate {P : ℕ → Prop} {b : ℕ}
    (hb : P b) (hmin : ∀ m < b, ¬ P m) :
    sInf {m | P m} = b := by
  have hle := Nat.sInf_le (s := {m | P m}) hb
  have hmem := Nat.sInf_mem (s := {m | P m}) ⟨b, hb⟩
  exact le_antisymm hle (le_of_not_gt fun h => hmin _ h hmem)

private theorem kempner_eq_of_certificate {n b : ℕ} (hbound : b ≤ 22)
    (hb : 0 < b ∧ n ∣ b.factorial)
    (hmin : ∀ m : Fin 22, m.val < b → ¬ (0 < m.val ∧ n ∣ m.val.factorial)) :
    kempner n = b := by
  apply inf_eq_of_certificate hb
  intro m hm
  exact hmin ⟨m, hm.trans_le hbound⟩ hm

private def risingProduct (m k : ℕ) : ℕ :=
  ∏ t ∈ Icc 1 m, ∏ i ∈ range k, (t + i)

private theorem a_eq_of_certificate {n b total : ℕ} {f : ℕ → ℕ}
    (hb : kempner n = b) (hbound : b < 22)
    (hcert : ∀ k : Fin 22, 1 ≤ k.val → k.val ≤ b →
      (0 < f k.val ∧ n ∣ risingProduct (f k.val) k.val) ∧
      f k.val ≤ 22 ∧
      ∀ m : Fin 22, m.val < f k.val → ¬ (0 < m.val ∧ n ∣ risingProduct m.val k.val))
    (hsum : ∑ k ∈ Icc 1 b, f k = total) :
    a n = total := by
  unfold a
  rw [hb, ← hsum]
  apply sum_congr rfl
  intro k hk
  obtain ⟨hk₁, hk₂⟩ := mem_Icc.mp hk
  obtain ⟨hvalid, hlimit, hmin⟩ := hcert ⟨k, hk₂.trans_lt hbound⟩ hk₁ hk₂
  apply inf_eq_of_certificate hvalid
  intro m hm
  exact hmin ⟨m, hm.trans_le hlimit⟩ hm

private def minima1715 (k : ℕ) : ℕ :=
  ([21, 13, 7, 6, 5, 4, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1] : List ℕ).getD
    (k - 1) 0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem a1715 : a 1715 = 91 := by
  have hk : kempner 1715 = 21 :=
    kempner_eq_of_certificate (by decide) (by decide) (by decide)
  exact a_eq_of_certificate (f := minima1715) hk (by decide) (by decide) (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem a1716 : a 1716 = 91 := by
  have hk : kempner 1716 = 13 :=
    kempner_eq_of_certificate (by decide) (by decide) (by decide)
  exact a_eq_of_certificate (f := fun k => 14 - k) hk (by decide) (by decide) (by decide)

end OMA.S_oeis_a362070

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a362070.main) := by
  intro h
  exact h.1 1715 (by decide) (OMA.S_oeis_a362070.a1715.trans OMA.S_oeis_a362070.a1716.symm)
