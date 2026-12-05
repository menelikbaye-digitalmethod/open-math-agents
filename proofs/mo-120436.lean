import OMAStatements.S_mo_120436
import Mathlib

open OMA.S_mo_120436

namespace M1_120436

lemma rep_nonempty (n : ℕ) : {p | ∃ l, Rep n l ∧ l.prod = p}.Nonempty := by
  refine ⟨_, List.replicate n 2, ⟨by simp [List.mem_replicate], ?_⟩, rfl⟩
  simp

lemma attain (n : ℕ) : ∃ l, Rep n l ∧ l.prod = minProd n := Nat.sInf_mem (rep_nonempty n)

lemma le_prod {n : ℕ} {l : List ℕ} (h : Rep n l) : minProd n ≤ l.prod := Nat.sInf_le ⟨l, h, rfl⟩

lemma recur (n : ℕ) (hn : 0 < n) : minProd n = sInf (RecSet minProd n) := by
  have hne : (RecSet minProd n).Nonempty := ⟨_, 2, le_rfl, by simp; omega, rfl⟩
  apply le_antisymm
  · obtain ⟨k, hk2, hkn, hv⟩ := Nat.sInf_mem hne
    obtain ⟨l, ⟨hl1, hl2⟩, hlp⟩ := attain (n - k.choose 2)
    rw [hv, ← hlp]
    have : Rep n (k :: l) := ⟨by simpa using ⟨hk2, hl1⟩, by simp [hl2]; omega⟩
    simpa using le_prod this
  · obtain ⟨l, ⟨hl1, hl2⟩, hlp⟩ := attain n
    rcases l with _ | ⟨k, l⟩
    · simp at hl2; omega
    · simp only [List.mem_cons, forall_eq_or_imp] at hl1
      simp only [List.map_cons, List.sum_cons] at hl2
      have hr : Rep (n - k.choose 2) l := ⟨hl1.2, by omega⟩
      have h1 := le_prod hr
      have h2 : k * minProd (n - k.choose 2) ∈ RecSet minProd n := ⟨k, hl1.1, by omega, rfl⟩
      calc sInf (RecSet minProd n) ≤ k * minProd (n - k.choose 2) := Nat.sInf_le h2
        _ ≤ k * l.prod := Nat.mul_le_mul_left _ h1
        _ = minProd n := by rw [← hlp]; simp

lemma eval (n v : ℕ) (hn : 0 < n) (hv : v ∈ RecSet minProd n) (hlow : ∀ w ∈ RecSet minProd n, v ≤ w) :
    minProd n = v := by
  rw [recur n hn]
  exact le_antisymm (Nat.sInf_le hv) (le_csInf ⟨v, hv⟩ hlow)

lemma kbound (k n : ℕ) (hn : n ≤ 11) (h : k.choose 2 ≤ n) : k ≤ 5 := by
  by_contra hk
  have : (6 : ℕ).choose 2 ≤ k.choose 2 := Nat.choose_le_choose 2 (by omega)
  simp [Nat.choose] at this
  omega

lemma v0 : minProd 0 = 1 := by
  apply le_antisymm
  · simpa using le_prod (n := 0) (l := []) ⟨by simp, by simp⟩
  · obtain ⟨l, ⟨hl1, -⟩, hlp⟩ := attain 0
    rw [← hlp]
    exact Nat.one_le_iff_ne_zero.2 (List.prod_ne_zero (fun h => by have := hl1 0 h; omega))

lemma v1 : minProd 1 = 2 := by
  apply eval 1 2 (by norm_num) ⟨2, by norm_num, by decide, by simp [Nat.choose, v0]⟩
  rintro w ⟨k, hk, hkn, rfl⟩
  have := kbound k 1 (by norm_num) hkn
  interval_cases k <;> simp_all [Nat.choose, v0]

lemma v2 : minProd 2 = 4 := by
  apply eval 2 4 (by norm_num) ⟨2, by norm_num, by decide, by simp [Nat.choose, v1]⟩
  rintro w ⟨k, hk, hkn, rfl⟩
  have := kbound k 2 (by norm_num) hkn
  interval_cases k <;> simp_all [Nat.choose, v1]

lemma v3 : minProd 3 = 3 := by
  apply eval 3 3 (by norm_num) ⟨3, by norm_num, by decide, by simp [Nat.choose, v0]⟩
  rintro w ⟨k, hk, hkn, rfl⟩
  have := kbound k 3 (by norm_num) hkn
  interval_cases k <;> simp_all [Nat.choose, v0, v2]

lemma v4 : minProd 4 = 6 := by
  apply eval 4 6 (by norm_num) ⟨2, by norm_num, by decide, by simp [Nat.choose, v3]⟩
  rintro w ⟨k, hk, hkn, rfl⟩
  have := kbound k 4 (by norm_num) hkn
  interval_cases k <;> simp_all [Nat.choose, v1, v3]

lemma v5 : minProd 5 = 12 := by
  apply eval 5 12 (by norm_num) ⟨2, by norm_num, by decide, by simp [Nat.choose, v4]⟩
  rintro w ⟨k, hk, hkn, rfl⟩
  have := kbound k 5 (by norm_num) hkn
  interval_cases k <;> simp_all [Nat.choose, v2, v4]

lemma v6 : minProd 6 = 4 := by
  apply eval 6 4 (by norm_num) ⟨4, by norm_num, by decide, by simp [Nat.choose, v0]⟩
  rintro w ⟨k, hk, hkn, rfl⟩
  have := kbound k 6 (by norm_num) hkn
  interval_cases k <;> simp_all [Nat.choose, v0, v3, v5]

lemma v7 : minProd 7 = 8 := by
  apply eval 7 8 (by norm_num) ⟨2, by norm_num, by decide, by simp [Nat.choose, v6]⟩
  rintro w ⟨k, hk, hkn, rfl⟩
  have := kbound k 7 (by norm_num) hkn
  interval_cases k <;> simp_all [Nat.choose, v1, v4, v6]

lemma v8 : minProd 8 = 16 := by
  apply eval 8 16 (by norm_num) ⟨2, by norm_num, by decide, by simp [Nat.choose, v7]⟩
  rintro w ⟨k, hk, hkn, rfl⟩
  have := kbound k 8 (by norm_num) hkn
  interval_cases k <;> simp_all [Nat.choose, v2, v5, v7]

lemma v9 : minProd 9 = 12 := by
  apply eval 9 12 (by norm_num) ⟨3, by norm_num, by decide, by simp [Nat.choose, v6]⟩
  rintro w ⟨k, hk, hkn, rfl⟩
  have := kbound k 9 (by norm_num) hkn
  interval_cases k <;> simp_all [Nat.choose, v3, v6, v8]

lemma v10 : minProd 10 = 5 := by
  apply eval 10 5 (by norm_num) ⟨5, by norm_num, by decide, by simp [Nat.choose, v0]⟩
  rintro w ⟨k, hk, hkn, rfl⟩
  have := kbound k 10 (by norm_num) hkn
  interval_cases k <;> simp_all [Nat.choose, v0, v4, v7, v9]

lemma v11 : minProd 11 = 10 := by
  apply eval 11 10 (by norm_num) ⟨2, by norm_num, by decide, by simp [Nat.choose, v10]⟩
  rintro w ⟨k, hk, hkn, rfl⟩
  have := kbound k 11 (by norm_num) hkn
  interval_cases k <;> simp_all [Nat.choose, v1, v5, v8, v10]

end M1_120436

open M1_120436 in
theorem OMA.solution : type_of% @OMA.S_mo_120436.main := by
  refine ⟨recur, ?_⟩
  simp [List.range_succ, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]

