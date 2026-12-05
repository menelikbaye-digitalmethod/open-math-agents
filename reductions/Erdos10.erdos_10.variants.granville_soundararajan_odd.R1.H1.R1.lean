import OMAReductions.R_Erdos10_erdos_10_variants_granville_soundararajan_odd_R1

-- Reduction Erdos10.erdos_10.variants.granville_soundararajan_odd.R1.H1.R1 of step Erdos10.erdos_10.variants.granville_soundararajan_odd.R1.H1
-- Credit: @git-xuan

namespace OMA.R_Erdos10_erdos_10_variants_granville_soundararajan_odd_R1_H1_R1

theorem left_profiles : ∀ s : Fin 255, ([[0,1,9,17],[0,2,10,18],[0,3,11,19],[0,4,12,20],[0,5,13,21],[0,6,14,22],[0,7,15,23],[0,8,16,24],[1,5,9,13,17,21],[2,6,10,14,18,22],[3,7,11,15,19,23],[4,8,12,16,20,24]] : List (List ℕ)).any
    (fun T => T.all (fun e => (decide (s.val%3 ≠ (if e=0 then 0 else 2^e)%3) && decide (s.val%5 ≠ (if e=0 then 0 else 2^e)%5) && decide (s.val%17 ≠ (if e=0 then 0 else 2^e)%17)))) = true := by decide +kernel

theorem right_profile_0 : ∀ s : Fin 1729, ([0,1,9,17] : List ℕ).any
    (fun e => (decide (s.val%7 ≠ (if e=0 then 0 else 2^e)%7) && decide (s.val%13 ≠ (if e=0 then 0 else 2^e)%13) && decide (s.val%19 ≠ (if e=0 then 0 else 2^e)%19))) = true := by decide +kernel

theorem right_profile_1 : ∀ s : Fin 1729, ([0,2,10,18] : List ℕ).any
    (fun e => (decide (s.val%7 ≠ (if e=0 then 0 else 2^e)%7) && decide (s.val%13 ≠ (if e=0 then 0 else 2^e)%13) && decide (s.val%19 ≠ (if e=0 then 0 else 2^e)%19))) = true := by decide +kernel

theorem right_profile_2 : ∀ s : Fin 1729, ([0,3,11,19] : List ℕ).any
    (fun e => (decide (s.val%7 ≠ (if e=0 then 0 else 2^e)%7) && decide (s.val%13 ≠ (if e=0 then 0 else 2^e)%13) && decide (s.val%19 ≠ (if e=0 then 0 else 2^e)%19))) = true := by decide +kernel

theorem right_profile_3 : ∀ s : Fin 1729, ([0,4,12,20] : List ℕ).any
    (fun e => (decide (s.val%7 ≠ (if e=0 then 0 else 2^e)%7) && decide (s.val%13 ≠ (if e=0 then 0 else 2^e)%13) && decide (s.val%19 ≠ (if e=0 then 0 else 2^e)%19))) = true := by decide +kernel

theorem right_profile_4 : ∀ s : Fin 1729, ([0,5,13,21] : List ℕ).any
    (fun e => (decide (s.val%7 ≠ (if e=0 then 0 else 2^e)%7) && decide (s.val%13 ≠ (if e=0 then 0 else 2^e)%13) && decide (s.val%19 ≠ (if e=0 then 0 else 2^e)%19))) = true := by decide +kernel

theorem right_profile_5 : ∀ s : Fin 1729, ([0,6,14,22] : List ℕ).any
    (fun e => (decide (s.val%7 ≠ (if e=0 then 0 else 2^e)%7) && decide (s.val%13 ≠ (if e=0 then 0 else 2^e)%13) && decide (s.val%19 ≠ (if e=0 then 0 else 2^e)%19))) = true := by decide +kernel

theorem right_profile_6 : ∀ s : Fin 1729, ([0,7,15,23] : List ℕ).any
    (fun e => (decide (s.val%7 ≠ (if e=0 then 0 else 2^e)%7) && decide (s.val%13 ≠ (if e=0 then 0 else 2^e)%13) && decide (s.val%19 ≠ (if e=0 then 0 else 2^e)%19))) = true := by decide +kernel

theorem right_profile_7 : ∀ s : Fin 1729, ([0,8,16,24] : List ℕ).any
    (fun e => (decide (s.val%7 ≠ (if e=0 then 0 else 2^e)%7) && decide (s.val%13 ≠ (if e=0 then 0 else 2^e)%13) && decide (s.val%19 ≠ (if e=0 then 0 else 2^e)%19))) = true := by decide +kernel

theorem right_profile_8 : ∀ s : Fin 1729, ([1,5,9,13,17,21] : List ℕ).any
    (fun e => (decide (s.val%7 ≠ (if e=0 then 0 else 2^e)%7) && decide (s.val%13 ≠ (if e=0 then 0 else 2^e)%13) && decide (s.val%19 ≠ (if e=0 then 0 else 2^e)%19))) = true := by decide +kernel

theorem right_profile_9 : ∀ s : Fin 1729, ([2,6,10,14,18,22] : List ℕ).any
    (fun e => (decide (s.val%7 ≠ (if e=0 then 0 else 2^e)%7) && decide (s.val%13 ≠ (if e=0 then 0 else 2^e)%13) && decide (s.val%19 ≠ (if e=0 then 0 else 2^e)%19))) = true := by decide +kernel

theorem right_profile_10 : ∀ s : Fin 1729, ([3,7,11,15,19,23] : List ℕ).any
    (fun e => (decide (s.val%7 ≠ (if e=0 then 0 else 2^e)%7) && decide (s.val%13 ≠ (if e=0 then 0 else 2^e)%13) && decide (s.val%19 ≠ (if e=0 then 0 else 2^e)%19))) = true := by decide +kernel

theorem right_profile_11 : ∀ s : Fin 1729, ([4,8,12,16,20,24] : List ℕ).any
    (fun e => (decide (s.val%7 ≠ (if e=0 then 0 else 2^e)%7) && decide (s.val%13 ≠ (if e=0 then 0 else 2^e)%13) && decide (s.val%19 ≠ (if e=0 then 0 else 2^e)%19))) = true := by decide +kernel

theorem escape (n : ℕ) : ∃ e : ℕ, e≤24 ∧
    ∀ p ∈ ([3,5,7,13,17,19] : List ℕ), n%p ≠ (if e=0 then 0 else 2^e)%p := by
  let a : Fin 255 := ⟨n%255,Nat.mod_lt _ (by decide)⟩
  let b : Fin 1729 := ⟨n%1729,Nat.mod_lt _ (by decide)⟩
  obtain ⟨T,ht,hL⟩ := List.any_eq_true.mp (left_profiles a)
  have hR : T.any (fun e => (decide (b.val%7 ≠ (if e=0 then 0 else 2^e)%7) && decide (b.val%13 ≠ (if e=0 then 0 else 2^e)%13) && decide (b.val%19 ≠ (if e=0 then 0 else 2^e)%19))) = true := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact right_profile_0 b
    · exact right_profile_1 b
    · exact right_profile_2 b
    · exact right_profile_3 b
    · exact right_profile_4 b
    · exact right_profile_5 b
    · exact right_profile_6 b
    · exact right_profile_7 b
    · exact right_profile_8 b
    · exact right_profile_9 b
    · exact right_profile_10 b
    · exact right_profile_11 b
  obtain ⟨e,he,hR⟩ := List.any_eq_true.mp hR
  have hL := List.all_eq_true.mp hL e he
  have bounded : ([[0,1,9,17],[0,2,10,18],[0,3,11,19],[0,4,12,20],[0,5,13,21],[0,6,14,22],[0,7,15,23],[0,8,16,24],[1,5,9,13,17,21],[2,6,10,14,18,22],[3,7,11,15,19,23],[4,8,12,16,20,24]] : List (List ℕ)).all
      (fun U => U.all (fun j => decide (j≤24))) = true := by decide
  have le := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp bounded T ht) e he)
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hL hR
  dsimp [a,b] at hL hR
  simp only [Nat.mod_mod_of_dvd n (by decide : 3∣255),Nat.mod_mod_of_dvd n (by decide : 5∣255),
    Nat.mod_mod_of_dvd n (by decide : 17∣255)] at hL
  simp only [Nat.mod_mod_of_dvd n (by decide : 7∣1729),Nat.mod_mod_of_dvd n (by decide : 13∣1729),
    Nat.mod_mod_of_dvd n (by decide : 19∣1729)] at hR
  refine ⟨e,le,?_⟩
  intro p hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> tauto


/-- Every odd input through the largest required shift plus one is already a
prime plus at most two powers of two. -/
def H1 : Prop :=
  ∀ n : ℕ, Odd n → 1<n → n≤16777217 → n ∈ Erdos10.sumPrimeAndTwoPows 2

/-- The unbounded two-power problem only for numbers avoiding six primes. -/
def H2 : Prop :=
  ∀ n : ℕ, Odd n → 1<n → (∀ p ∈ ([3,5,7,13,17,19] : List ℕ), ¬p∣n) →
    n ∈ Erdos10.sumPrimeAndTwoPows 2

theorem main : H1 → H2 → OMA.R_Erdos10_erdos_10_variants_granville_soundararajan_odd_R1.H1 := by
  intro finite rough n hn
  obtain ⟨odd,low⟩ := hn
  have weaken {n : ℕ} (h : n ∈ Erdos10.sumPrimeAndTwoPows 2) :
      n ∈ Erdos10.sumPrimeAndTwoPows 3 := by
    obtain ⟨p,m,hp,hm,eq⟩ := h
    exact ⟨p,m,hp,by omega,eq⟩
  by_cases hsmall : n≤16777217
  · exact weaken (finite n odd low hsmall)
  obtain ⟨e,hle,good⟩ := escape n
  by_cases zero : e=0
  · subst e
    apply weaken (rough n odd low ?_)
    intro p hp hd
    exact good p hp (by simpa using Nat.mod_eq_zero_of_dvd hd)
  have bound : (2:ℕ)^e ≤ 16777216 := (show (2:ℕ)^24=16777216 by decide) ▸
    (Nat.pow_le_pow_right (by decide : 0<2) hle)
  have le : 2^e ≤ n := by omega
  have gt : 1<n-2^e := by omega
  have even : Even ((2:ℕ)^e) := Even.pow_of_ne_zero (by decide : Even (2:ℕ)) zero
  have oh : Odd (n-2^e) := by
    rw [Nat.odd_iff] at odd ⊢
    rw [Nat.even_iff] at even
    omega
  obtain ⟨p,m,hp,hm,eq⟩ := rough (n-2^e) oh gt (by
    intro q hq hd
    have diff : n%q ≠ 2^e%q := by simpa [zero] using good q hq
    apply diff
    calc
      n%q = ((n-2^e)+2^e)%q := congrArg (·%q) (Nat.sub_add_cancel le).symm
      _ = 2^e%q := by rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd hd,zero_add,Nat.mod_mod])
  refine ⟨p,e ::ₘ m,hp,?_,?_⟩
  · simp only [Multiset.card_cons]
    omega
  · simp only [Multiset.map_cons,Multiset.sum_cons]
    omega

end OMA.R_Erdos10_erdos_10_variants_granville_soundararajan_odd_R1_H1_R1

