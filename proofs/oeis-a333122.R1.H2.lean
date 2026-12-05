import OMAReductions.R_oeis_a333122_R1

namespace OMA.Aux_a333122

open Finset

lemma proper_pp_le (X : ℕ) (A : Finset ℕ)
    (hA : ∀ y ∈ A, y ≤ X ∧ ∃ p k : ℕ, p.Prime ∧ 2 ≤ k ∧ y = p ^ k) :
    A.card ≤ (Nat.sqrt X + 1) * (Nat.log 2 X + 1) := by
  classical
  have hsub : A ⊆ ((range (Nat.sqrt X + 1)) ×ˢ (range (Nat.log 2 X + 1))).image
      (fun mk : ℕ × ℕ => mk.1 ^ mk.2) := by
    intro y hy
    obtain ⟨hyX, p, k, hp, hk, rfl⟩ := hA y hy
    rw [mem_image]
    refine ⟨(p, k), ?_, rfl⟩
    rw [mem_product, mem_range, mem_range]
    constructor
    · rw [Nat.lt_succ_iff]
      apply Nat.le_sqrt'.mpr
      calc p ^ 2 ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk
        _ ≤ X := hyX
    · rw [Nat.lt_succ_iff]
      apply Nat.le_log_of_pow_le (by norm_num)
      calc 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp.two_le k
        _ ≤ X := hyX
  calc A.card ≤ _ := card_le_card hsub
    _ ≤ _ := card_image_le
    _ = _ := by rw [card_product, card_range, card_range]

lemma one_r (t r : ℕ) :
    ((Icc (t ^ 6) (2 * t ^ 6)).filter fun k =>
        IsPrimePow (30 * k + r) ∧ ¬ Nat.Prime (30 * k + r)).card
      ≤ (Nat.sqrt (60 * t ^ 6 + r) + 1) * (Nat.log 2 (60 * t ^ 6 + r) + 1) := by
  classical
  set S := ((Icc (t ^ 6) (2 * t ^ 6)).filter fun k =>
        IsPrimePow (30 * k + r) ∧ ¬ Nat.Prime (30 * k + r)) with hS
  have hinj : Function.Injective (fun k : ℕ => 30 * k + r) := by
    intro a b h
    simp only at h
    omega
  rw [← card_image_of_injective S hinj]
  apply proper_pp_le
  intro y hy
  obtain ⟨k, hk, rfl⟩ := mem_image.mp hy
  obtain ⟨hkI, hpp, hnp⟩ := mem_filter.mp hk
  have hk2 := (mem_Icc.mp hkI).2
  refine ⟨by omega, ?_⟩
  obtain ⟨p, e, hp, he, heq⟩ := isPrimePow_nat_iff _ |>.mp hpp
  refine ⟨p, e, hp, ?_, heq.symm⟩
  by_contra hlt
  have : e = 1 := by omega
  subst this
  rw [pow_one] at heq
  exact hnp (heq ▸ hp)

lemma key_ind (L : ℕ) (hL : 8 ≤ L) : 324 * L + 648 ≤ 4 ^ L := by
  induction L, hL using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ]
    omega

lemma final_bound (t : ℕ) (ht : 256 ≤ t) :
    6 * ((Nat.sqrt (60 * t ^ 6 + 23) + 1) * (Nat.log 2 (60 * t ^ 6 + 23) + 1)) ≤ t ^ 5 := by
  set X := 60 * t ^ 6 + 23 with hX
  set L := Nat.log 2 t with hLdef
  have ht0 : t ≠ 0 := by omega
  have hL : 2 ^ L ≤ t := Nat.pow_log_le_self 2 ht0
  have hL' : t < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) t
  have L8 : 8 ≤ L := Nat.le_log_of_pow_le (by norm_num) (by norm_num; omega)
  have hkey := key_ind L L8
  have t2 : 4 ^ L ≤ t ^ 2 := by
    have : (4 : ℕ) ^ L = (2 ^ L) ^ 2 := by
      rw [← pow_mul, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm]
    rw [this]
    exact Nat.pow_le_pow_left hL 2
  have hX64 : X ≤ (8 * t ^ 3) ^ 2 := by
    have : 23 ≤ 4 * t ^ 6 := by
      have : t ≤ t ^ 6 := Nat.le_self_pow (by norm_num) t
      omega
    rw [hX]; ring_nf; omega
  have hsq : Nat.sqrt X ≤ 8 * t ^ 3 := by
    calc Nat.sqrt X ≤ Nat.sqrt ((8 * t ^ 3) ^ 2) := Nat.sqrt_le_sqrt hX64
      _ = 8 * t ^ 3 := Nat.sqrt_eq' _
  have hlog : Nat.log 2 X < 6 * L + 12 := by
    apply Nat.log_lt_of_lt_pow (by omega)
    have h6 : t ^ 6 < (2 ^ (L + 1)) ^ 6 := Nat.pow_lt_pow_left hL' (by norm_num)
    have e : (2 : ℕ) ^ (6 * L + 12) = 64 * (2 ^ (L + 1)) ^ 6 := by
      rw [← pow_mul, show 6 * L + 12 = 6 + (L + 1) * 6 by ring, pow_add]
      norm_num
    rw [e]
    calc X ≤ (8 * t ^ 3) ^ 2 := hX64
      _ = 64 * t ^ 6 := by ring
      _ < 64 * (2 ^ (L + 1)) ^ 6 := by omega
  have ht3 : 1 ≤ t ^ 3 := Nat.one_le_pow _ _ (by omega)
  have a1 : Nat.sqrt X + 1 ≤ 9 * t ^ 3 := by omega
  have a2 : Nat.log 2 X + 1 ≤ 6 * L + 12 := by omega
  have a3 : 54 * (6 * L + 12) ≤ t ^ 2 := by omega
  calc 6 * ((Nat.sqrt X + 1) * (Nat.log 2 X + 1))
      ≤ 6 * ((9 * t ^ 3) * (6 * L + 12)) := by
        apply Nat.mul_le_mul_left; exact Nat.mul_le_mul a1 a2
    _ = t ^ 3 * (54 * (6 * L + 12)) := by ring
    _ ≤ t ^ 3 * t ^ 2 := Nat.mul_le_mul_left _ a3
    _ = t ^ 5 := by ring

end OMA.Aux_a333122

open Finset

theorem OMA.solution : OMA.R_oeis_a333122_R1.H2 := by
  classical
  refine ⟨256, fun t ht => ?_⟩
  let rs : Finset ℕ := {7, 11, 13, 17, 19, 23}
  let Sr : ℕ → Finset ℕ := fun r => (Icc (t ^ 6) (2 * t ^ 6)).filter fun k =>
        IsPrimePow (30 * k + r) ∧ ¬ Nat.Prime (30 * k + r)
  set B := (Nat.sqrt (60 * t ^ 6 + 23) + 1) * (Nat.log 2 (60 * t ^ 6 + 23) + 1) with hB
  have hsub : ((Icc (t ^ 6) (2 * t ^ 6)).filter fun k =>
      ∃ r ∈ ([7, 11, 13, 17, 19, 23] : List ℕ),
        IsPrimePow (30 * k + r) ∧ ¬ Nat.Prime (30 * k + r)) ⊆ rs.biUnion Sr := by
    intro k hk
    obtain ⟨hkI, r, hr, hrk⟩ := mem_filter.mp hk
    rw [mem_biUnion]
    refine ⟨r, ?_, mem_filter.mpr ⟨hkI, hrk⟩⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    simp only [rs, mem_insert, mem_singleton]
    exact hr
  have hbound : ∀ r ∈ rs, (Sr r).card ≤ B := by
    intro r hr
    have hr23 : r ≤ 23 := by
      simp only [rs, mem_insert, mem_singleton] at hr
      omega
    calc (Sr r).card ≤ _ := OMA.Aux_a333122.one_r t r
      _ ≤ B := by
        apply Nat.mul_le_mul
        · exact Nat.add_le_add_right (Nat.sqrt_le_sqrt (by omega)) 1
        · exact Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1
  have hrs : rs.card = 6 := by decide
  calc _ ≤ (rs.biUnion Sr).card := card_le_card hsub
    _ ≤ rs.card * B := card_biUnion_le_card_mul rs Sr B hbound
    _ = 6 * B := by rw [hrs]
    _ ≤ t ^ 5 := OMA.Aux_a333122.final_bound t ht
