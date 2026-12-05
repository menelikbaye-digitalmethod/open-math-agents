import OMAStatements.S_mo_222324
import Mathlib
open Finset OMA.S_mo_222324
open scoped Classical
private theorem marginal (L U p : ℤ) (t : ℝ) (hp : 0 < p) (hlu : L ≤ U) : (((Icc L U).filter (good p t)).card : ℚ) = mass L U p t := by
 classical
 let A := (Icc L U).filter (good p t)
 have mem : Set.MapsTo (fun x => x % p) (↑A) (↑(residues p t)) := by
  intro x hx
  change x ∈ A at hx
  simp only [A, mem_filter, good] at hx
  have := Int.emod_lt_of_pos x hp
  change x % p ∈ residues p t
  simp only [residues, mem_filter, mem_Icc]; exact ⟨⟨by omega, by omega⟩, hx.2.2⟩
 have h := Finset.card_eq_sum_card_fiberwise mem
 change (A.card : ℚ) = _
 rw [h, Nat.cast_sum]; unfold mass
 apply sum_congr rfl; intro r hr
 simp only [residues, mem_filter, mem_Icc] at hr
 let B := Icc ((L-1-r)/p+1) ((U-r)/p)
 have hb : B.card = (A.filter (fun x => x % p = r)).card := by
  apply card_bij (fun j _ => r+j*p)
  · intro j hj; obtain ⟨h1,h2⟩ := mem_Icc.mp hj
    have h3 := (Int.ediv_lt_iff_lt_mul hp).mp (show (L-1-r)/p < j by omega)
    have h4 := (Int.le_ediv_iff_mul_le hp).mp h2
    have he : (r+j*p)%p = r := by rw [Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
    simp only [A, mem_filter, mem_Icc, good, he, and_true]; exact ⟨⟨by omega,by omega⟩,by omega, hr.2⟩
  · intro i hi j hj he; exact mul_right_cancel₀ (by omega : p ≠ 0) (add_left_cancel he)
  · intro x hx; simp only [A, mem_filter, mem_Icc] at hx
    have he := Int.emod_add_ediv_mul x p; rw [hx.2] at he
    refine ⟨x/p, mem_Icc.mpr ⟨?_,?_⟩, he⟩
    · have := (Int.ediv_lt_iff_lt_mul hp).mpr (show L-1-r < x/p*p by omega); omega
    · apply (Int.le_ediv_iff_mul_le hp).mpr; omega
 rw [← hb]; simp only [B, Int.card_Icc]
 have hd := Int.ediv_le_ediv hp (show L-1-r ≤ U-r by omega)
 have hcast := Int.toNat_of_nonneg (show 0 ≤ (U-r)/p+1-((L-1-r)/p+1) by omega)
 exact_mod_cast (show (((U-r)/p+1-((L-1-r)/p+1)).toNat : ℤ) = (U-r)/p-(L-1-r)/p by omega)

theorem OMA.solution : type_of% @OMA.S_mo_222324.main := by
 classical
 intro n m α β k l hn hm hα hβ hk hl L U I P s t Q
 have hlu : L ≤ U := pow_le_pow_right₀ (by norm_num : (1:ℤ) ≤ 2) hm.le
 simp_rw [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
 rw [sum_comm, Finset.sum_div]
 apply sum_congr rfl; intro p hp
 have hpos : 0 < (p:ℤ) := by exact_mod_cast (show Nat.Prime p from (mem_filter.mp hp).2.1).pos
 let A := I.filter (good p s); let B := I.filter (good p t)
 have he : (Q.filter fun q => good p s q.1.1 ∧ good p s q.1.2 ∧ good p t q.2.1 ∧ good p t q.2.2) = (A ×ˢ A) ×ˢ (B ×ˢ B) := by ext q; simp [Q,A,B]; tauto
 rw [Finset.sum_boole, he]; simp only [card_product, Nat.cast_mul]
 rw [← marginal L U p s hpos hlu, ← marginal L U p t hpos hlu]; dsimp only [A,B,I]; simp only [div_eq_mul_inv, inv_pow]; ring
