import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

/-! Classify the prime suppliers above a rung congruent to 343 modulo 480. -/

open Finset
open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1

namespace OMA.Supplier343

lemma core_product {a c : ℕ} (ha : 0 < a) (hc : Odd c) :
    (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)) =
      (1+2^a) * ∏ p ∈ c.primeFactors, (1+p^c.factorization p) := by
  have hpow : (2 : ℕ)^a ≠ 0 := pow_ne_zero _ (by decide)
  have hc0 := hc.pos.ne'
  have hc2 : ¬ 2 ∣ c := by obtain ⟨k, hk⟩ := hc; omega
  have hm : 2 ∉ c.primeFactors := fun h => hc2 (Nat.dvd_of_mem_primeFactors h)
  rw [Nat.primeFactors_mul hpow hc0, Nat.primeFactors_prime_pow ha.ne' Nat.prime_two,
    singleton_union, prod_insert hm, Nat.factorization_mul hpow hc0, Nat.prime_two.factorization_pow]
  simp only [Finsupp.add_apply, Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd hc2,
    add_zero]
  congr 1
  apply prod_congr rfl
  intro p hp
  have hp2 : 2 ≠ p := fun h => hm (h ▸ hp)
  simp [hp2]

lemma avoids_binary {t a : ℕ} (ht : t.Prime) (hres : t % 480 = 343) : ¬ t ∣ 1 + 2^a := by
  intro hd
  let : Fact t.Prime := ⟨ht⟩
  have sq := (ZMod.exists_sq_eq_two_iff (p := t) (by omega)).2 (Or.inr (by omega))
  have hz := (ZMod.natCast_eq_zero_iff _ t).2 hd
  push_cast at hz
  have hneg : (2 : ZMod t)^a = -1 := by linear_combination hz
  have contra := ZMod.exists_sq_eq_neg_one_iff.mp (hneg ▸ sq.pow a)
  omega

lemma pure_residues {v w t : ℕ} (ht : t % 480 = 343) (hw : w.Prime) (hlt : t < w)
    (he : 1+w = 2^v*t) (h8 : 1+w ≠ 8*t) :
    7 ≤ v ∧ v % 4 = 3 ∧ w % 480 = 223 := by
  have h3 : ¬ 3 ∣ w := by
    intro hd
    rcases (Nat.dvd_prime hw).mp hd with h | h <;> omega
  have h5 : ¬ 5 ∣ w := by
    intro hd
    rcases (Nat.dvd_prime hw).mp hd with h | h <;> omega
  have hp : Nat.ModEq 15 (2^v) (2^(v%4)) := calc
    2^v = 2^(v%4 + 4*(v/4)) := by rw [Nat.mod_add_div]
    _ ≡ 2^(v%4) * 1^(v/4) [MOD 15] := by
      rw [pow_add, pow_mul]
      exact Nat.ModEq.mul_left _ ((show Nat.ModEq 15 (2^4) 1 by decide).pow _)
    _ = _ := by simp
  have ht15 : Nat.ModEq 15 t 13 := by change t % 15 = 13; omega
  have hm := hp.mul ht15
  rw [← he] at hm
  change (1+w)%15 = (2^(v%4)*13)%15 at hm
  have hphase : v%4 = 3 ∧ w%15 = 13 := by
    have hb := Nat.mod_lt v (by decide : 0 < 4)
    interval_cases h : v % 4 <;> norm_num [h] at hm <;> omega
  have hv3 : v ≠ 3 := by rintro rfl; exact h8 he
  have hv : 7 ≤ v := by omega
  have hd : 32 ∣ 1+w := by
    rw [he]
    exact dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega : 5 ≤ v)) t
  have hw32 : Nat.ModEq 32 w 223 := by change w % 32 = 31; omega
  exact ⟨hv, hphase.1, (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 15 32)).mp
    (show Nat.ModEq 15 w 223 ∧ Nat.ModEq 32 w 223 from ⟨hphase.2, hw32⟩)⟩

end OMA.Supplier343

open OMA.Supplier343

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro a c S b u ha hc hS balance t ht hres hcore h8
  change (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)) * (∏ p ∈ S, (1+p)) =
    2*(2^a*c)*(∏ p ∈ S, p) at balance
  have hright : 2*(2^a*c) = 2^(a+1)*c := by rw [pow_succ]; ac_rfl
  rw [core_product ha hc, hright] at balance
  let F := ∏ q ∈ c.primeFactors, (1+q^c.factorization q)
  have hpos : 0 < F := prod_pos fun _ _ => by omega
  have tp := (hS t ht).1
  have htd : t ∣ (1+2^a)*F*(∏ p ∈ S, (1+p)) :=
    balance ▸ dvd_mul_of_dvd_right (dvd_prod_of_mem id ht) _
  have htail := (tp.dvd_mul.mp htd).resolve_left (fun h =>
    (tp.dvd_mul.mp h).elim (avoids_binary tp hres) (fun hd => hcore.not_ge (Nat.le_of_dvd hpos hd)))
  obtain ⟨w, hw, htw⟩ := (tp.prime.dvd_finsetProd_iff (fun x : ℕ => 1+x)).mp htail
  have support (p : ℕ) (hp : p ∈ S) : p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ c := by
    obtain ⟨hpp, hn⟩ := hS p hp
    refine ⟨hpp, ?_, fun hd => hn (dvd_mul_of_dvd_right hd _)⟩
    rintro rfl
    exact hn (dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') c)
  have wp := (hS w hw).1
  have hlt := supplier_above tp wp (support t ht).2.1 (support w hw).2.1 htw
  obtain ⟨k, hk⟩ := htw
  by_cases hpow : ∃ v : ℕ, k = 2^v
  · obtain ⟨v, rfl⟩ := hpow
    rw [mul_comm t] at hk
    obtain ⟨hv, hv4, hw480⟩ := pure_residues hres wp hlt hk (h8 w hw)
    by_cases hlarge : 15 ≤ v
    · exact Or.inr (Or.inl ⟨w, hw, v, hlarge, hv4, hw480, hk⟩)
    · refine Or.inl ⟨w, hw, hw480, ?_⟩
      rcases (show v = 7 ∨ v = 11 by omega) with rfl | rfl
      · exact Or.inl hk
      · exact Or.inr hk
  · have hk0 : k ≠ 0 := by rintro rfl; simp at hk
    have hex : ∃ r : ℕ, r.Prime ∧ r ∣ k ∧ r ≠ 2 := by
      by_contra! hall
      exact hpow ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd hk0 (fun hr hd => hall _ hr hd)⟩
    obtain ⟨r, rp, hrk, hr2⟩ := hex
    have hmix : t*r ∣ 1+w := hk ▸ Nat.mul_dvd_mul dvd_rfl hrk
    have hsup : 1+w ∣ 2^(a+1)*c*(∏ p ∈ S, p) := by
      rw [← balance]
      exact dvd_mul_of_dvd_right (dvd_prod_of_mem (fun p : ℕ => 1+p) hw) _
    have hrt : r ≠ t := by
      rintro rfl
      exact support_square_not_dvd support ht (by simpa only [pow_two] using hmix.trans hsup)
    refine Or.inr (Or.inr ⟨w, hw, r, rp, hr2, hrt, ?_, hmix⟩)
    have hr := ((dvd_mul_left r t).trans hmix).trans hsup
    rcases rp.dvd_mul.mp hr with h | h
    · rcases rp.dvd_mul.mp h with hb | hrc
      · exact (hr2 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp (rp.dvd_of_dvd_pow hb))).elim
      · exact Or.inl hrc
    · obtain ⟨p, hp, hd⟩ := (rp.prime.dvd_finsetProd_iff id).mp h
      exact Or.inr (((Nat.prime_dvd_prime_iff_eq rp (hS p hp).1).mp hd).symm ▸ hp)
