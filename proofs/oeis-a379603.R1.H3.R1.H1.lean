import OMAReductions.R_oeis_a379603_R1_H3_R1
import Mathlib

namespace OMA.Aux_oeis_a379603_R1_H3_R1_H1

lemma finite_fin : ∀ a b c d e : Fin 4, ∀ q : Fin 29,
    (10000*(a:ℕ)+1000*(b:ℕ)+100*(c:ℕ)+10*(d:ℕ)+(e:ℕ))^2 < 40000000*((q:ℕ)+1) →
    400000*(100*(q:ℕ)+66) < (10000*(a:ℕ)+1000*(b:ℕ)+100*(c:ℕ)+10*(d:ℕ)+(e:ℕ)+2)^2 →
    (q:ℕ) = 2 ∨ (q:ℕ) = 3 ∨ (q:ℕ) = 22 ∨ (q:ℕ) = 25 ∨ (q:ℕ) = 27 := by
  decide +kernel

lemma finite_check (a : ℕ) (ha : a < 4) (b : ℕ) (hb : b < 4) (c : ℕ) (hc : c < 4)
    (d : ℕ) (hd : d < 4) (e : ℕ) (he : e < 4) (q : ℕ) (hq : q < 29)
    (h1 : (10000*a+1000*b+100*c+10*d+e)^2 < 40000000*(q+1))
    (h2 : 400000*(100*q+66) < (10000*a+1000*b+100*c+10*d+e+2)^2) :
    q = 2 ∨ q = 3 ∨ q = 22 ∨ q = 25 ∨ q = 27 :=
  finite_fin ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩ ⟨e, he⟩ ⟨q, hq⟩ h1 h2

end OMA.Aux_oeis_a379603_R1_H3_R1_H1

open OMA.Aux_oeis_a379603_R1_H3_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a379603_R1_H3_R1.H1 := by
  intro n k hn hk hb low high
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 5 := ⟨n - 5, by omega⟩
  obtain ⟨U, hU⟩ : ∃ U : ℕ, U = 10 ^ (j + 2) := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : ℕ, V = U ^ 2 := ⟨_, rfl⟩
  have hU100 : 100 ≤ U := by
    rw [hU]
    calc 100 = 10 ^ 2 := by norm_num
      _ ≤ 10 ^ (j + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hVU : 100 * U ≤ V := by rw [hV, pow_two]; exact Nat.mul_le_mul_right U hU100
  have hVpos : 0 < V := by omega
  have hT : (10:ℕ) ^ (j + 5) = 1000 * U := by rw [hU]; ring
  have hN : (10:ℕ) ^ (2 * (j + 5) + 1) = 10000000 * V := by rw [hV, hU]; ring
  have hP : (10:ℕ) ^ (2 * (j + 5) - 1) = 100000 * V := by
    rw [show 2 * (j + 5) - 1 = 2 * j + 9 by omega, hV, hU]; ring
  have hA : (100:ℕ) ^ (j + 5) = 1000000 * V := by
    rw [hV, hU, show (100:ℕ) = 10 ^ 2 by norm_num, ← pow_mul]; ring
  -- bound on k
  have hk17 : k < 17000 * U := by
    simp only [OMA.S_oeis_a379603.evenValue] at hb
    rw [hN, hA, hT] at hb
    omega
  have l1 := low (2 * (j + 5)) (by omega)
  have l2 := low (2 * (j + 5) - 1) (by omega)
  obtain ⟨q, hq⟩ : ∃ q, q = k ^ 2 / 10 ^ (2 * (j + 5) + 1) := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = k ^ 2 % 10 ^ (2 * (j + 5) + 1) := ⟨_, rfl⟩
  have hdm : k ^ 2 = 10000000 * V * q + r := by
    rw [hq, hr, ← hN]; exact (Nat.div_add_mod _ _).symm
  have hrlt : r < 10000000 * V := by
    rw [hr, ← hN]; exact Nat.mod_lt _ (by positivity)
  rw [← hr] at l1 l2
  rw [← hq] at high ⊢
  have e1 : r / 10 ^ (2 * (j + 5)) = r / 10 ^ (2 * (j + 5) - 1) / 10 := by
    rw [Nat.div_div_eq_div_mul, ← pow_succ]
    congr 2
  rw [e1] at l1
  rw [hP] at l1 l2
  have hdlt : r / (100000 * V) < 100 := by
    apply Nat.div_lt_of_lt_mul
    omega
  have h1 := Nat.div_mul_le_self r (100000 * V)
  clear e1
  obtain ⟨dd, hdd⟩ : ∃ dd, dd = r / (100000 * V) := ⟨_, rfl⟩
  rw [← hdd] at l1 l2 hdlt h1
  have hd66 : 66 ≤ dd := by omega
  have hr66 : 6600000 * V ≤ r := by
    have h2 := Nat.mul_le_mul_right (100000 * V) hd66
    omega
  -- digits of m / U
  have dig : ∀ t, (2 * k - q - 1) / U / 10 ^ t % 10 ≤ 3 := by
    intro t
    have := high (j + 2 + t)
    rwa [pow_add, ← Nat.div_div_eq_div_mul, ← hU] at this
  obtain ⟨w, hw⟩ : ∃ w, w = (2 * k - q - 1) / U := ⟨_, rfl⟩
  rw [← hw] at dig
  have hUpos : 0 < U := by omega
  have hw1 := Nat.div_add_mod (2 * k - q - 1) U
  have hw2 := Nat.mod_lt (2 * k - q - 1) hUpos
  rw [← hw] at hw1
  -- q ≤ 28
  have hksq : k ^ 2 < 289000000 * V := by
    calc k ^ 2 < (17000 * U) ^ 2 := Nat.pow_lt_pow_left hk17 (by norm_num)
      _ = 289000000 * V := by rw [hV]; ring
  have hq29 : q < 29 := by
    by_contra hcon
    have : V * 29 ≤ V * q := Nat.mul_le_mul_left V (by omega)
    linarith
  have hwlt : w < 34000 := by
    have : U * w < U * 34000 := by omega
    exact Nat.lt_of_mul_lt_mul_left this
  -- inequality 1
  have i1 : w ^ 2 < 40000000 * (q + 1) := by
    have hle : U * w ≤ 2 * k := by omega
    have h2 : (U * w) ^ 2 ≤ (2 * k) ^ 2 := Nat.pow_le_pow_left hle 2
    have h4 : (U * w) ^ 2 = V * w ^ 2 := by rw [hV]; ring
    have h3 : V * w ^ 2 < V * (40000000 * (q + 1)) := by
      linarith
    exact Nat.lt_of_mul_lt_mul_left h3
  -- inequality 2
  have i2 : 400000 * (100 * q + 66) < (w + 2) ^ 2 := by
    have hlt : 2 * k < U * (w + 2) := by
      have : U * (w + 2) = U * w + 2 * U := by ring
      omega
    have h2 : (2 * k) ^ 2 < (U * (w + 2)) ^ 2 := Nat.pow_lt_pow_left hlt (by norm_num)
    have h4 : (U * (w + 2)) ^ 2 = V * (w + 2) ^ 2 := by rw [hV]; ring
    have h3 : V * (400000 * (100 * q + 66)) < V * (w + 2) ^ 2 := by
      linarith
    exact Nat.lt_of_mul_lt_mul_left h3
  have d0 := dig 0
  have d1 := dig 1
  have d2 := dig 2
  have d3 := dig 3
  have d4 := dig 4
  norm_num at d0 d1 d2 d3 d4
  obtain ⟨a, b, c, d, e, ha, hb', hc, hd, he, hwe⟩ : ∃ a b c d e : ℕ, a < 4 ∧ b < 4 ∧ c < 4 ∧
      d < 4 ∧ e < 4 ∧ w = 10000*a+1000*b+100*c+10*d+e :=
    ⟨w / 10000 % 10, w / 1000 % 10, w / 100 % 10, w / 10 % 10, w % 10,
      by omega, by omega, by omega, by omega, by omega, by omega⟩
  rw [hwe] at i1 i2
  have fin := finite_check a ha b hb' c hc d hd e he q hq29 i1 i2
  simp only [Finset.mem_insert, Finset.mem_singleton]
  exact fin
