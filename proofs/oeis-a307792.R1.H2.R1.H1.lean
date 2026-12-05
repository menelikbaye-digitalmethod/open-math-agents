import OMAReductions.R_oeis_a307792_R1_H2_R1
import Mathlib

lemma OMA.A307792.digit (i : ℕ) : ∀ x : ℕ, 0 < x / 10 ^ i → x / 10 ^ i % 10 ∈ Nat.digits 10 x := by
  induction i with
  | zero =>
    intro x hx
    simp only [pow_zero, Nat.div_one] at hx ⊢
    rw [Nat.digits_def' (by norm_num) hx]
    exact List.mem_cons_self ..
  | succ i ih =>
    intro x hx
    have e : x / 10 ^ (i + 1) = x / 10 / 10 ^ i := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ']
    rw [e] at hx ⊢
    have hx0 : 0 < x := by
      rcases Nat.eq_zero_or_pos x with h | h
      · subst h; simp at hx
      · exact h
    rw [Nat.digits_def' (by norm_num) hx0]
    exact List.mem_cons_of_mem _ (ih (x / 10) hx)

lemma OMA.A307792.core (n X p d : ℕ) (hn : 0 < n) (h4 : ¬ 4 ∣ n) (hpos : 0 < X / 10 ^ p)
    (hd : X / 10 ^ p % 10 = d) (hdv : d = 0 ∨ d = 4 ∨ d = 8)
    (h : (Nat.digits 10 X).prod = n) : False := by
  have hmem := OMA.A307792.digit p X hpos
  rw [hd] at hmem
  have hdvd : d ∣ (Nat.digits 10 X).prod := List.dvd_prod hmem
  rw [h] at hdvd
  rcases hdv with rfl | rfl | rfl
  · rw [zero_dvd_iff] at hdvd; omega
  · exact h4 hdvd
  · exact h4 (dvd_trans (by norm_num) hdvd)

lemma OMA.A307792.facts (i : Fin 2) (u v w : ℕ) :
    0 < 2^i.val * 3^u * 5^(v+1) * 7^w ∧ ¬ 4 ∣ 2^i.val * 3^u * 5^(v+1) * 7^w := by
  have ho : Odd (3^u * 5^(v+1) * 7^w) :=
    ((Odd.pow (by decide)).mul (Odd.pow (by decide))).mul (Odd.pow (by decide))
  obtain ⟨k, hk⟩ := ho
  have e : 2^i.val * 3^u * 5^(v+1) * 7^w = 2^i.val * (2 * k + 1) := by rw [← hk]; ring
  rw [e]
  have hi := i.isLt
  rcases (show i.val = 0 ∨ i.val = 1 by omega) with h0 | h0 <;> rw [h0] <;> constructor <;> norm_num <;> omega


lemma OMA.A307792.c20 (n Q t : ℕ) (hn : 0 < n) (h4 : ¬ 4 ∣ n) (ht : t % 20 = 0)
    (e : n * (n + 1) = 20 * Q + t) (h : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hX0 : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
  generalize n * (n + 1) / 2 = X at h2 h hX0
  rw [e] at h2
  exact OMA.A307792.core n X 0 0 hn h4 (by norm_num; omega) (by norm_num; omega) (by norm_num) h
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a307792_R1_H2_R1.H1 := by
  intro i u v w n hr h
  obtain ⟨hn, h4⟩ := OMA.A307792.facts i u v w
  exfalso
  rcases hr with hr | hr
  · obtain ⟨q, hq⟩ : ∃ q, n = 20 * q := ⟨n / 20, by omega⟩
    exact OMA.A307792.c20 n (20 * q * q + q) 0 hn h4 rfl (by rw [hq]; ring) h
  · obtain ⟨q, hq⟩ : ∃ q, n = 20 * q + 15 := ⟨n / 20, by omega⟩
    exact OMA.A307792.c20 n (20 * q * q + 31 * q) 240 hn h4 rfl (by rw [hq]; ring) h
