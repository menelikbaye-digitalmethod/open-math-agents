import OMAStatements.S_oeis_a386655
import Mathlib

namespace OMA.S_oeis_a386655
section generic
variable {R : Type*} [CommRing R]

def Tm (v : ZMod 6 → R) : ZMod 6 → R := fun j => v j + v (j+1)

lemma pascal_sum (n : ℕ) (F : ℕ → R) :
    ∑ j ∈ Finset.range (n+2), ((n+1).choose j : R) * F j =
      ∑ j ∈ Finset.range (n+1), (n.choose j : R) * F j
        + ∑ j ∈ Finset.range (n+1), (n.choose j : R) * F (j+1) := by
  rw [Finset.sum_range_succ' _ (n+1)]
  have h1 : ∀ j, ((n+1).choose (j+1) : R) * F (j+1)
      = (n.choose j : R) * F (j+1) + (n.choose (j+1) : R) * F (j+1) := by
    intro j; rw [Nat.choose_succ_succ', Nat.cast_add, add_mul]
  simp only [h1, Finset.sum_add_distrib]
  rw [Finset.sum_range_succ' (fun j => (n.choose j : R) * F j) n]
  rw [Finset.sum_range_succ (fun j => (n.choose (j+1) : R) * F (j+1)) n]
  simp
  ring

def Vg (F : ℕ → R) (n i : ℕ) : R := ∑ j ∈ Finset.range (n+1), (n.choose j : R) * F (j + i)

lemma Vg_succ (F : ℕ → R) (n i : ℕ) : Vg F (n+1) i = Vg F n i + Vg F n (i+1) := by
  unfold Vg
  rw [pascal_sum n (fun j => F (j + i))]
  congr 1
  exact Finset.sum_congr rfl (fun j _ => by rw [show j + 1 + i = j + (i+1) by omega])

lemma Vg_iter (F : ℕ → R) (w : ZMod 6 → R) (hF : ∀ j : ℕ, F j = w (j : ZMod 6)) (n : ℕ) :
    ∀ i : ℕ, Vg F n i = (Tm^[n] w) (i : ZMod 6) := by
  induction n with
  | zero => intro i; simp [Vg, hF]
  | succ n ih =>
    intro i
    rw [Vg_succ, ih, ih, Function.iterate_succ_apply']
    simp only [Tm]
    push_cast
    rfl

lemma G_period {p : ℕ} (base : ℕ → ZMod p) (hb : ∀ j, base (j+6) = base j)
    (hz : ∀ x : ZMod p, x = 0 ∨ x ^ 6 = 1) (j : ℕ) (hj : 2 ≤ j) :
    (base (j+6)) ^ (j + 6 - 1) = (base j) ^ (j - 1) := by
  have h1 : j + 6 - 1 = (j - 1) + 6 := by omega
  rw [h1, pow_add, hb]
  rcases hz (base j) with h | h
  · rw [h, zero_pow (by omega)]; simp
  · rw [h, mul_one]

lemma refl_sum (g : ℕ → R) (n : ℕ) :
    ∑ k ∈ Finset.range n, (n.choose k : R) * g (n - k) + g 0
      = ∑ j ∈ Finset.range (n+1), (n.choose j : R) * g j := by
  have e2 : ∑ k ∈ Finset.range n, (n.choose k : R) * g (n - k)
      = ∑ k ∈ Finset.range n, (n.choose (k+1) : R) * g (k+1) := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have hk' := Finset.mem_range.mp hk
    have h5 : n - (n - 1 - k) = k + 1 := by omega
    rw [h5, show n - 1 - k = n - (k + 1) by omega, Nat.choose_symm (by omega : k + 1 ≤ n)]
  rw [e2, Finset.sum_range_succ' (fun j => (n.choose j : R) * g j) n]
  simp

lemma sum_G (G : ℕ → R) (hper : ∀ j, 2 ≤ j → G (j+6) = G j) (n : ℕ) (hn : 1 ≤ n) :
    ∑ j ∈ Finset.range (n+1), (n.choose j : R) * G j
      = (Tm^[n] (fun i : ZMod 6 => G (6 + i.val))) 0 + (G 0 - G 6) + (n : R) * (G 1 - G 7) := by
  have hmod : ∀ j, 2 ≤ j → G j = G (6 + j % 6) := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hj
      by_cases h8 : j < 8
      · interval_cases j <;> first | rfl | exact (hper _ (by norm_num)).symm
      · obtain ⟨m, rfl⟩ : ∃ m, j = m + 6 := ⟨j - 6, by omega⟩
        rw [hper m (by omega), ih m (by omega) (by omega),
          show (m + 6) % 6 = m % 6 by omega]
  have hG : ∀ j : ℕ, G j = (fun i : ZMod 6 => G (6 + i.val)) (j : ZMod 6)
      + (if j = 0 then G 0 - G 6 else 0) + (if j = 1 then G 1 - G 7 else 0) := by
    intro j
    simp only [ZMod.val_natCast]
    rcases (show j = 0 ∨ j = 1 ∨ 2 ≤ j by omega) with h | h | h
    · subst h; simp
    · subst h; simp
    · rw [if_neg (by omega), if_neg (by omega), add_zero, add_zero]; exact hmod j h
  have e1 : ∑ j ∈ Finset.range (n+1), (n.choose j : R) * G j
      = ∑ j ∈ Finset.range (n+1), (n.choose j : R) * (fun i : ZMod 6 => G (6 + i.val)) (j : ZMod 6)
        + ∑ j ∈ Finset.range (n+1), (n.choose j : R) * (if j = 0 then G 0 - G 6 else 0)
        + ∑ j ∈ Finset.range (n+1), (n.choose j : R) * (if j = 1 then G 1 - G 7 else 0) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    linear_combination (n.choose j : R) * hG j
  have h1 : 1 < n + 1 := by omega
  have e2 := Vg_iter (fun j : ℕ => (fun i : ZMod 6 => G (6 + i.val)) (j : ZMod 6))
    (fun i : ZMod 6 => G (6 + i.val)) (fun _ => rfl) n 0
  unfold Vg at e2
  simp only [add_zero, Nat.cast_zero] at e2
  rw [e1, e2]
  simp [mul_ite, Finset.sum_ite_eq', h1]

lemma iter_per {α : Type*} (f : α → α) (x : α) (h : f^[36] x = f^[18] x) (m : ℕ) (hm : 18 ≤ m) :
    f^[m+18] x = f^[m] x := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 18 := ⟨m - 18, by omega⟩
  have e1 : f^[k + 18 + 18] x = f^[k] (f^[36] x) := by
    rw [← Function.iterate_add_apply]
  rw [e1, h, ← Function.iterate_add_apply]

lemma Qstep {p : ℕ} (w : ZMod 6 → ZMod p) (K K' : ZMod p) (hp : (18 : ZMod p) = 0)
    (h : Tm^[36] w = Tm^[18] w) (m : ℕ) (hm : 18 ≤ m) :
    (Tm^[m+18] w) 0 + K + ((m + 18 : ℕ) : ZMod p) * K' = (Tm^[m] w) 0 + K + (m : ZMod p) * K' := by
  rw [iter_per Tm w h m hm]
  push_cast
  rw [hp, add_zero]

lemma P_gen {R : Type*} (S : ℕ → Prop) (Q c : ℕ → R) (N L : ℕ) (hN : 6 ≤ N) (hL : 0 < L)
    (hS : ∀ m, S (m + L) → S m)
    (hsmall : ∀ n, S n → 6 ≤ n → n < N + L → Q n = c n)
    (hstep : ∀ m, N ≤ m → Q (m + L) = Q m) (hc : ∀ m, c (m + L) = c m) :
    ∀ n, S n → 6 ≤ n → Q n = c n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hS' hn
    by_cases h : n < N + L
    · exact hsmall n hS' hn h
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + L := ⟨n - L, by omega⟩
      have := ih m (by omega) (hS m hS') (by omega)
      rw [hstep m (by omega), this, hc m]
end generic

lemma mod6 (x t : ℤ) (h2 : (x : ZMod 2) = t) (h3 : (x : ZMod 3) = t) : x ≡ t [ZMOD 6] := by
  have d2 : ((2:ℕ):ℤ) ∣ x - t :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp (by push_cast; simp [h2])
  have d3 : ((3:ℕ):ℤ) ∣ x - t :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp (by push_cast; simp [h3])
  have d6 : (6 : ℤ) ∣ x - t := by
    have := IsCoprime.mul_dvd (show IsCoprime (2:ℤ) 3 by norm_num) (by exact_mod_cast d2) (by exact_mod_cast d3)
    simpa using this
  exact Int.modEq_iff_dvd.mpr (dvd_sub_comm.mp d6)

def Gf2 (j : ℕ) : ZMod 2 := ((1 : ZMod 2) - (j : ZMod 2)) ^ (j - 1)
def Gs (s : ZMod 3) (j : ℕ) : ZMod 3 := (s * (-1) ^ j - (j : ZMod 3)) ^ (j - 1)

lemma Gf2_per (j : ℕ) (hj : 2 ≤ j) : Gf2 (j+6) = Gf2 j := by
  unfold Gf2
  refine G_period (fun j : ℕ => (1 : ZMod 2) - (j : ZMod 2)) ?_ (by decide) j hj
  intro j; push_cast
  have : (6 : ZMod 2) = 0 := by decide
  rw [this]; ring

lemma Gs_per (s : ZMod 3) (j : ℕ) (hj : 2 ≤ j) : Gs s (j+6) = Gs s j := by
  unfold Gs
  refine G_period (fun j : ℕ => s * (-1) ^ j - (j : ZMod 3)) ?_ (by decide) j hj
  intro j; push_cast
  have h6 : (6 : ZMod 3) = 0 := by decide
  have h1 : ((-1 : ZMod 3)) ^ 6 = 1 := by decide
  rw [pow_add, h1, h6]; ring

def c2 (n : ℕ) : ZMod 2 := ((targetMod6 n : ℤ) : ZMod 2)
def c3 (n : ℕ) : ZMod 3 := ((targetMod6 n : ℤ) : ZMod 3)

lemma c2_per (m : ℕ) : c2 (m + 6) = c2 m := by
  unfold c2 targetMod6
  rw [show (m + 6) % 6 = m % 6 by omega]
lemma c3_per (m : ℕ) : c3 (m + 18) = c3 m := by
  unfold c3 targetMod6
  rw [show (m + 18) % 6 = m % 6 by omega]

lemma a_mod2 (n : ℕ) (hn : 2 ≤ n) : ((a n : ℤ) : ZMod 2) = Gf2 n := by
  have h3 : (2 : ZMod 2) = 0 := by decide
  unfold a Gf2
  push_cast
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Finset.sum_range_succ', h3]
  rw [zero_pow (by positivity)]
  have : ∀ k ∈ Finset.range m, ((m+1).choose (k+1) : ZMod 2) * 0 ^ ((k+1) * (k+1+1))
      * (0 ^ (k+1) - ((m + 1 - (k+1) : ℕ) : ZMod 2)) ^ (m + 1 - (k+1) - 1) = 0 := by
    intro k _
    rw [zero_pow (by positivity)]; simp
  rw [Finset.sum_eq_zero this]
  simp

lemma P2 : ∀ n, True → 6 ≤ n → Gf2 n = c2 n := by
  exact P_gen (fun _ => True) Gf2 c2 6 6 (by norm_num) (by norm_num) (fun _ _ => trivial)
    (by
      intro n _ h6 hlt
      interval_cases n <;> decide)
    (fun m hm => Gf2_per m (by omega)) c2_per

lemma neg_sq (n : ℕ) : ((-1 : ZMod 3)) ^ (n ^ 2) = (-1) ^ n := by
  rcases Nat.even_or_odd n with he | ho
  · rw [he.neg_one_pow, (Nat.even_pow.mpr ⟨he, by norm_num⟩).neg_one_pow]
  · rw [ho.neg_one_pow, (ho.pow : Odd (n ^ 2)).neg_one_pow]

lemma a_mod3 (n : ℕ) (hn : 1 ≤ n) :
    ((a n : ℤ) : ZMod 3) = (Tm^[n] (fun i : ZMod 6 => Gs ((-1) ^ n) (6 + i.val))) 0
      + ((Gs ((-1) ^ n) 0 - Gs ((-1) ^ n) 6) + (((-1 : ZMod 3)) ^ n - 1))
      + (n : ZMod 3) * (Gs ((-1) ^ n) 1 - Gs ((-1) ^ n) 7) := by
  have h2 : (2 : ZMod 3) = -1 := by decide
  have e1 : ((a n : ℤ) : ZMod 3) = (-1) ^ n
      + ∑ k ∈ Finset.range n, (n.choose k : ZMod 3) * Gs ((-1) ^ n) (n - k) := by
    unfold a
    push_cast
    simp only [h2, neg_sq]
    congr 1
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have hkn : k ≤ n := (Finset.mem_range.mp hk).le
    have hsq : ((-1 : ZMod 3)) ^ (n - k) * (-1) ^ (n - k) = 1 := by
      rw [← pow_add]; exact Even.neg_one_pow ⟨n - k, rfl⟩
    have hk2 : ((-1 : ZMod 3)) ^ k = (-1) ^ n * (-1) ^ (n - k) := by
      have h1 : ((-1 : ZMod 3)) ^ n = (-1) ^ k * (-1) ^ (n - k) := by
        rw [← pow_add, Nat.add_sub_cancel' hkn]
      rw [h1, mul_assoc, hsq, mul_one]
    have hk3 : ((-1 : ZMod 3)) ^ (k * (k + 1)) = 1 := Even.neg_one_pow (Nat.even_mul_succ_self k)
    unfold Gs
    rw [hk3, mul_one, hk2]
  have e2 := refl_sum (Gs ((-1) ^ n)) n
  have e0 : Gs ((-1) ^ n) 0 = 1 := by simp [Gs]
  rw [e0] at e2
  have e3 := sum_G (Gs ((-1) ^ n)) (Gs_per _) n hn
  rw [← e2] at e3
  rw [e1]
  linear_combination e3

lemma P3 (s : ZMod 3) (e : ℕ) (hse : (s = 1 ∧ e = 0) ∨ (s = -1 ∧ e = 1)) :
    ∀ n, n % 2 = e → 6 ≤ n →
      (Tm^[n] (fun i : ZMod 6 => Gs s (6 + i.val))) 0 + ((Gs s 0 - Gs s 6) + (s - 1))
        + (n : ZMod 3) * (Gs s 1 - Gs s 7) = c3 n := by
  have hT : Tm^[36] (fun i : ZMod 6 => Gs s (6 + i.val))
      = Tm^[18] (fun i : ZMod 6 => Gs s (6 + i.val)) := by
    rcases hse with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  exact P_gen (fun n => n % 2 = e)
    (fun n => (Tm^[n] (fun i : ZMod 6 => Gs s (6 + i.val))) 0 + ((Gs s 0 - Gs s 6) + (s - 1))
        + (n : ZMod 3) * (Gs s 1 - Gs s 7)) c3 18 18 (by norm_num) (by norm_num)
    (fun m hm => by omega)
    (by
      intro n hS h6 hlt
      rcases hse with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> interval_cases n <;>
        first | (exfalso; omega) | decide)
    (fun m hm => Qstep _ _ _ (by decide) hT m hm) c3_per

theorem main_aux (n : ℕ) (hn : 6 ≤ n) : a n ≡ targetMod6 n [ZMOD 6] := by
  have h3 : ((a n : ℤ) : ZMod 3) = ((targetMod6 n : ℤ) : ZMod 3) := by
    rw [a_mod3 n (by omega)]
    rcases Nat.even_or_odd n with he | ho
    · have hs : ((-1 : ZMod 3)) ^ n = 1 := he.neg_one_pow
      rw [hs]
      exact P3 1 0 (Or.inl ⟨rfl, rfl⟩) n (Nat.even_iff.mp he) hn
    · have hs : ((-1 : ZMod 3)) ^ n = -1 := ho.neg_one_pow
      rw [hs]
      exact P3 (-1) 1 (Or.inr ⟨rfl, rfl⟩) n (Nat.odd_iff.mp ho) hn
  have h2 : ((a n : ℤ) : ZMod 2) = ((targetMod6 n : ℤ) : ZMod 2) := by
    rw [a_mod2 n (by omega)]; exact P2 n trivial hn
  exact mod6 _ _ h2 h3

end OMA.S_oeis_a386655

theorem OMA.solution : type_of% @OMA.S_oeis_a386655.main := by
  intro n hn
  exact OMA.S_oeis_a386655.main_aux n hn
