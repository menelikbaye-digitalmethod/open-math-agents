import OMAStatements.S_oeis_a272882

/-!
The smallest absent positive half-difference and the smallest one of
the opposite parity determine the discriminator. Splitting pairs by
their last binary digits yields a recursion for these two minima.
-/

namespace CantorRecurrence

set_option maxHeartbeats 3000000 in
theorem nine (F D : ℕ → ℤ)
    (he : ∀ a, 0 < a → F (2 * a) = 3 * F a - 1)
    (ho : ∀ a, 0 < a → F (2 * a + 1) = 3 * F a + 1)
    (hd : ∀ a, 0 < a → D a = if F a % 2 = 1 then F a else
       if F (a+1) = F a + 1 then F (a+1) else F (a+1) - 1)
    (n : ℕ) (hn : 0 < n) :
      (3 * D (8 * n) = 13 * D (4 * n) - 6 * D (4 * n + 1) + 2 * D (4 * n + 2)) ∧
      (2 * D (8 * n + 1) = 3 * D (2 * n) + 7 * D (4 * n) -
        4 * D (4 * n + 1) + 2 * D (4 * n + 2)) ∧
      (3 * D (8 * n + 2) = 10 * D (4 * n) - 6 * D (4 * n + 1) + 5 * D (4 * n + 2)) ∧
      (6 * D (8 * n + 3) = 27 * D (2 * n) + 11 * D (4 * n) -
        18 * D (4 * n + 1) + 16 * D (4 * n + 2)) ∧
      (D (8 * n + 4) = 6 * D (2 * n) - 2 * D (4 * n) +
        2 * D (4 * n + 1) + D (4 * n + 2)) ∧
      (D (8 * n + 5) = 6 * D (2 * n) - 2 * D (4 * n) +
        D (4 * n + 1) + 2 * D (4 * n + 2)) ∧
      (2 * D (8 * n + 6) = 3 * D (2 * n) - D (4 * n) -
        2 * D (4 * n + 1) + 8 * D (4 * n + 2)) ∧
      (D (16 * n + 7) = -3 * D (2 * n) + D (4 * n) +
        7 * D (4 * n + 1) + 2 * D (4 * n + 2)) ∧
      (2 * D (16 * n + 15) = -18 * D n + 27 * D (2 * n) - 15 * D (4 * n) +
        18 * D (4 * n + 1) - 12 * D (4 * n + 2) + 20 * D (4 * n + 3)) := by
  have f2_0 : F (2 * n) = 3 * F n - 1 := by
    rw [show 2 * n = 2 * (n) by omega, he _ (by omega)]
  have f2_1 : F (2 * n + 1) = 3 * F n + 1 := by
    rw [show 2 * n + 1 = 2 * (n) + 1 by omega, ho _ (by omega)]
  have f2_2 : F (2 * n + 2) = 3 * F (n + 1) - 1 := by
    rw [show 2 * n + 2 = 2 * (n + 1) by omega, he _ (by omega)]
  have f4_0 : F (4 * n) = 9 * F n - 4 := by
    rw [show 4 * n = 2 * (2 * n) by omega, he _ (by omega), f2_0]
    ring
  have f4_1 : F (4 * n + 1) = 9 * F n - 2 := by
    rw [show 4 * n + 1 = 2 * (2 * n) + 1 by omega, ho _ (by omega), f2_0]
    ring
  have f4_2 : F (4 * n + 2) = 9 * F n + 2 := by
    rw [show 4 * n + 2 = 2 * (2 * n + 1) by omega, he _ (by omega), f2_1]
    ring
  have f4_3 : F (4 * n + 3) = 9 * F n + 4 := by
    rw [show 4 * n + 3 = 2 * (2 * n + 1) + 1 by omega, ho _ (by omega), f2_1]
    ring
  have f4_4 : F (4 * n + 4) = 9 * F (n + 1) - 4 := by
    rw [show 4 * n + 4 = 2 * (2 * n + 2) by omega, he _ (by omega), f2_2]
    ring
  have f8_0 : F (8 * n) = 27 * F n - 13 := by
    rw [show 8 * n = 2 * (4 * n) by omega, he _ (by omega), f4_0]
    ring
  have f8_1 : F (8 * n + 1) = 27 * F n - 11 := by
    rw [show 8 * n + 1 = 2 * (4 * n) + 1 by omega, ho _ (by omega), f4_0]
    ring
  have f8_2 : F (8 * n + 2) = 27 * F n - 7 := by
    rw [show 8 * n + 2 = 2 * (4 * n + 1) by omega, he _ (by omega), f4_1]
    ring
  have f8_3 : F (8 * n + 3) = 27 * F n - 5 := by
    rw [show 8 * n + 3 = 2 * (4 * n + 1) + 1 by omega, ho _ (by omega), f4_1]
    ring
  have f8_4 : F (8 * n + 4) = 27 * F n + 5 := by
    rw [show 8 * n + 4 = 2 * (4 * n + 2) by omega, he _ (by omega), f4_2]
    ring
  have f8_5 : F (8 * n + 5) = 27 * F n + 7 := by
    rw [show 8 * n + 5 = 2 * (4 * n + 2) + 1 by omega, ho _ (by omega), f4_2]
    ring
  have f8_6 : F (8 * n + 6) = 27 * F n + 11 := by
    rw [show 8 * n + 6 = 2 * (4 * n + 3) by omega, he _ (by omega), f4_3]
    ring
  have f8_7 : F (8 * n + 7) = 27 * F n + 13 := by
    rw [show 8 * n + 7 = 2 * (4 * n + 3) + 1 by omega, ho _ (by omega), f4_3]
    ring
  have f8_8 : F (8 * n + 8) = 27 * F (n + 1) - 13 := by
    rw [show 8 * n + 8 = 2 * (4 * n + 4) by omega, he _ (by omega), f4_4]
    ring
  have f16_7 : F (16 * n + 7) = 81 * F n - 14 := by
    rw [show 16 * n + 7 = 2 * (8 * n + 3) + 1 by omega, ho _ (by omega), f8_3]
    ring
  have f16_8 : F (16 * n + 8) = 81 * F n + 14 := by
    rw [show 16 * n + 8 = 2 * (8 * n + 4) by omega, he _ (by omega), f8_4]
    ring
  have f16_15 : F (16 * n + 15) = 81 * F n + 40 := by
    rw [show 16 * n + 15 = 2 * (8 * n + 7) + 1 by omega, ho _ (by omega), f8_7]
    ring
  have f16_16 : F (16 * n + 16) = 81 * F (n + 1) - 40 := by
    rw [show 16 * n + 16 = 2 * (8 * n + 8) by omega, he _ (by omega), f8_8]
    ring
  have d1_0 := hd (n) (by omega)
  have d2_0 := hd (2 * n) (by omega)
  simp only [f2_0, f2_1] at d2_0
  have d4_0 := hd (4 * n) (by omega)
  simp only [f4_0, f4_1] at d4_0
  have d4_1 := hd (4 * n + 1) (by omega)
  simp only [f4_1, f4_2] at d4_1
  have d4_2 := hd (4 * n + 2) (by omega)
  simp only [f4_2, f4_3] at d4_2
  have d4_3 := hd (4 * n + 3) (by omega)
  simp only [f4_3, f4_4] at d4_3
  have d8_0 := hd (8 * n) (by omega)
  simp only [f8_0, f8_1] at d8_0
  have d8_1 := hd (8 * n + 1) (by omega)
  simp only [f8_1, f8_2] at d8_1
  have d8_2 := hd (8 * n + 2) (by omega)
  simp only [f8_2, f8_3] at d8_2
  have d8_3 := hd (8 * n + 3) (by omega)
  simp only [f8_3, f8_4] at d8_3
  have d8_4 := hd (8 * n + 4) (by omega)
  simp only [f8_4, f8_5] at d8_4
  have d8_5 := hd (8 * n + 5) (by omega)
  simp only [f8_5, f8_6] at d8_5
  have d8_6 := hd (8 * n + 6) (by omega)
  simp only [f8_6, f8_7] at d8_6
  have d16_7 := hd (16 * n + 7) (by omega)
  simp only [f16_7, f16_8] at d16_7
  have d16_15 := hd (16 * n + 15) (by omega)
  simp only [f16_15, f16_16] at d16_15
  simp only [d1_0, d2_0, d4_0, d4_1, d4_2, d4_3, d8_0, d8_1, d8_2, d8_3, d8_4, d8_5, d8_6, d16_7, d16_15]
  clear d1_0 d2_0 d4_0 d4_1 d4_2 d4_3 d8_0 d8_1 d8_2 d8_3 d8_4 d8_5 d8_6 d16_7 d16_15 f2_0 f2_1 f2_2 f4_0 f4_1 f4_2 f4_3 f4_4 f8_0 f8_1 f8_2 f8_3 f8_4 f8_5 f8_6 f8_7 f8_8 f16_7 f16_8 f16_15 f16_16 hd ho he hn D
  by_cases hp : F n % 2 = 1 <;> by_cases hg : F (n+1) = F n + 1
  all_goals
    simp (disch := omega) only [if_pos, if_neg]
    all_goals repeat' apply And.intro
    all_goals omega

end CantorRecurrence

namespace OMA.CantorDiscriminator

open OMA.S_oeis_a272882

private theorem cantor_zero : cantorNumber 0 = 0 := by simp [cantorNumber]

private theorem cantor_step (n b : ℕ) (hb : b < 2) :
    cantorNumber (2*n+b) = 3*cantorNumber n + 2*b := by
  rcases eq_or_ne n 0 with rfl | hn
  · interval_cases b <;> decide
  have hlog : Nat.log 2 (2*n+b) = Nat.log 2 n + 1 := by
    interval_cases b
    · exact Nat.log_two_bit (b := false) hn
    · exact Nat.log_two_bit (b := true) hn
  unfold cantorNumber
  rw [hlog, Finset.sum_range_succ']
  simp only [pow_zero, Nat.div_one, mul_one]
  have hz : (2*n+b) % 2 = b := by omega
  rw [hz, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have hd : (2*n+b)/2^(i+1) = n/2^i := by
    rw [pow_succ', ← Nat.div_div_eq_div_mul]
    congr 1
    omega
  rw [hd, pow_succ]
  ring

private theorem cantor_even (n : ℕ) : 2 ∣ cantorNumber n := by
  unfold cantorNumber
  apply Finset.dvd_sum
  intro i hi
  exact dvd_mul_of_dvd_left (dvd_mul_right 2 _) _

private theorem cantor_mono : StrictMono cantorNumber := by
  intro i j hij
  induction j using Nat.strong_induction_on generalizing i with
  | h j ih =>
    have hjpos : 0 < j := by omega
    have hjhalf : j / 2 < j := by omega
    have hi : cantorNumber i = 3*cantorNumber (i/2) + 2*(i%2) := by
      conv_lhs => rw [show i = 2*(i/2)+i%2 by omega]
      exact cantor_step _ _ (by omega)
    have hj : cantorNumber j = 3*cantorNumber (j/2) + 2*(j%2) := by
      conv_lhs => rw [show j = 2*(j/2)+j%2 by omega]
      exact cantor_step _ _ (by omega)
    rcases lt_or_eq_of_le (show i/2 ≤ j/2 by omega) with h | h
    · have := ih (j/2) hjhalf h
      omega
    · rw [h] at hi
      omega

private def Occurs (n : ℕ) (d : ℤ) : Prop :=
  ∃ i j : ℕ, i < n ∧ j < n ∧ (cantorNumber i : ℤ) - cantorNumber j = 2*d

private theorem cantor_split (i : ℕ) :
    (cantorNumber i : ℤ) = 3*(cantorNumber (i/2) : ℤ) + 2*(i%2 : ℕ) := by
  have h : cantorNumber i = 3*cantorNumber (i/2) + 2*(i%2) := by
    conv_lhs => rw [show i = 2*(i/2)+i%2 by omega]
    exact cantor_step _ _ (by omega)
  exact_mod_cast h

private theorem cantor_step_int (i b : ℕ) (hb : b < 2) :
    (cantorNumber (2*i+b) : ℤ) = 3*(cantorNumber i : ℤ) + 2*(b : ℤ) := by
  exact_mod_cast cantor_step i b hb

private theorem occurs_triple (n : ℕ) (d : ℤ) (r : ℤ)
    (hr₁ : -1 ≤ r) (hr₂ : r ≤ 1) :
    Occurs n (3*d+r) → ∃ i j : ℕ,
      i < (n+1)/2 ∧ j < (n+1)/2 ∧
      (cantorNumber i : ℤ) - cantorNumber j = 2*d ∧
      (r = 1 → i < n/2) ∧ (r = -1 → j < n/2) := by
  rintro ⟨i,j,hi,hj,h⟩
  have hci := cantor_split i
  have hcj := cantor_split j
  refine ⟨i/2,j/2,by omega,by omega,by omega,?_,?_⟩
  · intro h'
    omega
  · intro h'
    omega

private theorem occurs_zero_iff (n : ℕ) (d : ℤ) :
    Occurs n (3*d) ↔ Occurs ((n+1)/2) d := by
  constructor
  · intro h
    obtain ⟨i,j,hi,hj,hij,-,-⟩ := occurs_triple n d 0 (by norm_num) (by norm_num)
      (by simpa using h)
    exact ⟨i,j,hi,hj,hij⟩
  · rintro ⟨i,j,hi,hj,h⟩
    refine ⟨2*i+0,2*j+0,by omega,by omega,?_⟩
    rw [cantor_step_int i 0 (by decide), cantor_step_int j 0 (by decide)]
    omega

private theorem cantor_order_of_diff (i j : ℕ) (d : ℤ)
    (hd : 0 ≤ d) (h : (cantorNumber i : ℤ) - cantorNumber j = 2*d) : j ≤ i := by
  by_contra! hji
  have h' := cantor_mono hji
  omega

private theorem occurs_plus_iff (n : ℕ) (d : ℤ) (hd : 0 ≤ d) :
    Occurs n (3*d+1) ↔ Occurs (n/2) d := by
  constructor
  · intro h
    obtain ⟨i,j,hi,hj,hij,h1,-⟩ := occurs_triple n d 1 (by norm_num) (by norm_num) h
    exact ⟨i,j,h1 rfl,(cantor_order_of_diff i j d hd hij).trans_lt (h1 rfl),hij⟩
  · rintro ⟨i,j,hi,hj,h⟩
    refine ⟨2*i+1,2*j+0,by omega,by omega,?_⟩
    rw [cantor_step_int i 1 (by decide), cantor_step_int j 0 (by decide)]
    omega

private theorem occurs_minus_iff (n : ℕ) (d : ℤ) (hd : 0 < d) :
    Occurs n (3*d-1) ↔ Occurs ((n+1)/2) d := by
  constructor
  · intro h
    obtain ⟨i,j,hi,hj,hij,-,-⟩ := occurs_triple n d (-1) (by norm_num) (by norm_num)
      (by simpa [sub_eq_add_neg] using h)
    exact ⟨i,j,hi,hj,hij⟩
  · rintro ⟨i,j,hi,hj,h⟩
    have hne : j ≠ i := by
      intro he
      rw [he] at h
      omega
    have hlt := lt_of_le_of_ne (cantor_order_of_diff i j d hd.le h) hne
    refine ⟨2*i+0,2*j+1,by omega,by omega,?_⟩
    rw [cantor_step_int i 0 (by decide), cantor_step_int j 1 (by decide)]
    omega

private def F (n : ℕ) : ℤ :=
  if h : n < 2 then (n : ℤ) else
    3 * F (n/2) + (if n%2=0 then -1 else 1)
termination_by n
decreasing_by omega

private theorem Fzero : F 0 = 0 := by rw [F]; decide

private theorem Fone : F 1 = 1 := by rw [F]; decide

private theorem Feven (n : ℕ) (hn : 0 < n) : F (2*n) = 3*F n-1 := by
  rw [F]
  have h : ¬ 2*n < 2 := by omega
  simp [h, show (2*n)/2=n by omega, show (2*n)%2=0 by omega, sub_eq_add_neg]

private theorem Fodd (n : ℕ) (hn : 0 < n) : F (2*n+1) = 3*F n+1 := by
  rw [F]
  have h : ¬ 2*n+1 < 2 := by omega
  simp [h, show (2*n+1)/2=n by omega, show (2*n+1)%2=1 by omega]

private theorem Fgap (n : ℕ) :
    F (n+1)-F n = 1 ∨ (2 ≤ F (n+1)-F n ∧ (F (n+1)-F n)%2=0) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 2
    · interval_cases n
      · simp [Fzero,Fone]
      · have hv := Feven 1 (by decide)
        rw [Fone] at hv
        norm_num [Fone,hv]
    have hh : 0 < n/2 := by omega
    rcases (show n = 2*(n/2) ∨ n = 2*(n/2)+1 by omega) with h | h
    · have h1 : n+1=2*(n/2)+1 := by omega
      have ht : F (n+1)-F n=2 := calc
        F (n+1) - F n = F (2*(n/2)+1)-F (2*(n/2)) := by rw [← h1, ← h]
        _ = 2 := by rw [Feven _ hh,Fodd _ hh]; omega
      simp [ht]
    · have h1 : n+1=2*(n/2+1) := by omega
      have ht : F (n+1) - F n = 3*(F (n/2+1)-F (n/2))-2 := by
        calc
          F (n+1) - F n = F (2*(n/2+1))-F (2*(n/2)+1) := by rw [← h1, ← h]
          _ = _ := by rw [Feven _ (by omega),Fodd _ hh]; ring
      rw [ht]
      rcases ih (n/2) (by omega) with h' | ⟨h', hp⟩ <;> omega

private theorem Fmono : StrictMono F :=
  strictMono_nat_of_lt_succ (fun n => by rcases Fgap n with h|⟨h,_⟩ <;> omega)

private theorem Fpos (n : ℕ) (hn : n > 0) : 0 < F n := by
  have := Fmono hn
  rwa [Fzero] at this

private def G (n : ℕ) : ℤ :=
  if F (n+1)-F n = 1 then F (n+1) else F (n+1)-1

private theorem Geven (n : ℕ) (hn : n > 0) : G (2*n) = F (2*n)+1 := by
  have hgap : F (2*n+1)-F (2*n) = 2 := by rw [Fodd _ hn, Feven _ hn]; omega
  simp [G,hgap]
  omega

private theorem Godd (n : ℕ) (hn : n > 0) :
    G (2*n+1) = if F (n+1)-F n = 1 then 3*F (n+1)-1 else 3*G n+1 := by
  have hs : 2*n+1+1=2*(n+1) := by omega
  have ht : F (2*n+1+1)-F (2*n+1)=3*(F (n+1)-F n)-2 := by
    rw [hs, Feven _ (by omega), Fodd _ hn]
    ring
  by_cases h : F (n+1)-F n=1
  · have h' : F (2*n+1+1)-F (2*n+1)=1 := by omega
    rw [G,if_pos h',hs,Feven (n+1) (by omega),if_pos h]
  · have h' : F (2*n+1+1)-F (2*n+1)≠1 := by omega
    rw [G,if_neg h',hs,Feven (n+1) (by omega),if_neg h,G,if_neg h]
    omega

private theorem Gspec (n : ℕ) : F n < G n ∧ G n ≤ F (n+1) ∧ G n % 2 ≠ F n % 2 := by
  unfold G
  rcases Fgap n with h | ⟨h,hp⟩
  · simp only [h,if_true]
    omega
  · have hn : F (n+1)-F n ≠ 1 := by omega
    simp only [hn,if_false]
    omega

private theorem occurs_at_zero (n : ℕ) (hn : n > 0) : Occurs n 0 :=
  ⟨0,0,hn,hn,by simp⟩

private def Minima (n : ℕ) : Prop :=
  ¬ Occurs n (F n) ∧ ¬ Occurs n (G n) ∧
  ∀ d : ℤ, 0 < d → ¬ Occurs n d →
    F n ≤ d ∧ (d%2 ≠ F n%2 → G n ≤ d)

private theorem notOccurs_split (n : ℕ) (d : ℤ) (hd : 0 < d) (h : ¬ Occurs n d) :
    (∃ q : ℤ, 0 < q ∧ d=3*q-1 ∧ ¬ Occurs ((n+1)/2) q) ∨
    (∃ q : ℤ, 0 < q ∧ d=3*q ∧ ¬ Occurs ((n+1)/2) q) ∨
    (∃ q : ℤ, 0 ≤ q ∧ d=3*q+1 ∧ ¬ Occurs (n/2) q) := by
  rcases (show d % 3 = 0 ∨ d % 3 = 1 ∨ d % 3 = 2 by omega) with hr | hr | hr
  · right; left
    have he : d=3*(d/3) := by omega
    exact ⟨d/3,by omega,he,fun h' => h (he ▸ (occurs_zero_iff _ _).mpr h')⟩
  · right; right
    have he : d=3*(d/3)+1 := by omega
    exact ⟨d/3,by omega,he,fun h' => h (he ▸ (occurs_plus_iff _ _ (by omega)).mpr h')⟩
  · left
    have he : d=3*(d/3+1)-1 := by omega
    exact ⟨d/3+1,by omega,he,fun h' => h (he ▸ (occurs_minus_iff _ _ (by omega)).mpr h')⟩

private theorem minima_even (n : ℕ) (hn : n > 0) (hmin : Minima n) : Minima (2*n) := by
  have hf := Fpos n hn
  have he : (2*n+1)/2=n := by omega
  have hd : (2*n)/2=n := by omega
  have hg : G (2*n)=3*F n := by rw [Geven _ hn, Feven _ hn]; omega
  refine ⟨?_,?_,?_⟩
  · rw [Feven _ hn,occurs_minus_iff _ _ hf,he]
    exact hmin.1
  · rw [hg,occurs_zero_iff,he]
    exact hmin.1
  · intro d hd' hmiss
    rw [Feven _ hn,hg]
    have hsplit := notOccurs_split (2*n) d hd' hmiss
    rw [he,hd] at hsplit
    rcases hsplit with ⟨q,hq,rfl,habs⟩ | ⟨q,hq,rfl,habs⟩ | ⟨q,hq,rfl,habs⟩
    · have hle := (hmin.2.2 q hq habs).1
      omega
    · have hle := (hmin.2.2 q hq habs).1
      omega
    · have hq' : 0 < q := by
        by_contra! h'
        interval_cases q
        exact habs (occurs_at_zero _ hn)
      have hle := (hmin.2.2 q hq' habs).1
      omega

private theorem minima_odd (n : ℕ) (hn : n > 0) (hmin : Minima n)
    (hnext : Minima (n+1)) : Minima (2*n+1) := by
  have hf := Fpos n hn
  have hh := Fpos (n+1) (by omega)
  have hF := Fmono (show n<n+1 by omega)
  obtain ⟨hG, hGle, hGpar⟩ := Gspec n
  have he : (2*n+1+1)/2=n+1 := by omega
  have hd : (2*n+1)/2=n := by omega
  refine ⟨?_,?_,?_⟩
  · rw [Fodd _ hn,occurs_plus_iff _ _ hf.le,hd]
    exact hmin.1
  · rw [Godd _ hn]
    split
    · rw [occurs_minus_iff _ _ hh,he]
      exact hnext.1
    · rw [occurs_plus_iff _ _ (by omega),hd]
      exact hmin.2.1
  · intro d hd' hmiss
    rw [Fodd _ hn,Godd _ hn]
    have hsplit := notOccurs_split (2*n+1) d hd' hmiss
    rw [he,hd] at hsplit
    rcases hsplit with ⟨q,hq,rfl,habs⟩ | ⟨q,hq,rfl,habs⟩ | ⟨q,hq,rfl,habs⟩
    · have hle := (hnext.2.2 q hq habs).1
      unfold G
      split <;> omega
    · have hle := (hnext.2.2 q hq habs).1
      unfold G
      split <;> omega
    · have hq' : 0 < q := by
        by_contra! h'
        interval_cases q
        exact habs (occurs_at_zero _ hn)
      obtain ⟨hle,hop⟩ := hmin.2.2 q hq' habs
      refine ⟨by omega,fun hpar => ?_⟩
      have hleG := hop (by omega)
      split
      · unfold G at hleG
        split at hleG <;> omega
      · omega

private theorem minima (n : ℕ) (hn : n > 0) : Minima n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases eq_or_lt_of_le (show 1 ≤ n by omega) with rfl | hn'
    · have habs (d : ℤ) (h : 0 < d) : ¬ Occurs 1 d := by
        rintro ⟨i,j,hi,hj,hd⟩
        interval_cases i
        interval_cases j
        omega
      have h1 : F 2=2 := by
        have h := Feven 1 (by decide)
        rw [Fone] at h
        exact h
      have hG1 : G 1=2 := by norm_num [G,Fone,h1]
      refine ⟨Fone ▸ habs 1 (by norm_num),hG1 ▸ habs 2 (by norm_num),?_⟩
      intro d hd _
      rw [Fone,hG1]
      norm_num
      omega
    have hhalf : 0 < n/2 := by omega
    have hi : n/2<n := by omega
    rcases (show n = 2*(n/2) ∨ n = 2*(n/2)+1 by omega) with h | h
    · exact h ▸ minima_even _ hhalf (ih _ hi hhalf)
    · exact h ▸ minima_odd _ hhalf (ih _ hi hhalf) (ih _ (by omega) (by omega))

private theorem G_le_double (n : ℕ) (hn : n > 0) : G n ≤ 2*F n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h1 : n = 1
    · subst n
      have h2 : F 2 = 2 := by rw [show 2=2*1 by decide,Feven _ (by decide),Fone]; decide
      norm_num [G,Fone,h2]
    have hhalf : 0 < n/2 := by omega
    let m := n/2
    have hm : 0 < m := hhalf
    have hF := Fpos m hm
    rcases (show n=2*m ∨ n=2*m+1 by dsimp [m]; omega) with h | h
    · have hh : G (2*m) ≤ 2*F (2*m) := by rw [Geven _ hm,Feven _ hm]; omega
      exact h ▸ hh
    · have hih := ih m (by dsimp [m]; omega) hm
      have hh : G (2*m+1) ≤ 2*F (2*m+1) := by
        rw [Godd _ hm,Fodd _ hm]
        split <;> omega
      exact h ▸ hh

private theorem cantor_lt_quad (n : ℕ) (hn : n > 0) :
    (cantorNumber n : ℤ)+2 ≤ 4*F n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h1 : n=1
    · subst n
      rw [Fone]
      decide
    let m := n/2
    have hm : 0 < m := by dsimp [m]; omega
    have hih := ih m (by dsimp [m]; omega) hm
    rcases (show n=2*m ∨ n=2*m+1 by dsimp [m]; omega) with h | h
    · have hh : (cantorNumber (2*m) : ℤ)+2 ≤ 4*F (2*m) := by
        rw [show (cantorNumber (2*m) : ℤ)=(cantorNumber (2*m+0) : ℤ) by simp,
          cantor_step_int m 0 (by decide),Feven _ hm]
        omega
      exact h ▸ hh
    · have hh : (cantorNumber (2*m+1) : ℤ)+2 ≤ 4*F (2*m+1) := by
        rw [cantor_step_int m 1 (by decide),Fodd _ hm]
        omega
      exact h ▸ hh

private theorem collision_iff (n m : ℕ) :
    ¬ Function.Injective (fun i : Fin n => cantorNumber i % m) ↔
    ∃ d : ℤ, 0 < d ∧ Occurs n d ∧ (m : ℤ) ∣ 2*d := by
  classical
  constructor
  · intro h
    simp only [Function.Injective, not_forall] at h
    obtain ⟨i,j,heq,hne⟩ := h
    have hval : i.val ≠ j.val := fun h' => hne (Fin.ext h')
    have key (i j : Fin n) (hij : i.val < j.val)
        (heq : cantorNumber i % m = cantorNumber j % m) :
        ∃ d : ℤ, 0 < d ∧ Occurs n d ∧ (m : ℤ) ∣ 2*d := by
      have ha := cantor_mono hij
      obtain ⟨a,ha'⟩ := cantor_even i
      obtain ⟨b,hb'⟩ := cantor_even j
      have hdiff : (cantorNumber j : ℤ)-cantorNumber i=2*((b:ℤ)-a) := by omega
      refine ⟨(b:ℤ)-a,by omega,⟨j,i,j.isLt,i.isLt,hdiff⟩,?_⟩
      rw [← hdiff]
      exact Nat.modEq_iff_dvd.mp heq
    rcases lt_or_gt_of_ne hval with h' | h'
    · exact key _ _ h' heq
    · exact key _ _ h' heq.symm
  · rintro ⟨d,hd,⟨i,j,hi,hj,h⟩,hdiv⟩ hinj
    have heq := Nat.modEq_iff_dvd.mpr (h ▸ hdiv)
    have hh : j = i := congrArg Fin.val (hinj (a₁ := ⟨j,hj⟩) (a₂ := ⟨i,hi⟩) heq)
    subst j
    omega

private theorem dvd_of_odd_dvd_twice (m d : ℤ) (hodd : m%2=1) (hd : m ∣ 2*d) :
    m ∣ d := by
  have hm : 2*(m/2)+1=m := by omega
  have hh : d=m*d-(2*d)*(m/2) := by
    linear_combination d*hm
  rw [hh]
  exact dvd_sub (dvd_mul_right m d) (dvd_mul_of_dvd_left hd _)

private theorem discriminator_formula (n : ℕ) (hn : n > 0) :
    discriminator n = if F n % 2 = 1 then F n else G n := by
  classical
  let t := if F n % 2 = 1 then F n else G n
  have hf := Fpos n hn
  have hmin := minima n hn
  obtain ⟨hG, hGle, hGpar⟩ := Gspec n
  have hG2 := G_le_double n hn
  have htF : F n ≤ t := by dsimp [t]; split <;> omega
  have htF2 : t ≤ 2*F n := by dsimp [t]; split <;> omega
  have hodd : t%2=1 := by dsimp [t]; split <;> omega
  have ht : 0 < t := by omega
  have htn : (t.toNat : ℤ) = t := Int.toNat_of_nonneg ht.le
  have habs : ¬ Occurs n t := by dsimp [t]; split; exact hmin.1; exact hmin.2.1
  let S := {m : ℕ | 0 < m ∧ Function.Injective (fun i : Fin n => cantorNumber i % m)}
  have htmem : t.toNat ∈ S := by
    refine ⟨by omega,?_⟩
    by_contra hcoll
    obtain ⟨d,hd,hOcc,hdiv⟩ := (collision_iff n t.toNat).mp hcoll
    rw [htn] at hdiv
    obtain ⟨i,j,hi,hj,h⟩ := hOcc
    have hbound := cantor_lt_quad n hn
    have hiC := cantor_mono hi
    have hdcap : d < 2*t := by omega
    obtain ⟨k,hk⟩ := dvd_of_odd_dvd_twice _ _ hodd hdiv
    have hk1 : 1 ≤ k := by
      by_contra! hh
      have hmul := mul_nonpos_of_nonneg_of_nonpos ht.le (show k ≤ 0 by omega)
      omega
    have hk2 : k < 2 := by
      by_contra! hh
      have hmul := mul_le_mul_of_nonneg_left hh ht.le
      rw [hk] at hdcap
      omega
    have hdt : d=t := by
      have hke : k=1 := by omega
      simp [hk,hke]
    exact habs (hdt ▸ ⟨i,j,hi,hj,h⟩)
  have hleast (q : ℕ) (hq : q ∈ S) : t.toNat ≤ q := by
    by_contra! hq'
    have hpos : (0:ℤ) < (q:ℤ) := by exact_mod_cast hq.1
    have hqt : (q:ℤ) < t := by omega
    apply ((collision_iff n q).mpr ?_) hq.2
    by_cases hqpar : (q:ℤ)%2=1
    · refine ⟨q,hpos,?_,⟨2,by ring⟩⟩
      by_contra habs'
      obtain ⟨hl,hpar⟩ := hmin.2.2 q hpos habs'
      dsimp [t] at hqt
      split at hqt <;> (try have h' := hpar (by omega)) <;> omega
    · let d := (q:ℤ)/2
      have hd : 0 < d := by dsimp [d]; omega
      have hqd : (q:ℤ)=2*d := by dsimp [d]; omega
      refine ⟨d,hd,?_,hqd ▸ dvd_rfl⟩
      by_contra habs'
      have hl := (hmin.2.2 d hd habs').1
      omega
  have hval : sInf S = t.toNat :=
    le_antisymm (Nat.sInf_le htmem) (hleast _ (Nat.sInf_mem ⟨_,htmem⟩))
  change ((sInf S : ℕ) : ℤ) = t
  rw [hval,htn]


theorem recurrences : type_of% @OMA.S_oeis_a272882.main := by
  intro n hn
  have h (a : ℕ) (ha : 0 < a) : discriminator a =
      if F a % 2 = 1 then F a else
        if F (a+1) = F a + 1 then F (a+1) else F (a+1)-1 := by
    rw [discriminator_formula a ha]
    simp only [G, show F (a+1)-F a=1 ↔ F (a+1)=F a+1 by omega]
  exact CantorRecurrence.nine F discriminator Feven Fodd h n hn

end OMA.CantorDiscriminator

theorem OMA.solution : type_of% @OMA.S_oeis_a272882.main :=
  OMA.CantorDiscriminator.recurrences
