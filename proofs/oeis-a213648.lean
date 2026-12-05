import OMAStatements.S_oeis_a213648
import Mathlib

/-! Proof of DuPre conjecture a(n) = A001177(n) - 1 for A213648 (Euclid-reversal of the continued fraction plus Cassini). -/

namespace OMA.P213648
open OMA.S_oeis_a213648

structure M2 where
  p : ℕ
  p' : ℕ
  q : ℕ
  q' : ℕ

def mat : List ℕ → M2
  | [] => ⟨1, 0, 0, 1⟩
  | t :: l => ⟨t * (mat l).p + (mat l).q, t * (mat l).p' + (mat l).q', (mat l).p, (mat l).p'⟩

theorem cfList_succ (a b : ℕ) (hb : b ≠ 0) : cfList a b = (a / b) :: cfList b (a % b) := by
  rw [cfList]; simp [hb]

theorem cfList_zero (a : ℕ) : cfList a 0 = [] := by
  rw [cfList]; simp

theorem mat_cf : ∀ b a : ℕ, 0 < b → Nat.Coprime a b → (mat (cfList a b)).p = a ∧ (mat (cfList a b)).q = b := by
  intro b
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    intro a hb hc
    rw [cfList_succ a b hb.ne']
    by_cases hr : a % b = 0
    · have hdv : b ∣ a := Nat.dvd_of_mod_eq_zero hr
      have hb1 : b = 1 := Nat.Coprime.eq_one_of_dvd hc.symm hdv
      subst hb1
      simp [hr, cfList_zero, mat]
    · have hr' : 0 < a % b := Nat.pos_of_ne_zero hr
      have hc' : Nat.Coprime b (a % b) := by
        rw [Nat.Coprime, Nat.gcd_comm, ← Nat.gcd_rec]; exact hc.symm
      obtain ⟨h1, h2⟩ := ih (a % b) (Nat.mod_lt _ hb) b hr' hc'
      simp only [mat, h1, h2, and_true]
      rw [mul_comm]; exact Nat.div_add_mod a b

theorem mat_concat (t : ℕ) : ∀ l : List ℕ, mat (l ++ [t]) =
    ⟨t * (mat l).p + (mat l).p', (mat l).p, t * (mat l).q + (mat l).q', (mat l).q⟩
  | [] => by simp [mat]
  | s :: l => by
    have ih := mat_concat t l
    simp only [List.cons_append, mat, ih, M2.mk.injEq, and_true]
    ring

theorem mat_det : ∀ l : List ℕ, ((mat l).p * (mat l).q' : ℤ) - (mat l).p' * (mat l).q = 1 ∨
    ((mat l).p * (mat l).q' : ℤ) - (mat l).p' * (mat l).q = -1
  | [] => by simp [mat]
  | s :: l => by
    have ih := mat_det l
    simp only [mat]; push_cast
    rcases ih with h | h
    · right; linear_combination -h
    · left; linear_combination -h

theorem mat_inv : ∀ l : List ℕ, (∀ t ∈ l, 1 ≤ t) → (mat l).p' ≤ (mat l).p ∧
    (mat l).p' + (mat l).q' ≤ (mat l).p + (mat l).q ∧ 1 ≤ (mat l).p
  | [] => by simp [mat]
  | s :: l => by
    intro h
    obtain ⟨h1, h2, h3⟩ := mat_inv l (fun t ht => h t (List.mem_cons_of_mem _ ht))
    have hs : 1 ≤ s := h s List.mem_cons_self
    simp only [mat]
    refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

theorem cf_pos : ∀ b a : ℕ, 0 < b → b ≤ a → ∀ t ∈ cfList a b, 1 ≤ t := by
  intro b
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    intro a hb hba t ht
    rw [cfList_succ a b hb.ne'] at ht
    rcases List.mem_cons.1 ht with h | h
    · subst h; exact (Nat.one_le_div_iff hb).2 hba
    · by_cases hr : a % b = 0
      · rw [hr, cfList_zero] at h; simp at h
      · exact ih (a % b) (Nat.mod_lt _ hb) b (Nat.pos_of_ne_zero hr) (Nat.mod_lt _ hb).le t h

theorem cf_last : ∀ b a : ℕ, 0 < b → b < a → ∀ t ∈ (cfList a b).getLast?, 2 ≤ t := by
  intro b
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    intro a hb hba t ht
    rw [cfList_succ a b hb.ne'] at ht
    by_cases hr : a % b = 0
    · rw [hr, cfList_zero] at ht
      simp at ht; subst ht
      obtain ⟨k, rfl⟩ := Nat.dvd_of_mod_eq_zero hr
      rw [Nat.mul_div_cancel_left _ hb]
      by_contra hk; push Not at hk
      interval_cases k <;> simp_all
    · have hne : cfList b (a % b) ≠ [] := by
        rw [cfList_succ b _ hr]; simp
      rw [List.getLast?_cons, List.getLast?_eq_some_getLast hne] at ht
      simp at ht
      apply ih (a % b) (Nat.mod_lt _ hb) b (Nat.pos_of_ne_zero hr) (Nat.mod_lt _ hb)
      rw [List.getLast?_eq_some_getLast hne]; simp [ht]

end OMA.P213648

namespace OMA.P213648
open OMA.S_oeis_a213648

theorem cf_main (A B : ℕ) (hc : Nat.Coprime A B) (hB : 2 ≤ B) (hAB : 2 * B ≤ A) :
    ∃ x : ℕ, 0 < x ∧ x < A ∧ ((A : ℤ) ∣ (x : ℤ) * B - 1 ∨ (A : ℤ) ∣ (x : ℤ) * B + 1) ∧
      (cfList A B).head? = some (A / B) ∧ (cfList A B).getLast? = some (A / x) ∧ 2 ≤ A / x := by
  have hB0 : B ≠ 0 := by omega
  have hc1 : cfList A B = (A / B) :: cfList B (A % B) := cfList_succ A B hB0
  have hr : A % B ≠ 0 := by
    intro h
    have := Nat.Coprime.eq_one_of_dvd hc.symm (Nat.dvd_of_mod_eq_zero h)
    omega
  have hd : cfList B (A % B) ≠ [] := by rw [cfList_succ B _ hr]; simp
  have hne : cfList A B ≠ [] := by rw [hc1]; simp
  set c := cfList A B with hcdef
  set l := c.dropLast with hl
  set t := c.getLast hne with ht
  have hct : c = l ++ [t] := (List.dropLast_append_getLast hne).symm
  have hl1 : l = (A / B) :: (cfList B (A % B)).dropLast := by
    rw [hl, hc1, List.dropLast_cons_of_ne_nil hd]
  set l1 := (cfList B (A % B)).dropLast
  have hmc := mat_cf B A (by omega) hc
  rw [← hcdef, hct, mat_concat] at hmc
  simp only at hmc
  obtain ⟨hA, hBq⟩ := hmc
  have hdet := mat_det c
  rw [hct, mat_concat] at hdet
  simp only at hdet
  have hpos : ∀ s ∈ c, 1 ≤ s := cf_pos B A (by omega) (by omega)
  have hinv := mat_inv l (fun s hs => hpos s (List.mem_of_mem_dropLast hs))
  have hinv1 := mat_inv l1 (fun s hs => hpos s (by
    rw [hc1]; exact List.mem_cons_of_mem _ (List.mem_of_mem_dropLast hs)))
  have hP2 : 2 ≤ (mat l).p := by
    have h2 : 2 ≤ A / B := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
    rw [hl1]; simp only [mat]; nlinarith [hinv1.2.2]
  set P := (mat l).p
  set P' := (mat l).p'
  set Q := (mat l).q
  set Q' := (mat l).q'
  have hPP : P' < P := by
    rcases Nat.lt_or_ge P' P with h | h
    · exact h
    · exfalso
      have he : P' = P := le_antisymm hinv.1 h
      rw [he] at hA
      have hdv : (P : ℤ) ∣ 1 := by
        rw [he] at hdet; push_cast at hdet
        rcases hdet with h1 | h1
        · exact ⟨Q - Q', by linear_combination -h1⟩
        · exact ⟨Q' - Q, by linear_combination h1⟩
      have := Int.eq_one_of_dvd_one (by positivity) hdv
      omega
  have hlast : (cfList A B).getLast? = some t := by
    rw [← hcdef, hct]; simp
  have ht2 : 2 ≤ t := cf_last B A (by omega) (by omega) t (by rw [hlast]; rfl)
  have hdivt : A / P = t := by
    apply Nat.div_eq_of_lt_le
    · rw [← hA]; nlinarith
    · rw [← hA]; nlinarith
  refine ⟨P, by omega, by rw [← hA]; nlinarith, ?_, by rw [hc1]; rfl, by rw [hdivt]; exact hlast,
    by rw [hdivt]; exact ht2⟩
  rw [hA, hBq] at hdet
  rcases hdet with h1 | h1
  · right; exact ⟨Q, by linear_combination -h1⟩
  · left; exact ⟨Q, by linear_combination -h1⟩

end OMA.P213648

namespace OMA.P213648
open OMA.S_oeis_a213648

theorem cfValue_cons (a : ℕ) (l : List ℕ) (hl : l ≠ []) : cfValue (a :: l) = a + 1 / cfValue l := by
  cases l with
  | nil => exact absurd rfl hl
  | cons b l => rfl

theorem val_ones (n : ℕ) (hn : 1 ≤ n) : ∀ k : ℕ, cfValue (List.replicate (k + 1) 1 ++ [n]) =
    ((n * Nat.fib (k + 2) + Nat.fib (k + 1) : ℕ) : ℚ) / ((n * Nat.fib (k + 1) + Nat.fib k : ℕ) : ℚ)
  | 0 => by
    simp [cfValue]
    have : (n : ℚ) ≠ 0 := by positivity
    field_simp
  | k + 1 => by
    rw [List.replicate_succ, List.cons_append, cfValue_cons _ _ (by simp), val_ones n hn k]
    have h1 : (0 : ℚ) < ((n * Nat.fib (k + 2) + Nat.fib (k + 1) : ℕ) : ℚ) := by
      have : 0 < Nat.fib (k + 2) := Nat.fib_pos.2 (by omega)
      positivity
    have h2 : (0 : ℚ) < ((n * Nat.fib (k + 1) + Nat.fib k : ℕ) : ℚ) := by
      have : 0 < Nat.fib (k + 1) := Nat.fib_pos.2 (by omega)
      positivity
    rw [Nat.fib_add_two (n := k + 1), Nat.fib_add_two (n := k)] at *
    field_simp
    push_cast
    ring

theorem cassini : ∀ j : ℕ, (Nat.fib j : ℤ) * Nat.fib (j + 2) - (Nat.fib (j + 1) : ℤ) ^ 2 = (-1) ^ (j + 1)
  | 0 => by simp
  | j + 1 => by
    have ih := cassini j
    rw [Nat.fib_add_two (n := j + 1), Nat.fib_add_two (n := j)] at *
    push_cast at *
    have h : (-1 : ℤ) ^ (j + 1 + 1) = -(-1) ^ (j + 1) := by ring
    rw [h, ← ih]; ring

theorem value_eq (n j : ℕ) (hn : 1 ≤ n) :
    (n : ℚ) * cfValue ([n] ++ List.replicate (j + 1) 1 ++ [n]) =
      ((n * (n * (n * Nat.fib (j + 2) + Nat.fib (j + 1)) + (n * Nat.fib (j + 1) + Nat.fib j)) : ℕ) : ℚ) /
      ((n * Nat.fib (j + 2) + Nat.fib (j + 1) : ℕ) : ℚ) := by
  rw [List.singleton_append, List.cons_append, cfValue_cons _ _ (by simp), val_ones n hn j]
  have h1 : (0 : ℚ) < ((n * Nat.fib (j + 2) + Nat.fib (j + 1) : ℕ) : ℚ) := by
    have : 0 < Nat.fib (j + 2) := Nat.fib_pos.2 (by omega)
    positivity
  have h2 : (0 : ℚ) < ((n * Nat.fib (j + 1) + Nat.fib j : ℕ) : ℚ) := by
    have : 0 < Nat.fib (j + 1) := Nat.fib_pos.2 (by omega)
    positivity
  field_simp
  push_cast
  ring

end OMA.P213648

namespace OMA.P213648
open OMA.S_oeis_a213648

theorem cond_iff_aux (n j P Q A B g : ℕ)
    (hval : (n : ℚ) * cfValue ([n] ++ List.replicate (j + 1) 1 ++ [n]) = ((n * P : ℕ) : ℚ) / ((Q : ℕ) : ℚ))
    (hA : A * g = n * P) (hB : B * g = Q) (hg : 1 ≤ g) (hB0 : 0 < B) (hcop : Nat.Coprime A B) :
    S_oeis_a213648.cond n (j + 1) ↔ (cfList A B).head? = (cfList A B).getLast? := by
  have hx : (n : ℚ) * cfValue ([n] ++ List.replicate (j + 1) 1 ++ [n]) = ((A : ℤ) : ℚ) / ((B : ℤ) : ℚ) := by
    rw [hval, ← hA, ← hB]
    have : (g : ℚ) ≠ 0 := by have : (0 : ℚ) < g := by exact_mod_cast hg
                             exact this.ne'
    have : (B : ℚ) ≠ 0 := by have : (0 : ℚ) < B := by exact_mod_cast hB0
                             exact this.ne'
    push_cast
    field_simp
  have hc' : Nat.Coprime (A : ℤ).natAbs (B : ℤ).natAbs := by simpa using hcop
  have hnum := Rat.num_div_eq_of_coprime (a := (A : ℤ)) (b := (B : ℤ)) (by exact_mod_cast hB0) hc'
  have hden := Rat.den_div_eq_of_coprime (a := (A : ℤ)) (b := (B : ℤ)) (by exact_mod_cast hB0) hc'
  have hden' : (((A : ℤ) : ℚ) / ((B : ℤ) : ℚ)).den = B := by exact_mod_cast hden
  dsimp only [S_oeis_a213648.cond]
  rw [hx, hnum, hden', Int.toNat_natCast]

theorem setup (n j : ℕ) (hn : 2 ≤ n) : ∃ F G H Q R P g A B : ℕ,
    F = Nat.fib (j + 2) ∧ F = G + H ∧ 1 ≤ G ∧ H ≤ G ∧ Nat.Coprime F G ∧
    Q = n * F + G ∧ R = n * G + H ∧ P = n * Q + R ∧
    (∃ s : ℤ, (s = 1 ∨ s = -1) ∧ (P : ℤ) * F - (Q : ℤ) ^ 2 = s) ∧
    g ∣ n ∧ 1 ≤ g ∧ A * g = n * P ∧ B * g = Q ∧ Nat.Coprime A B ∧
    (S_oeis_a213648.cond n (j + 1) ↔ (cfList A B).head? = (cfList A B).getLast?) := by
  have hF : Nat.fib (j + 2) = Nat.fib (j + 1) + Nat.fib j := Nat.fib_add_two.trans (add_comm _ _)
  have hG1 : 1 ≤ Nat.fib (j + 1) := Nat.fib_pos.2 (by omega)
  have hHG : Nat.fib j ≤ Nat.fib (j + 1) := Nat.fib_mono (by omega)
  have hcop : Nat.Coprime (Nat.fib (j + 2)) (Nat.fib (j + 1)) := (Nat.fib_coprime_fib_succ (j + 1)).symm
  have hcasF := cassini j
  set F := Nat.fib (j + 2)
  set G := Nat.fib (j + 1)
  set H := Nat.fib j
  set Q := n * F + G with hQ
  set R := n * G + H with hR
  set P := n * Q + R with hP
  have hcas : (P : ℤ) * F - (Q : ℤ) ^ 2 = (-1) ^ (j + 1) := by
    rw [hP, hQ, hR]; push_cast; linear_combination hcasF
  have hs : ((-1 : ℤ) ^ (j + 1) = 1 ∨ (-1 : ℤ) ^ (j + 1) = -1) := by
    rcases neg_one_pow_eq_or ℤ (j + 1) with h | h
    · exact Or.inl h
    · exact Or.inr h
  have hPQ : Nat.Coprime P Q := by
    rw [← Nat.isCoprime_iff_coprime]
    rcases hs with h | h
    · exact ⟨F, -Q, by linear_combination hcas + h⟩
    · exact ⟨-F, Q, by linear_combination -hcas - h⟩
  set g := Nat.gcd n Q with hg
  have hgnP : Nat.gcd (n * P) Q = g := Nat.Coprime.gcd_mul_right_cancel n hPQ
  have hg1 : 1 ≤ g := Nat.pos_of_ne_zero (by
    rw [hg]; intro h; rw [Nat.gcd_eq_zero_iff] at h; omega)
  refine ⟨F, G, H, Q, R, P, g, n * P / g, Q / g, rfl, hF, hG1, hHG, hcop, rfl, rfl, rfl,
    ⟨_, hs, hcas⟩, Nat.gcd_dvd_left _ _, hg1, ?_, ?_, ?_, ?_⟩
  · exact Nat.div_mul_cancel (hgnP ▸ Nat.gcd_dvd_left _ _)
  · exact Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  · have := Nat.coprime_div_gcd_div_gcd (m := n * P) (n := Q) (by omega)
    rwa [hgnP] at this
  · have hval : (n : ℚ) * cfValue ([n] ++ List.replicate (j + 1) 1 ++ [n]) =
        ((n * P : ℕ) : ℚ) / ((Q : ℕ) : ℚ) := value_eq n j (by omega)
    have hQg : g ∣ Q := Nat.gcd_dvd_right _ _
    have hgQ : g ≤ n := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left _ _)
    have hB0 : 0 < Q / g := Nat.div_pos (by rw [hQ]; nlinarith [Nat.fib_pos.2 (show 0 < j + 2 by omega)]) (by omega)
    exact cond_iff_aux n j P Q _ _ g hval (Nat.div_mul_cancel (hgnP ▸ Nat.gcd_dvd_left _ _))
      (Nat.div_mul_cancel hQg) hg1 hB0 (by
        have := Nat.coprime_div_gcd_div_gcd (m := n * P) (n := Q) (by omega)
        rwa [hgnP] at this)

end OMA.P213648

namespace OMA.P213648

theorem dvd_pm (M x Q e s c : ℤ) (hs : s = 1 ∨ s = -1) (he : e = 1 ∨ e = -1)
    (h1 : M ∣ x * Q - e * c) (h2 : M ∣ Q ^ 2 + s) : M ∣ x - c * Q ∨ M ∣ x + c * Q := by
  have h3 := (h2.mul_left (s * x)).sub (h1.mul_left (s * Q))
  rcases hs with rfl | rfl <;> rcases he with rfl | rfl
  · right; have : 1 * x * (Q ^ 2 + 1) - 1 * Q * (x * Q - 1 * c) = x + c * Q := by ring
    rwa [this] at h3
  · left; have : 1 * x * (Q ^ 2 + 1) - 1 * Q * (x * Q - -1 * c) = x - c * Q := by ring
    rwa [this] at h3
  · left; have : -1 * x * (Q ^ 2 + -1) - -1 * Q * (x * Q - 1 * c) = x - c * Q := by ring
    rwa [this] at h3
  · right; have : -1 * x * (Q ^ 2 + -1) - -1 * Q * (x * Q - -1 * c) = x + c * Q := by ring
    rwa [this] at h3


theorem eq_one_of_window (M y : ℤ) (c : ℤ) (hc : y = M * c) (h0 : 0 < y) (h2 : y < M * 2) : c = 1 := by
  have hM : 0 < M := by nlinarith
  have hc0 : 0 < c := by
    by_contra hh; push Not at hh
    nlinarith
  have : c < 2 := by
    by_contra hh; push Not at hh
    nlinarith
  omega

theorem bwd_aux (A Q x : ℕ) (e s : ℤ) (hs : s = 1 ∨ s = -1) (he : e = 1 ∨ e = -1)
    (hA2 : (A : ℤ) ∣ (Q : ℤ) ^ 2 + s) (hdv : (A : ℤ) ∣ (x : ℤ) * Q - e * 1) (hx0 : 0 < x)
    (hxA : x < A) (hQ5 : 5 * Q ≤ A) (hQ : 1 ≤ Q) (hlast2 : 2 ≤ A / x) : x = Q := by
  rcases dvd_pm A x Q e s 1 hs he hdv hA2 with h | h
  · have h0 : (x : ℤ) - 1 * Q = 0 := Int.eq_zero_of_abs_lt_dvd h (by
      rw [abs_lt]; constructor <;> push_cast <;> omega)
    omega
  · exfalso
    obtain ⟨c, hc⟩ := h
    have hc1 := eq_one_of_window A _ c hc (by push_cast; omega) (by push_cast; omega)
    rw [hc1] at hc
    have hxA' : x + Q = A := by omega
    have : A / x = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    omega

theorem fwd_far (n g Q R G H F h x : ℕ) (hn : 2 ≤ n) (hg1 : 1 ≤ g) (hgle : g ≤ n)
    (hF : F = G + H) (hFG : F ≤ 2 * G) (hG1 : 1 ≤ G) (hQ : Q = n * F + G) (hR : R = n * G + H)
    (hhn : n * n + 1 ≤ h) (hxP' : x + g * Q = n * Q + R) (hlt : h * x * g < (h + 1) * Q) : False := by
  have hQ3 : Q ≤ 3 * R := by rw [hQ, hR]; nlinarith
  rcases Nat.lt_or_ge g n with hgn | hgn
  · have hxQR : Q + R ≤ x := by
      have : (g + 1) * Q ≤ n * Q := Nat.mul_le_mul_right Q hgn
      nlinarith
    have b1 : h * (Q + R) ≤ h * x := Nat.mul_le_mul_left h hxQR
    have b2 : h * x ≤ h * x * g := Nat.le_mul_of_pos_right _ (by omega)
    have b3 : 5 * R ≤ h * R := Nat.mul_le_mul_right R (by nlinarith)
    nlinarith
  · have hgn' : g = n := le_antisymm hgle hgn
    subst hgn'
    have hxR : x = R := by omega
    subst hxR
    have c1 : (h : ℤ) * (x * g) - h * Q - Q = h * (G * (g * g - g - 1)) - Q := by
      rw [hR, hQ, hF]; push_cast; ring
    have c2 : (1 : ℤ) ≤ g * g - g - 1 := by nlinarith
    have c3 : (h : ℤ) * G ≤ h * (G * (g * g - g - 1)) := by
      have : (G : ℤ) ≤ G * (g * g - g - 1) := by nlinarith
      exact mul_le_mul_of_nonneg_left this (by positivity)
    have c4 : ((g * g + 1 : ℕ) : ℤ) * G ≤ h * G := by
      exact_mod_cast Nat.mul_le_mul_right G hhn
    have c5 : (Q : ℤ) ≤ (2 * g + 1) * G := by
      rw [hQ]; push_cast; have : (F : ℤ) ≤ 2 * G := by exact_mod_cast hFG
      nlinarith
    have c6 : ((2 * g + 1 : ℕ) : ℤ) * G ≤ ((g * g + 1 : ℕ) : ℤ) * G := by
      exact_mod_cast Nat.mul_le_mul_right G (by nlinarith)
    have : ((h * x * g : ℕ) : ℤ) < (((h + 1) * Q : ℕ) : ℤ) := by exact_mod_cast hlt
    push_cast at this c4 c6
    nlinarith

theorem fwd_g1 (n P Q F : ℕ) (s e : ℤ) (hs : s = 1 ∨ s = -1) (he : e = 1 ∨ e = -1)
    (hcas : (P : ℤ) * F - (Q : ℤ) ^ 2 = s) (hP6 : 6 ≤ P)
    (hdv : (n : ℤ) * P ∣ Q * Q - e) : n ∣ F := by
  have hQ2 : (P : ℤ) ∣ (Q : ℤ) ^ 2 + s := ⟨F, by linear_combination -hcas⟩
  rcases hs with rfl | rfl <;> rcases he with rfl | rfl
  · exfalso
    have : (P : ℤ) ∣ 2 := by
      have h3 := (dvd_trans (Dvd.intro_left _ rfl) hdv).sub hQ2
      have : ((Q : ℤ) * Q - 1) - (Q ^ 2 + 1) = -2 := by ring
      rw [this] at h3; exact (dvd_neg).1 h3
    have := Int.le_of_dvd (by norm_num) this
    omega
  · have : (n : ℤ) * P ∣ F * P := by
      have : ((Q : ℤ) * Q - -1) = F * P := by linear_combination -hcas
      rwa [this] at hdv
    rw [mul_dvd_mul_iff_right (show (P : ℤ) ≠ 0 by positivity)] at this
    exact_mod_cast this
  · have : (n : ℤ) * P ∣ F * P := by
      have : ((Q : ℤ) * Q - 1) = F * P := by linear_combination -hcas
      rwa [this] at hdv
    rw [mul_dvd_mul_iff_right (show (P : ℤ) ≠ 0 by positivity)] at this
    exact_mod_cast this
  · exfalso
    have : (P : ℤ) ∣ 2 := by
      have h3 := (dvd_trans (Dvd.intro_left _ rfl) hdv).sub hQ2
      have : ((Q : ℤ) * Q - -1) - (Q ^ 2 + -1) = 2 := by ring
      rwa [this] at h3
    have := Int.le_of_dvd (by norm_num) this
    omega

end OMA.P213648

namespace OMA.P213648
open OMA.S_oeis_a213648

theorem fwd (n F G H Q R P g A B n' x h : ℕ) (s e : ℤ) (hn : 2 ≤ n) (hF : F = G + H) (hG1 : 1 ≤ G)
    (hQ : Q = n * F + G) (hR : R = n * G + H) (hP : P = n * Q + R) (hs : s = 1 ∨ s = -1)
    (hcas : (P : ℤ) * F - (Q : ℤ) ^ 2 = s) (hg1 : 1 ≤ g) (hgle : g ≤ n) (hA : A * g = n * P)
    (hB : B * g = Q) (hn' : n = g * n') (hA' : A = n' * P) (hP6 : 6 ≤ P) (hFG : F ≤ 2 * G)
    (hR1 : 1 ≤ R) (hx0 : 0 < x) (he : e = 1 ∨ e = -1) (hdv : (A : ℤ) ∣ (x : ℤ) * B - e)
    (hhB' : A < (h + 1) * B) (hhn : n * n + 1 ≤ h) (hxl : h * x ≤ A)
    (hQ2 : (P : ℤ) ∣ (Q : ℤ) ^ 2 + s) : n ∣ F := by
  have hn'n : n' ≤ n := by rw [hn']; exact Nat.le_mul_of_pos_left n' (by omega)
  have hxP : x < P := by
    have e1 : (n + 1) * x ≤ h * x := Nat.mul_le_mul_right x (by nlinarith)
    have e2 : n' * P ≤ n * P := Nat.mul_le_mul_right P hn'n
    have e3 : (n + 1) * x ≤ n * P := by omega
    by_contra hh; push Not at hh
    have : (n + 1) * P ≤ (n + 1) * x := Nat.mul_le_mul_left _ hh
    have : (n + 1) * P = n * P + P := by ring
    omega
  have hgQP : g * Q < P := by
    have := Nat.mul_le_mul_right Q hgle
    omega
  have hPA : (P : ℤ) ∣ A := ⟨n', by rw [hA']; push_cast; ring⟩
  have h1 : (P : ℤ) ∣ (x : ℤ) * Q - e * g := by
    have := (dvd_trans hPA hdv).mul_left (g : ℤ)
    rw [← hB]; push_cast
    have h' : (g : ℤ) * (x * B - e) = x * (B * g) - e * g := by ring
    rwa [h'] at this
  rcases dvd_pm P x Q e s g hs he h1 hQ2 with hd | hd
  · have h0 : (x : ℤ) - g * Q = 0 := Int.eq_zero_of_abs_lt_dvd hd (by
      have : ((g * Q : ℕ) : ℤ) < P := by exact_mod_cast hgQP
      push_cast at this
      rw [abs_lt]; constructor <;> omega)
    have hxg : x = g * Q := by
      have : (x : ℤ) = g * Q := by linarith
      exact_mod_cast this
    have hg1' : g = 1 := by
      by_contra hne
      have hg2 : 2 ≤ g := by omega
      have hx4 : 4 * B ≤ x := by
        rw [hxg, ← hB]
        have := Nat.mul_le_mul hg2 hg2
        calc 4 * B = (2 * 2) * B := by ring
          _ ≤ (g * g) * B := Nat.mul_le_mul_right B this
          _ = g * (B * g) := by ring
      have h4 : h * (4 * B) ≤ h * x := Nat.mul_le_mul_left h hx4
      have h5 : h * (4 * B) = 4 * (h * B) := by ring
      have h6 : (h + 1) * B = h * B + B := by ring
      have h7 : B ≤ h * B := Nat.le_mul_of_pos_left B (by omega)
      omega
    subst hg1'
    have hBQ : B = Q := by simpa using hB
    have hAn : A = n * P := by simpa using hA
    rw [hAn, hBQ, hxg] at hdv
    push_cast at hdv
    exact fwd_g1 n P Q F s e hs he hcas hP6 (by simpa using hdv)
  · exfalso
    obtain ⟨c, hc⟩ := hd
    have hc1 := eq_one_of_window P _ c hc (by push_cast; omega) (by
      have : ((g * Q : ℕ) : ℤ) < P := by exact_mod_cast hgQP
      push_cast at this ⊢; omega)
    rw [hc1] at hc
    have hxP' : x + g * Q = n * Q + R := by
      rw [← hP]
      have : ((x + g * Q : ℕ) : ℤ) = (P : ℤ) := by push_cast; rw [hc, mul_one]
      exact_mod_cast this
    have hlt : h * x * g < (h + 1) * Q := by
      have a1 : h * x * g ≤ A * g := Nat.mul_le_mul_right g hxl
      have a2 : A * g < (h + 1) * B * g := Nat.mul_lt_mul_of_pos_right hhB' (by omega)
      rw [mul_assoc, hB] at a2
      omega
    exact fwd_far n g Q R G H F h x hn hg1 hgle hF hFG hG1 hQ hR hhn hxP' hlt

theorem core (n j : ℕ) (hn : 2 ≤ n) : S_oeis_a213648.cond n (j + 1) ↔ n ∣ Nat.fib (j + 2) := by
  obtain ⟨F, G, H, Q, R, P, g, A, B, hFdef, hF, hG1, hHG, hcop, hQ, hR, hP, ⟨s, hs, hcas⟩, hgn, hg1,
    hA, hB, hAB, hiff⟩ := setup n j hn
  rw [hiff, ← hFdef]
  clear hiff hFdef
  have hnn : n + 1 ≤ n * n := by nlinarith
  have hQR : Q ≤ n * R := by
    rw [hQ, hR, hF]; nlinarith [Nat.mul_le_mul_right G hnn]
  have hnP : (n * n + 1) * Q ≤ n * P := by rw [hP]; nlinarith
  have hQn : n < Q := by rw [hQ, hF]; nlinarith
  have hgle : g ≤ n := Nat.le_of_dvd (by omega) hgn
  have hB2 : 2 ≤ B := by
    by_contra hc; push Not at hc
    have : B * g ≤ 1 * g := Nat.mul_le_mul_right g (by omega)
    omega
  have hAB5 : (n * n + 1) * B ≤ A := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < g by omega)
    rw [hA, mul_assoc, hB]; exact hnP
  obtain ⟨n', hn'⟩ := hgn
  have hA' : A = n' * P := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < g by omega)
    rw [hA, hn']; ring
  have hR1 : 1 ≤ R := by rw [hR]; nlinarith
  have hP6 : 6 ≤ P := by rw [hP]; nlinarith
  have hA5 : 5 * B ≤ A := le_trans (Nat.mul_le_mul_right B (show 5 ≤ n * n + 1 by nlinarith)) hAB5
  have hFG : F ≤ 2 * G := by omega
  obtain ⟨x, hx0, hxA, hcong, hhead, hlast, hlast2⟩ := cf_main A B hAB hB2 (by omega)
  rw [hhead, hlast]
  simp only [Option.some.injEq]
  obtain ⟨e, he, hdv⟩ : ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ (A : ℤ) ∣ (x : ℤ) * B - e := by
    rcases hcong with h | h
    · exact ⟨1, Or.inl rfl, h⟩
    · exact ⟨-1, Or.inr rfl, by simpa using h⟩
  clear hcong
  have hQ2 : (P : ℤ) ∣ (Q : ℤ) ^ 2 + s := ⟨F, by linear_combination -hcas⟩
  have hhB := Nat.div_mul_le_self A B
  have hhB' : A < (A / B + 1) * B := by
    have h1 := Nat.div_add_mod A B
    have h2 := Nat.mod_lt A (show 0 < B by omega)
    have h3 : (A / B + 1) * B = B * (A / B) + B := by ring
    omega
  have hhn : n * n + 1 ≤ A / B := (Nat.le_div_iff_mul_le (by omega)).2 hAB5
  constructor
  · intro heq
    have hxl : A / B * x ≤ A := by rw [heq]; exact Nat.div_mul_le_self A x
    exact fwd n F G H Q R P g A B n' x (A / B) s e hn hF hG1 hQ hR hP hs hcas hg1 hgle hA hB hn' hA'
      hP6 hFG hR1 hx0 he hdv hhB' hhn hxl hQ2
  · intro hdvd
    obtain ⟨k, hk⟩ := hdvd
    have hg1' : g = 1 := by
      have hgF : g ∣ F := dvd_trans ⟨n', hn'⟩ ⟨k, hk⟩
      have hgQ : g ∣ Q := ⟨B, by rw [← hB]; ring⟩
      have hgG : g ∣ G := by
        have : g ∣ n * F := dvd_mul_of_dvd_right hgF n
        rw [hQ] at hgQ; exact (Nat.dvd_add_right this).1 hgQ
      have := Nat.dvd_gcd hgF hgG
      rw [Nat.Coprime.gcd_eq_one hcop] at this
      exact Nat.dvd_one.1 this
    subst hg1'
    have hBQ : B = Q := by simpa using hB
    have hAn : A = n * P := by simpa using hA
    have hA2 : (A : ℤ) ∣ (Q : ℤ) ^ 2 + s := ⟨k, by
      rw [hAn]; push_cast; rw [hk] at hcas; push_cast at hcas; linear_combination -hcas⟩
    have h1 : (A : ℤ) ∣ (x : ℤ) * Q - e * 1 := by rw [← hBQ, mul_one]; exact hdv
    have hxQ := bwd_aux A Q x e s hs he hA2 h1 hx0 hxA (hBQ ▸ hA5) (by omega) hlast2
    rw [hxQ, hBQ]

end OMA.P213648

namespace OMA.P213648
open OMA.S_oeis_a213648

theorem final (n : ℕ) (hn : 2 ≤ n) : S_oeis_a213648.a n = S_oeis_a213648.A001177 n - 1 := by
  have hset : {m : ℕ | 1 ≤ m ∧ S_oeis_a213648.cond n m} = {m : ℕ | 1 ≤ m ∧ n ∣ Nat.fib (m + 1)} := by
    ext m
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hm, hc⟩
      obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
      exact ⟨hm, (core n j hn).1 hc⟩
    · rintro ⟨hm, hc⟩
      obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
      exact ⟨hm, (core n j hn).2 hc⟩
  unfold S_oeis_a213648.a S_oeis_a213648.A001177
  rw [hset]
  by_cases hne : {k : ℕ | 1 ≤ k ∧ n ∣ Nat.fib k}.Nonempty
  · have hmem := Nat.sInf_mem hne
    set k0 := sInf {k : ℕ | 1 ≤ k ∧ n ∣ Nat.fib k} with hk0
    have hk2 : 2 ≤ k0 := by
      rcases hmem with ⟨h1, h2⟩
      by_contra hh
      have : k0 = 1 := by omega
      rw [this, Nat.fib_one] at h2
      have := Nat.le_of_dvd one_pos h2
      omega
    apply le_antisymm
    · apply Nat.sInf_le
      refine ⟨by omega, ?_⟩
      rw [Nat.sub_add_cancel (by omega)]; exact hmem.2
    · have hne1 : ({m : ℕ | 1 ≤ m ∧ n ∣ Nat.fib (m + 1)}).Nonempty :=
        ⟨k0 - 1, by omega, by rw [Nat.sub_add_cancel (by omega)]; exact hmem.2⟩
      apply le_csInf hne1
      intro m hm
      have : k0 ≤ m + 1 := Nat.sInf_le ⟨by omega, hm.2⟩
      omega
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    have h1 : {m : ℕ | 1 ≤ m ∧ n ∣ Nat.fib (m + 1)} = ∅ := by
      ext m
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hm
      have : m + 1 ∈ {k : ℕ | 1 ≤ k ∧ n ∣ Nat.fib k} := ⟨by omega, hm.2⟩
      rw [hne] at this
      exact this
    rw [h1, hne, Nat.sInf_empty]

end OMA.P213648

theorem OMA.solution : type_of% @OMA.S_oeis_a213648.main := OMA.P213648.final
