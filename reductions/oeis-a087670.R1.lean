import OMAStatements.S_oeis_a087670

/-! The initial floors are successive squares of two until the first
crossing of 2n. At the crossing the full dyadic part of the denominator
has cleared. Thereafter it suffices to lose one odd prime at a time. -/

namespace OMA.R_oeis_a087670_R1
open OMA.S_oeis_a087670

def H1 : Prop := ∀ d u : ℕ, Odd d → d.Prime → (∃ n k : ℕ, 0 < n ∧ b n k = (u : ℚ)/d) →
  ∃ t : ℕ, d ∣ ((fun v : ℕ => v * (v/d))^[t] u)

def H2 : Prop := ∀ d u : ℕ, Odd d → 1 < d → ¬ d.Prime → (∃ n k : ℕ, 0 < n ∧ b n k = (u : ℚ)/d) →
  ∃ t p : ℕ, p.Prime ∧ p ∣ d ∧ p ∣ ((fun v : ℕ => v * (v/d))^[t] u)

lemma iter_fraction (d u t : ℕ) :
    step^[t] ((u : ℚ)/d) = (((fun v : ℕ => v * (v/d))^[t] u) : ℚ)/d := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hf (v : ℕ) : (⌊(v : ℚ)/d⌋ : ℚ) = ((v/d : ℕ) : ℚ) := by
      rw [Rat.floor_natCast_div_natCast, ← Int.natCast_ediv, Int.cast_natCast]
    rw [Function.iterate_succ_apply',ih,step,hf,Function.iterate_succ_apply']
    simp only [Nat.cast_mul]
    ring

lemma advance (n k t : ℕ) : b n (t+k) = step^[t] (b n k) :=
  Function.iterate_add_apply ..

lemma descend (h₁ : H1) (h₂ : H2) {n : ℕ} (hn : 0 < n) (d : ℕ) :
    ∀ u k : ℕ, Odd d → b n k = (u : ℚ)/d → ∃ j : ℕ, ∃ m : ℤ, b n j = m := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro u k ho hk
    by_cases hd : d=1
    · exact ⟨k,(u : ℤ),by simpa [hd] using hk⟩
    have hd0 := ho.pos
    have hr : (∃ n k : ℕ, 0 < n ∧ b n k = (u : ℚ)/d) := ⟨n,k,hn,hk⟩
    obtain ⟨t,p,hp,hpd,hpu⟩ : ∃ t p, p.Prime ∧ p ∣ d ∧ p ∣ ((fun v : ℕ => v * (v/d))^[t] u) := by
      by_cases h : d.Prime
      · obtain ⟨t,ht⟩ := h₁ d u ho h hr
        exact ⟨t,d,h,dvd_rfl,ht⟩
      · exact h₂ d u ho (by omega) h hr
    obtain ⟨e,he⟩ := hpd
    obtain ⟨v,hv⟩ := hpu
    have heo := (Nat.odd_mul.mp (he ▸ ho)).2
    have hepos := heo.pos
    have hel : e < d := by nlinarith [hp.two_le]
    apply ih e hel v (t+k) heo
    rw [advance,hk,iter_fraction,hv,he]
    push_cast
    field_simp [hp.ne_zero,hepos.ne']

lemma prefix_value (n : ℕ) (hn : 0 < n) (k : ℕ)
    (h : ∀ i < k, (2^(2^i) : ℕ) < 2*n) :
    b n k = ((2^(2^k) : ℕ) : ℚ) + ((2^(2^k) : ℕ) : ℚ)/(2*n) := by
  induction k with
  | zero =>
    change (2*(n:ℚ)+1)/n = 2+2/(2*n)
    field_simp
  | succ k ih =>
    have hl := h k (Nat.lt_succ_self k)
    have hpos : (0 : ℚ) < 2*n := by positivity
    have hf : ⌊((2^(2^k) : ℕ) : ℚ)+((2^(2^k) : ℕ) : ℚ)/(2*n)⌋ = ((2^(2^k) : ℕ) : ℤ) := by
      rw [Int.floor_eq_iff,Int.cast_natCast]
      constructor
      · linarith [div_nonneg (Nat.cast_nonneg ((2^(2^k) : ℕ)) : (0:ℚ) ≤ _) hpos.le]
      · have : ((2^(2^k) : ℕ) : ℚ)/(2*n) < 1 := by
          rw [div_lt_one hpos]
          exact_mod_cast hl
        linarith
    have hp : (2^(2^(k+1)) : ℕ) = ((2^(2^k) : ℕ))^2 := by simp [pow_succ (2:ℕ) k,pow_mul]
    rw [show b n (k+1) = step (b n k) from Function.iterate_succ_apply' ..,
      ih (fun i hi => h i (by omega)),step,hf,hp]
    push_cast
    ring

lemma odd_denominator {n : ℕ} (hn : 0<n) {a d : ℕ} (ho : Odd d) (he : n=2^a*d) :
    ∃ k u : ℕ, b n k = (u : ℚ)/d := by
  have hx : ∃ k : ℕ, 2*n ≤ (2^(2^k) : ℕ) :=
    ⟨2*n,(2*n).lt_two_pow_self.le.trans (2^(2*n)).lt_two_pow_self.le⟩
  let k := Nat.find hx
  have hlarge : 2*n ≤ (2^(2^k) : ℕ) := Nat.find_spec hx
  have hp := prefix_value n hn k (fun i hi => Nat.lt_of_not_ge (Nat.find_min hx hi))
  have ha : a+1 ≤ 2^k := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    change 2^(a+1) ≤ (2^(2^k) : ℕ)
    calc 2^(a+1) ≤ 2*n := by rw [he,pow_succ]; nlinarith [ho.pos]
         _ ≤ _ := hlarge
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le ha
  have hpow : (2^(2^k) : ℕ) = (2*2^a)*2^j := by
    rw [hj,pow_add,pow_succ]
    ring
  refine ⟨k, (2^(2^k) : ℕ)*d+2^j, ?_⟩
  rw [hp,he,hpow]
  push_cast
  field_simp [ho.pos.ne']

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a087670.main := by
  intro h₁ h₂ n hn
  obtain ⟨a,d,ho,he⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : n ≠ 0)
  obtain ⟨k,u,hu⟩ := odd_denominator hn ho he
  exact descend h₁ h₂ hn d u k ho hu

end OMA.R_oeis_a087670_R1
