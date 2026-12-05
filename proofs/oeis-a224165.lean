import OMAStatements.S_oeis_a224165
import Mathlib

open OMA.S_oeis_a224165

private lemma oddPart_val (x m : ℤ) (k : ℕ) (_hm : m ≠ 0 := by omega)
    (hodd : ¬ 2 ∣ m.natAbs := by decide) (hx : x = m * (2 : ℤ) ^ k := by norm_num) : oddPart x = m := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hx_abs : x.natAbs = m.natAbs * 2 ^ k := by
    rw [hx, Int.natAbs_mul, Int.natAbs_pow]; rfl
  have hm0 : m.natAbs ≠ 0 := by omega
  have hx0 : x.natAbs ≠ 0 := by rw [hx_abs]; exact Nat.mul_ne_zero hm0 (pow_ne_zero k (by decide))
  have hle : k ≤ padicValNat 2 x.natAbs := by
    have h1 : 2 ^ k ∣ x.natAbs := by rw [hx_abs]; exact dvd_mul_left _ _
    rw [padicValNat_dvd_iff] at h1
    rcases h1 with h | h <;> first | exact h | exact absurd h hx0
  have hlt : ¬ k + 1 ≤ padicValNat 2 x.natAbs := by
    intro hk1
    have hdvd : 2 ^ (k + 1) ∣ m.natAbs * 2 ^ k := by
      rw [← hx_abs, padicValNat_dvd_iff]; simp [hk1]
    rw [pow_succ'] at hdvd
    exact hodd ((Nat.mul_dvd_mul_iff_right (by positivity)).mp hdvd)
  have hval : padicValInt 2 x = k := by
    change padicValNat 2 x.natAbs = k; omega
  rw [oddPart, hval, hx, Int.mul_ediv_cancel _ (pow_ne_zero k (by decide))]

private lemma oddPart_neg_ne_one {x : ℤ} (hx : x < 0) : oddPart x ≠ 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set k := padicValInt 2 x
  have hdvd : 2 ^ k ∣ x.natAbs := by
    change 2 ^ padicValNat 2 x.natAbs ∣ x.natAbs
    rw [padicValNat_dvd_iff]; simp
  rcases hdvd with ⟨c, hc⟩
  have hxeq : x = -(c : ℤ) * (2 : ℤ) ^ k := by
    have hxabs : x = -(x.natAbs : ℤ) := by omega
    rw [hxabs, hc]; push_cast; ring
  rw [oddPart]
  change x / (2 : ℤ) ^ k ≠ 1
  rw [hxeq, Int.mul_ediv_cancel _ (pow_ne_zero k (by decide))]
  omega

private lemma g4_eq (y : ℤ) : g^[4] (3, y) = g^[4] (1, y) := by
  change g (g (g (g (3, y)))) = g (g (g (g (1, y))))
  simp only [g,
    oddPart_val (3 * 3 + 1) 5 1,
    oddPart_val (1 - 3 * 5) (-7) 1,
    oddPart_val (3 * (-7) + 1) (-5) 2,
    oddPart_val (1 - 3 * (-5)) 1 4,
    oddPart_val (3 * 1 + 1) 1 2,
    oddPart_val (1 - 3 * 1) (-1) 1,
    oddPart_val (3 * (-1) + 1) (-1) 1,
    oddPart_val (1 - 3 * (-1)) 1 2]

private lemma s3_eq_s1 : zeroSet 3 = zeroSet 1 := by
  ext n
  simp only [zeroSet, Set.mem_ofPred_eq]
  have h1_4 : g^[4] (3, 1) = (1, 1) := by
    rw [g4_eq]
    change g (g (g (g (1, 1)))) = (1, 1)
    simp only [g,
      oddPart_val (1 - 3 * 1) (-1) 1,
      oddPart_val (3 * 1 + 1) 1 2,
      oddPart_val (3 * (-1) + 1) (-1) 1,
      oddPart_val (1 - 3 * (-1)) 1 2]
  refine ⟨fun ⟨hn, h3⟩ => ⟨hn, fun k => ?_⟩, fun ⟨hn, h1⟩ => ⟨hn, fun k => ?_⟩⟩
  · have hn1 : n ≠ 1 := by
      rintro rfl
      exact h3 4 (by rw [show (2 : ℤ) * ((1 : ℕ) : ℤ) - 1 = 1 by norm_num]; exact h1_4)
    rcases k with _ | _ | _ | _ | k
    · change (1, 2 * (n : ℤ) - 1) ≠ (1, 1); intro h; have := Prod.ext_iff.mp h; omega
    · change g (1, 2 * (n : ℤ) - 1) ≠ (1, 1)
      simp only [g]; intro h
      exact oddPart_neg_ne_one (by omega) (Prod.ext_iff.mp h).1
    · change g (g (1, 2 * (n : ℤ) - 1)) ≠ (1, 1)
      simp only [g, oddPart_val (3 * 1 + 1) 1 2,
        oddPart_val (1 - 3 * 1) (-1) 1]
      intro h; have := Prod.ext_iff.mp h; omega
    · change g (g (g (1, 2 * (n : ℤ) - 1))) ≠ (1, 1)
      simp only [g, oddPart_val (3 * 1 + 1) 1 2,
        oddPart_val (1 - 3 * 1) (-1) 1,
        oddPart_val (3 * (-1) + 1) (-1) 1]
      intro h; have := Prod.ext_iff.mp h; omega
    · change g^[k + 4] (1, 2 * (n : ℤ) - 1) ≠ (1, 1)
      rw [Function.iterate_add_apply, ← g4_eq, ← Function.iterate_add_apply]
      exact h3 _
  · rcases k with _ | _ | _ | _ | k
    · change (3, 2 * (n : ℤ) - 1) ≠ (1, 1); intro h; have := Prod.ext_iff.mp h; omega
    · change g (3, 2 * (n : ℤ) - 1) ≠ (1, 1)
      simp only [g, oddPart_val (3 * 3 + 1) 5 1]
      intro h; have := Prod.ext_iff.mp h; omega
    · change g (g (3, 2 * (n : ℤ) - 1)) ≠ (1, 1)
      simp only [g, oddPart_val (3 * 3 + 1) 5 1,
        oddPart_val (1 - 3 * 5) (-7) 1]
      intro h; have := Prod.ext_iff.mp h; omega
    · change g (g (g (3, 2 * (n : ℤ) - 1))) ≠ (1, 1)
      simp only [g, oddPart_val (3 * 3 + 1) 5 1,
        oddPart_val (1 - 3 * 5) (-7) 1,
        oddPart_val (3 * (-7) + 1) (-5) 2]
      intro h; have := Prod.ext_iff.mp h; omega
    · change g^[k + 4] (3, 2 * (n : ℤ) - 1) ≠ (1, 1)
      rw [Function.iterate_add_apply, g4_eq, ← Function.iterate_add_apply]
      exact h1 _

private lemma cycle_step {z : ℤ}
    (hz : z = -91 ∨ z = 103 ∨ z = -115 ∨ z = 65 ∨ z = -145 ∨ z = 41) :
    oddPart (1 - 3 * z) ≠ 1 ∧
      (oddPart (3 * oddPart (1 - 3 * z) + 1) = -91 ∨
       oddPart (3 * oddPart (1 - 3 * z) + 1) = 103 ∨
       oddPart (3 * oddPart (1 - 3 * z) + 1) = -115 ∨
       oddPart (3 * oddPart (1 - 3 * z) + 1) = 65 ∨
       oddPart (3 * oddPart (1 - 3 * z) + 1) = -145 ∨
       oddPart (3 * oddPart (1 - 3 * z) + 1) = 41) := by
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [oddPart_val (1 - 3 * (-91)) 137 1,
      oddPart_val (3 * 137 + 1) 103 2]; decide
  · simp only [oddPart_val (1 - 3 * 103) (-77) 2,
      oddPart_val (3 * (-77) + 1) (-115) 1]; decide
  · simp only [oddPart_val (1 - 3 * (-115)) 173 1,
      oddPart_val (3 * 173 + 1) 65 3]; decide
  · simp only [oddPart_val (1 - 3 * 65) (-97) 1,
      oddPart_val (3 * (-97) + 1) (-145) 1]; decide
  · simp only [oddPart_val (1 - 3 * (-145)) 109 2,
      oddPart_val (3 * 109 + 1) 41 3]; decide
  · simp only [oddPart_val (1 - 3 * 41) (-61) 1,
      oddPart_val (3 * (-61) + 1) (-91) 1]; decide

theorem OMA.solution : type_of% @OMA.S_oeis_a224165.main := by
  refine ⟨?_, s3_eq_s1⟩
  let f : ℕ → ℕ := fun t => (2 + 61 * 4 ^ t) / 3
  have hdiv : ∀ t, 3 * f t = 2 + 61 * 4 ^ t := by
    intro t; induction t with
    | zero => decide
    | succ t ih =>
      have hpos : 1 ≤ 4 ^ t := Nat.one_le_pow _ _ (by decide)
      have hpow : 4 ^ (t + 1) = 4 * 4 ^ t := by ring
      dsimp only [f] at ih ⊢
      rw [hpow]; omega
  have hinj : Function.Injective f := by
    have hpow : ∀ a b : ℕ, 4 ^ a = 4 ^ b → a = b := by
      intro a; induction a with
      | zero => intro b hb; rcases b with _ | b; rfl; rw [pow_zero, pow_succ] at hb; omega
      | succ a ih =>
        intro b hb; rcases b with _ | b
        · rw [pow_zero, pow_succ] at hb; omega
        · rw [pow_succ, pow_succ] at hb; exact congrArg Nat.succ (ih b (by omega))
    intro a b hab
    exact hpow a b (by have := hdiv a; have := hdiv b; omega)
  refine Set.infinite_of_injective_forall_mem hinj fun t => ?_
  refine ⟨by have := hdiv t; have : 1 ≤ 4 ^ t := Nat.one_le_pow _ _ (by decide); omega, fun k => ?_⟩
  set y : ℤ := 2 * (f t : ℤ) - 1
  have hy_eq : 1 - 3 * y = -61 * (2 : ℤ) ^ (2 * t + 1) := by
    have hf : (3 : ℤ) * (f t : ℤ) = 2 + 61 * (4 : ℤ) ^ t := by exact_mod_cast hdiv t
    have h42 : (4 : ℤ) ^ t = (2 : ℤ) ^ (2 * t) := by
      rw [show (4 : ℤ) = 2 ^ 2 by norm_num, ← pow_mul]
    dsimp only [y]; rw [pow_succ, ← h42]; linarith
  have hAy : oddPart (1 - 3 * y) = -61 :=
    oddPart_val _ (-61) (2 * t + 1) (by omega) (by decide) hy_eq
  have hg1 : g (3, y) = (-61, 5) := by
    simp only [g, hAy, oddPart_val (3 * 3 + 1) 5 1]
  have hg2 : g^[2] (3, y) = (-7, -91) := by
    change g (g (3, y)) = (-7, -91)
    rw [hg1]
    simp only [g, oddPart_val (1 - 3 * 5) (-7) 1,
      oddPart_val (3 * (-61) + 1) (-91) 1]
  have hg2_snd : ∀ p : ℤ × ℤ, (g^[2] p).2 = oddPart (3 * oddPart (1 - 3 * p.2) + 1) := by
    intro p; change (g (g p)).2 = _; simp only [g]
  have hcyc : ∀ m : ℕ, (g^[2 * m + 2] (3, y)).2 = -91 ∨ (g^[2 * m + 2] (3, y)).2 = 103 ∨
      (g^[2 * m + 2] (3, y)).2 = -115 ∨ (g^[2 * m + 2] (3, y)).2 = 65 ∨
      (g^[2 * m + 2] (3, y)).2 = -145 ∨ (g^[2 * m + 2] (3, y)).2 = 41 := by
    intro m; induction m with
    | zero => simp [hg2]
    | succ m ih =>
      rw [show 2 * (m + 1) + 2 = 2 + (2 * m + 2) by omega, Function.iterate_add_apply, hg2_snd]
      exact (cycle_step ih).2
  rcases k with _ | _ | k
  · change (3, y) ≠ (1, 1); intro h; have := Prod.ext_iff.mp h; omega
  · change g (3, y) ≠ (1, 1); rw [hg1]; intro h; have := Prod.ext_iff.mp h; omega
  · rcases Nat.mod_two_eq_zero_or_one k with hk | hk
    · change g^[k + 2] (3, y) ≠ (1, 1)
      rw [show k + 2 = 2 * (k / 2) + 2 by omega]
      intro h
      have h2 := (Prod.ext_iff.mp h).2
      have hc := hcyc (k / 2)
      omega
    · change g^[k + 2] (3, y) ≠ (1, 1)
      rw [show k + 2 = 1 + (2 * (k / 2) + 2) by omega, Function.iterate_add_apply]
      change g (g^[2 * (k / 2) + 2] (3, y)) ≠ (1, 1)
      simp only [g]
      intro h
      exact (cycle_step (hcyc (k / 2))).1 (Prod.ext_iff.mp h).1
