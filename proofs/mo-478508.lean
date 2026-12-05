import OMAStatements.S_mo_478508
import Mathlib

-- The least k is 2. One value never suffices: the cocycle om (a generator of H^3) can be gauged to
-- vanish at any single triple. The values at (1,1,1) and (2,2,2) suffice: an explicit gauge nu,
-- found by linear algebra mod 3, writes any cocycle with integral invariant as a coboundary.
-- Credit: @t1c1
-- Author: Thomas Ciszek

namespace OMA.P_mo_478508

open OMA.S_mo_478508

lemma z11 : (1 : ZMod 3) + 1 = 2 := by decide
lemma z12 : (1 : ZMod 3) + 2 = 0 := by decide
lemma z21 : (2 : ZMod 3) + 1 = 0 := by decide
lemma z22 : (2 : ZMod 3) + 2 = 1 := by decide

lemma cob_cob {G : Type*} [AddSemigroup G] (g : G → G → ℝ) (a b c d : G) :
    cob2 g b c d - cob2 g (a + b) c d + cob2 g a (b + c) d - cob2 g a b (c + d) + cob2 g a b c
      = 0 := by
  simp only [cob2, add_assoc]
  ring

lemma det_mono {S T : Finset (ZMod 3 × ZMod 3 × ZMod 3)} (hS : Determines S) (h : S ⊆ T) :
    Determines T :=
  fun φ ψ hφ hψ hT => hS φ ψ hφ hψ (fun s hs => hT s (h hs))

/-- The standard 3-cocycle `ω(a, b, c) = a ⌊(b + c) / 3⌋ / 3`, a generator of `H^3(Z/3, U(1))`. -/
noncomputable def om (a b c : ZMod 3) : ℝ := ((a.val * ((b.val + c.val) / 3) : ℕ) : ℝ) / 3

lemma om_int : ∀ a b c d : ZMod 3,
    ((b.val * ((c.val + d.val) / 3) : ℕ) : ℤ) - (((a + b).val * ((c.val + d.val) / 3) : ℕ) : ℤ)
      + ((a.val * (((b + c).val + d.val) / 3) : ℕ) : ℤ)
      - ((a.val * ((b.val + (c + d).val) / 3) : ℕ) : ℤ) + ((a.val * ((b.val + c.val) / 3) : ℕ) : ℤ)
      = 3 * ((((a.val + b.val) / 3) * ((c.val + d.val) / 3) : ℕ) : ℤ) := by
  decide

lemma om_cocycle : IsCocycle3 om := by
  intro a b c d
  refine ⟨(((a.val + b.val) / 3) * ((c.val + d.val) / 3) : ℕ), ?_⟩
  have h := congrArg (fun x : ℤ => (x : ℝ)) (om_int a b c d)
  simp only [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] at h
  simp only [om, Int.cast_natCast]
  linear_combination (1 / 3 : ℝ) * h

/-- An auxiliary 2-cochain whose coboundary is nonzero wherever `om` is not an integer. -/
noncomputable def fsq (_x y : ZMod 3) : ℝ := ((y.val ^ 2 : ℕ) : ℝ)

lemma om_or_cob : ∀ a b c : ZMod 3,
    a.val * ((b.val + c.val) / 3) = 0 ∨ (((b + c).val ^ 2 : ℕ) : ℤ) - ((b.val ^ 2 : ℕ) : ℤ) ≠ 0 := by
  decide

lemma cob_fsq (a b c : ZMod 3) :
    cob2 fsq a b c = (((b + c).val ^ 2 : ℕ) : ℝ) - ((b.val ^ 2 : ℕ) : ℝ) := by
  simp only [cob2, fsq]
  ring

lemma not_det_single (s : ZMod 3 × ZMod 3 × ZMod 3) : ¬ Determines {s} := by
  obtain ⟨a0, b0, c0⟩ := s
  intro h
  set lam : ℝ := - om a0 b0 c0 / cob2 fsq a0 b0 c0 with hlam
  have hc : IsCocycle3 (fun a b c => om a b c + lam * cob2 fsq a b c) := by
    intro a b c d
    obtain ⟨z, hz⟩ := om_cocycle a b c d
    refine ⟨z, ?_⟩
    have := cob_cob fsq a b c d
    beta_reduce
    linear_combination hz + lam * this
  have h0 : IsCocycle3 (fun (_ _ _ : ZMod 3) => (0 : ℝ)) := fun _ _ _ _ => ⟨0, by simp⟩
  have hagree : om a0 b0 c0 + lam * cob2 fsq a0 b0 c0 = 0 := by
    by_cases hz : cob2 fsq a0 b0 c0 = 0
    · rcases om_or_cob a0 b0 c0 with ho | ho
      · rw [hz, mul_zero, add_zero, om, ho]
        simp
      · exfalso
        rw [cob_fsq, sub_eq_zero] at hz
        have he : ((b0 + c0).val ^ 2 : ℕ) = (b0.val ^ 2 : ℕ) := by exact_mod_cast hz
        exact ho (by simp [he])
    · rw [hlam, div_mul_eq_mul_div, mul_div_assoc, div_self hz, mul_one]
      ring
  obtain ⟨μ, hμ⟩ := h _ _ hc h0 (by
    intro t ht
    rw [Finset.mem_singleton] at ht
    subst ht
    exact ⟨0, by simpa using hagree⟩)
  obtain ⟨w1, hw1⟩ := hμ 1 1 1
  obtain ⟨w2, hw2⟩ := hμ 2 2 2
  have hw1' : om 1 1 1 + lam * cob2 fsq 1 1 1 = cob2 μ 1 1 1 + w1 := by
    simpa only [sub_zero] using hw1
  have hw2' : om 2 2 2 + lam * cob2 fsq 2 2 2 = cob2 μ 2 2 2 + w2 := by
    simpa only [sub_zero] using hw2
  have e1 : (1 : ZMod 3).val * (((1 : ZMod 3).val + (1 : ZMod 3).val) / 3) = 0 := by decide
  have e2 : (2 : ZMod 3).val * (((2 : ZMod 3).val + (2 : ZMod 3).val) / 3) = 2 := by decide
  have v1 : om 1 1 1 = 0 := by
    rw [om, e1]
    simp
  have v2 : om 2 2 2 = 2 / 3 := by
    rw [om, e2]
    norm_num
  have vc : cob2 fsq 1 1 1 + cob2 fsq 2 2 2 = 0 := by
    rw [cob_fsq, cob_fsq]
    have hn : ((1 + 1 : ZMod 3).val ^ 2 : ℕ) + ((2 + 2 : ZMod 3).val ^ 2 : ℕ)
        = ((1 : ZMod 3).val ^ 2 : ℕ) + ((2 : ZMod 3).val ^ 2 : ℕ) := by decide
    have hr := congrArg (fun x : ℕ => (x : ℝ)) hn
    simp only [Nat.cast_add] at hr
    linarith
  have vμ : cob2 μ 1 1 1 + cob2 μ 2 2 2 = 0 := by
    simp only [cob2, z11, z22]
    ring
  have hsum : (2 / 3 : ℝ) = (w1 : ℝ) + w2 := by
    linear_combination hw1' + hw2' - v1 - v2 - lam * vc + vμ
  have h3 : ((3 * (w1 + w2) : ℤ) : ℝ) = 2 := by
    push_cast
    linarith
  have h3' : 3 * (w1 + w2) = 2 := by exact_mod_cast h3
  omega

/-- The explicit gauge 2-cochain, linear in the values of `θ` (computed by linear algebra mod 3). -/
noncomputable def nu (θ : ZMod 3 → ZMod 3 → ZMod 3 → ℝ) : ZMod 3 → ZMod 3 → ℝ :=
  fun x y => (![
    ![(-1 : ℝ) * θ 0 0 0 + (-1 : ℝ) * θ 0 0 1 + (-1 : ℝ) * θ 0 0 2 + (2 / 3 : ℝ) * θ 2 0 0 + (2 / 3 : ℝ) * θ 2 0 1 + (2 / 3 : ℝ) * θ 2 0 2 + (2 : ℝ) * θ 2 1 0 + (2 : ℝ) * θ 2 2 0, (-1 : ℝ) * θ 0 1 0 + (-1 : ℝ) * θ 0 1 1 + (-1 : ℝ) * θ 0 1 2 + (2 / 3 : ℝ) * θ 2 0 0 + (2 / 3 : ℝ) * θ 2 0 1 + (2 / 3 : ℝ) * θ 2 0 2 + (2 : ℝ) * θ 2 1 1 + (2 : ℝ) * θ 2 2 1, (-1 : ℝ) * θ 0 2 0 + (-1 : ℝ) * θ 0 2 1 + (-1 : ℝ) * θ 0 2 2 + (2 / 3 : ℝ) * θ 2 0 0 + (2 / 3 : ℝ) * θ 2 0 1 + (2 / 3 : ℝ) * θ 2 0 2 + (2 : ℝ) * θ 2 1 2 + (2 : ℝ) * θ 2 2 2],
    ![(-1 : ℝ) * θ 1 0 0 + (-1 : ℝ) * θ 1 0 1 + (-1 : ℝ) * θ 1 0 2 + (2 / 3 : ℝ) * θ 2 0 0 + (2 / 3 : ℝ) * θ 2 0 1 + (2 / 3 : ℝ) * θ 2 0 2 + (2 : ℝ) * θ 2 2 0, (-1 : ℝ) * θ 1 1 0 + (-1 : ℝ) * θ 1 1 1 + (-1 : ℝ) * θ 1 1 2 + (2 / 3 : ℝ) * θ 2 0 0 + (2 / 3 : ℝ) * θ 2 0 1 + (2 / 3 : ℝ) * θ 2 0 2 + (2 / 3 : ℝ) * θ 2 1 0 + (2 / 3 : ℝ) * θ 2 1 1 + (2 / 3 : ℝ) * θ 2 1 2 + (-2 / 3 : ℝ) * θ 2 2 0 + (4 / 3 : ℝ) * θ 2 2 1 + (-2 / 3 : ℝ) * θ 2 2 2, (-1 : ℝ) * θ 1 2 0 + (-1 : ℝ) * θ 1 2 1 + (-1 : ℝ) * θ 1 2 2 + (2 / 3 : ℝ) * θ 2 1 0 + (2 / 3 : ℝ) * θ 2 1 1 + (2 / 3 : ℝ) * θ 2 1 2 + (2 : ℝ) * θ 2 2 2],
    ![(-1 / 3 : ℝ) * θ 2 0 0 + (-1 / 3 : ℝ) * θ 2 0 1 + (-1 / 3 : ℝ) * θ 2 0 2, (-1 / 3 : ℝ) * θ 2 1 0 + (-1 / 3 : ℝ) * θ 2 1 1 + (-1 / 3 : ℝ) * θ 2 1 2, (-1 / 3 : ℝ) * θ 2 2 0 + (-1 / 3 : ℝ) * θ 2 2 1 + (-1 / 3 : ℝ) * θ 2 2 2]] : Fin 3 → Fin 3 → ℝ) x y

lemma nu00 (θ : ZMod 3 → ZMod 3 → ZMod 3 → ℝ) : nu θ 0 0 = (-1 : ℝ) * θ 0 0 0 + (-1 : ℝ) * θ 0 0 1 + (-1 : ℝ) * θ 0 0 2 + (2 / 3 : ℝ) * θ 2 0 0 + (2 / 3 : ℝ) * θ 2 0 1 + (2 / 3 : ℝ) * θ 2 0 2 + (2 : ℝ) * θ 2 1 0 + (2 : ℝ) * θ 2 2 0 := rfl

lemma nu01 (θ : ZMod 3 → ZMod 3 → ZMod 3 → ℝ) : nu θ 0 1 = (-1 : ℝ) * θ 0 1 0 + (-1 : ℝ) * θ 0 1 1 + (-1 : ℝ) * θ 0 1 2 + (2 / 3 : ℝ) * θ 2 0 0 + (2 / 3 : ℝ) * θ 2 0 1 + (2 / 3 : ℝ) * θ 2 0 2 + (2 : ℝ) * θ 2 1 1 + (2 : ℝ) * θ 2 2 1 := rfl

lemma nu02 (θ : ZMod 3 → ZMod 3 → ZMod 3 → ℝ) : nu θ 0 2 = (-1 : ℝ) * θ 0 2 0 + (-1 : ℝ) * θ 0 2 1 + (-1 : ℝ) * θ 0 2 2 + (2 / 3 : ℝ) * θ 2 0 0 + (2 / 3 : ℝ) * θ 2 0 1 + (2 / 3 : ℝ) * θ 2 0 2 + (2 : ℝ) * θ 2 1 2 + (2 : ℝ) * θ 2 2 2 := rfl

lemma nu10 (θ : ZMod 3 → ZMod 3 → ZMod 3 → ℝ) : nu θ 1 0 = (-1 : ℝ) * θ 1 0 0 + (-1 : ℝ) * θ 1 0 1 + (-1 : ℝ) * θ 1 0 2 + (2 / 3 : ℝ) * θ 2 0 0 + (2 / 3 : ℝ) * θ 2 0 1 + (2 / 3 : ℝ) * θ 2 0 2 + (2 : ℝ) * θ 2 2 0 := rfl

lemma nu11 (θ : ZMod 3 → ZMod 3 → ZMod 3 → ℝ) : nu θ 1 1 = (-1 : ℝ) * θ 1 1 0 + (-1 : ℝ) * θ 1 1 1 + (-1 : ℝ) * θ 1 1 2 + (2 / 3 : ℝ) * θ 2 0 0 + (2 / 3 : ℝ) * θ 2 0 1 + (2 / 3 : ℝ) * θ 2 0 2 + (2 / 3 : ℝ) * θ 2 1 0 + (2 / 3 : ℝ) * θ 2 1 1 + (2 / 3 : ℝ) * θ 2 1 2 + (-2 / 3 : ℝ) * θ 2 2 0 + (4 / 3 : ℝ) * θ 2 2 1 + (-2 / 3 : ℝ) * θ 2 2 2 := rfl

lemma nu12 (θ : ZMod 3 → ZMod 3 → ZMod 3 → ℝ) : nu θ 1 2 = (-1 : ℝ) * θ 1 2 0 + (-1 : ℝ) * θ 1 2 1 + (-1 : ℝ) * θ 1 2 2 + (2 / 3 : ℝ) * θ 2 1 0 + (2 / 3 : ℝ) * θ 2 1 1 + (2 / 3 : ℝ) * θ 2 1 2 + (2 : ℝ) * θ 2 2 2 := rfl

lemma nu20 (θ : ZMod 3 → ZMod 3 → ZMod 3 → ℝ) : nu θ 2 0 = (-1 / 3 : ℝ) * θ 2 0 0 + (-1 / 3 : ℝ) * θ 2 0 1 + (-1 / 3 : ℝ) * θ 2 0 2 := rfl

lemma nu21 (θ : ZMod 3 → ZMod 3 → ZMod 3 → ℝ) : nu θ 2 1 = (-1 / 3 : ℝ) * θ 2 1 0 + (-1 / 3 : ℝ) * θ 2 1 1 + (-1 / 3 : ℝ) * θ 2 1 2 := rfl

lemma nu22 (θ : ZMod 3 → ZMod 3 → ZMod 3 → ℝ) : nu θ 2 2 = (-1 / 3 : ℝ) * θ 2 2 0 + (-1 / 3 : ℝ) * θ 2 2 1 + (-1 / 3 : ℝ) * θ 2 2 2 := rfl


lemma core (θ : ZMod 3 → ZMod 3 → ZMod 3 → ℝ) (z : ZMod 3 → ZMod 3 → ZMod 3 → ZMod 3 → ℤ)
    (key : ∀ a b c d : ZMod 3,
      θ b c d - θ (a + b) c d + θ a (b + c) d - θ a b (c + d) + θ a b c = z a b c d)
    (n : ℤ) (hn : θ 1 1 1 + θ 2 2 2 = n) :
    ∃ ν : ZMod 3 → ZMod 3 → ℝ, ∀ a b c : ZMod 3, ∃ w : ℤ, θ a b c = cob2 ν a b c + w := by
  have k0021 := key 0 0 2 1
  have k0111 := key 0 1 1 1
  have k0112 := key 0 1 1 2
  have k0121 := key 0 1 2 1
  have k0212 := key 0 2 1 2
  have k0221 := key 0 2 2 1
  have k1002 := key 1 0 0 2
  have k1021 := key 1 0 2 1
  have k1022 := key 1 0 2 2
  have k1101 := key 1 1 0 1
  have k1110 := key 1 1 1 0
  have k1112 := key 1 1 1 2
  have k1120 := key 1 1 2 0
  have k1121 := key 1 1 2 1
  have k1122 := key 1 1 2 2
  have k1200 := key 1 2 0 0
  have k1201 := key 1 2 0 1
  have k1202 := key 1 2 0 2
  have k1210 := key 1 2 1 0
  have k1211 := key 1 2 1 1
  have k1212 := key 1 2 1 2
  have k1220 := key 1 2 2 0
  have k1221 := key 1 2 2 1
  have k1222 := key 1 2 2 2
  have k2000 := key 2 0 0 0
  have k2002 := key 2 0 0 2
  have k2010 := key 2 0 1 0
  have k2020 := key 2 0 2 0
  have k2100 := key 2 1 0 0
  have k2101 := key 2 1 0 1
  have k2102 := key 2 1 0 2
  have k2110 := key 2 1 1 0
  have k2111 := key 2 1 1 1
  have k2112 := key 2 1 1 2
  have k2120 := key 2 1 2 0
  have k2121 := key 2 1 2 1
  have k2122 := key 2 1 2 2
  have k2200 := key 2 2 0 0
  have k2201 := key 2 2 0 1
  have k2202 := key 2 2 0 2
  have k2210 := key 2 2 1 0
  have k2211 := key 2 2 1 1
  have k2212 := key 2 2 1 2
  have k2220 := key 2 2 2 0
  have k2221 := key 2 2 2 1
  have k2222 := key 2 2 2 2
  simp only [z11, z12, z21, z22, zero_add, add_zero] at k0021 k0111 k0112 k0121 k0212 k0221 k1002 k1021 k1022 k1101 k1110 k1112 k1120 k1121 k1122 k1200 k1201 k1202 k1210 k1211 k1212 k1220 k1221 k1222 k2000 k2002 k2010 k2020 k2100 k2101 k2102 k2110 k2111 k2112 k2120 k2121 k2122 k2200 k2201 k2202 k2210 k2211 k2212 k2220 k2221 k2222
  refine ⟨nu θ, ?_⟩
  have e3 : ∀ a : ZMod 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide
  intro a b c
  rcases e3 a with rfl | rfl | rfl <;> rcases e3 b with rfl | rfl | rfl <;>
    rcases e3 c with rfl | rfl | rfl
  · refine ⟨(1) * z 2 0 0 0, ?_⟩
    simp only [cob2, z11, z12, z21, z22, zero_add, add_zero, nu00, nu01, nu02, nu10, nu11, nu12, nu20, nu21, nu22]
    push_cast
    linear_combination (1 : ℝ) * k2000
  · refine ⟨(-1) * z 1 2 1 0 + (1) * z 2 1 0 0 + (1) * z 2 1 0 2 + (-1) * z 2 1 1 1 + (-1) * z 2 1 1 2 + (1) * z 2 2 0 2 + (-1) * z 2 2 1 2 + (1) * n, ?_⟩
    simp only [cob2, z11, z12, z21, z22, zero_add, add_zero, nu00, nu01, nu02, nu10, nu11, nu12, nu20, nu21, nu22]
    push_cast
    linear_combination (-1 : ℝ) * k1210 + (1 : ℝ) * k2100 + (1 : ℝ) * k2102 + (-1 : ℝ) * k2111 + (-1 : ℝ) * k2112 + (1 : ℝ) * k2202 + (-1 : ℝ) * k2212 + (1 : ℝ) * hn
  · refine ⟨(1) * z 0 2 2 1 + (1) * z 1 2 0 0 + (1) * z 2 0 2 0 + (1) * z 2 1 0 1 + (1) * z 2 1 1 1 + (-1) * z 2 1 2 0 + (-1) * z 2 1 2 1 + (1) * z 2 2 0 1 + (-1) * z 2 2 2 1 + (-1) * n, ?_⟩
    simp only [cob2, z11, z12, z21, z22, zero_add, add_zero, nu00, nu01, nu02, nu10, nu11, nu12, nu20, nu21, nu22]
    push_cast
    linear_combination (1 : ℝ) * k0221 + (1 : ℝ) * k1200 + (1 : ℝ) * k2020 + (1 : ℝ) * k2101 + (1 : ℝ) * k2111 + (-1 : ℝ) * k2120 + (-1 : ℝ) * k2121 + (1 : ℝ) * k2201 + (-1 : ℝ) * k2221 + (-1 : ℝ) * hn
  · refine ⟨(1) * z 2 0 1 0, ?_⟩
    simp only [cob2, z11, z12, z21, z22, zero_add, add_zero, nu00, nu01, nu02, nu10, nu11, nu12, nu20, nu21, nu22]
    push_cast
    linear_combination (1 : ℝ) * k2010
  · refine ⟨(1) * z 0 1 1 1 + (1) * z 0 1 1 2 + (1) * z 2 0 2 0 + (2) * z 2 1 1 1 + (-2) * n, ?_⟩
    simp only [cob2, z11, z12, z21, z22, zero_add, add_zero, nu00, nu01, nu02, nu10, nu11, nu12, nu20, nu21, nu22]
    push_cast
    linear_combination (1 : ℝ) * k0111 + (1 : ℝ) * k0112 + (1 : ℝ) * k2020 + (2 : ℝ) * k2111 + (-2 : ℝ) * hn
  · refine ⟨(1) * z 0 1 2 1 + (-1) * z 1 2 0 0 + (1) * z 2 0 0 2 + (1) * z 2 1 1 1 + (1) * z 2 1 1 2 + (1) * z 2 2 1 2 + (-1) * z 2 2 2 0 + (-1) * n, ?_⟩
    simp only [cob2, z11, z12, z21, z22, zero_add, add_zero, nu00, nu01, nu02, nu10, nu11, nu12, nu20, nu21, nu22]
    push_cast
    linear_combination (1 : ℝ) * k0121 + (-1 : ℝ) * k1200 + (1 : ℝ) * k2002 + (1 : ℝ) * k2111 + (1 : ℝ) * k2112 + (1 : ℝ) * k2212 + (-1 : ℝ) * k2220 + (-1 : ℝ) * hn
  · refine ⟨(1) * z 2 0 2 0, ?_⟩
    simp only [cob2, z11, z12, z21, z22, zero_add, add_zero, nu00, nu01, nu02, nu10, nu11, nu12, nu20, nu21, nu22]
    push_cast
    linear_combination (1 : ℝ) * k2020
  · refine ⟨(-1) * z 0 0 2 1 + (2) * z 0 2 1 2 + (-1) * z 0 2 2 1 + (-1) * z 2 1 0 1 + (-1) * z 2 1 1 1 + (1) * z 2 1 2 1 + (-1) * z 2 2 0 1 + (1) * z 2 2 2 1 + (1) * n, ?_⟩
    simp only [cob2, z11, z12, z21, z22, zero_add, add_zero, nu00, nu01, nu02, nu10, nu11, nu12, nu20, nu21, nu22]
    push_cast
    linear_combination (-1 : ℝ) * k0021 + (2 : ℝ) * k0212 + (-1 : ℝ) * k0221 + (-1 : ℝ) * k2101 + (-1 : ℝ) * k2111 + (1 : ℝ) * k2121 + (-1 : ℝ) * k2201 + (1 : ℝ) * k2221 + (1 : ℝ) * hn
  · refine ⟨(-1) * z 0 1 1 1 + (-1) * z 0 1 1 2 + (1) * z 0 2 2 1 + (-2) * z 2 1 1 1 + (2) * n, ?_⟩
    simp only [cob2, z11, z12, z21, z22, zero_add, add_zero, nu00, nu01, nu02, nu10, nu11, nu12, nu20, nu21, nu22]
    push_cast
    linear_combination (-1 : ℝ) * k0111 + (-1 : ℝ) * k0112 + (1 : ℝ) * k0221 + (-2 : ℝ) * k2111 + (2 : ℝ) * hn
  · refine ⟨(1) * z 1 0 0 2 + (-1) * z 2 1 0 0 + (-1) * z 2 1 0 1, ?_⟩
    simp only [cob2, z11, z12, z21, z22, zero_add, add_zero, nu00, nu01, nu02, nu10, nu11, nu12, nu20, nu21, nu22]
    push_cast
    linear_combination (1 : ℝ) * k1002 + (-1 : ℝ) * k2100 + (-1 : ℝ) * k2101
  · refine ⟨(-1) * z 1 2 1 0 + (-1) * z 2 1 1 1 + (-1) * z 2 1 1 2 + (1) * z 2 2 0 2 + (-1) * z 2 2 1 2 + (1) * n, ?_⟩
    simp only [cob2, z11, z12, z21, z22, zero_add, add_zero, nu00, nu01, nu02, nu10, nu11, nu12, nu20, nu21, nu22]
    push_cast
    linear_combination (-1 : ℝ) * k1210 + (-1 : ℝ) * k2111 + (-1 : ℝ) * k2112 + (1 : ℝ) * k2202 + (-1 : ℝ) * k2212 + (1 : ℝ) * hn
  · refine ⟨(1) * z 1 0 2 1 + (1) * z 1 0 2 2 + (-1) * z 1 1 2 2 + (1) * z 2 0 2 0 + (1) * z 2 2 0 2 + (-1) * z 2 2 1 2 + (-1) * z 2 2 2 2 + (-1) * n, ?_⟩
    simp only [cob2, z11, z12, z21, z22, zero_add, add_zero, nu00, nu01, nu02, nu10, nu11, nu12, nu20, nu21, nu22]
    push_cast
    linear_combination (1 : ℝ) * k1021 + (1 : ℝ) * k1022 + (-1 : ℝ) * k1122 + (1 : ℝ) * k2020 + (1 : ℝ) * k2202 + (-1 : ℝ) * k2212 + (-1 : ℝ) * k2222 + (-1 : ℝ) * hn
  · refine ⟨(1) * z 1 1 0 1 + (-1) * z 2 2 0 0 + (-1) * z 2 2 0 2, ?_⟩
    simp only [cob2, z11, z12, z21, z22, zero_add, add_zero, nu00, nu01, nu02, nu10, nu11, nu12, nu20, nu21, nu22]
    push_cast
    linear_combination (1 : ℝ) * k1101 + (-1 : ℝ) * k2200 + (-1 : ℝ) * k2202
  · refine ⟨(-1) * z 2 2 2 0 + (-1) * z 2 2 2 1 + (-1) * z 2 2 2 2 + (1) * n, ?_⟩
    simp only [cob2, z11, z12, z21, z22, zero_add, add_zero, nu00, nu01, nu02, nu10, nu11, nu12, nu20, nu21, nu22]
    push_cast
    linear_combination (-1 : ℝ) * k2220 + (-1 : ℝ) * k2221 + (-1 : ℝ) * k2222 + (1 : ℝ) * hn
  · refine ⟨(1) * z 1 1 2 0 + (1) * z 1 1 2 1 + (-1) * z 2 2 0 2 + (1) * z 2 2 1 2 + (-1) * z 2 2 2 2 + (-1) * n, ?_⟩
    simp only [cob2, z11, z12, z21, z22, zero_add, add_zero, nu00, nu01, nu02, nu10, nu11, nu12, nu20, nu21, nu22]
    push_cast
    linear_combination (1 : ℝ) * k1120 + (1 : ℝ) * k1121 + (-1 : ℝ) * k2202 + (1 : ℝ) * k2212 + (-1 : ℝ) * k2222 + (-1 : ℝ) * hn
  · refine ⟨(1) * z 1 2 0 0 + (1) * z 1 2 0 1 + (1) * z 2 1 0 2 + (1) * z 2 2 0 2 + (1) * z 2 2 2 0, ?_⟩
    simp only [cob2, z11, z12, z21, z22, zero_add, add_zero, nu00, nu01, nu02, nu10, nu11, nu12, nu20, nu21, nu22]
    push_cast
    linear_combination (1 : ℝ) * k1200 + (1 : ℝ) * k1201 + (1 : ℝ) * k2102 + (1 : ℝ) * k2202 + (1 : ℝ) * k2220
  · refine ⟨(1) * z 1 2 1 0 + (1) * z 1 2 1 1 + (1) * z 1 2 1 2 + (2) * z 2 2 2 1, ?_⟩
    simp only [cob2, z11, z12, z21, z22, zero_add, add_zero, nu00, nu01, nu02, nu10, nu11, nu12, nu20, nu21, nu22]
    push_cast
    linear_combination (1 : ℝ) * k1210 + (1 : ℝ) * k1211 + (1 : ℝ) * k1212 + (2 : ℝ) * k2221
  · refine ⟨(1) * z 1 2 2 0 + (1) * z 1 2 2 1 + (1) * z 1 2 2 2 + (2) * z 2 2 2 2, ?_⟩
    simp only [cob2, z11, z12, z21, z22, zero_add, add_zero, nu00, nu01, nu02, nu10, nu11, nu12, nu20, nu21, nu22]
    push_cast
    linear_combination (1 : ℝ) * k1220 + (1 : ℝ) * k1221 + (1 : ℝ) * k1222 + (2 : ℝ) * k2222
  · refine ⟨(1) * z 1 1 2 0 + (-1) * z 1 2 0 2 + (-1) * z 2 1 0 0 + (-1) * z 2 1 0 1 + (-1) * z 2 2 0 1, ?_⟩
    simp only [cob2, z11, z12, z21, z22, zero_add, add_zero, nu00, nu01, nu02, nu10, nu11, nu12, nu20, nu21, nu22]
    push_cast
    linear_combination (1 : ℝ) * k1120 + (-1 : ℝ) * k1202 + (-1 : ℝ) * k2100 + (-1 : ℝ) * k2101 + (-1 : ℝ) * k2201
  · refine ⟨(-1) * z 2 1 1 0 + (-1) * z 2 1 1 1 + (-1) * z 2 1 1 2 + (-1) * z 2 2 1 0 + (-1) * z 2 2 1 2 + (1) * n, ?_⟩
    simp only [cob2, z11, z12, z21, z22, zero_add, add_zero, nu00, nu01, nu02, nu10, nu11, nu12, nu20, nu21, nu22]
    push_cast
    linear_combination (-1 : ℝ) * k2110 + (-1 : ℝ) * k2111 + (-1 : ℝ) * k2112 + (-1 : ℝ) * k2210 + (-1 : ℝ) * k2212 + (1 : ℝ) * hn
  · refine ⟨(1) * z 1 1 1 0 + (1) * z 1 1 1 2 + (-1) * z 1 2 2 2 + (-1) * z 2 1 2 0 + (-1) * z 2 1 2 1 + (-1) * n, ?_⟩
    simp only [cob2, z11, z12, z21, z22, zero_add, add_zero, nu00, nu01, nu02, nu10, nu11, nu12, nu20, nu21, nu22]
    push_cast
    linear_combination (1 : ℝ) * k1110 + (1 : ℝ) * k1112 + (-1 : ℝ) * k1222 + (-1 : ℝ) * k2120 + (-1 : ℝ) * k2121 + (-1 : ℝ) * hn
  · refine ⟨(1) * z 2 1 0 0 + (1) * z 2 1 0 1 + (1) * z 2 1 0 2, ?_⟩
    simp only [cob2, z11, z12, z21, z22, zero_add, add_zero, nu00, nu01, nu02, nu10, nu11, nu12, nu20, nu21, nu22]
    push_cast
    linear_combination (1 : ℝ) * k2100 + (1 : ℝ) * k2101 + (1 : ℝ) * k2102
  · refine ⟨(1) * z 2 1 1 0 + (1) * z 2 1 1 1 + (1) * z 2 1 1 2, ?_⟩
    simp only [cob2, z11, z12, z21, z22, zero_add, add_zero, nu00, nu01, nu02, nu10, nu11, nu12, nu20, nu21, nu22]
    push_cast
    linear_combination (1 : ℝ) * k2110 + (1 : ℝ) * k2111 + (1 : ℝ) * k2112
  · refine ⟨(1) * z 2 1 2 0 + (1) * z 2 1 2 1 + (1) * z 2 1 2 2, ?_⟩
    simp only [cob2, z11, z12, z21, z22, zero_add, add_zero, nu00, nu01, nu02, nu10, nu11, nu12, nu20, nu21, nu22]
    push_cast
    linear_combination (1 : ℝ) * k2120 + (1 : ℝ) * k2121 + (1 : ℝ) * k2122
  · refine ⟨(1) * z 2 2 0 0 + (1) * z 2 2 0 1 + (1) * z 2 2 0 2, ?_⟩
    simp only [cob2, z11, z12, z21, z22, zero_add, add_zero, nu00, nu01, nu02, nu10, nu11, nu12, nu20, nu21, nu22]
    push_cast
    linear_combination (1 : ℝ) * k2200 + (1 : ℝ) * k2201 + (1 : ℝ) * k2202
  · refine ⟨(1) * z 2 2 1 0 + (1) * z 2 2 1 1 + (1) * z 2 2 1 2, ?_⟩
    simp only [cob2, z11, z12, z21, z22, zero_add, add_zero, nu00, nu01, nu02, nu10, nu11, nu12, nu20, nu21, nu22]
    push_cast
    linear_combination (1 : ℝ) * k2210 + (1 : ℝ) * k2211 + (1 : ℝ) * k2212
  · refine ⟨(1) * z 2 2 2 0 + (1) * z 2 2 2 1 + (1) * z 2 2 2 2, ?_⟩
    simp only [cob2, z11, z12, z21, z22, zero_add, add_zero, nu00, nu01, nu02, nu10, nu11, nu12, nu20, nu21, nu22]
    push_cast
    linear_combination (1 : ℝ) * k2220 + (1 : ℝ) * k2221 + (1 : ℝ) * k2222

lemma upper : Determines ({(1, 1, 1), (2, 2, 2)} : Finset (ZMod 3 × ZMod 3 × ZMod 3)) := by
  intro φ ψ hφ hψ hS
  choose zφ hzφ using hφ
  choose zψ hzψ using hψ
  obtain ⟨n1, hn1⟩ := hS (1, 1, 1) (by simp)
  obtain ⟨n2, hn2⟩ := hS (2, 2, 2) (by simp)
  dsimp only at hn1 hn2
  obtain ⟨ν, hν⟩ := core (fun a b c => φ a b c - ψ a b c) (fun a b c d => zφ a b c d - zψ a b c d)
    (fun a b c d => by push_cast; linear_combination hzφ a b c d - hzψ a b c d) (n1 + n2)
    (by push_cast; linear_combination hn1 + hn2)
  exact ⟨ν, hν⟩

theorem solution :
    sInf {k : ℕ | ∃ S : Finset (ZMod 3 × ZMod 3 × ZMod 3), S.card = k ∧ Determines S} = 2 := by
  have h2 : 2 ∈ {k : ℕ | ∃ S : Finset (ZMod 3 × ZMod 3 × ZMod 3), S.card = k ∧ Determines S} :=
    ⟨{(1, 1, 1), (2, 2, 2)}, by decide, upper⟩
  apply le_antisymm (Nat.sInf_le h2)
  apply le_csInf ⟨2, h2⟩
  rintro k ⟨S, rfl, hS⟩
  by_contra hlt
  obtain ⟨s, hs⟩ := Finset.card_le_one_iff_subset_singleton.mp (by omega : S.card ≤ 1)
  exact not_det_single s (det_mono hS hs)

end OMA.P_mo_478508

theorem OMA.solution : type_of% @OMA.S_mo_478508.main := OMA.P_mo_478508.solution
