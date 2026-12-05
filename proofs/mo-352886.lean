import OMAStatements.S_mo_352886
import Mathlib

-- Proof of mo-352886 with c = 1/16.
-- Credit: @t1c1
-- Author: Thomas Ciszek
-- For odd p take a, b with a² + b² = -1 and u = (1, a, b, 0), w = (1, -a, -b, 0), z = (0, b, -a, 1)
-- in 𝔽_p^4; u, w, z are isotropic, z is orthogonal to u and w, and u · w = 2. The vectors
-- v = P (u + r w) + α z with P ≠ 0, 1 ≤ r ≤ (p - 1)/2 satisfy v · v' = 2 P P' (r + r') ≠ 0, and
-- there are (p - 1) ((p - 1)/2) p of them. Every vector of ℤ_{p²}^4 reducing to one of them is in E,
-- so |E| = p^4 (p - 1) ((p - 1)/2) p > p^7 / 16 and 0 ∉ Π(E). For p = 2 the vectors reducing to
-- (1, 0, 0, 0) give |E| = 16 > 2^7 / 16.

namespace OMA.P_mo_352886

open OMA.S_mo_352886 Finset

/-- Lift a residue vector mod `p` to `ℤ_{p²}^4`, choosing the digits `k` of the second place. -/
def lift (p : ℕ) (s : Fin 4 → ZMod p) (k : Fin 4 → Fin p) : Fin 4 → ZMod (p ^ 2) :=
  fun i => (((s i).val + p * (k i).val : ℕ) : ZMod (p ^ 2))

theorem cast_lift {p : ℕ} [NeZero p] (s : Fin 4 → ZMod p) (k : Fin 4 → Fin p) (i : Fin 4) :
    ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p) (lift p s k i) = s i := by
  simp only [lift]
  rw [map_natCast]
  simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val]

theorem lift_injective {p : ℕ} [NeZero p] :
    Function.Injective (fun sk : (Fin 4 → ZMod p) × (Fin 4 → Fin p) => lift p sk.1 sk.2) := by
  rintro ⟨s, k⟩ ⟨s', k'⟩ h
  simp only at h
  have hp : 0 < p := Nat.pos_of_neZero p
  have hs : s = s' := by
    funext i
    have := congrArg (fun x => ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p) (x i)) h
    simpa only [cast_lift] using this
  subst hs
  have hk : k = k' := by
    funext i
    have hi := congrFun h i
    simp only [lift] at hi
    have hlt : ∀ (a : ZMod p) (b : Fin p), a.val + p * b.val < p ^ 2 := by
      intro a b
      have ha := ZMod.val_lt a
      have hb := b.isLt
      nlinarith
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (hlt _ _), Nat.mod_eq_of_lt (hlt _ _)] at hi
    have : p * (k i).val = p * (k' i).val := Nat.add_left_cancel hi
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left hp this)
  rw [hk]

/-- From a set `S ⊆ 𝔽_p^4` with no zero dot product, the set of all its lifts. -/
theorem from_mod_p {p : ℕ} [NeZero p] (S : Finset (Fin 4 → ZMod p))
    (hS : ∀ v ∈ S, ∀ w ∈ S, ∑ i, v i * w i ≠ 0) :
    ∃ E : Finset (Fin 4 → ZMod (p ^ 2)), E.card = S.card * p ^ 4 ∧ dotSet E ≠ Set.univ := by
  refine ⟨(S ×ˢ (univ : Finset (Fin 4 → Fin p))).image (fun sk => lift p sk.1 sk.2), ?_, ?_⟩
  · rw [card_image_of_injective _ lift_injective, card_product, card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin]
  · intro hall
    have h0 : (0 : ZMod (p ^ 2)) ∈ dotSet ((S ×ˢ (univ : Finset (Fin 4 → Fin p))).image
        (fun sk => lift p sk.1 sk.2)) := by rw [hall]; trivial
    obtain ⟨x, hx, y, hy, hxy⟩ := h0
    obtain ⟨⟨s, k⟩, hsk, rfl⟩ := mem_image.mp hx
    obtain ⟨⟨s', k'⟩, hsk', rfl⟩ := mem_image.mp hy
    have := congrArg (ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p)) hxy
    simp only [map_sum, map_mul, map_zero, cast_lift] at this
    exact hS s (mem_product.mp hsk).1 s' (mem_product.mp hsk').1 this

/-- The construction modulo an odd prime: `v = P (u + r w) + α z` with `u, w, z` built from
`a² + b² = -1`, so that `v · v' = 2 P P' (r + r')`. -/
def vec {p : ℕ} (a b P r α : ZMod p) : Fin 4 → ZMod p :=
  ![P + P * r, P * a - P * r * a + α * b, P * b - P * r * b - α * a, α]

theorem vec_dot {p : ℕ} {a b : ZMod p} (hab : a ^ 2 + b ^ 2 = -1) (P r α P' r' α' : ZMod p) :
    ∑ i, vec a b P r α i * vec a b P' r' α' i = 2 * P * P' * (r + r') := by
  simp [vec, Fin.sum_univ_four]
  linear_combination (P * P' * (1 - (r + r') + r * r') + α * α') * hab

/-- The parameter set: `P ≠ 0`, `1 ≤ m ≤ (p - 1) / 2`, any `α`. -/
def Dset (p : ℕ) [NeZero p] : Finset (ZMod p × ℕ × ZMod p) :=
  ((univ : Finset (ZMod p)).filter (· ≠ 0)) ×ˢ (Icc 1 ((p - 1) / 2) ×ˢ (univ : Finset (ZMod p)))

theorem mem_D {p : ℕ} [NeZero p] {x : ZMod p × ℕ × ZMod p} (hx : x ∈ Dset p) :
    x.1 ≠ 0 ∧ 1 ≤ x.2.1 ∧ x.2.1 ≤ (p - 1) / 2 := by
  simp only [Dset, mem_product, mem_filter, mem_univ, true_and, mem_Icc, and_true] at hx
  exact ⟨hx.1, hx.2.1, hx.2.2⟩

theorem card_D (p : ℕ) [NeZero p] : (Dset p).card = (p - 1) * ((p - 1) / 2) * p := by
  have h1 : ((univ : Finset (ZMod p)).filter (· ≠ 0)).card = p - 1 := by
    rw [filter_ne', card_erase_of_mem (mem_univ _), card_univ, ZMod.card]
  simp only [Dset, card_product, h1, Nat.card_Icc, card_univ, ZMod.card]
  rw [show (p - 1) / 2 + 1 - 1 = (p - 1) / 2 by omega]
  ring

theorem odd_case (p : ℕ) [hp : Fact p.Prime] (hodd : p ≠ 2) :
    ∃ S : Finset (Fin 4 → ZMod p), (∀ v ∈ S, ∀ w ∈ S, ∑ i, v i * w i ≠ 0) ∧
      S.card = (p - 1) * ((p - 1) / 2) * p := by
  obtain ⟨a, b, hab⟩ := ZMod.sq_add_sq p (-1)
  have hp2 : 2 < p := lt_of_le_of_ne hp.out.two_le (Ne.symm hodd)
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    have := Nat.le_of_dvd (by norm_num) this
    omega
  let f : ZMod p × ℕ × ZMod p → Fin 4 → ZMod p := fun x => vec a b x.1 (x.2.1 : ZMod p) x.2.2
  have hcast : ∀ x ∈ Dset p, ∀ y ∈ Dset p, ((x.2.1 : ZMod p) + (y.2.1 : ZMod p)) ≠ 0 := by
    intro x hx y hy
    obtain ⟨_, h1, h2'⟩ := mem_D hx
    obtain ⟨_, h1', h2''⟩ := mem_D hy
    rw [← Nat.cast_add]
    intro h
    rw [ZMod.natCast_eq_zero_iff] at h
    have := Nat.le_of_dvd (by omega) h
    omega
  have hinj : Set.InjOn f (Dset p) := by
    rintro ⟨P, m, α⟩ hx ⟨P', m', α'⟩ hx' hf
    obtain ⟨hP0, hm1, hm2⟩ := mem_D hx
    obtain ⟨_, hm1', hm2'⟩ := mem_D hx'
    simp only at hP0 hm1 hm2 hm1' hm2'
    have e0 := congrFun hf 0
    have e1 := congrFun hf 1
    have e2 := congrFun hf 2
    have e3 := congrFun hf 3
    simp [f, vec] at e0 e1 e2 e3
    have hP2 : 2 * P = 2 * P' := by
      linear_combination e0 - a * e1 - b * e2 +
        (P * (1 - (m : ZMod p)) - P' * (1 - (m' : ZMod p))) * hab
    have hP : P = P' := mul_left_cancel₀ h2 hP2
    subst hP
    have hm : (m : ZMod p) = (m' : ZMod p) := by
      have : P * (m : ZMod p) = P * (m' : ZMod p) := by linear_combination e0
      exact mul_left_cancel₀ hP0 this
    have hmm : m = m' := by
      rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)] at hm
      exact hm
    subst hmm
    rw [e3]
  refine ⟨(Dset p).image f, ?_, ?_⟩
  · intro v hv w hw
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hv
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hw
    simp only [f]
    rw [vec_dot hab]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero h2 (mem_D hx).1) (mem_D hy).1) (hcast x hx y hy)
  · rw [card_image_of_injOn hinj, card_D]

end OMA.P_mo_352886

theorem OMA.solution : type_of% @OMA.S_mo_352886.main := by
  refine ⟨1 / 16, by norm_num, fun p hp => ?_⟩
  have := Fact.mk hp
  by_cases h2 : p = 2
  · subst h2
    obtain ⟨E, hcard, hE⟩ := OMA.P_mo_352886.from_mod_p ({![1, 0, 0, 0]} : Finset (Fin 4 → ZMod 2)) (by simp [Fin.sum_univ_four])
    refine ⟨E, ?_, hE⟩
    rw [hcard]
    norm_num
  · obtain ⟨S, hS, hScard⟩ := OMA.P_mo_352886.odd_case p h2
    obtain ⟨E, hcard, hE⟩ := OMA.P_mo_352886.from_mod_p S hS
    refine ⟨E, ?_, hE⟩
    have hp3 : 3 ≤ p := by have := hp.two_le; omega
    have hdiv : (p - 1) / 2 * 2 = p - 1 := by
      have : p % 2 = 1 := by
        rcases Nat.Prime.eq_two_or_odd hp with h | h
        · exact absurd h h2
        · exact h
      omega
    have key : p ^ 7 < 16 * ((p - 1) * ((p - 1) / 2) * p * p ^ 4) := by
      have h8 : p ^ 2 < 8 * (p - 1) ^ 2 := by
        zify [show 1 ≤ p by omega]
        nlinarith
      have hsq : (p - 1) * ((p - 1) / 2) * 2 = (p - 1) ^ 2 := by rw [mul_assoc, hdiv, sq]
      have e : 16 * ((p - 1) * ((p - 1) / 2) * p * p ^ 4) =
          8 * ((p - 1) * ((p - 1) / 2) * 2) * p ^ 5 := by ring
      rw [e, hsq, show p ^ 7 = p ^ 2 * p ^ 5 by ring]
      exact Nat.mul_lt_mul_of_pos_right h8 (by positivity)
    have hk : ((p : ℝ) ^ 7) < 16 * ((E.card : ℕ) : ℝ) := by
      rw [hcard, hScard]
      exact_mod_cast key
    linarith
