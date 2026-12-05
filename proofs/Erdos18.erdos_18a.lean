import FormalConjectures.ErdosProblems.«18»
import Mathlib

/-!
# Short divisor sums for infinitely many practical numbers

We extend practical numbers by blocks of primes. A greedy average controls
collisions for the two halves of the old prime set, so a Fourier bound gives
a four-term residue cover at each step.

The construction follows Wouter van Doorn and GPT-6 Astra Pro, Practical numbers
and Egyptian fractions, building on work by Liam Price and GPT-5.6 Sol Pro.
See https://github.com/Woett/ChatGPT-s-note-on-Erdos18.
-/

open Finset Filter Real
open scoped BigOperators ComplexConjugate

namespace Short18
noncomputable section

-- An extension step can adjoin a block of primes while increasing the cost by four.
def Good (S : Finset ℕ) : Prop :=
  ∀ p ∈ S, p.Prime ∧ Odd p ∧ p ≤ S.card ^ 20

def Cover (V A : ℕ) : Prop :=
  ∀ m : ℕ, ∃ z : Fin 4 → ℕ, (∀ i, z i ∣ V) ∧ m ≡ (∑ i, 2 ^ i.val * z i) [MOD A]

def Rep (n L : ℕ) : Prop :=
  ∀ m ≤ n, ∃ D : Finset ℕ, D ⊆ n.divisors ∧ D.card ≤ L ∧ D.sum id = m

lemma rep_bound {n L : ℕ} (h : Rep n L) : n.IsPractical ∧ Erdos18.practicalH n ≤ L := by
  refine ⟨fun m hm ↦ ?_, Finset.sup_le fun m hm ↦ ?_⟩
  · obtain ⟨D, hD, _, hs⟩ := h m hm
    exact ⟨D, hD, hs.symm⟩
  · obtain ⟨D, hD, hL, hs⟩ := h m (mem_Icc.1 hm).2
    apply le_trans (Nat.sInf_le (m := D.card) ?_) hL
    exact ⟨D, hD, rfl, D, subset_rfl, hs.symm⟩

lemma lift {n A L B : ℕ} (hn : 0 < n) (hA : 0 < A) (h : Rep n L)
    (hr : ∀ m : ℕ, ∃ D : Finset ℕ, D ⊆ n.divisors ∧ D.card ≤ B ∧ D.sum id ≤ n ∧
      (∀ d ∈ D, ¬ A ∣ d) ∧ m ≡ D.sum id [MOD A]) :
    Rep (A * n) (L + B) := by
  have ha := (Nat.mul_pos hA hn).ne'
  have hsub := Nat.divisors_subset_of_dvd ha (dvd_mul_left n A)
  intro m hm
  by_cases hmn : m ≤ n
  · obtain ⟨D, hD, hL, hs⟩ := h m hmn
    exact ⟨D, hD.trans hsub, by omega, hs⟩
  obtain ⟨D, hD, hB, hs, hnot, hmod⟩ := hr m
  obtain ⟨q, hq⟩ := (Nat.modEq_iff_dvd' (by omega : D.sum id ≤ m)).1 hmod.symm
  obtain ⟨F, hF, hL, hf⟩ := h q (Nat.le_of_mul_le_mul_left (by omega) hA)
  let f : ℕ ↪ ℕ := ⟨(A * ·), fun _ _ ↦ Nat.eq_of_mul_eq_mul_left hA⟩
  have hdj : Disjoint D (F.map f) := disjoint_left.2 fun d hd he ↦ by
    obtain ⟨x, _, rfl⟩ := mem_map.1 he
    exact hnot _ hd (dvd_mul_right A x)
  refine ⟨D ∪ F.map f, union_subset (hD.trans hsub) ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_map.1 hx
    exact Nat.mem_divisors.2 ⟨Nat.mul_dvd_mul_left A (Nat.dvd_of_mem_divisors (hF hy)), ha⟩
  · rw [card_union_of_disjoint hdj, card_map]
    omega
  · rw [sum_union hdj, sum_map]
    change D.sum id + (∑ x ∈ F, A * x) = m
    rw [← mul_sum]
    change D.sum id + A * F.sum id = m
    rw [hf]
    omega

lemma prod_pos_prime {S : Finset ℕ} (h : ∀ p ∈ S, p.Prime) : 0 < S.prod id :=
  prod_pos fun p hp ↦ (h p hp).pos

lemma prod_odd {S : Finset ℕ} (h : ∀ p ∈ S, Odd p) : Odd (S.prod id) := by
  rw [← Nat.not_even_iff_odd, even_iff_two_dvd, Nat.prime_two.prime.dvd_finsetProd_iff id]
  exact fun ⟨p, hp, hd⟩ ↦ (h p hp).not_two_dvd_nat hd

lemma prod_one_lt {S : Finset ℕ} (h : ∀ p ∈ S, p.Prime) (hS : S.Nonempty) :
    1 < S.prod id := by
  obtain ⟨p, hp⟩ := hS
  exact (h p hp).one_lt.trans_le (Nat.le_of_dvd (prod_pos_prime h) (dvd_prod_of_mem id hp))

lemma prod_coprime {S T : Finset ℕ} (h : Disjoint S T)
    (hS : ∀ p ∈ S, p.Prime) (hT : ∀ p ∈ T, p.Prime) :
    (S.prod id).Coprime (T.prod id) := by
  apply Nat.coprime_prod_right_iff.2
  intro p hp
  rw [Nat.coprime_prod_left_iff]
  exact fun q hq ↦ (Nat.coprime_primes (hS q hq) (hT p hp)).2
    (fun e ↦ disjoint_left.1 h hq (e ▸ hp))

lemma lift_four {A V E L : ℕ} (hA : 1 < A) (hV : 0 < V)
    (hVo : Odd V) (hAo : Odd A) (hAV : A.Coprime V) (hE : 16 ∣ E) (hEp : 0 < E)
    (h : Rep (E * V) L) (hc : Cover V A) : Rep (E * (V * A)) (L + 4) := by
  rw [show E * (V * A) = A * (E * V) by ring]
  apply lift (by positivity) (by omega) h
  intro m
  obtain ⟨z, hz, hm⟩ := hc m
  let f (i : Fin 4) := 2 ^ i.val * z i
  have hf (i : Fin 4) : padicValNat 2 (f i) = i.val := by
    rw [show f i = 2^i.val * z i from rfl,
      padicValNat_base_pow_mul (by decide) (Nat.pos_of_dvd_of_pos (hz i) hV).ne']
    simp [padicValNat.eq_zero_of_not_dvd (fun hd ↦ hVo.not_two_dvd_nat (hd.trans (hz i)))]
  have hinj : Function.Injective f := fun i j he ↦ Fin.ext (by rw [← hf i, ← hf j, he])
  let D := univ.image f
  have hs : D.sum id = ∑ i, f i := sum_image hinj.injOn
  refine ⟨D, ?_, by simp [D, card_image_of_injective _ hinj], ?_, ?_, hs ▸ hm⟩
  · intro d hd
    obtain ⟨i, _, rfl⟩ := mem_image.1 hd
    exact Nat.mem_divisors.2 ⟨Nat.mul_dvd_mul ((pow_dvd_pow 2 (by omega : i.val ≤ 4)).trans hE) (hz i), by positivity⟩
  · rw [hs]
    calc
      _ ≤ ∑ i : Fin 4, 2 ^ i.val * V :=
        sum_le_sum fun i _ ↦ Nat.mul_le_mul_left _ (Nat.le_of_dvd hV (hz i))
      _ = 15 * V := by rw [← sum_mul]; rfl
      _ ≤ _ := Nat.mul_le_mul_right _ ((by decide : 15 ≤ 16).trans (Nat.le_of_dvd hEp hE))
  · intro d hd ha
    obtain ⟨i, _, rfl⟩ := mem_image.1 hd
    have hc := (((Nat.coprime_two_left.2 hAo).symm.pow_right i.val).mul_right
      (hAV.of_dvd_right (hz i))).of_dvd_right ha
    simp [Nat.coprime_self, hA.ne'] at hc

def increment (k : ℕ) : ℕ := ⌊(k : ℝ) / (1000 * log (k : ℝ))⌋₊

lemma log_two_half : (1 / 2 : ℝ) ≤ log 2 := by linarith [log_two_gt_d9]

lemma log_small : ∀ᶠ k : ℕ in atTop, log (k : ℝ) ≤ k / 2000 := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (isLittleO_log_id_atTop.bound (by norm_num : (0 : ℝ) < 1 / 2000))] with k h
  simp only [id_eq, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ (k : ℝ))] at h
  linarith [le_abs_self (log (k : ℝ))]

lemma tendsto_log_nat : Tendsto (fun k : ℕ ↦ log (k : ℝ)) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

lemma eventually_increment : ∀ᶠ k : ℕ in atTop, 10 ≤ k ∧ 0 < increment k ∧ increment k ≤ k ∧
    (∀ s ≤ increment k, ((2 : ℝ) ^ (k / 2))⁻¹ ≤ (1 / (k : ℝ)^17)^s) ∧
    (1 : ℝ) ≤ 2000 * (log ((k + increment k : ℕ) : ℝ)^2 - log (k : ℝ)^2) := by
  filter_upwards [log_small, eventually_ge_atTop (10 : ℕ),
    tendsto_log_nat.eventually (eventually_ge_atTop (1 : ℝ))] with k hk hk₀ hl
  let t := increment k
  let x := (k : ℝ) / (1000 * log (k : ℝ))
  have hk' : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hp : 0 < 1000 * log (k : ℝ) := by linarith
  have h2 : 2 ≤ x := (le_div_iff₀ hp).2 (by linarith)
  have hf : (t : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hf' : x < (t : ℝ) + 1 := Nat.lt_floor_add_one x
  have hmul := (le_div_iff₀ hp).1 hf
  have hmul' : (k : ℝ) ≤ (2 * (t : ℝ)) * (1000 * log (k : ℝ)) :=
    (div_le_iff₀ hp).1 (show x ≤ 2 * (t : ℝ) by linarith)
  have htk : (t : ℝ) ≤ k := hf.trans (div_le_self hk'.le (by linarith))
  refine ⟨hk₀, by exact_mod_cast (show (0 : ℝ) < t by linarith), by exact_mod_cast htk, ?_, ?_⟩
  · intro s hs
    have hs' : (s : ℝ) ≤ t := by exact_mod_cast hs
    have hsl := (mul_le_mul_of_nonneg_right hs' hp.le).trans hmul
    have hhalf : (k : ℝ) ≤ 4 * ((k / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : k ≤ 4 * (k / 2))
    have hhalf' := mul_le_mul_of_nonneg_left log_two_half (Nat.cast_nonneg (k / 2))
    rw [div_pow, one_pow, ← pow_mul, one_div]
    apply inv_anti₀ (by positivity)
    apply (log_le_log_iff (by positivity) (by positivity)).1
    rw [log_pow, log_pow]
    push_cast
    linarith
  · have hd : (t : ℝ)/(2*k) ≤ log ((k+t : ℕ) : ℝ) - log (k : ℝ) := by
      rw [Nat.cast_add]
      have hpos : 0 < (k : ℝ)+t := by positivity
      have hlog := one_sub_inv_le_log_of_pos (div_pos hpos hk')
      rw [log_div hpos.ne' hk'.ne', inv_div] at hlog
      refine (div_le_div_of_nonneg_left (Nat.cast_nonneg t) hpos (by linarith)).trans ?_
      have he : (t : ℝ)/((k : ℝ)+t) = 1 - (k : ℝ)/((k : ℝ)+t) := by field_simp; ring
      rwa [he]
    have he : (1 / 4000 : ℝ) ≤ log (k : ℝ) * ((t : ℝ)/(2*k)) := by
      field_simp
      linarith
    have hf := he.trans (mul_le_mul_of_nonneg_left hd (by linarith : 0 ≤ log (k : ℝ)))
    nlinarith [sq_nonneg (log ((k + t : ℕ) : ℝ) - log (k : ℝ))]


def candidates (k : ℕ) (S : Finset ℕ) : Finset ℕ :=
  (Nat.primesLE (k ^ 20)).erase 2 \ S

lemma mem_candidates {k p : ℕ} {S : Finset ℕ} :
    p ∈ candidates k S ↔ p.Prime ∧ p ≠ 2 ∧ p ≤ k ^ 20 ∧ p ∉ S := by
  simp only [candidates, Finset.mem_sdiff, mem_erase, Nat.mem_primesLE]
  tauto

lemma eventually_candidates : ∀ᶠ k : ℕ in atTop, ∀ S : Finset ℕ, S.card ≤ k →
    22 * k ^ 19 ≤ (candidates k S).card := by
  filter_upwards [log_small, eventually_ge_atTop (10 : ℕ)] with k hs hk S hS
  let x := k ^ 20
  have hkR : (10 : ℝ) ≤ k := by exact_mod_cast hk
  have hx : (x : ℝ) = (k : ℝ)^20 := by simp [x]
  have hx2 : (2 : ℝ) ≤ x := by
    exact_mod_cast ((by decide : 2 ≤ (10 : ℕ)^20).trans (Nat.pow_le_pow_left hk 20))
  have hl : 0 < log (x : ℝ) := log_pos (by linarith)
  have hadd := log_le_log (by positivity : (0 : ℝ) < (x : ℝ) + 1)
    (show (x : ℝ) + 1 ≤ 2*x by linarith)
  rw [log_mul (by norm_num) (by positivity)] at hadd
  have hlog := log_le_log (by norm_num : (0 : ℝ) < 2) hx2
  have ha : (24 * (k : ℝ)^19 + 2) * log (x : ℝ) ≤ (x : ℝ) * log 2 := calc
    _ ≤ (26 * (k : ℝ)^19) * (20 * ((k : ℝ) / 2000)) := by
      refine mul_le_mul (by linarith [one_le_pow₀ (by linarith : (1 : ℝ) ≤ k) (n := 19)])
        ?_ hl.le (by positivity)
      rw [hx, log_pow]
      norm_num
      linarith
    _ = (x : ℝ) * (13 / 50) := by rw [hx]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [log_two_half]) (Nat.cast_nonneg x)
  have hb := Chebyshev.pi_ge x
  rw [div_le_iff₀ hl] at hb
  have hc : (24 * (k : ℝ)^19) ≤ x.primeCounting :=
    le_of_mul_le_mul_right (by linarith only [ha, hb, hadd, hlog]) hl
  have hd : 24 * k ^ 19 ≤ (Nat.primesLE x).card := by
    rw [Nat.primesLE_card_eq_primeCounting]
    exact_mod_cast hc
  have he := card_le_card_sdiff_add_card (s := (Nat.primesLE x).erase 2) (t := S)
  have hg := pred_card_le_card_erase (s := Nat.primesLE x) (a := 2)
  have h' : k ≤ k ^ 19 := Nat.le_self_pow (by decide) _
  change 22 * k ^ 19 ≤ ((Nat.primesLE x).erase 2 \ S).card
  omega

lemma bad_primes {k : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) {m : ℕ} (hm : 0 < m)
    (hb : m ≤ (k ^ 20)^k) : (P.filter (· ∣ m)).card ≤ 20 * k^2 := by
  let T := P.filter (· ∣ m)
  have hp (p : ℕ) (h : p ∈ T) := hP p (mem_filter.1 h).1
  have hd : T.prod id ∣ m :=
    (prod_dvd_prod_of_subset T m.primeFactors id fun p h ↦
      (hp p h).mem_primeFactors (mem_filter.1 h).2 hm.ne').trans (Nat.prod_primeFactors_dvd m)
  apply (pow_le_pow_iff_right₀ (show 1 < (2 : ℕ) by decide)).1
  calc
    2^T.card ≤ T.prod id := by rw [← prod_const]; exact prod_le_prod' fun p h ↦ (hp p h).two_le
    _ ≤ (k^20)^k := (Nat.le_of_dvd hm hd).trans hb
    _ ≤ ((2^k)^20)^k := Nat.pow_le_pow_left (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _) _
    _ = 2^(20*k^2) := by simp only [← pow_mul]; congr 1; ring

section
open Complex

def collision (d : ℕ) (X : Finset ℕ) : ℝ :=
  𝔼 a ∈ X, 𝔼 b ∈ X, if d ∣ Nat.dist a b then (1 : ℝ) else 0

lemma mod_eq_iff_dist {d a b : ℕ} : a % d = b % d ↔ d ∣ Nat.dist a b := by
  rcases le_total a b with h | h
  · rw [Nat.dist_eq_sub_of_le h]
    exact Nat.modEq_iff_dvd' h
  · rw [Nat.dist_eq_sub_of_le_right h, eq_comm]
    exact Nat.modEq_iff_dvd' h

def coeff (d : ℕ) [NeZero d] (X : Finset ℕ) (t : ZMod d) : ℂ :=
  𝔼 x ∈ X, ZMod.stdAddChar (t * (x : ZMod d))

lemma wave_sum {d : ℕ} [NeZero d] (x : ZMod d) :
    ∑ t : ZMod d, ZMod.stdAddChar (t*x) = if x = 0 then (d : ℂ) else 0 := by
  by_cases hx : x = 0
  · simp [hx, ZMod.card]
  · simpa only [if_neg hx, mul_comm _ x, ← AddChar.mulShift_apply] using
      AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar d hx)

lemma coeff_energy {d : ℕ} [NeZero d] (X : Finset ℕ) :
    ∑ t : ZMod d, ‖coeff d X t‖ ^ 2 = d * collision d X := by
  classical
  have hterm (t : ZMod d) :
      ((‖coeff d X t‖ ^ 2 : ℝ) : ℂ) =
        (∑ a ∈ X, ∑ b ∈ X, ZMod.stdAddChar (t * ((a : ZMod d) - (b : ZMod d)))) /
          (X.card : ℂ)^2 := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj']
    simp only [coeff, expect_eq_sum_div_card, map_div₀, map_natCast, map_sum, ← AddChar.inv_apply_eq_conj, ← AddChar.map_neg_eq_inv, div_mul_div_comm, ← pow_two]
    congr 1
    rw [sum_mul]
    simp only [mul_sum]
    exact sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ by
      rw [← AddChar.map_add_eq_mul, mul_sub, sub_eq_add_neg]
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast]
  simp_rw [hterm, ← sum_div, sum_comm (s := (univ : Finset (ZMod d))),
    wave_sum, sub_eq_zero, ZMod.natCast_eq_natCast_iff', mod_eq_iff_dist]
  simp only [collision, expect_eq_sum_div_card, ← sum_div, div_div, ← pow_two]
  push_cast
  rw [← mul_div_assoc]
  congr 1
  simp only [mul_sum]
  exact sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ by split_ifs <;> simp

private def residueCount (d : ℕ) (X : Finset ℕ) (r : ZMod d) : ℕ :=
  (X.filter (fun x : ℕ ↦ (x : ZMod d) = r)).card

lemma sum_by_residue {M : Type*} [AddCommMonoid M] {d : ℕ} [NeZero d]
    (X : Finset ℕ) (f : ZMod d → M) :
    ∑ x ∈ X, f (x : ZMod d) = ∑ r, residueCount d X r • f r := by
  rw [← Finset.sum_fiberwise X (fun x ↦ (x : ZMod d))]
  refine sum_congr rfl fun r _ ↦ ?_
  rw [residueCount, ← sum_const]
  exact sum_congr rfl fun x hx ↦ congrArg f (mem_filter.1 hx).2

lemma collision_count {d : ℕ} [NeZero d] (X : Finset ℕ) :
    collision d X = (∑ r : ZMod d, (residueCount d X r : ℝ)^2) / (X.card : ℝ)^2 := by
  classical
  simp only [collision, expect_eq_sum_div_card, ← sum_div, div_div, ← pow_two]
  congr 1
  have h (a : ℕ) :
      (∑ b ∈ X, if d ∣ Nat.dist a b then (1 : ℝ) else 0) = residueCount d X (a : ZMod d) := by
    simp_rw [← mod_eq_iff_dist, ← ZMod.natCast_eq_natCast_iff', @eq_comm (ZMod d) (a : ZMod d), sum_boole]
    rfl
  simp_rw [h]
  rw [sum_by_residue X (fun r ↦ (residueCount d X r : ℝ))]
  simp [nsmul_eq_mul, pow_two]

lemma coeff_product {d U V : ℕ} [NeZero d] (h : U.Coprime V) (t : ZMod d) :
    coeff d (U * V).divisors t =
      (∑ x ∈ U.divisors, coeff d V.divisors (t * (x : ZMod d))) / U.divisors.card := by
  unfold coeff
  rw [Nat.divisors_mul, ← expect_eq_sum_div_card]
  change (𝔼 z ∈ (U.divisors ×ˢ V.divisors).image (fun p ↦ p.1 * p.2),
    ZMod.stdAddChar (t * (z : ZMod d))) = _
  simp only [expect_image h.mul_injOn_divisors, Nat.cast_mul]
  simpa only [mul_assoc] using
    (expect_product' U.divisors V.divisors (fun (a b : ℕ) ↦ ZMod.stdAddChar (t * ((a : ZMod d) * (b : ZMod d)))))

lemma bilinear_bound {d V₁ V₂ : ℕ} [NeZero d] (h : V₁.Coprime V₂)
    (t : (ZMod d)ˣ) :
    ‖coeff d (V₁ * V₂).divisors t‖ ^ 2 ≤
      d * collision d V₁.divisors * collision d V₂.divisors := by
  classical
  let f (r : ZMod d) := ‖coeff d V₂.divisors ((t : ZMod d) * r)‖
  rw [coeff_product h, norm_div, Complex.norm_natCast, div_pow]
  have hnormle : ‖∑ x ∈ V₁.divisors, coeff d V₂.divisors ((t : ZMod d) * (x : ZMod d))‖ ^ 2 ≤
      (∑ x ∈ V₁.divisors, f (x : ZMod d)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le ..) 2
  rw [sum_by_residue] at hnormle
  simp only [nsmul_eq_mul] at hnormle
  have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun r : ZMod d ↦ (residueCount d V₁.divisors r : ℝ)) f
  refine (div_le_div_of_nonneg_right (hnormle.trans hc) (sq_nonneg _)).trans_eq ?_
  have henergy : ∑ r : ZMod d, f r ^ 2 = d * collision d V₂.divisors := by
    rw [← coeff_energy]
    exact Fintype.sum_bijective _ t.mulLeft_bijective _ _ (fun _ ↦ rfl)
  rw [henergy, collision_count V₁.divisors]
  ring

def errorWeight (d : ℕ) [NeZero d] (X : Finset ℕ) (t : ZMod d) : ℝ :=
  ∏ i : Fin 4, ‖coeff d X (2^i.val*t)‖

lemma collision_nonneg (d : ℕ) (X : Finset ℕ) : 0 ≤ collision d X := by
  unfold collision
  positivity

lemma wave_natCast {d : ℕ} [NeZero d] (t : ℕ) :
    ZMod.stdAddChar (t : ZMod d) = cexp (2 * Real.pi * I * t / d) := by
  exact_mod_cast (ZMod.stdAddChar_coe (N := d) (t : ℤ))

lemma scaled_coeff {A d g u t : ℕ} [NeZero A] [NeZero d]
    (hA : A = d * g) (ht : t = u * g) (hg : 0 < g)
    (X : Finset ℕ) (r : ℕ) :
    coeff A X ((r : ZMod A) * t) = coeff d X ((r : ZMod d) * u) := by
  refine expect_congr rfl fun x _ ↦ ?_
  simp_rw [← Nat.cast_mul, wave_natCast]
  congr 1
  have hgc : (g : ℂ) ≠ 0 := by exact_mod_cast hg.ne'
  have hdc : (d : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne d)
  rw [hA, ht]
  push_cast
  field_simp

lemma reduced_errorWeight {A d g u t : ℕ} [NeZero A] [NeZero d]
    (hA : A = d * g) (ht : t = u * g) (hg : 0 < g)
    (X : Finset ℕ) :
    errorWeight A X (t : ZMod A) = errorWeight d X (u : ZMod d) := by
  apply prod_congr rfl
  intro i _
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using
    congrArg norm (scaled_coeff hA ht hg X (2^i.val))

lemma errorWeight_le {d U V : ℕ} [NeZero d] (h : U.Coprime V) (hd : Odd d)
    (t : ZMod d) (ht : IsUnit t) :
    errorWeight d (U * V).divisors t ≤ (d * collision d U.divisors * collision d V.divisors)^2 := by
  let K : ℝ := d * collision d U.divisors * collision d V.divisors
  have hK : 0 ≤ K := by positivity [collision_nonneg d U.divisors, collision_nonneg d V.divisors]
  have h2 : IsUnit (2 : ZMod d) := (ZMod.isUnit_iff_coprime 2 d).2 (Nat.coprime_two_left.2 hd)
  calc
    _ ≤ ∏ _ : Fin 4, √K := by
      apply prod_le_prod (fun _ _ ↦ norm_nonneg _)
      intro i _
      obtain ⟨u, hu⟩ := (h2.pow i.val).mul ht
      rw [← hu]
      exact le_sqrt_of_sq_le (bilinear_bound h u)
    _ = _ := by
      rw [prod_const, card_univ, Fintype.card_fin]
      exact (pow_mul _ 2 2).trans (by rw [sq_sqrt hK])

-- Nonzero frequencies inject into pairs of a reduced denominator and its numerator.
lemma errorWeight_bound {A U V : ℕ} [NeZero A] (h : U.Coprime V) (hA : Odd A) :
    (∑ t ∈ univ.erase (0 : ZMod A), errorWeight A (U * V).divisors t) ≤
      ∑ d ∈ A.divisors.erase 1, d * (d * collision d U.divisors * collision d V.divisors)^2 := by
  classical
  let N := univ.erase (0 : ZMod A)
  let D := A.divisors.erase 1
  let g (t : ZMod A) := A.gcd t.val
  let d (t : ZMod A) := A / g t
  let u (t : ZMod A) := t.val / g t
  let f (t : ZMod A) : Σ _ : ℕ, ℕ := ⟨d t, u t⟩
  let w (d : ℕ) : ℝ := (d * collision d U.divisors * collision d V.divisors)^2
  have hp : 0 < A := Nat.pos_of_ne_zero (NeZero.ne A)
  have hg (t : ZMod A) : 0 < g t := Nat.gcd_pos_of_pos_left _ hp
  have hd (t : ZMod A) : d t * g t = A := Nat.div_mul_cancel (Nat.gcd_dvd_left ..)
  have hu (t : ZMod A) : u t * g t = t.val := Nat.div_mul_cancel (Nat.gcd_dvd_right ..)
  have hlt (t : ZMod A) : u t < d t :=
    (Nat.div_lt_iff_lt_mul (hg t)).2 ((hd t).symm ▸ t.val_lt)
  have hmem (t : ZMod A) (ht : t ∈ N) : d t ∈ D := by
    have hn : u t ≠ 0 := fun he ↦
      (mem_erase.1 ht).1 (ZMod.val_injective A (by simpa [he] using (hu t).symm))
    have := hlt t
    exact mem_erase.2 ⟨by omega, Nat.mem_divisors.2 ⟨⟨_, (hd t).symm⟩, hp.ne'⟩⟩
  have hinj : Function.Injective f := by
    intro x y he
    have hdx : d x = d y := congrArg Sigma.fst he
    have hux : u x = u y := congrArg (fun p : Σ _ : ℕ, ℕ ↦ p.2) he
    have hdy : 0 < d y := by have := hlt y; omega
    have hgy := Nat.eq_of_mul_eq_mul_left hdy
      ((hdx ▸ hd x : d y * g x = A).trans (hd y).symm)
    apply ZMod.val_injective A
    rw [← hu x, ← hu y, hux, hgy]
  calc
    _ ≤ ∑ t ∈ N, w (d t) := by
      apply sum_le_sum
      intro t ht
      have : NeZero (d t) := ⟨by have := hlt t; omega⟩
      have ho := hA.of_dvd_nat ⟨g t, (hd t).symm⟩
      conv_lhs => rw [← ZMod.natCast_zmod_val t, reduced_errorWeight (hd t).symm (hu t).symm (hg t)]
      have hc : (u t).Coprime (d t) := Nat.Coprime.symm (Nat.gcd_div_gcd_div_gcd_of_pos_left hp)
      exact errorWeight_le h ho _ ((ZMod.isUnit_iff_coprime ..).2 hc)
    _ = ∑ p ∈ N.image f, w p.1 :=
      (sum_image (f := fun p : Σ _ : ℕ, ℕ ↦ w p.1) hinj.injOn).symm
    _ ≤ ∑ p ∈ D.sigma range, w p.1 := by
      apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ ↦ sq_nonneg _)
      intro p hp
      obtain ⟨t, ht, rfl⟩ := mem_image.1 hp
      exact mem_sigma.2 ⟨hmem t ht, mem_range.2 (hlt t)⟩
    _ = _ := by simp [D, sum_sigma, w, nsmul_eq_mul]

lemma coverage_tuple {A U V : ℕ} (hA : 1 < A) (ho : Odd A)
    (hU : 0 < U) (hV : 0 < V) (h : U.Coprime V)
    (hb : (∑ d ∈ A.divisors.erase 1, d * (d * collision d U.divisors * collision d V.divisors)^2) < 1) :
    Cover (U * V) A := by
  classical
  intro c
  have : NeZero A := ⟨by omega⟩
  let X := (U * V).divisors
  have hX : X.Nonempty := ⟨1, Nat.one_mem_divisors.2 (by positivity)⟩
  by_contra! hc
  let phase (t : ZMod A) := ZMod.stdAddChar (-(t * (c : ZMod A))) *
    ∏ i : Fin 4, coeff A X (2^i.val*t)
  let Y := Fintype.piFinset (fun _ : Fin 4 ↦ X)
  let value (z : Fin 4 → ℕ) : ZMod A := (∑ i, 2^i.val*(z i : ZMod A)) - (c : ZMod A)
  have hval (z : Fin 4 → ℕ) (hz : z ∈ Y) : value z ≠ 0 := by
    intro he
    refine hc z (fun i ↦ Nat.dvd_of_mem_divisors (Fintype.mem_piFinset.1 hz i)) ?_
    apply (ZMod.natCast_eq_natCast_iff ..).1
    push_cast
    exact (sub_eq_zero.1 he).symm
  have hex (t : ZMod A) : phase t =
      (∑ z ∈ Y, ZMod.stdAddChar (t * value z)) / (X.card : ℂ)^4 := by
    simp only [phase, coeff, expect_eq_sum_div_card, prod_div_distrib, prod_const, card_univ, Fintype.card_fin,
      ← mul_div_assoc, prod_univ_sum, mul_sum]
    congr 1
    apply sum_congr rfl
    intro z hz
    simp only [Fin.prod_univ_four, ← AddChar.map_add_eq_mul, value, Fin.sum_univ_four]
    congr 1
    ring
  have hs : ∑ t : ZMod A, phase t = 0 := by
    simp_rw [hex, ← sum_div, sum_comm (s := (univ : Finset (ZMod A))), wave_sum]
    exact div_eq_zero_iff.2 (Or.inl (sum_eq_zero fun z hz ↦ if_neg (hval z hz)))
  have hzero : phase 0 = 1 := by simp [phase, coeff, expect_const hX]
  have hr := sum_erase_add univ phase (mem_univ 0)
  rw [hs, hzero] at hr
  have ht := norm_sum_le (univ.erase (0 : ZMod A)) phase
  rw [eq_neg_of_add_eq_zero_left hr, norm_neg, norm_one] at ht
  simp only [phase, norm_mul, AddChar.norm_apply, one_mul, norm_prod] at ht
  exact hb.not_ge (ht.trans (errorWeight_bound h ho))

end
-- Greedily control the weighted off-diagonal collisions of every subproduct.
def off (d : ℕ) (X : Finset ℕ) : ℝ :=
  𝔼 a ∈ X, 𝔼 b ∈ X, if a ≠ b ∧ d ∣ Nat.dist a b then 1 else 0

lemma off_le_one (d : ℕ) {X : Finset ℕ} (hX : X.Nonempty) : off d X ≤ 1 := by
  exact expect_le hX fun _ _ ↦ expect_le hX fun _ _ ↦ by split_ifs <;> norm_num

lemma collision_off (d : ℕ) {X : Finset ℕ} (hX : X.Nonempty) :
    collision d X = (X.card : ℝ)⁻¹ + off d X := by
  have h (a b : ℕ) : (if d ∣ Nat.dist a b then (1 : ℝ) else 0) =
      (if b = a then 1 else 0) + (if a ≠ b ∧ d ∣ Nat.dist a b then 1 else 0) := by
    by_cases he : b = a
    · subst b; simp
    · simp [he, Ne.symm he]
  have hd (a : ℕ) (ha : a ∈ X) :
      (𝔼 b ∈ X, if b = a then (1 : ℝ) else 0) = (X.card : ℝ)⁻¹ := by
    rw [expect_eq_sum_div_card]
    simp [ha, one_div]
  simp_rw [collision, off, h, expect_add_distrib]
  rw [expect_congr rfl hd, expect_const hX]

lemma off_average (P X : Finset ℕ) (d : ℕ) (r : ℝ)
    (h : ∀ a ∈ X, ∀ b ∈ X, a ≠ b → ((P.filter (· ∣ Nat.dist a b)).card : ℝ) / P.card ≤ r) :
    (𝔼 p ∈ P, off (d * p) X) ≤ r * off d X := by
  unfold off
  rw [expect_comm]
  simp_rw [expect_comm (s := P), mul_expect]
  apply expect_le_expect
  intro a ha
  apply expect_le_expect
  intro b hb
  by_cases hd : a ≠ b ∧ d ∣ Nat.dist a b
  · rw [if_pos hd, mul_one]
    refine (expect_le_expect (g := fun p ↦ if p ∣ Nat.dist a b then 1 else 0) fun p hp ↦ ?_).trans ?_
    · split_ifs with hp' hq
      · rfl
      · exact (hq ((dvd_mul_left p d).trans hp'.2)).elim
      · norm_num
      · rfl
    · rw [expect_eq_sum_div_card, sum_boole]
      exact h a ha b hb hd.1
  · rw [if_neg hd, mul_zero]
    exact (expect_eq_zero fun p _ ↦ if_neg (fun hp ↦
      hd ⟨hp.1, (dvd_mul_right d p).trans hp.2⟩)).le

lemma greedy (P : Finset ℕ) (t : ℕ) (w r : ℝ) (hw : 0 ≤ w) (hr : 0 ≤ r)
    (g : ℕ → ℕ → ℝ) (h : ∀ T ⊆ P, T.card < t → (P \ T).Nonempty ∧
      ∀ s d : ℕ, (𝔼 p ∈ P \ T, g (s+1) (d * p)) ≤ r * g s d) :
    ∃ T ⊆ P, T.card = t ∧ ∑ U ∈ T.powerset.erase ∅, w^U.card * g U.card (U.prod id) ≤
      ((1+w*r)^t-1) * g 0 1 := by
  let score (T : Finset ℕ) := ∑ U ∈ T.powerset, w^U.card * g U.card (U.prod id)
  let gain (T : Finset ℕ) (p : ℕ) :=
    ∑ U ∈ T.powerset, w^(U.card+1) * g (U.card+1) (U.prod id * p)
  have hstep (T : Finset ℕ) (hT : T ⊆ P) (ht : T.card < t) :
      ∃ p ∈ P \ T, score (insert p T) ≤ (1+w*r) * score T := by
    obtain ⟨hne, hg⟩ := h T hT ht
    have hm : (𝔼 p ∈ P \ T, gain T p) ≤ w*r*score T := calc
      _ = ∑ U ∈ T.powerset, w^(U.card+1) * (𝔼 p ∈ P \ T, g (U.card+1) (U.prod id * p)) := by
        rw [show gain T = _ from rfl, expect_sum_comm]
        simp_rw [mul_expect]
      _ ≤ ∑ U ∈ T.powerset, w^(U.card+1) * (r * g U.card (U.prod id)) :=
        sum_le_sum fun U _ ↦ mul_le_mul_of_nonneg_left (hg U.card (U.prod id)) (by positivity)
      _ = _ := by
        rw [show score T = _ from rfl, mul_sum]
        exact sum_congr rfl fun U _ ↦ by rw [pow_succ]; ring
    obtain ⟨p, hp, hp'⟩ := exists_le_of_expect_le hne hm
    refine ⟨p, hp, ?_⟩
    have hn := (mem_sdiff.1 hp).2
    have hsplit : score (insert p T) = score T + gain T p := by
      unfold score gain
      rw [sum_powerset_insert hn]
      congr 1
      exact sum_congr rfl fun U hU ↦ by
        have hpu : p ∉ U := fun hp ↦ hn (mem_powerset.1 hU hp)
        rw [card_insert_of_notMem hpu, prod_insert hpu, id_eq, mul_comm p]
    rw [hsplit, add_mul, one_mul]
    gcongr
  have hp (i : ℕ) (hi : i ≤ t) : ∃ T ⊆ P, T.card = i ∧ score T ≤ (1+w*r)^i * g 0 1 := by
    induction i with
    | zero => exact ⟨∅, empty_subset _, rfl, by simp [score]⟩
    | succ i ih =>
      obtain ⟨T, hT, hc, hs⟩ := ih (by omega)
      obtain ⟨p, hp, hps⟩ := hstep T hT (by omega)
      obtain ⟨hpP, hpT⟩ := mem_sdiff.1 hp
      refine ⟨insert p T, insert_subset hpP hT, by simp [hpT, hc], hps.trans ?_⟩
      rw [pow_succ', mul_assoc]
      exact mul_le_mul_of_nonneg_left hs (by positivity)
  obtain ⟨T, ht, hc, hg⟩ := hp t le_rfl
  refine ⟨T, ht, hc, ?_⟩
  have he := sum_erase_add T.powerset (fun U : Finset ℕ ↦ w^U.card * g U.card (U.prod id))
    (empty_mem_powerset T)
  simp only [card_empty, pow_zero, prod_empty, one_mul] at he
  dsimp only [score] at hg
  rw [← he] at hg
  linarith

lemma squarefree_prod (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    Squarefree (S.prod id) := by
  exact Finset.squarefree_prod_of_pairwise_isCoprime
    (fun p hp q hq hn ↦ Nat.coprime_iff_isRelPrime.1 ((Nat.coprime_primes (hS p hp) (hS q hq)).2 hn))
    (fun p hp ↦ (hS p hp).squarefree)

lemma prod_inj (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    Set.InjOn (fun U : Finset ℕ ↦ U.prod id) S.powerset := by
  apply Nat.prod_primeFactors_invOn_squarefree.1.injOn.mono
  exact fun T hT p hp ↦ hS p (mem_powerset.1 hT hp)

lemma prod_divisors (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    (S.prod id).divisors = S.powerset.image (fun U : Finset ℕ ↦ U.prod id) := by
  have hs := squarefree_prod S hS
  ext d
  rw [Nat.mem_divisors, mem_image]
  constructor
  · rintro ⟨hd, _⟩
    refine ⟨d.primeFactors, mem_powerset.2 ?_, Nat.prod_primeFactors_of_squarefree (hs.squarefree_of_dvd hd)⟩
    rw [← Nat.primeFactors_prod hS]
    exact Nat.primeFactors_mono hd hs.ne_zero
  · rintro ⟨U, hU, rfl⟩
    exact ⟨prod_dvd_prod_of_subset U S id (mem_powerset.1 hU), hs.ne_zero⟩

lemma prod_divisors_card (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    (S.prod id).divisors.card = 2 ^ S.card := by
  rw [prod_divisors S hS, card_image_of_injOn (prod_inj S hS), card_powerset]

lemma sum_subproducts (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (f : ℕ → ℝ) :
    ∑ d ∈ (S.prod id).divisors.erase 1, f d =
      ∑ U ∈ S.powerset.erase ∅, f (U.prod id) := by
  have h := sum_erase_add S.powerset (fun U : Finset ℕ ↦ f (U.prod id)) (empty_mem_powerset S)
  simp only [prod_empty] at h
  apply add_right_cancel (b := f 1)
  rw [sum_erase_add _ _ (Nat.one_mem_divisors.2 (prod_pos_prime hS).ne'), h,
    prod_divisors S hS, sum_image (prod_inj S hS)]

lemma pow_small {k t : ℕ} (hk : 10 ≤ k) (ht : t ≤ k) :
    (1 + (k : ℝ)^15 * (1/(k : ℝ)^17))^t ≤ 10/9 := by
  have hkR : (10 : ℝ) ≤ k := by exact_mod_cast hk
  have hkP : 0 < (k : ℝ) := by linarith
  have htR : (t : ℝ) ≤ k := by exact_mod_cast ht
  have he : (k : ℝ)^15 * (1/(k : ℝ)^17) = 1/(k : ℝ)^2 := by field_simp
  rw [he]
  calc
    _ ≤ (exp (1/(k : ℝ)^2))^t :=
      pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp (1/(k : ℝ)^2)]) _
    _ = exp ((t : ℝ) * (1/(k : ℝ)^2)) := (exp_nat_mul _ _).symm
    _ ≤ exp (1/10) := by
      apply exp_le_exp.2
      rw [mul_one_div, div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right hkR hkP.le]
    _ ≤ _ := (exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans_eq (by norm_num)

lemma select {k t : ℕ} {P X Y : Finset ℕ} (hk : 10 ≤ k) (ht : t ≤ k)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≤ k^20) (hPc : 22*k^19 ≤ P.card)
    (hX : ∀ a ∈ X, a ≤ (k^20)^k) (hY : ∀ a ∈ Y, a ≤ (k^20)^k)
    (hXc : 2^(k/2) ≤ X.card) (hYc : 2^(k/2) ≤ Y.card)
    (hd : ∀ s ≤ t, ((2 : ℝ)^(k/2))⁻¹ ≤ (1/(k : ℝ)^17)^s) :
    ∃ T ⊆ P, T.card = t ∧
      ∑ d ∈ (T.prod id).divisors.erase 1, d * (d * collision d X * collision d Y)^2 < 1 := by
  let w : ℝ := (k : ℝ)^15
  let r : ℝ := 1/(k : ℝ)^17
  let g (s d : ℕ) := off d X + off d Y + 2*r^s
  have hXne : X.Nonempty := card_pos.1 (lt_of_lt_of_le (by positivity) hXc)
  have hYne : Y.Nonempty := card_pos.1 (lt_of_lt_of_le (by positivity) hYc)
  have hkP : 0 < k := by omega
  have hc (T : Finset ℕ) (hT : T.card ≤ k) : 20*k^19 ≤ (P \ T).card := by
    have h := card_le_card_sdiff_add_card (s := P) (t := T)
    have h' : k ≤ k^19 := Nat.le_self_pow (by decide) _
    omega
  have havg (T : Finset ℕ) (hT : T.card ≤ k) (a b : ℕ) (ha : a ≤ (k^20)^k)
      (hb : b ≤ (k^20)^k) (hne : a ≠ b) :
      (((P \ T).filter (· ∣ Nat.dist a b)).card : ℝ) / (P \ T).card ≤ r := by
    have hbad := bad_primes (k := k) (P := P \ T) (fun p hp ↦ (hP p (mem_sdiff.1 hp).1).1)
      (Nat.dist_pos_of_ne hne) (show Nat.dist a b ≤ (k^20)^k by unfold Nat.dist; omega)
    have hcard := hc T hT
    have hpos : (0 : ℝ) < (P \ T).card := by
      exact_mod_cast (lt_of_lt_of_le (by positivity : 0 < 20*k^19) hcard)
    have hmul := (Nat.mul_le_mul_right (k^17) hbad).trans
      (show 20*k^2*k^17 ≤ (P \ T).card by rw [mul_assoc, ← pow_add]; exact hcard)
    dsimp [r]
    rw [div_le_div_iff₀ hpos (by positivity), one_mul]
    exact_mod_cast hmul
  obtain ⟨T, hT, ht', herr⟩ := greedy P t w r (by dsimp [w]; positivity) (by dsimp [r]; positivity) g
    (fun T _ hT ↦ by
      have hTk : T.card ≤ k := by omega
      have hne : (P \ T).Nonempty := card_pos.1 (lt_of_lt_of_le (by positivity) (hc T hTk))
      refine ⟨hne, fun s d ↦ ?_⟩
      have hx := off_average (P \ T) X d r (fun a ha b hb ↦ havg T hTk a b (hX a ha) (hX b hb))
      have hy := off_average (P \ T) Y d r (fun a ha b hb ↦ havg T hTk a b (hY a ha) (hY b hb))
      simp only [g, expect_add_distrib, expect_const hne, pow_succ]
      linarith)
  let I := T.powerset.erase ∅
  let f (U : Finset ℕ) : ℝ := w^U.card * (collision (U.prod id) X + collision (U.prod id) Y)
  have hdiag (D : Finset ℕ) (hD : 2^(k/2) ≤ D.card) (s : ℕ) (hs : s ≤ t) :
      (D.card : ℝ)⁻¹ ≤ r^s :=
    (inv_anti₀ (by positivity : 0 < (2 : ℝ)^(k/2)) (by exact_mod_cast hD)).trans (hd s hs)
  have hg : g 0 1 ≤ 4 := by
    simp only [g, pow_zero, mul_one]
    linarith [off_le_one 1 hXne, off_le_one 1 hYne]
  have hδ : 0 ≤ (1+w*r)^t-1 := by
    apply sub_nonneg.2 (one_le_pow₀ ?_)
    dsimp [w, r]
    exact le_add_of_nonneg_right (by positivity)
  have htotal : ∑ U ∈ I, f U < 1 := calc
    _ ≤ ∑ U ∈ I, w^U.card * g U.card (U.prod id) := by
      apply sum_le_sum
      intro U hU
      have hUt : U.card ≤ t := ht' ▸ card_le_card (mem_powerset.1 (mem_erase.1 hU).2)
      dsimp [f, g]
      rw [collision_off _ hXne, collision_off _ hYne]
      apply mul_le_mul_of_nonneg_left _ (by dsimp [w]; positivity)
      linarith [hdiag X hXc _ hUt, hdiag Y hYc _ hUt]
    _ ≤ ((1+w*r)^t-1) * 4 := herr.trans (mul_le_mul_of_nonneg_left hg hδ)
    _ < _ := by linarith [pow_small hk ht]
  have hf (U : Finset ℕ) : 0 ≤ f U := by
    dsimp [f, w]
    positivity [collision_nonneg (U.prod id) X, collision_nonneg (U.prod id) Y]
  refine ⟨T, hT, ht', ?_⟩
  rw [sum_subproducts T (fun p hp ↦ (hP p (hT hp)).1)]
  refine (sum_le_sum (g := f) fun U hU ↦ ?_).trans_lt htotal
  have hUsub := (mem_powerset.1 (mem_erase.1 hU).2).trans hT
  have hUprod : (↑(U.prod id) : ℝ) ≤ ((k : ℝ)^20)^U.card := by
    exact_mod_cast (show U.prod id ≤ (k^20)^U.card by
      rw [← prod_const]
      exact prod_le_prod' fun p hp ↦ (hP p (hUsub hp)).2)
  have hW : (↑(U.prod id) : ℝ)^3 ≤ (w^U.card)^4 := by
    refine (pow_le_pow_left₀ (by positivity) hUprod 3).trans_eq ?_
    dsimp [w]
    rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
    congr 1
    omega
  let x := collision (U.prod id) X
  let y := collision (U.prod id) Y
  have hx : 0 ≤ x := collision_nonneg ..
  have hy : 0 ≤ y := collision_nonneg ..
  have hxy : x*y ≤ (x+y)^2 := by nlinarith [sq_nonneg x, sq_nonneg y, mul_nonneg hx hy]
  have hsmall : f U ≤ 1 := (single_le_sum (fun V _ ↦ hf V) hU).trans htotal.le
  calc
    _ = (↑(U.prod id) : ℝ)^3 * (x*y)^2 := by dsimp [x, y]; ring
    _ ≤ (w^U.card)^4 * ((x+y)^2)^2 := by gcongr
    _ = (f U)^4 := by dsimp [f, x, y]; ring
    _ ≤ _ := by
      rw [pow_succ' (f U) 3]
      exact (mul_le_mul_of_nonneg_left (pow_le_one₀ (hf U) hsmall) (hf U)).trans_eq (mul_one _)

lemma extend {S : Finset ℕ} (hS : Good S) (hk : 10 ≤ S.card)
    (hP : 22*S.card^19 ≤ (candidates S.card S).card)
    (ht : 0 < increment S.card) (ht' : increment S.card ≤ S.card)
    (hd : ∀ s ≤ increment S.card, ((2 : ℝ)^(S.card/2))⁻¹ ≤ (1/(S.card : ℝ)^17)^s) :
    ∃ T, Disjoint S T ∧ T.card = increment S.card ∧
      (∀ p ∈ T, p.Prime ∧ Odd p ∧ p ≤ S.card^20) ∧ Cover (S.prod id) (T.prod id) := by
  let k := S.card
  obtain ⟨U, hU, hUc⟩ := exists_subset_card_eq (s := S) (Nat.div_le_self k 2)
  let V := S \ U
  have hu : Disjoint U V := disjoint_sdiff
  have hv : V ⊆ S := sdiff_subset
  have hVu : U.prod id * V.prod id = S.prod id := by
    rw [← prod_union hu, union_sdiff_of_subset hU]
  have hp (D : Finset ℕ) (hD : D ⊆ S) : ∀ p ∈ D, p.Prime := fun p hp ↦ (hS p (hD hp)).1
  have hlim (D : Finset ℕ) (hD : D ⊆ S) (a : ℕ) (ha : a ∈ (D.prod id).divisors) :
      a ≤ (k^20)^k := calc
    _ ≤ S.prod id := Nat.le_of_dvd (prod_pos_prime (hp S subset_rfl))
      ((Nat.dvd_of_mem_divisors ha).trans (prod_dvd_prod_of_subset D S id hD))
    _ ≤ _ := by rw [← prod_const]; exact prod_le_prod' fun p hp ↦ (hS p hp).2.2
  have hcard (D : Finset ℕ) (hD : D ⊆ S) (hc : k/2 ≤ D.card) :
      2^(k/2) ≤ (D.prod id).divisors.card := by
    rw [prod_divisors_card D (hp D hD)]
    exact Nat.pow_le_pow_right (by decide) hc
  have hVc : k/2 ≤ V.card := by
    rw [show V.card = S.card - U.card from card_sdiff_of_subset hU, hUc]
    dsimp [k]
    omega
  obtain ⟨T, hT, hc, herror⟩ := select hk ht'
    (fun p hp ↦ let h := mem_candidates.1 hp; ⟨h.1, h.2.2.1⟩)
    hP (hlim U hU) (hlim V hv) (hcard U hU hUc.ge) (hcard V hv hVc) hd
  have hm (p : ℕ) (hp : p ∈ T) := mem_candidates.1 (hT hp)
  have hT' (p : ℕ) (hp : p ∈ T) : p.Prime ∧ Odd p ∧ p ≤ k^20 := by
    obtain ⟨h, hn, hb, _⟩ := hm p hp
    exact ⟨h, h.odd_of_ne_two hn, hb⟩
  have hTp (p : ℕ) (hp : p ∈ T) := (hT' p hp).1
  refine ⟨T, disjoint_left.2 (fun p hp hq ↦ (hm p hq).2.2.2 hp), hc, hT', ?_⟩
  rw [← hVu]
  exact coverage_tuple (prod_one_lt hTp (card_pos.1 (hc ▸ ht)))
    (prod_odd fun p hp ↦ (hT' p hp).2.1)
    (prod_pos_prime (hp U hU)) (prod_pos_prime (hp V hv)) (prod_coprime hu (hp U hU) (hp V hv)) herror

end
end Short18

open Short18 in
theorem OMA.solution : type_of% @Erdos18.erdos_18a := by
  obtain ⟨K, hK⟩ := eventually_atTop.1 (eventually_increment.and eventually_candidates)
  have hK₀ := (hK K le_rfl).1.1
  have hK₀ := (hK K le_rfl).1.1
  obtain ⟨S, hS, hSc⟩ := exists_subset_card_eq
    (s := candidates K ∅) (n := K) (by
      have h := (hK K le_rfl).2 ∅ (by simp)
      have h' : K ≤ K^19 := Nat.le_self_pow (by decide) _
      omega)
  have hGood : Good S := fun p hp ↦ by
    obtain ⟨h, hn, hb, _⟩ := mem_candidates.1 (hS hp)
    exact ⟨h, h.odd_of_ne_two hn, hSc.symm ▸ hb⟩
  let V := S.prod id
  have hV := prod_pos_prime (fun p hp ↦ (hGood p hp).1)
  obtain ⟨B, hB⟩ := Nat.dvd_factorial (by positivity : 0 < 16 * V) le_rfl
  let E := 16*B
  have hEV : E * V = (16*V).factorial := by rw [hB]; dsimp [E]; ring
  have hEp : 0 < E := Nat.pos_of_mul_pos_right (hEV.symm ▸ Nat.factorial_pos _)
  let L₀ := (E*V).divisors.card
  have hRep : Rep (E * V) L₀ := by
    intro m hm
    obtain ⟨D, hD, hs⟩ := (hEV.symm ▸ Erdos18.factorial_isPractical (16*V)) m hm
    exact ⟨D, hD, card_le_card hD, hs.symm⟩
  have iter (j : ℕ) : ∃ U : Finset ℕ, Good U ∧ K+j ≤ U.card ∧
      ∃ L : ℕ, Rep (E * U.prod id) L ∧ (L : ℝ) ≤ L₀ + 8000*log (U.card : ℝ)^2 := by
    induction j with
    | zero => exact ⟨S, hGood, by simp [hSc], L₀, hRep, le_add_of_nonneg_right (by positivity)⟩
    | succ j ih =>
      obtain ⟨U, hu, hc, L, hR, hL⟩ := ih
      obtain ⟨⟨hk, ht, ht', hd, hinc⟩, hP⟩ := hK U.card (by omega)
      obtain ⟨T, hUT, hTc, hp, hCov⟩ := extend hu hk (hP U le_rfl) ht ht' hd
      have hc' : (U ∪ T).card = U.card + increment U.card := by rw [card_union_of_disjoint hUT, hTc]
      have hGood' : Good (U ∪ T) := fun p h ↦ by
        obtain ⟨hp', h₂, hb⟩ := (mem_union.1 h).elim (hu p) (hp p)
        exact ⟨hp', h₂, hb.trans (Nat.pow_le_pow_left (by omega) _)⟩
      have hUp (p : ℕ) (hp : p ∈ U) := (hu p hp).1
      have hTp (p : ℕ) (hq : p ∈ T) := (hp p hq).1
      refine ⟨U ∪ T, hGood', by omega, L+4, ?_, ?_⟩
      · rw [prod_union hUT]
        exact lift_four (prod_one_lt hTp (card_pos.1 (hTc ▸ ht))) (prod_pos_prime hUp) (prod_odd fun p h ↦ (hu p h).2.1)
          (prod_odd fun p h ↦ (hp p h).2.1)
          (prod_coprime hUT.symm hTp hUp) (dvd_mul_right 16 B) hEp hR hCov
      · rw [hc']
        push_cast at hinc ⊢
        linarith
  refine ⟨3, by norm_num, frequently_atTop.2 fun a ↦ ?_⟩
  obtain ⟨b, hb⟩ := eventually_atTop.1
    (tendsto_log_nat.eventually (eventually_gt_atTop (max (8*((L₀ : ℝ)+8001)) (-2*log (log 2)))))
  obtain ⟨U, hu, hc, L, hR, hL⟩ := iter (max a b)
  let n := E * U.prod id
  have hn : 2^U.card ≤ n := (by
    rw [← prod_const]
    exact prod_le_prod' fun p hp ↦ (hu p hp).1.two_le : 2^U.card ≤ U.prod id).trans
      (Nat.le_mul_of_pos_left _ hEp)
  have hpow : U.card < 2^U.card := Nat.lt_two_pow_self
  refine ⟨n, by omega, (rep_bound hR).1, ?_⟩
  let x := log (U.card : ℝ)
  have hx := hb U.card (by omega)
  have hu' : 0 < (U.card : ℝ) := by exact_mod_cast (show 0 < U.card from by omega)
  have h₂ := log_pos (by norm_num : (1 : ℝ) < 2)
  have hlog := log_le_log (by positivity : (0 : ℝ) < 2^U.card) (by exact_mod_cast hn : (2 : ℝ)^U.card ≤ n)
  rw [log_pow] at hlog
  have hl := log_le_log (mul_pos hu' h₂) hlog
  rw [log_mul hu'.ne' h₂.ne'] at hl
  have hshift : x/2 ≤ log (log (n : ℝ)) := by linarith [lt_of_le_of_lt (le_max_right _ _) hx]
  have hx' : 8*((L₀ : ℝ)+8001) < x := lt_of_le_of_lt (le_max_left _ _) hx
  have hx₁ : 1 ≤ x := by linarith
  have hx₂ : 1 ≤ x^2 := by nlinarith
  have hr : (Erdos18.practicalH n : ℝ) ≤ L := by exact_mod_cast (rep_bound hR).2
  rw [Real.rpow_ofNat]
  calc
    _ ≤ (L₀ : ℝ)+8000*x^2 := hr.trans hL
    _ < (x/2)^3 := by
      nlinarith only [mul_nonneg (Nat.cast_nonneg L₀) (sub_nonneg.2 hx₂),
        mul_pos (show 0 < x^2 by positivity) (sub_pos.2 hx')]
    _ ≤ _ := pow_le_pow_left₀ (by linarith) hshift _
