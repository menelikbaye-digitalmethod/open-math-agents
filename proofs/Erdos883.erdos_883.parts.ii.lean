import FormalConjectures.ErdosProblems.«883»
import Mathlib

/-!
Erdős Problem 883 (ii). The original formalization is credited to @ivillar.

Sieve by a primorial and retain vertices of small reciprocal-prime weight.
In the dense case, overlapping seven-residue windows give three compatible classes.
In the sparse case, the first cutoff giving a light center bounds the number of missing
multiples of 2 or 3, and totient counts give two sufficiently full classes.
-/

open Finset SimpleGraph Erdos883

namespace OMA883

private abbrev Contains (A : Finset ℕ) (l : ℕ) :=
  (completeMultipartiteGraph (fun i : Fin 3 ↦ Fin (![1, l, l] i))).IsContained
    (coprimeGraph.induce (A : Set ℕ))

private lemma multipartite {ι V : Type*} {k : ι → ℕ} {G : SimpleGraph V}
    (f : ∀ i, Fin (k i) ↪ V)
    (h : ∀ ⦃i j⦄, i ≠ j → ∀ u v, G.Adj (f i u) (f j v)) :
    (completeMultipartiteGraph (fun i ↦ Fin (k i))).IsContained G := by
  refine ⟨⟨⟨fun p ↦ f p.1 p.2, ?_⟩, ?_⟩⟩
  · intro p q hpq
    exact h hpq _ _
  · rintro ⟨i, u⟩ ⟨j, v⟩ e
    by_cases hij : i = j
    · subst j
      cases (f i).injective (show f i u = f i v from e)
      rfl
    · exact ((h hij u v).ne e).elim

private def into {U A : Finset ℕ} {l : ℕ} (hU : U ⊆ A) (hc : U.card = l) :
    Fin l ↪ (A : Set ℕ) :=
  ⟨fun i ↦ ⟨U.orderEmbOfFin hc i, hU (U.orderEmbOfFin_mem hc i)⟩,
    fun _ _ e ↦ (U.orderEmbOfFin hc).injective (congrArg (fun a : (A : Set ℕ) ↦ a.val) e)⟩

private lemma embed {A U V : Finset ℕ} {l x : ℕ}
    (hx : x ∈ A) (hU : U ⊆ A) (hV : V ⊆ A) (hu : U.card = l) (hv : V.card = l)
    (hU1 : ∀ u ∈ U, 1 < u) (hV1 : ∀ v ∈ V, 1 < v)
    (hxU : ∀ u ∈ U, x.Coprime u) (hxV : ∀ v ∈ V, x.Coprime v)
    (hUV : ∀ u ∈ U, ∀ v ∈ V, u.Coprime v) : Contains A l := by
  let f₀ : Fin 1 ↪ (A : Set ℕ) := ⟨fun _ ↦ ⟨x, hx⟩, fun _ _ _ ↦ Subsingleton.elim _ _⟩
  let f : ∀ i : Fin 3, Fin (![1, l, l] i) ↪ (A : Set ℕ) :=
    Fin.cases f₀ (Fin.cases (into hU hu) (Fin.cases (into hV hv) (fun i ↦ i.elim0)))
  have edge {a b : (A : Set ℕ)} (hb : 1 < b.val) (hc : a.val.Coprime b.val) :
      (coprimeGraph.induce (A : Set ℕ)).Adj a b := by
    refine ⟨fun e ↦ ?_, Or.inl hc⟩
    change a.val = b.val at e
    rw [e, Nat.coprime_self] at hc
    omega
  have eU (u : Fin l) : (coprimeGraph.induce (A : Set ℕ)).Adj ⟨x, hx⟩ (into hU hu u) :=
    edge (hU1 _ (U.orderEmbOfFin_mem hu u)) (hxU _ (U.orderEmbOfFin_mem hu u))
  have eV (v : Fin l) : (coprimeGraph.induce (A : Set ℕ)).Adj ⟨x, hx⟩ (into hV hv v) :=
    edge (hV1 _ (V.orderEmbOfFin_mem hv v)) (hxV _ (V.orderEmbOfFin_mem hv v))
  have eUV (u v : Fin l) : (coprimeGraph.induce (A : Set ℕ)).Adj (into hU hu u) (into hV hv v) :=
    edge (hV1 _ (V.orderEmbOfFin_mem hv v))
      (hUV _ (U.orderEmbOfFin_mem hu u) _ (V.orderEmbOfFin_mem hv v))
  apply multipartite f
  intro i j hij u v
  fin_cases i <;> fin_cases j
  all_goals first | contradiction | exact eU v | exact eV v | exact (eU u).symm |
    exact (eV u).symm | exact eUV u v | exact (eUV v u).symm

private abbrev size {α : Type*} (A : Finset α) : ℝ := A.card

private lemma cover {α β : Type*} [DecidableEq β] {s : Finset β} {P : Finset α}
    {f : α → Finset β} (h : ∀ x ∈ s, ∃ i ∈ P, x ∈ f i) :
    size s ≤ ∑ i ∈ P, size (f i) := by
  exact_mod_cast (card_le_card (fun x hx ↦ mem_biUnion.mpr (h x hx))).trans card_biUnion_le

private def fiber (A : Finset ℕ) (Q j : ℕ) := A.filter fun y ↦ y ≡ j [MOD Q]

private abbrev interval (n : ℕ) := Icc 1 n

private lemma interval_eq (n : ℕ) : interval n = Ioc 0 n := Icc_succ_left_eq_Ioc 0 n

private lemma transfer {Q d x y : ℕ} (hd : d ∣ Q) (h : x ≡ y [MOD Q]) (hx : d ∣ x) : d ∣ y :=
  Nat.modEq_zero_iff_dvd.mp ((h.of_dvd hd).symm.trans (Nat.modEq_zero_iff_dvd.mpr hx))

private lemma fiber_sub {A B : Finset ℕ} {Q j : ℕ} (h : A ⊆ B) :
    fiber A Q j ⊆ fiber B Q j := filter_subset_filter _ h

private lemma cc {α : Type*} {A B : Finset α} (h : A ⊆ B) :
    size A ≤ B.card := Nat.cast_le.mpr (card_le_card h)

private lemma fiber_bounds (n Q j : ℕ) (hQ : 0 < Q) :
    (n : ℝ) / Q - 1 ≤ (fiber (interval n) Q j).card ∧
    size (fiber (interval n) Q j) ≤ (n : ℝ) / Q + 1 := by
  let a := (0 - (j : ℚ)) / Q
  let b := ((n : ℚ) - j) / Q
  have h : ((fiber (interval n) Q j).card : ℤ) = max (⌊b⌋ - ⌊a⌋) 0 := by
    rw [fiber, interval_eq]
    exact Nat.Ioc_filter_modEq_card 0 n hQ j
  have he : ((fiber (interval n) Q j).card : ℚ) = max ((⌊b⌋ : ℚ) - ⌊a⌋) 0 := by
    exact_mod_cast h
  have hd : b - a = (n : ℚ) / Q := by dsimp [a, b]; ring
  have h₁ : (n : ℚ) / Q - 1 ≤ ((fiber (interval n) Q j).card : ℚ) := by
    rw [he]
    exact (show (n : ℚ) / Q - 1 ≤ (⌊b⌋ : ℚ) - ⌊a⌋ by
      linarith only [hd, Int.lt_floor_add_one b, Int.floor_le a]).trans (le_max_left ..)
  have h₂ : ((fiber (interval n) Q j).card : ℚ) ≤ (n : ℚ) / Q + 1 := by
    rw [he, max_le_iff]
    exact ⟨by linarith only [hd, Int.floor_le b, Int.lt_floor_add_one a], by positivity⟩
  have h₁' := Rat.cast_le (K := ℝ).mpr h₁
  have h₂' := Rat.cast_le (K := ℝ).mpr h₂
  push_cast at h₁' h₂'
  exact ⟨h₁', h₂'⟩

private lemma fiber_mult (n Q j p : ℕ) (hQ : 0 < Q) (hp : 0 < p) (hc : Q.Coprime p) :
    size ((fiber (interval n) Q j).filter fun x ↦ p ∣ x) ≤ (n : ℝ) / (Q * p) + 1 := by
  have h : (fiber (interval n) Q j).filter (p ∣ ·) ⊆
      fiber (interval n) (Q*p) (Nat.chineseRemainder hc j 0) := by
    intro x hx
    obtain ⟨⟨hi, hm⟩, hd⟩ := (mem_filter.mp hx).imp_left mem_filter.mp
    exact mem_filter.mpr ⟨hi, Nat.chineseRemainder_modEq_unique hc hm (Nat.modEq_zero_iff_dvd.mpr hd)⟩
  exact (cc h).trans (by simpa only [Nat.cast_mul] using
    (fiber_bounds n (Q*p) _ (Nat.mul_pos hQ hp)).2)

private def Compatible (R a b : ℕ) : Prop :=
  ∀ ⦃p⦄, p.Prime → p ≤ R → p ∣ a → p ∣ b → False

private lemma compatible {a b R : ℕ} (h : a.Coprime b) : Compatible R a b :=
  fun _ hp _ ha hb ↦ hp.not_dvd_one (h ▸ Nat.dvd_gcd ha hb)

private lemma compatible_mod {R a b x y : ℕ} (h : Compatible R a b)
    (hx : x ≡ a [MOD primorial R]) (hy : y ≡ b [MOD primorial R]) : Compatible R x y :=
  fun _ hp hR hx' hy' ↦ h hp hR
    (transfer (hp.dvd_primorial_iff.mpr hR) hx hx')
    (transfer (hp.dvd_primorial_iff.mpr hR) hy hy')

private noncomputable def weight (R x : ℕ) : ℝ :=
  ∑ p ∈ x.primeFactors.filter (R < ·), (1 : ℝ) / p

private def primes (R n : ℕ) := (Ioo R (n + 1)).filter Nat.Prime

private lemma inv_sq (R n : ℕ) :
    ∑ p ∈ primes R n, ((p : ℝ) ^ 2)⁻¹ ≤ 2 / (R + 1) :=
  (sum_le_sum_of_subset_of_nonneg (filter_subset ..) (by intros; positivity)).trans
    (sum_Ioo_inv_sq_le R (n + 1))

private lemma prime_coprime {R p : ℕ} (hp : p.Prime) (h : R < p) : (primorial R).Coprime p :=
  (hp.coprime_iff_not_dvd.mpr (fun hd ↦ h.not_ge (hp.dvd_primorial_iff.mp hd))).symm

private lemma noncoprime_fiber {n R j x : ℕ} (hx : x ≠ 0) (hc : Compatible R x j) :
    size ((fiber (interval n) (primorial R) j).filter fun y ↦ ¬ x.Coprime y) ≤
      (n : ℝ) / primorial R * weight R x + x.primeFactors.card := by
  let Q := primorial R
  let C := fiber (interval n) Q j
  let P := x.primeFactors.filter (R < ·)
  calc
    _ ≤ ∑ p ∈ P, (size (C.filter fun y ↦ p ∣ y)) := by
      apply cover
      intro y hy
      obtain ⟨hy, hn⟩ := mem_filter.mp hy
      obtain ⟨p, hp, hpx, hpy⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
      have hpR : R < p := lt_of_not_ge fun h ↦ hc hp h hpx
        (transfer (hp.dvd_primorial_iff.mpr h) (mem_filter.mp hy).2 hpy)
      exact ⟨p, mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hpx, hx⟩, hpR⟩,
        mem_filter.mpr ⟨hy, hpy⟩⟩
    _ ≤ ∑ p ∈ P, ((n : ℝ) / Q * (1 / p) + 1) := by
      apply sum_le_sum
      intro p hp
      rw [← div_eq_mul_one_div, div_div]
      have h := Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1
      exact fiber_mult _ _ _ _ (primorial_pos R) h.pos (prime_coprime h (mem_filter.mp hp).2)
    _ = (n : ℝ) / Q * weight R x + P.card := by
      rw [weight, sum_add_distrib, mul_sum, sum_const, nsmul_eq_mul, mul_one]
    _ ≤ _ := by
      have h := cc (filter_subset (R < ·) x.primeFactors)
      linarith only [h]

private noncomputable def heavySet (n R : ℕ) (η : ℝ) :=
  (interval n).filter fun x ↦ η < weight R x

private lemma heavy (n R : ℕ) (η : ℝ) :
    η * size (heavySet n R η) * (R + 1) ≤ 2 * (n : ℝ) := by
  classical
  have hw (x) (hx : x ∈ interval n) : weight R x =
      ∑ p ∈ primes R n, if p ∣ x then (1 : ℝ) / p else 0 := by
    obtain ⟨hx₁, hxn⟩ := mem_Icc.mp hx
    rw [weight, ← sum_filter]
    congr 1
    ext p
    simp only [primes, mem_filter, Nat.mem_primeFactors, mem_Ioo]
    constructor
    · rintro ⟨⟨hp, hd, _⟩, hr⟩
      exact ⟨⟨⟨hr, Nat.lt_succ_of_le ((Nat.le_of_dvd hx₁ hd).trans hxn)⟩, hp⟩, hd⟩
    · rintro ⟨⟨⟨hr, _⟩, hp⟩, hd⟩
      exact ⟨⟨hp, hd, Nat.ne_zero_of_lt hx₁⟩, hr⟩
  have hm : η * size (heavySet n R η) ≤ (n : ℝ) * (2 / (R + 1)) := calc
    _ = ∑ x ∈ heavySet n R η, η := by simp [mul_comm]
    _ ≤ ∑ x ∈ heavySet n R η, weight R x := sum_le_sum fun x hx ↦ (mem_filter.mp hx).2.le
    _ ≤ ∑ x ∈ interval n, weight R x :=
      sum_le_sum_of_subset_of_nonneg (filter_subset ..) (by intros; unfold weight; positivity)
    _ = ∑ p ∈ primes R n, (1 / (p : ℝ)) * ((n / p : ℕ) : ℝ) := by
      rw [sum_congr rfl hw, sum_comm]
      exact sum_congr rfl fun p _ ↦ by
        rw [← sum_filter, sum_const, nsmul_eq_mul, interval_eq, Nat.Ioc_filter_dvd_card_eq_div, mul_comm]
    _ ≤ ∑ p ∈ primes R n, (n : ℝ) * ((p : ℝ)^2)⁻¹ := by
      apply sum_le_sum
      intro p _
      calc
        _ ≤ (1 / (p : ℝ)) * ((n : ℝ) / p) :=
          mul_le_mul_of_nonneg_left Nat.cast_div_le (by positivity)
        _ = _ := by ring
    _ ≤ _ := by rw [← mul_sum]; gcongr; exact inv_sq R n
  have ht := mul_le_mul_of_nonneg_right hm (show 0 ≤ (R : ℝ) + 1 by positivity)
  rw [← mul_div_assoc, div_mul_cancel₀ _ (by positivity)] at ht
  nlinarith only [ht]

private lemma prime_product {x k : ℕ} {P : Finset ℕ} (hx : 0 < x)
    (hP : P ⊆ x.primeFactors) (hk : ∀ p ∈ P, k ≤ p) : k ^ P.card ≤ x := calc
  _ = ∏ _ ∈ P, k := (prod_const _).symm
  _ ≤ ∏ p ∈ P, p := prod_le_prod' hk
  _ ≤ ∏ p ∈ x.primeFactors, p :=
    prod_le_prod_of_subset_of_one_le' hP fun _ hp _ ↦ (Nat.prime_of_mem_primeFactors hp).one_lt.le
  _ ≤ x := Nat.le_of_dvd hx (Nat.prod_primeFactors_dvd _)

private lemma factor_bound {x n : ℕ} (hx : 0 < x) (hxn : x ≤ n) :
    size x.primeFactors ≤ Nat.log 2 n := by
  exact_mod_cast Nat.le_log_of_pow_le (by decide : 1 < (2 : ℕ))
    ((prime_product hx (Subset.rfl) fun _ hp ↦ (Nat.prime_of_mem_primeFactors hp).two_le).trans hxn)

private lemma weight_top {R x n : ℕ} (hx : 0 < x) (hxn : x ≤ n) (hR : 2 ^ 48 ≤ R + 1)
    (hn : n < 64 ^ (R + 1)) : weight R x ≤ 1 / 8 := by
  let P := x.primeFactors.filter (R < ·)
  have h := prime_product hx (P := P) (filter_subset ..) (fun p hp ↦ (mem_filter.mp hp).2)
  have hc : 8 * P.card < R + 1 := by
    by_contra! h'
    apply hn.not_ge
    calc
      _ = 2 ^ (6 * (R + 1)) := by rw [pow_mul]; rfl
      _ ≤ 2 ^ (48 * P.card) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = (2 ^ 48) ^ P.card := pow_mul ..
      _ ≤ _ := (Nat.pow_le_pow_left hR _).trans (h.trans hxn)
  have hcr : 8 * size P ≤ R + 1 := mod_cast hc.le
  calc
    _ ≤ ∑ p ∈ P, (1 : ℝ) / (R + 1) := sum_le_sum fun p hp ↦
      one_div_le_one_div_of_le (by positivity) (mod_cast (mem_filter.mp hp).2)
    _ ≤ _ := by rw [sum_const, nsmul_eq_mul, ← div_eq_mul_one_div, div_le_iff₀ (by positivity)]; linarith

private noncomputable abbrev block (n R : ℕ) : ℝ := (n : ℝ) / primorial R

private noncomputable abbrev light (l : ℕ) (δ : ℝ) := δ / (8 * (l : ℝ))

private lemma light_mul (n R l : ℕ) (δ : ℝ) (hl : 1 ≤ l) :
    δ * size (heavySet n R (light l δ)) * (R+1) ≤ 16 * (l : ℝ) * n := by
  have h₀ : (0 : ℝ) < l := mod_cast hl
  have h := heavy n R (light l δ)
  unfold light at h
  rw [div_mul_eq_mul_div δ, div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h
  nlinarith only [h]

private lemma factor_scale {l n R : ℕ} {δ T : ℝ} (hδ : 0 < δ)
    (hT : 1 ≤ T) (hQ : (primorial R : ℝ) ≤ T) (hn : T ^ 3 ≤ n)
    (hbig : 104 * (l : ℝ) ≤ δ * T) (hlog : (Nat.log 2 n : ℝ) ≤ 12 * T) :
    (l : ℝ) * ((Nat.log 2 n : ℝ) + 1) ≤ δ * block n R / 8 := by
  have hB : T ^ 2 ≤ block n R := (le_div_iff₀ (mod_cast primorial_pos R)).mpr
    (by nlinarith only [hn, mul_le_mul_of_nonneg_left hQ (sq_nonneg T)])
  nlinarith only [mul_le_mul_of_nonneg_right hbig (show 0 ≤ T by linarith),
    mul_le_mul_of_nonneg_left hB hδ.le,
    mul_le_mul_of_nonneg_left (show (Nat.log 2 n : ℝ) + 1 ≤ 13*T by linarith)
      (show (0 : ℝ) ≤ l by positivity)]

private lemma clean_weight {A : Finset ℕ} {n R x : ℕ} {η : ℝ} (hA : A ⊆ interval n)
    (hx : x ∈ A \ heavySet n R η) : weight R x ≤ η :=
  le_of_not_gt fun h ↦ (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨hA (mem_sdiff.mp hx).1, h⟩)

private lemma remove_le {α : Type*} [DecidableEq α] (A B : Finset α) :
    size A - B.card ≤ (A \ B).card := by
  apply sub_le_iff_le_add.mpr
  exact_mod_cast (card_sdiff_add_card_inter A B).symm.le.trans
    (Nat.add_le_add_left (card_le_card inter_subset_right) _)

-- Choose the first side from the light vertices and use a union bound on their excluded neighbors.
private lemma sieve {A D : Finset ℕ} {l n R x a b : ℕ} {δ : ℝ}
    (hA : A ⊆ interval n) (hD : D ⊆ A) (hl : 1 ≤ l) (hx : x ∈ A) (hw : weight R x ≤ δ / 4)
    (hlight : ∀ u ∈ D, weight R u ≤ light l δ)
    (ha : Compatible R x a) (hb : Compatible R x b) (hab : Compatible R a b)
    (da : δ * block n R ≤ (fiber D (primorial R) a).card)
    (db : δ * block n R ≤ (fiber D (primorial R) b).card)
    (hfac : (l : ℝ) * ((Nat.log 2 n : ℝ) + 1) ≤ δ * block n R / 8) :
    Contains A l := by
  classical
  let Q := primorial R
  set B := block n R
  let F j := fiber D Q j
  let bad (y j : ℕ) := (F j).filter fun z ↦ ¬ y.Coprime z
  let S j := F j \ insert 1 (bad x j)
  let k : ℝ := Nat.log 2 n
  have hl' : (1 : ℝ) ≤ l := mod_cast hl
  have hk : 0 ≤ k := by positivity
  change (l : ℝ) * (k+1) ≤ δ*B/8 at hfac
  have hlk : k+1 ≤ (l : ℝ)*(k+1) := le_mul_of_one_le_left (by linarith) hl'
  have hll : (l : ℝ) ≤ (l : ℝ)*(k+1) := le_mul_of_one_le_right (by positivity) (by linarith)
  have hm y j (hy : y ∈ A) (hc : Compatible R y j) : size (bad y j) ≤ B * weight R y + k := by
    obtain ⟨hy₀, hyn⟩ := mem_Icc.mp (hA hy)
    linarith only [cc (filter_subset_filter (fun v ↦ ¬ y.Coprime v) (fiber_sub (j := j) (Q := Q) (hD.trans hA))),
      noncoprime_fiber (n := n) (Nat.ne_zero_of_lt hy₀) hc, factor_bound hy₀ hyn]
  have hs j (hj : Compatible R x j) (d : δ*B ≤ (F j).card) :
      3*δ*B/4 - (k+1) ≤ (S j).card := by
    have hi : size (insert 1 (bad x j)) ≤ (bad x j).card + 1 := mod_cast card_insert_le 1 (bad x j)
    linarith only [remove_le (F j) (insert 1 (bad x j)), hi, d, hm x j hx hj,
      mul_le_mul_of_nonneg_left hw (show 0 ≤ B by positivity)]
  obtain ⟨U, hU, hu⟩ := exists_subset_card_eq (s := S a) (n := l) (by
    apply Nat.cast_le (α := ℝ).mp
    linarith only [hs a ha da, hfac, hlk, hll])
  have member j y (hy : y ∈ S j) : y ∈ D ∧ y ≡ j [MOD Q] ∧ 1 < y ∧ x.Coprime y := by
    obtain ⟨hy, hf⟩ := mem_sdiff.mp hy
    have ha := (mem_filter.mp hy).1
    have hgt := (mem_Icc.mp (hA (hD ha))).1
    simp only [mem_insert, bad, mem_filter, hy, true_and, not_or, not_not] at hf
    exact ⟨ha, (mem_filter.mp hy).2, by omega, hf.2⟩
  let Z := U.biUnion fun u ↦ bad u b
  have hZ : size Z ≤ δ*B/8 + (l : ℝ)*k := calc
    _ ≤ ∑ u ∈ U, size (bad u b) := mod_cast card_biUnion_le
    _ ≤ ∑ _ ∈ U, (B * light l δ + k) := by
      apply sum_le_sum
      intro u hu
      obtain ⟨huD, huM, _, _⟩ := member a u (hU hu)
      have hw' := hlight u huD
      exact (hm u b (hD huD) (compatible_mod hab huM Nat.ModEq.rfl)).trans (by gcongr)
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, hu]
      unfold light
      have hl₀ : (l : ℝ) ≠ 0 := by linarith
      field_simp
  obtain ⟨V, hV, hv⟩ := exists_subset_card_eq (s := S b \ Z) (n := l) (by
    apply Nat.cast_le (α := ℝ).mp
    linarith only [remove_le (S b) Z, hs b hb db, hZ, hfac, hlk, hll])
  have hV' : V ⊆ S b := hV.trans sdiff_subset
  have uMem u (hu' : u ∈ U) := member a u (hU hu')
  have vMem v (hv' : v ∈ V) := member b v (hV' hv')
  exact embed hx (fun u hu ↦ hD (uMem u hu).1) (fun v hv ↦ hD (vMem v hv).1) hu hv
    (fun u hu ↦ (uMem u hu).2.2.1) (fun v hv ↦ (vMem v hv).2.2.1)
    (fun u hu ↦ (uMem u hu).2.2.2) (fun v hv ↦ (vMem v hv).2.2.2)
    (fun u hu v hv ↦ by
      by_contra hn
      exact (mem_sdiff.mp (hV hv)).2 (mem_biUnion.mpr
        ⟨u, hu, mem_filter.mpr ⟨(mem_sdiff.mp (hV' hv)).1, hn⟩⟩))

private def offsets : Finset ℕ := {0, 2, 3, 4, 6}

-- These five offsets form a clique whenever the window starts at a unit modulo 6.
private lemma offset_edge {m a b : ℕ} (h₂ : m % 2 = 1) (h₃ : m % 3 ≠ 0)
    (ha : a ∈ offsets) (hb : b ∈ offsets) (hne : a ≠ b) : (m + a).Coprime (m + b) := by
  suffices h : ∀ a b, a ∈ offsets → b ∈ offsets → a < b → (m + a).Coprime (m + b) by
    rcases lt_or_gt_of_ne hne with hab | hab
    · exact h a b ha hb hab
    · exact (h b a hb ha hab).symm
  clear ha hb hne a b
  intro a b ha hb hab
  have ha' := ha
  have hb' := hb
  simp only [offsets, mem_insert, mem_singleton] at ha' hb'
  have hd : b - a ≤ 6 ∧ b - a ≠ 5 ∧
      (2 ∣ b - a → a % 2 = 0) ∧ (3 ∣ b - a → a % 3 = 0) := by omega
  rw [show m + b = (b - a) + (m + a) by omega, Nat.coprime_add_self_right]
  apply Nat.coprime_of_dvd
  intro p hp hpm hpd
  have hp2 := hp.two_le
  have hp6 := (Nat.le_of_dvd (by omega : 0 < b - a) hpd).trans hd.1
  interval_cases p
  · have := hd.2.2.1 hpd; omega
  · have := hd.2.2.2 hpd; omega
  · norm_num at hp
  · omega
  · norm_num at hp

private lemma window_bound {m : ℕ} {f : ℕ → ℝ} {d M : ℝ} (hd : d ≤ M)
    (hm₂ : m % 2 = 1) (hm₃ : m % 3 ≠ 0) (hf : ∀ k, f k ≤ M)
    (h : ¬ ∃ a b c, d < f a ∧ d < f b ∧ d < f c ∧
      (m + a).Coprime (m + b) ∧ (m + a).Coprime (m + c) ∧ (m + b).Coprime (m + c)) :
    ∑ k ∈ range 7, f k ≤ 4 * M + 3 * d := by
  classical
  let G := offsets.filter fun k ↦ d < f k
  have hG : G.card ≤ 2 := by
    by_contra! hgt
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := two_lt_card.mp hgt
    obtain ⟨ha, da⟩ := mem_filter.mp ha
    obtain ⟨hb, db⟩ := mem_filter.mp hb
    obtain ⟨hc, dc⟩ := mem_filter.mp hc
    exact h ⟨a, b, c, da, db, dc, offset_edge hm₂ hm₃ ha hb hab,
      offset_edge hm₂ hm₃ ha hc hac, offset_edge hm₂ hm₃ hb hc hbc⟩
  let H := (range 7).filter fun k ↦ d < f k
  let L := (range 7).filter fun k ↦ ¬ d < f k
  have hH : H.card ≤ 4 := by
    have sub : H ⊆ G ∪ {1, 5} := by
      intro k hk
      obtain ⟨hk, hc⟩ := mem_filter.mp hk
      simp only [mem_union, G, mem_filter, offsets, mem_range, mem_insert, mem_singleton, hc, and_true] at hk ⊢
      omega
    have := (card_le_card sub).trans (card_union_le G {1, 5})
    have : ({1, 5} : Finset ℕ).card ≤ 2 := card_le_two
    omega
  have hH' : size H ≤ 4 := mod_cast hH
  have hrs : size H + L.card = 7 := by
    exact_mod_cast (by simpa only [card_range] using card_filter_add_card_filter_not (s := range 7) (fun k ↦ d < f k) :
      H.card + L.card = 7)
  have hHsum : ∑ k ∈ H, f k ≤ size H * M := by
    simpa [nsmul_eq_mul] using sum_le_card_nsmul H f M (fun k _ ↦ hf k)
  have hLsum : ∑ k ∈ L, f k ≤ size L * d := by
    simpa [nsmul_eq_mul] using sum_le_card_nsmul L f d (fun k hk ↦ le_of_not_gt (mem_filter.mp hk).2)
  rw [← sum_filter_add_sum_filter_not (range 7) (fun k ↦ d < f k)]
  nlinarith only [hHsum, hLsum, mul_le_mul_of_nonneg_right hH' (sub_nonneg.mpr hd),
    congrArg (fun x : ℝ ↦ x * d) hrs]

private lemma sum_shift (f : ℕ → ℕ) (Q : ℕ) (h : Function.Periodic f Q) (r : ℕ) :
    ∑ u ∈ range Q, f (u+r) = ∑ u ∈ range Q, f u := by
  have he := (sum_range_add f r Q).symm.trans (by rw [add_comm r Q, sum_range_add])
  have h' := sum_congr (s₁ := range r) rfl (fun u _ ↦ h u)
  simp only [add_comm Q, h'] at he
  rw [add_comm (∑ u ∈ range Q, f u)] at he
  simpa only [add_comm r] using Nat.add_left_cancel he

private lemma sum_residue (A : Finset ℕ) {q r : ℕ} (hq : 0 < q) (hr : r < 6) :
    ∑ i ∈ range q, (fiber A (6 * q) (6 * i + r)).card = (fiber A 6 r).card := by
  symm
  rw [card_eq_sum_card_fiberwise (f := fun y ↦ y % (6 * q) / 6) (t := range q) ?_]
  · refine sum_congr rfl fun i hi ↦ ?_
    have hi' := mem_range.mp hi
    unfold fiber
    rw [filter_filter]
    congr 1
    apply filter_congr
    intro y _
    have h := Nat.mod_mul_right_mod y 6 q
    simp only [Nat.ModEq, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt (show 6 * i + r < 6 * q by omega)]
    omega
  · intro y _
    simp only [mem_coe, mem_range]

    have := Nat.mod_lt y (show 0 < 6 * q by omega)
    omega

private lemma window_sum (A : Finset ℕ) {q r : ℕ} (hq : 0 < q) (hr : r < 6) :
    ∑ i ∈ range q, ∑ k ∈ range 7, (fiber A (6 * q) (6 * i + r + k)).card =
      (fiber A 6 r).card + A.card := by
  let f j := (fiber A (6 * q) j).card
  have hf : Function.Periodic f (6 * q) := fun j ↦ congrArg card
    (filter_congr fun x _ ↦ by simp [Nat.ModEq, Nat.add_mod_right])
  have hbase : ∑ u ∈ range (6*q), f u = A.card := by
    symm
    rw [card_eq_sum_card_fiberwise (f := fun y : ℕ ↦ y % (6*q)) (t := range (6*q))
      (fun y _ ↦ mem_range.mpr (Nat.mod_lt y (by omega)))]
    exact sum_congr rfl fun u hu ↦ by simp [f, fiber, Nat.ModEq, Nat.mod_eq_of_lt (mem_range.mp hu)]
  have blocks (g : ℕ → ℕ) (j : ℕ) :
      ∑ u ∈ range (6*j), g u = ∑ i ∈ range j, ∑ k ∈ range 6, g (6*i+k) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ (fun i ↦ ∑ k ∈ range 6, g (6*i+k)) j]
  have hwin (i : ℕ) : ∑ k ∈ range 7, f (6 * i + r + k) =
      f (6 * i + r) + ∑ k ∈ range 6, f ((6 * i + k) + (r + 1)) := by
    rw [sum_range_succ', add_comm]
    simp only [add_zero]
    congr 1
    exact sum_congr rfl fun k _ ↦ by congr 1; omega
  change ∑ i ∈ range q, ∑ k ∈ range 7, f (6 * i + r + k) = _
  rw [sum_congr rfl (fun i _ ↦ hwin i), sum_add_distrib, sum_residue A hq hr,
    ← blocks (fun u ↦ f (u + (r + 1))) q, sum_shift f _ hf, hbase]

private lemma dense_window {A : Finset ℕ} {n R r : ℕ} {δ : ℝ} (hA : A ⊆ interval n)
    (hr : r = 1 ∨ r = 5) (h₆ : 6 ∣ primorial R) (hd : δ ≤ 1)
    (h : (2 * (n : ℝ) / 3 + 2 * (primorial R : ℝ) / 3 + δ * n / 2) <
      (fiber A 6 r).card + A.card) :
    ∃ a b c, a.Coprime b ∧ a.Coprime c ∧ b.Coprime c ∧
      δ * block n R < (fiber A (primorial R) a).card ∧
      δ * block n R < (fiber A (primorial R) b).card ∧
      δ * block n R < (fiber A (primorial R) c).card := by
  by_contra hno
  obtain ⟨q, hq⟩ := h₆
  have hq₀ : 0 < q := by have := primorial_pos R; omega
  set B := block n R
  have hb : δ * B ≤ B + 1 := by
    have := mul_le_mul_of_nonneg_right hd (show 0 ≤ B by positivity)
    linarith
  have hw (i : ℕ) : ∑ k ∈ range 7, size (fiber A (primorial R) (6*i+r+k)) ≤
      4 * (B + 1) + 3 * (δ * B) :=
    window_bound (m := 6*i+r) hb (by omega) (by omega) (fun k ↦ (cc (fiber_sub hA)).trans (fiber_bounds n _ _ (primorial_pos R)).2) (by
      rintro ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩
      exact hno ⟨_, _, _, hab, hac, hbc, ha, hb, hc⟩)
  have hs := sum_le_sum (fun i (_ : i ∈ range q) ↦ hw i)
  rw [sum_const, card_range, nsmul_eq_mul] at hs
  have hsum : (∑ i ∈ range q, ∑ k ∈ range 7, size (fiber A (primorial R) (6*i+r+k))) =
      (fiber A 6 r).card + A.card := by
    rw [hq]
    exact_mod_cast window_sum A hq₀ (by omega : r < 6)
  have hq' : (primorial R : ℝ) = 6 * (q : ℝ) := mod_cast hq
  have he : (q : ℝ) * (4 * (B + 1) + 3 * (δ * B)) =
      2 * (n : ℝ) / 3 + 2 * (primorial R : ℝ) / 3 + δ * n / 2 := by
    rw [show B = (n : ℝ) / primorial R from rfl, hq']
    have hqp : (0 : ℝ) < q := mod_cast hq₀
    field_simp
    ring
  rw [hsum, he] at hs
  linarith

private def base (n : ℕ) := (interval n).filter fun x ↦ 2 ∣ x ∨ 3 ∣ x

private def extra (A : Finset ℕ) := A.filter fun x ↦ ¬ (2 ∣ x ∨ 3 ∣ x)

private lemma card_base (n : ℕ) : (base n).card = n / 2 + n / 3 - n / 6 := by
  rw [base, interval_eq, filter_or]
  have hi : (Ioc 0 n).filter (2 ∣ ·) ∩ (Ioc 0 n).filter (3 ∣ ·) = (Ioc 0 n).filter (6 ∣ ·) := by
    rw [← filter_and]
    exact filter_congr fun x _ ↦ ⟨fun h ↦ (by decide : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd h.1 h.2,
      fun h ↦ ⟨dvd_trans (by decide : 2 ∣ 6) h, dvd_trans (by decide : 3 ∣ 6) h⟩⟩
  have h := card_union_add_card_inter ((Ioc 0 n).filter (2 ∣ ·)) ((Ioc 0 n).filter (3 ∣ ·))
  rw [hi] at h
  simpa only [Nat.Ioc_filter_dvd_card_eq_div] using Nat.eq_sub_of_add_eq h

private lemma missing_lt {A : Finset ℕ} {n : ℕ} (hA : A ⊆ interval n)
    (h : n / 2 + n / 3 - n / 6 < A.card) : (base n \ A).card < (extra A).card := by
  have he : A \ base n = extra A := by
    ext x
    by_cases hx : x ∈ A
    · simp [hx, base, extra, hA hx]
    · simp [hx, extra]
  have h₁ := card_sdiff_add_card_inter (base n) A
  have h₂ := card_sdiff_add_card_inter A (base n)
  rw [he, inter_comm A] at h₂
  rw [card_base] at h₁
  omega

private lemma extra_split (A : Finset ℕ) :
    size (extra A) ≤ (fiber A 6 1).card + (fiber A 6 5).card := by
  exact_mod_cast (card_le_card (show extra A ⊆ fiber A 6 1 ∪ fiber A 6 5 from by
    intro x hx
    simp only [extra, mem_filter, not_or] at hx
    simp only [mem_union, fiber, mem_filter, Nat.ModEq, hx.1, true_and,
      show 1 % 6 = 1 by decide, show 5 % 6 = 5 by decide]
    omega)).trans (card_union_le _ _)

private lemma primorial_step {k : ℕ} (h : (k + 1).Prime) :
    primorial (k + 1) = (k + 1) * primorial k := by
  simp [primorial, range_add_one (n := k + 1), filter_insert, h]

private lemma primorial_flat {k : ℕ} (h : ¬ (k + 1).Prime) : primorial (k + 1) = primorial k := by
  simp [primorial, range_add_one (n := k + 1), filter_insert, h]

-- Squaring the ratio makes the factors for successive odd candidates telescope.
private lemma wallis (L : ℕ) (hL : 2 ≤ L) : primorial L ^ 2 ≤ 3 * L * (primorial L).totient ^ 2 := by
  induction L using Nat.strong_induction_on with
  | _ L ih =>
    rcases (by omega : L = 2 ∨ L = 3 ∨ 4 ≤ L) with rfl | rfl | h₄
    · decide
    · decide
    obtain ⟨k, rfl⟩ : ∃ k, L = k + 1 := ⟨L - 1, by omega⟩
    by_cases hp : (k + 1).Prime
    · have hc : (k + 1).Coprime (primorial k) :=
        hp.coprime_iff_not_dvd.mpr fun h ↦ by have := hp.dvd_primorial_iff.mp h; omega
      rw [primorial_step hp, Nat.totient_mul hc, Nat.totient_prime hp, Nat.add_sub_cancel]
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      have ho : Odd j := by
        obtain ⟨a, ha⟩ := hp.odd_of_ne_two (by omega)
        exact ⟨a - 1, by omega⟩
      rw [primorial_succ (by omega) ho]
      let P := primorial j
      let t := P.totient
      change ((j+2)*P)^2 ≤ 3*(j+2)*((j+1)*t)^2
      have h : P^2 ≤ 3*j*t^2 := ih j (by omega) (by omega)
      have hs : j*(j+2) ≤ (j+1)^2 := by nlinarith
      nlinarith only [Nat.mul_le_mul_right ((j+2)^2) h, Nat.mul_le_mul_left (3*(j+2)*t^2) hs]
    · rw [primorial_flat hp]
      exact (ih k (by omega) (by omega)).trans (by gcongr; omega)

private lemma budget {m n : ℝ} {L : ℕ} (hL : 2 ≤ L) (hm : 0 ≤ m) (hn : 0 ≤ n)
    (h : 1200 * (L : ℝ) * m ^ 2 ≤ n ^ 2) :
    5 * m ≤ ((primorial L).totient : ℝ) * (n / primorial L) / 4 := by
  let Q := primorial L
  let t : ℝ := Q.totient
  have hQ : (0 : ℝ) < Q := mod_cast primorial_pos L
  have hw : (Q : ℝ) ^ 2 ≤ 3 * L * t ^ 2 := by dsimp [Q, t]; exact_mod_cast wallis L hL
  have hs : (20 * m * Q) ^ 2 ≤ (n * t) ^ 2 := by
    nlinarith only [mul_le_mul_of_nonneg_left hw (show 0 ≤ 400 * m ^ 2 by positivity),
      mul_le_mul_of_nonneg_right h (sq_nonneg t)]
  have hu := (sq_le_sq₀ (show 0 ≤ 20 * m * Q by positivity) (show 0 ≤ n * t by positivity)).mp hs
  have he : (n / Q : ℝ) * Q = n := div_mul_cancel₀ _ hQ.ne'
  apply le_of_mul_le_mul_right _ hQ
  nlinarith only [hu, congrArg (fun a : ℝ ↦ a * t) he]

-- A residue with gcd d shares with the primorial exactly the prime factors of d.
private lemma sparse_class {A : Finset ℕ} {n L d : ℕ} (hL : 3 ≤ L) (hd : d = 2 ∨ d = 3)
    (hq : 4 * (primorial L : ℝ) ≤ n)
    (hm : 5 * size (base n \ A) ≤ ((primorial L).totient : ℝ) * block n L / 4) :
    ∃ j, (∀ ⦃p⦄, p.Prime → p ≤ L → (p ∣ j ↔ p ∣ d)) ∧
      block n L / 2 ≤ (fiber A (primorial L) j).card := by
  let Q := primorial L
  let M := base n \ A
  let U := (range Q).filter fun u ↦ Q.gcd u = d
  have hp : d.Prime := by rcases hd with rfl | rfl; exacts [Nat.prime_two, Nat.prime_three]
  have hdQ : d ∣ Q := hp.dvd_primorial_iff.mpr (by omega)
  have htot : Q.totient ≤ d * U.card := by
    change Q.totient ≤ d * ((range Q).filter fun u ↦ Q.gcd u = d).card
    rw [← Nat.totient_div_of_dvd hdQ]
    obtain ⟨q, eq⟩ := hdQ
    have hc : d.Coprime q := Nat.coprime_of_squarefree_mul (eq ▸ squarefree_primorial L)
    rw [eq, Nat.totient_mul hc, Nat.mul_div_cancel_left _ hp.pos]
    exact Nat.mul_le_mul_right _ (Nat.totient_le d)
  have ht : 0 < Q.totient := Nat.totient_pos.mpr (primorial_pos L)
  have hU : U.Nonempty := card_pos.mp (by
    by_contra! h
    rw [show U.card = 0 by omega, mul_zero] at htot
    omega)
  have hf : ∑ u ∈ U, (fiber M Q u).card ≤ M.card := calc
    _ = (M.filter fun x ↦ x % Q ∈ U).card := by
      rw [← sum_card_fiberwise_eq_card_filter]
      exact sum_congr rfl fun u hu ↦ by
        simp [fiber, Nat.ModEq, Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hu).1)]
    _ ≤ _ := card_filter_le ..
  obtain ⟨j, hj, hj'⟩ := exists_le_of_sum_le hU
    (f := fun u ↦ (fiber M Q u).card * U.card) (g := fun _ ↦ M.card) (by
      rw [← sum_mul, sum_const, nsmul_eq_mul]
      simpa only [Nat.cast_id, mul_comm U.card] using Nat.mul_le_mul_right U.card hf)
  have hg : Q.gcd j = d := (mem_filter.mp hj).2
  refine ⟨j, ?_, ?_⟩
  · intro p hp hr
    rw [← hg, Nat.dvd_gcd_iff, and_iff_right (hp.dvd_primorial_iff.mpr hr)]
  · let F := fiber (interval n) Q j
    let G := fiber A Q j
    let D := fiber M Q j
    have hsub : F \ G ⊆ D := by
      intro y hy
      obtain ⟨hyF, hyG⟩ := mem_sdiff.mp hy
      obtain ⟨hyI, hym⟩ := mem_filter.mp hyF
      have hd' : d ∣ y := transfer hdQ hym.symm (hg ▸ Nat.gcd_dvd_right Q j)
      exact mem_filter.mpr ⟨mem_sdiff.mpr
        ⟨mem_filter.mpr ⟨hyI, by rcases hd with rfl | rfl <;> tauto⟩,
          fun ha ↦ hyG (mem_filter.mpr ⟨ha, hym⟩)⟩, hym⟩
    have hD : size D * Q.totient ≤ 5 * size M := by
      have h : D.card * Q.totient ≤ 5 * M.card := by
        nlinarith only [Nat.mul_le_mul_left D.card htot, Nat.mul_le_mul_left d hj',
          Nat.mul_le_mul_right M.card (show d ≤ 5 by omega)]
      exact_mod_cast h
    have hD' : size D ≤ block n L / 4 := by
      apply le_of_mul_le_mul_right _ (show (0 : ℝ) < Q.totient from mod_cast ht)
      nlinarith only [hD, hm]
    have hB : 4 ≤ block n L := (le_div_iff₀ (mod_cast primorial_pos L)).mpr hq
    linarith only [(fiber_bounds n Q j (primorial_pos L)).1, remove_le F G, cc hsub, hD', hB]

private lemma sparse {A D : Finset ℕ} {l n L x : ℕ} (hA : A ⊆ interval n) (hD : D ⊆ A)
    (hl : 1 ≤ l) (hL : 3 ≤ L) (hx : x ∈ extra A) (hw : weight L x ≤ 1 / 8)
    (hq : 4 * (primorial L : ℝ) ≤ n) (hlight : ∀ u ∈ D, weight L u ≤ light l (1/2))
    (hfac : (l : ℝ) * ((Nat.log 2 n : ℝ) + 1) ≤ block n L / 16)
    (hm : 5 * size (base n \ D) ≤ ((primorial L).totient : ℝ) * block n L / 4) :
    Contains A l := by
  obtain ⟨a, ha, da⟩ := sparse_class hL (Or.inl (rfl : 2 = 2)) hq hm
  obtain ⟨b, hb, db⟩ := sparse_class hL (Or.inr (rfl : 3 = 3)) hq hm
  obtain ⟨hxA, hx⟩ := mem_filter.mp hx
  refine sieve (a := a) (b := b) hA hD hl hxA (by convert hw using 1; norm_num)
    hlight ?_ ?_ ?_ (by linarith only [da]) (by linarith only [db]) (by linarith only [hfac])
  · intro p hp hr hx' hy
    exact hx (Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp ((ha hp hr).mp hy) ▸ hx'))
  · intro p hp hr hx' hy
    exact hx (Or.inr ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp ((hb hp hr).mp hy) ▸ hx'))
  · intro p hp hr hpa hpb
    exact compatible (by decide : Nat.Coprime 2 3) hp hr ((ha hp hr).mp hpa) ((hb hp hr).mp hpb)

private lemma log_bound {n R : ℕ} {T : ℝ} (hn : 0 < n) (hR : (R : ℝ) ≤ T)
    (hT : 1 ≤ T) (h : n < 64 ^ (R+1)) : (Nat.log 2 n : ℝ) ≤ 12 * T := by
  have hn₂ : n < 2 ^ (6*(R+1)) := by rwa [pow_mul]
  have hN : (Nat.log 2 n : ℝ) ≤ 6 * ((R : ℝ)+1) := by
    exact_mod_cast (Nat.log_lt_of_lt_pow hn.ne' hn₂).le
  linarith only [hN, hR, hT]

private lemma sparse_budget {A : Finset ℕ} {l n L : ℕ} (hA : A ⊆ interval n)
    (hl : 1 ≤ l) (hL : 4000000 * l^2 ≤ L)
    (hm : size (base n \ A) ≤ (extra A).card)
    (hs : size (extra A) * (4000000 * (l : ℝ)^2) ≤ 2 * (n : ℝ))
    (hmin : 4000000*l^2 < L → ∀ x ∈ extra A, 1/8 < weight (L-1) x) :
    1200 * (L : ℝ) * size (base n \ (A \ heavySet n L (light l (1/2))))^2 ≤ (n : ℝ)^2 := by
  let H := heavySet n L (light l (1/2))
  let m : ℝ := (base n \ (A \ H)).card
  let m₀ : ℝ := (base n \ A).card
  have hl' : (1 : ℝ) ≤ l := mod_cast hl
  have hLr : 4000000 * (l : ℝ)^2 ≤ L := mod_cast hL
  have hLp : (0 : ℝ) < L := by nlinarith only [hLr, hl', sq_nonneg ((l:ℝ)-1)]
  change m₀ ≤ size (extra A) at hm
  have hmL : m₀ * L ≤ 16 * (n : ℝ) := by
    by_cases he : L = 4000000*l^2
    · have he' : (L : ℝ) = 4000000*(l : ℝ)^2 := mod_cast he
      rw [he']
      nlinarith only [hs, mul_le_mul_of_nonneg_right hm (show 0 ≤ 4000000*(l : ℝ)^2 by positivity),
        show (0 : ℝ) ≤ n by positivity]
    · have hc : size (extra A) ≤ size (heavySet n (L-1) (1/8)) :=
        cc fun x hx ↦ mem_filter.mpr ⟨hA (mem_filter.mp hx).1, hmin (by omega) x hx⟩
      have hh := heavy n (L-1) (1/8)
      have hcast : ((L - 1 : ℕ) : ℝ) + 1 = L := mod_cast Nat.sub_add_cancel (show 1 ≤ L by omega)
      rw [hcast] at hh
      nlinarith only [mul_le_mul_of_nonneg_right (hm.trans hc) hLp.le, hh]
  have hsub : base n \ (A \ H) ⊆ (base n \ A) ∪ H := by
    intro x hx
    simp only [mem_sdiff, mem_union] at hx ⊢
    tauto
  have hc : m ≤ m₀ + H.card := (cc hsub).trans (by
    dsimp only [m₀]
    exact_mod_cast card_union_le (base n \ A) H)
  have hh : size H * L ≤ 32 * (l : ℝ) * n := by
    nlinarith only [light_mul n L l (1/2) hl, show 0 ≤ size H by positivity]
  have hml : m * L ≤ 48 * (l : ℝ) * n := by
    nlinarith only [mul_le_mul_of_nonneg_right hc hLp.le, hmL, hh,
      mul_le_mul_of_nonneg_right hl' (show (0 : ℝ) ≤ n by positivity)]
  have hsq : (m * L)^2 ≤ (48 * (l : ℝ) * (n : ℝ))^2 := by gcongr
  change 1200 * (L : ℝ) * m^2 ≤ (n : ℝ)^2
  apply le_of_mul_le_mul_right _ hLp
  nlinarith only [mul_le_mul_of_nonneg_left hsq (by norm_num : (0 : ℝ) ≤ 1200),
    mul_le_mul_of_nonneg_right hLr (sq_nonneg (n : ℝ)), show 0 ≤ (l : ℝ)^2 * n^2 by positivity]

end OMA883

open OMA883 in
set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @Erdos883.erdos_883.parts.ii := by
  classical
  intro l hl
  set S := 4000000*l^2
  have hlr : (1 : ℝ) ≤ l := mod_cast hl
  have hSbig : 8192*l ≤ S := by
    change 8192*l ≤ 4000000*l^2
    nlinarith only [Nat.mul_le_mul_left l hl, Nat.mul_le_mul_right l (by decide : 8192 ≤ 4000000)]
  set R₁ := 2048*l*S^2
  set δ : ℝ := 1 / S
  set C := 2^48 + S + R₁ + 8*S*primorial R₁
  rw [Filter.eventually_atTop]
  refine ⟨64^C, ?_⟩
  intro n hn A hA hcard
  set R := Nat.log 64 n
  set T := 4^R
  have hn₀ : 0 < n := lt_of_lt_of_le (by positivity) hn
  have hCR : C ≤ R := Nat.le_log_of_pow_le (by decide) hn
  have hRT : R ≤ T := (Nat.lt_pow_self (by decide : 1 < 4)).le
  have hCT := hCR.trans hRT
  have hTn : (T : ℝ)^3 ≤ n := by
    exact_mod_cast (show T^3 ≤ n by
      change (4^R)^3 ≤ n
      rw [← pow_mul, mul_comm R 3, pow_mul]
      exact Nat.pow_log_le_self 64 hn₀.ne')
  have hT : (4 : ℝ) ≤ T := mod_cast (show 4 ≤ T by omega)
  have hT₁ : (1 : ℝ) ≤ T := by linarith
  have hT₀ : (0 : ℝ) ≤ T := by positivity
  have hnT : (T : ℝ) ≤ n := (show (T : ℝ) ≤ (T : ℝ)^3 by
    simpa using pow_le_pow_right₀ hT₁ (by decide : (1 : ℕ) ≤ 3)).trans hTn
  have hnR : n < 64^(R+1) := Nat.lt_pow_succ_log_self (by decide) n
  have hlog := log_bound hn₀ (mod_cast hRT) hT₁ hnR
  have hQ {r : ℕ} (hr : r ≤ R) : (primorial r : ℝ) ≤ T := by
    exact_mod_cast (primorial_le_four_pow r).trans (Nat.pow_le_pow_right (by decide) hr)
  have hS₁ : (1 : ℝ) ≤ S := mod_cast (show 1 ≤ S by omega)
  have hSr : (0 : ℝ) < S := by linarith
  have hδ : 0 < δ := by positivity
  have hδ₁ : δ ≤ 1 := (div_le_one hSr).mpr hS₁
  have hm := missing_lt hA hcard
  by_cases hd : 2 * δ * (n : ℝ) ≤ (extra A).card
  · obtain ⟨r, hr, hden⟩ : ∃ r, (r = 1 ∨ r = 5) ∧ δ * (n : ℝ) ≤ (fiber A 6 r).card := by
      have hs := extra_split A
      by_cases h : δ * (n : ℝ) ≤ (fiber A 6 1).card
      · exact ⟨1, Or.inl rfl, h⟩
      · exact ⟨5, Or.inr rfl, by linarith⟩
    have hR₁ : R₁ ≤ R := by omega
    have hR₁₃ : 3 ≤ R₁ := (show 3 ≤ 2048*l by omega).trans (Nat.le_mul_of_pos_right _ (by positivity))
    have h₆ : 6 ∣ primorial R₁ := (by decide : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd
      (Nat.prime_two.dvd_primorial_iff.mpr (by omega)) (Nat.prime_three.dvd_primorial_iff.mpr hR₁₃)
    have hδR : δ^2 * (R₁ : ℝ) = 2048 * (l : ℝ) := by
      change (1/(S:ℝ))^2 * ((2048*l*S^2:ℕ):ℝ) = _
      push_cast
      field_simp
    have hdT : 104 * (l : ℝ) ≤ δ * (T : ℝ) := by
      have hR₁T : (R₁ : ℝ) ≤ T := mod_cast hR₁.trans hRT
      have hδ₂ : δ^2 ≤ δ := by nlinarith only [mul_le_mul_of_nonneg_right hδ₁ hδ.le]
      nlinarith only [hδR, mul_le_mul_of_nonneg_left hR₁T (sq_nonneg δ),
        mul_le_mul_of_nonneg_right hδ₂ hT₀, hlr]
    have hfac := factor_scale hδ hT₁ (hQ hR₁) hTn hdT hlog
    have hnQ : 8 * (S : ℝ) * primorial R₁ ≤ n :=
      (show 8 * (S : ℝ) * primorial R₁ ≤ T from mod_cast (show 8*S*primorial R₁ ≤ T by omega)).trans hnT
    have hden' : 8 * (primorial R₁ : ℝ) ≤ δ * n := by
      change _ ≤ (1 / (S : ℝ)) * n
      rw [one_div_mul_eq_div, le_div_iff₀ hSr]
      nlinarith only [hnQ]
    have hac : 2 * (n : ℝ) / 3 < A.card := by
      have h : 4 * n < 6 * A.card := by omega
      have hr : (4 : ℝ) * n < 6 * size A := mod_cast h
      linarith
    let H := heavySet n R₁ (light l δ)
    let D := A \ H
    have hD : D ⊆ A := sdiff_subset
    have hH : size H ≤ δ * n / 128 := by
      have hr : (0 : ℝ) < R₁ := mod_cast (show 0 < R₁ by omega)
      have hh := light_mul n R₁ l δ hl
      change δ * size H * (R₁+1) ≤ _ at hh
      apply le_of_mul_le_mul_right _ (show 0 < δ * (R₁ : ℝ) by positivity)
      nlinarith only [hh, congrArg (fun x : ℝ ↦ x * n) hδR,
        show 0 ≤ δ * size H by positivity]
    have hdcard : size A - H.card ≤ D.card := remove_le A H
    have hdc : size (fiber A 6 r) - H.card ≤ (fiber D 6 r).card := by
      have hsub : fiber A 6 r \ H ⊆ fiber D 6 r := by
        intro x hx
        obtain ⟨hx, hn⟩ := mem_sdiff.mp hx
        exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_filter.mp hx).1, hn⟩, (mem_filter.mp hx).2⟩
      exact (remove_le (fiber A 6 r) H).trans (cc hsub)
    have hQ₀ : (0 : ℝ) < primorial R₁ := mod_cast primorial_pos R₁
    obtain ⟨a,b,c,hab,hac',hbc,da,db,dc⟩ := dense_window (hD.trans hA) hr h₆ hδ₁
      (by linarith only [hden, hden', hac, hH, hdcard, hdc, hQ₀])
    obtain ⟨x,hx⟩ := card_pos.mp (Nat.cast_pos.mp (lt_of_le_of_lt (by positivity) da))
    obtain ⟨hxD, hxM⟩ := mem_filter.mp hx
    have hw := (clean_weight hA hxD).trans (div_le_div_of_nonneg_left hδ.le (by norm_num)
      (by linarith : (4 : ℝ) ≤ 8 * ↑l))
    exact sieve hA hD hl (hD hxD) hw (fun _ ↦ clean_weight hA)
      (compatible_mod (compatible hab) hxM Nat.ModEq.rfl)
      (compatible_mod (compatible hac') hxM Nat.ModEq.rfl) (compatible hbc) db.le dc.le hfac
  · have hSR : S ≤ R := by omega
    obtain ⟨x, hx⟩ := card_pos.mp (show 0 < (extra A).card by omega)
    have hxI := mem_Icc.mp (hA (mem_filter.mp hx).1)
    let P L := S ≤ L ∧ ∃ x ∈ extra A, weight L x ≤ 1/8
    have hPR : P R := ⟨hSR, x, hx, weight_top hxI.1 hxI.2 (by omega) hnR⟩
    have hex : ∃ L, P L := ⟨R, hPR⟩
    set L := Nat.find hex
    obtain ⟨hL₀, y, hy, hyw⟩ := Nat.find_spec hex
    have hLR : L ≤ R := Nat.find_min' hex hPR
    have hL₃ : 3 ≤ L := by omega
    have hLₗ : (8192 : ℝ) * l ≤ T := mod_cast hSbig.trans (hL₀.trans (hLR.trans hRT))
    have hfac := factor_scale (l := l) (by norm_num : (0 : ℝ) < 1/2)
      hT₁ (hQ hLR) hTn (by linarith only [hLₗ, hlr]) hlog
    have hs : size (extra A) * S ≤ 2 * (n : ℝ) := by
      have hlt := le_of_not_ge hd
      rw [show 2 * δ * (n : ℝ) = 2*n/S by change 2*(1/(S:ℝ))*n = _; ring] at hlt
      exact (le_div_iff₀ hSr).mp hlt
    have hmin (hL : S < L) (z : ℕ) (hz : z ∈ extra A) : 1/8 < weight (L-1) z := by
      by_contra! hw
      exact Nat.find_min hex (show L-1 < L by omega) ⟨by omega, z, hz, hw⟩
    have hB := sparse_budget hA hl hL₀ (mod_cast hm.le) (by simpa [S] using hs) hmin
    have hQ₄ : 4 * (primorial L : ℝ) ≤ n := by
      linarith only [mul_le_mul_of_nonneg_left (hQ hLR) (by norm_num : (0 : ℝ) ≤ 4),
        (show (4 : ℝ) * T ≤ (T : ℝ)^3 by
          nlinarith only [mul_le_mul_of_nonneg_right hT (sq_nonneg (T : ℝ)),
            mul_le_mul_of_nonneg_right hT₁ hT₀]), hTn]
    exact sparse hA sdiff_subset hl hL₃ hy hyw hQ₄ (fun _ ↦ clean_weight hA)
      (by linarith only [hfac]) (budget (by omega) (by positivity) (by positivity) hB)
