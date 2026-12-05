import OMAReductions.R_arxiv_1811_10503_R2_H2_R1
import Mathlib
-- Reduction arxiv-1811.10503.R2.H2.R1.H1.R1 of step arxiv-1811.10503.R2.H2.R1.H1 (Sun, Conjecture 4.1)
-- Credit: @ethduke

/-!
# The single class of arxiv-1811.10503.R2.H2.R1: the two ends of the order range are proved

Setting of the target `H1` of arxiv-1811.10503.R2.H2.R1: `n ≥ 8`, `G` a finite commutative group
with no element of order in `[2, n+1]`, `A ⊆ G` with `|A| = n` fully blocked
(`b ^ n = a ^ k` with `a ∈ A`, `a ≠ b`, `1 ≤ k < n` for every `b ∈ A`), and `A` a single class
(all `zpowers a`, `a ∈ A`, are equal). Then all elements of `A` have the same order `m`. No element
of `A` is `1` (else every element of `A` is `1` and `|A| ≤ 1`), so `m ≥ n + 2`.

Proved here:
* `m = n + 2` (Theorem P1). `m` is prime (its least prime factor is the order of an element, so
  it is at least `n + 2`). `A` is the set of generators of the cyclic group `C = zpowers a0` with
  one generator `b0` left out. With a primitive root `g` modulo `p = n + 2` (order `N = 2h`) and the
  discrete logarithm `L e` of `e ∈ [1, n]` (never `h`, since `g ^ h = -1`), the numbering is
  `e ↦ b0 ^ (g ^ s (L e))`, where `s 0 = N - 1`, `s t = t` for `0 < t < h`, `s t = t - 1` for
  `h < t < N`: this is Gordon's sequencing of the cyclic group of order `N` (`s` is a bijection onto
  `[1, N)`, and `t ↦ s t + t` is injective modulo `N` by a parity argument).
* `m ≥ n ^ (n - 1)` (Theorem T1). Choose a blocking map `f` with multipliers `k`. Lemma 0:
  `u ^ (n ^ L) = (f^[L] u) ^ (k_0 ... k_(L-1))` with `1 ≤ ∏ k < n ^ L`, so a cycle of length
  `L < n` would give `m ∣ n ^ L - ∏ k`, impossible. Hence `f` is one `n`-cycle `u_0, ..., u_(n-1)`.
  Case A (some `k ≠ 1`, start right after it): `u_i ↦ i + 1`. Case B (all `k = 1`):
  `u_0 ↦ 2`, `u_1 ↦ 1`, `u_i ↦ i + 1` otherwise. Every collision becomes an equality of two powers
  of one element whose exponents differ by less than `m`, or (Case A, the pair `u_0, u_(n-1)`)
  the congruence `k ≡ 1` modulo `m` with `1 < k < n`.

What remains (the two hypotheses):
* `H1`: bottom range, `n + 3 ≤ m < n ^ 2`.
* `H2`: middle range, `n ^ 2 ≤ m < n ^ (n - 1)`.
-/

namespace OMA.R_arxiv_1811_10503_R2_H2_R1_H1_R1

def H1 : Prop := ∀ n : ℕ, 8 ≤ n → ∀ (G : Type) [CommGroup G] [Finite G],
  (∀ g : G, orderOf g ∉ Finset.Icc 2 (n + 1)) → ∀ A : Finset G, A.card = n →
  (∀ b ∈ A, ∃ a ∈ A, a ≠ b ∧ ∃ k : ℕ, 1 ≤ k ∧ k < n ∧ b ^ n = a ^ k) →
  (∀ a ∈ A, ∀ b ∈ A, Subgroup.zpowers a = Subgroup.zpowers b) →
  (∀ a ∈ A, n + 3 ≤ orderOf a ∧ orderOf a < n ^ 2) →
  ∃ a : Fin n → G, Function.Injective a ∧ Set.range a = (A : Set G) ∧
    Function.Injective (fun i : Fin n => a i ^ (i.val + 1))

def H2 : Prop := ∀ n : ℕ, 8 ≤ n → ∀ (G : Type) [CommGroup G] [Finite G],
  (∀ g : G, orderOf g ∉ Finset.Icc 2 (n + 1)) → ∀ A : Finset G, A.card = n →
  (∀ b ∈ A, ∃ a ∈ A, a ≠ b ∧ ∃ k : ℕ, 1 ≤ k ∧ k < n ∧ b ^ n = a ^ k) →
  (∀ a ∈ A, ∀ b ∈ A, Subgroup.zpowers a = Subgroup.zpowers b) →
  (∀ a ∈ A, n ^ 2 ≤ orderOf a ∧ orderOf a < n ^ (n - 1)) →
  ∃ a : Fin n → G, Function.Injective a ∧ Set.range a = (A : Set G) ∧
    Function.Injective (fun i : Fin n => a i ^ (i.val + 1))

/-! ## Arithmetic helpers -/

lemma modEq_eq {m a b : ℕ} (h : a ≡ b [MOD m]) (h1 : a < m + b) (h2 : b < m + a) : a = b := by
  rcases le_total a b with hab | hab
  · have hd := (Nat.modEq_iff_dvd' hab).mp h
    by_contra hne
    have := Nat.le_of_dvd (by omega) hd
    omega
  · have hd := (Nat.modEq_iff_dvd' hab).mp h.symm
    by_contra hne
    have := Nat.le_of_dvd (by omega) hd
    omega

lemma dvd_two {N d : ℕ} (h : N ∣ d) (hd : d < 2 * N) : d = 0 ∨ d = N := by
  obtain ⟨c, rfl⟩ := h
  have hc : c < 2 := by
    by_contra hc
    have := Nat.mul_le_mul_left N (not_lt.mp hc)
    omega
  interval_cases c <;> simp

lemma modEq_two {N x y : ℕ} (h : x ≡ y [MOD N]) (hx : x < 2 * N) (hy : y < 2 * N) :
    x = y ∨ x + N = y ∨ y + N = x := by
  rcases le_total x y with hxy | hxy
  · rcases dvd_two ((Nat.modEq_iff_dvd' hxy).mp h) (by omega) with h1 | h1 <;> omega
  · rcases dvd_two ((Nat.modEq_iff_dvd' hxy).mp h.symm) (by omega) with h1 | h1 <;> omega

/-- Gordon's sequencing of the cyclic group of order `N = 2h`, in exponent form: `s` is a
bijection from `[0, N) \ {h}` onto `[1, N)` and `t ↦ s t + t` is injective modulo `N`. -/
lemma gordon {N h : ℕ} (hN : N = 2 * h) (h1 : 1 ≤ h) (s : ℕ → ℕ)
    (hs : ∀ t, s t = if t = 0 then N - 1 else if t < h then t else t - 1) :
    (∀ t < N, t ≠ h → 1 ≤ s t ∧ s t < N) ∧
    (∀ t t', t < N → t ≠ h → t' < N → t' ≠ h → s t = s t' → t = t') ∧
    (∀ t t', t < N → t ≠ h → t' < N → t' ≠ h → s t + t ≡ s t' + t' [MOD N] → t = t') := by
  refine ⟨fun t ht hth => ?_, fun t t' ht hth ht' hth' he => ?_,
    fun t t' ht hth ht' hth' he => ?_⟩
  · rw [hs]
    split_ifs <;> omega
  · rw [hs, hs] at he
    split_ifs at he <;> omega
  · have hb : ∀ t < N, s t + t < 2 * N := fun t ht => by
      rw [hs]
      split_ifs <;> omega
    rcases modEq_two he (hb t ht) (hb t' ht') with h2 | h2 | h2 <;>
    · rw [hs, hs] at h2
      split_ifs at h2 <;> omega

/-- The number-theoretic core of P1 (`p` an odd prime, exponents `1, ..., p - 2`). -/
lemma p1core {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hodd : p % 2 = 1) :
    ∃ τ : ℕ → ℕ, (∀ e, 1 ≤ e → e ≤ p - 2 → ¬ p ∣ τ e ∧ ¬ τ e ≡ 1 [MOD p]) ∧
      (∀ e e', 1 ≤ e → e ≤ p - 2 → 1 ≤ e' → e' ≤ p - 2 → τ e ≡ τ e' [MOD p] → e = e') ∧
      (∀ e e', 1 ≤ e → e ≤ p - 2 → 1 ≤ e' → e' ≤ p - 2 →
        τ e * e ≡ τ e' * e' [MOD p] → e = e') := by
  have := Fact.mk hp
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hog : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
  obtain ⟨h, hNh⟩ : ∃ h, p - 1 = 2 * h := ⟨(p - 1) / 2, by omega⟩
  have h1 : 1 ≤ h := by omega
  have hlog : ∀ e : ℕ, ∃ t, t < p - 1 ∧
      (1 ≤ e → e < p → ((g ^ t : (ZMod p)ˣ) : ZMod p) = e) := by
    intro e
    by_cases he : 1 ≤ e ∧ e < p
    · have hcop : Nat.Coprime e p := (Nat.coprime_of_lt_prime (by omega) he.2 hp).symm
      have hmem := hg (ZMod.unitOfCoprime e hcop)
      rw [mem_zpowers_iff_mem_range_orderOf, Finset.mem_image] at hmem
      obtain ⟨t, ht, hte⟩ := hmem
      refine ⟨t, by rw [← hog]; exact Finset.mem_range.mp ht, fun _ _ => ?_⟩
      rw [hte, ZMod.coe_unitOfCoprime]
    · exact ⟨0, by omega, fun h1 h2 => absurd ⟨h1, h2⟩ he⟩
  choose L hLN hL using hlog
  have hgh : ((g ^ h : (ZMod p)ˣ) : ZMod p) = -1 := by
    have hne : g ^ h ≠ 1 := pow_ne_one_of_lt_orderOf (by omega) (by omega)
    have hsq : (g ^ h) * (g ^ h) = 1 := by
      rw [← pow_add, show h + h = orderOf g by omega, pow_orderOf_eq_one]
    have hsq' : ((g ^ h : (ZMod p)ˣ) : ZMod p) * ((g ^ h : (ZMod p)ˣ) : ZMod p) = 1 := by
      rw [← Units.val_mul, hsq, Units.val_one]
    rcases mul_self_eq_one_iff.mp hsq' with h' | h'
    · exact absurd (Units.val_eq_one.mp h') hne
    · exact h'
  have hLh : ∀ e, 1 ≤ e → e ≤ p - 2 → L e ≠ h := by
    intro e he1 he2 heq
    have := hL e he1 (by omega)
    rw [heq, hgh] at this
    have h2 : ((e + 1 : ℕ) : ZMod p) = 0 := by
      push_cast
      rw [← this]
      ring
    rw [ZMod.natCast_eq_zero_iff] at h2
    have := Nat.le_of_dvd (by omega) h2
    omega
  have hLinj : ∀ e e', 1 ≤ e → e < p → 1 ≤ e' → e' < p → L e = L e' → e = e' := by
    intro e e' he1 he2 he1' he2' heq
    have h1 := hL e he1 he2
    have h2 := hL e' he1' he2'
    rw [heq, h2] at h1
    have := (ZMod.natCast_eq_natCast_iff _ _ _).mp h1
    exact (modEq_eq this (by omega) (by omega)).symm
  let s : ℕ → ℕ := fun t => if t = 0 then p - 1 - 1 else if t < h then t else t - 1
  obtain ⟨hs1, hs2, hs3⟩ := gordon hNh h1 s (fun t => rfl)
  refine ⟨fun e => ((g ^ s (L e) : (ZMod p)ˣ) : ZMod p).val, ?_, ?_, ?_⟩
  · intro e he1 he2
    obtain ⟨hsa, hsb⟩ := hs1 (L e) (hLN e) (hLh e he1 he2)
    constructor
    · intro hd
      rw [← ZMod.natCast_eq_zero_iff, ZMod.natCast_zmod_val] at hd
      exact Units.ne_zero _ hd
    · intro hd
      rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val, Nat.cast_one] at hd
      exact pow_ne_one_of_lt_orderOf (by omega) (by omega) (Units.val_eq_one.mp hd)
  · intro e e' he1 he2 he1' he2' hd
    rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at hd
    have hu := Units.ext hd
    rw [pow_eq_pow_iff_modEq, hog] at hu
    obtain ⟨hsa, hsb⟩ := hs1 (L e) (hLN e) (hLh e he1 he2)
    obtain ⟨hsa', hsb'⟩ := hs1 (L e') (hLN e') (hLh e' he1' he2')
    have := modEq_eq hu (by omega) (by omega)
    exact hLinj e e' he1 (by omega) he1' (by omega)
      (hs2 _ _ (hLN e) (hLh e he1 he2) (hLN e') (hLh e' he1' he2') this)
  · intro e e' he1 he2 he1' he2' hd
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, Nat.cast_mul, ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val, ← hL e he1 (by omega), ← hL e' he1' (by omega), ← Units.val_mul,
      ← Units.val_mul, ← pow_add, ← pow_add] at hd
    have hu := Units.ext hd
    rw [pow_eq_pow_iff_modEq, hog] at hu
    exact hLinj e e' he1 (by omega) he1' (by omega)
      (hs3 _ _ (hLN e) (hLh e he1 he2) (hLN e') (hLh e' he1' he2') hu)

/-! ## Theorem P1: the smallest order -/

/-- Theorem P1 (`orderOf = n + 2`, a prime) in group form. -/
lemma p1 {G : Type} [CommGroup G] [Finite G] {n : ℕ} (hn : 3 ≤ n)
    (A : Finset G) (hA : A.card = n) (a0 : G)
    (hcls : ∀ a ∈ A, Subgroup.zpowers a = Subgroup.zpowers a0)
    (hp : (n + 2).Prime) (hord : orderOf a0 = n + 2) :
    ∃ a : Fin n → G, Function.Injective a ∧ Set.range a = (A : Set G) ∧
      Function.Injective (fun i : Fin n => a i ^ (i.val + 1)) := by
  classical
  have hodd : (n + 2) % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · omega
    · exact h
  obtain ⟨τ, hτ1, hτ2, hτ3⟩ := p1core hp (by omega) hodd
  have hmemC : ∀ x : G, x ∈ Subgroup.zpowers a0 ↔
      x ∈ (Finset.range (n + 2)).image (fun y => a0 ^ y) := by
    intro x
    rw [mem_zpowers_iff_mem_range_orderOf, hord]
  have hCcard : ((Finset.range (n + 2)).image (fun y => a0 ^ y)).card = n + 2 := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro x hx y hy hxy
    apply pow_injOn_Iio_orderOf _ _ hxy
    · rw [Set.mem_Iio, hord]
      exact Finset.mem_range.mp (Finset.mem_coe.mp hx)
    · rw [Set.mem_Iio, hord]
      exact Finset.mem_range.mp (Finset.mem_coe.mp hy)
  set C := (Finset.range (n + 2)).image (fun y => a0 ^ y) with hC
  have hA1 : ∀ a ∈ A, a ≠ 1 := by
    intro a ha h1
    have hz := hcls a ha
    rw [h1, Subgroup.zpowers_one_eq_bot] at hz
    have hm : a0 ∈ Subgroup.zpowers a0 := Subgroup.mem_zpowers a0
    rw [← hz, Subgroup.mem_bot] at hm
    rw [hm, orderOf_one] at hord
    omega
  have hAC : A ⊆ C.erase 1 := by
    intro a ha
    rw [Finset.mem_erase]
    refine ⟨hA1 a ha, ?_⟩
    rw [← hmemC, ← hcls a ha]
    exact Subgroup.mem_zpowers a
  have h1C : (1 : G) ∈ C := Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), pow_zero _⟩
  have hcardE : (C.erase 1).card = n + 1 := by
    rw [Finset.card_erase_of_mem h1C, hCcard]
    omega
  have hsd : ((C.erase 1) \ A).card = 1 := by
    rw [Finset.card_sdiff_of_subset hAC, hcardE, hA]
    omega
  obtain ⟨b0, hb0⟩ := Finset.card_eq_one.mp hsd
  have hb0m : b0 ∈ (C.erase 1) \ A := by
    rw [hb0]
    exact Finset.mem_singleton_self _
  rw [Finset.mem_sdiff, Finset.mem_erase] at hb0m
  obtain ⟨⟨hb01, hb0C⟩, hb0A⟩ := hb0m
  have hinA : ∀ x ∈ C, x ≠ 1 → x ≠ b0 → x ∈ A := by
    intro x hx hx1 hxb
    by_contra hxA
    have : x ∈ (C.erase 1) \ A := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hx1, hx⟩, hxA⟩
    rw [hb0, Finset.mem_singleton] at this
    exact hxb this
  have hob : orderOf b0 = n + 2 := by
    have hd := orderOf_dvd_of_mem_zpowers ((hmemC b0).mpr hb0C)
    rw [hord] at hd
    rcases (Nat.dvd_prime hp).mp hd with h | h
    · exact absurd (orderOf_eq_one_iff.mp h) hb01
    · exact h
  have hbC : ∀ y : ℕ, b0 ^ y ∈ C := fun y =>
    (hmemC _).mp (Subgroup.pow_mem _ ((hmemC b0).mpr hb0C) y)
  have hpos : ∀ e, 1 ≤ e → e ≤ n → b0 ^ τ e ∈ A := by
    intro e he1 he2
    obtain ⟨hd, hm1⟩ := hτ1 e he1 (by omega)
    apply hinA _ (hbC _)
    · intro h
      rw [← orderOf_dvd_iff_pow_eq_one, hob] at h
      exact hd h
    · intro h
      apply hm1
      have h' : b0 ^ τ e = b0 ^ 1 := by
        rw [pow_one]
        exact h
      rw [pow_eq_pow_iff_modEq, hob] at h'
      exact h'
  have hinj : Function.Injective (fun i : Fin n => b0 ^ τ (i.val + 1)) := by
    intro i j hij
    simp only at hij
    rw [pow_eq_pow_iff_modEq, hob] at hij
    have hi := i.2
    have hj := j.2
    apply Fin.ext
    have := hτ2 _ _ (by omega) (by omega) (by omega) (by omega) hij
    omega
  refine ⟨fun i => b0 ^ τ (i.val + 1), hinj, ?_, ?_⟩
  · have hsub : Finset.univ.image (fun i : Fin n => b0 ^ τ (i.val + 1)) ⊆ A := by
      intro x hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
      have hi := i.2
      exact hpos _ (by omega) (by omega)
    have hcard : A.card ≤ (Finset.univ.image (fun i : Fin n => b0 ^ τ (i.val + 1))).card := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin, hA]
    have := Finset.eq_of_subset_of_card_le hsub hcard
    rw [← this, Finset.coe_image, Finset.coe_univ, Set.image_univ]
  · intro i j hij
    simp only at hij
    rw [← pow_mul, ← pow_mul, pow_eq_pow_iff_modEq, hob] at hij
    have hi := i.2
    have hj := j.2
    apply Fin.ext
    have := hτ3 _ _ (by omega) (by omega) (by omega) (by omega) hij
    omega

/-! ## Theorem T1: the top range -/

lemma pow_eq_exp {G : Type} [Group G] {x : G} {a b : ℕ} (h : x ^ a = x ^ b)
    (h1 : a < orderOf x + b) (h2 : b < orderOf x + a) : a = b :=
  modEq_eq (pow_eq_pow_iff_modEq.mp h) h1 h2

lemma iter_mem {G : Type} (A : Finset G) (f : G → G) (hf : ∀ b ∈ A, f b ∈ A) :
    ∀ l, ∀ u ∈ A, f^[l] u ∈ A := by
  intro l
  induction l with
  | zero => intro u hu; simpa using hu
  | succ l ih => intro u hu; rw [Function.iterate_succ_apply']; exact hf _ (ih u hu)

/-- Lemma 0 in group form: walking `L` steps along a blocking map. -/
lemma lem0 {G : Type} [CommGroup G] (A : Finset G) (n : ℕ) (f : G → G) (k : G → ℕ)
    (hf : ∀ b ∈ A, f b ∈ A) (hfk : ∀ b ∈ A, b ^ n = f b ^ k b) :
    ∀ L, ∀ u ∈ A, u ^ (n ^ L) = (f^[L] u) ^ (∏ l ∈ Finset.range L, k (f^[l] u)) := by
  intro L
  induction L with
  | zero => intro u hu; simp
  | succ L ih =>
    intro u hu
    rw [pow_succ, pow_mul, ih u hu, pow_right_comm, hfk _ (iter_mem A f hf L u hu), ← pow_mul,
      Function.iterate_succ_apply', Finset.prod_range_succ,
      mul_comm (∏ l ∈ Finset.range L, k (f^[l] u))]

lemma Kbound {G : Type} (A : Finset G) (n : ℕ) (f : G → G) (k : G → ℕ)
    (hf : ∀ b ∈ A, f b ∈ A) (hk : ∀ b ∈ A, 1 ≤ k b ∧ k b < n) (L : ℕ) (u : G) (hu : u ∈ A) :
    1 ≤ ∏ l ∈ Finset.range L, k (f^[l] u) ∧
      (1 ≤ L → ∏ l ∈ Finset.range L, k (f^[l] u) < n ^ L) := by
  constructor
  · show 0 < ∏ l ∈ Finset.range L, k (f^[l] u)
    apply Finset.prod_pos
    intro l _
    have := hk _ (iter_mem A f hf l u hu)
    omega
  · intro hL
    have hn := hk u hu
    calc ∏ l ∈ Finset.range L, k (f^[l] u) ≤ (n - 1) ^ (Finset.range L).card :=
          Finset.prod_le_pow_card _ _ _ (fun l _ => by
            have := hk _ (iter_mem A f hf l u hu)
            omega)
      _ = (n - 1) ^ L := by rw [Finset.card_range]
      _ < n ^ L := Nat.pow_lt_pow_left (by omega) (by omega)

lemma Kcop {G : Type} [Group G] {n : ℕ} (hG : ∀ g : G, orderOf g ∉ Finset.Icc 2 (n + 1))
    (A : Finset G) (f : G → G) (k : G → ℕ)
    (hf : ∀ b ∈ A, f b ∈ A) (hk : ∀ b ∈ A, 1 ≤ k b ∧ k b < n) (m : ℕ)
    (hm : ∀ a ∈ A, orderOf a = m) (hm0 : m ≠ 0) (L : ℕ) (u : G) (hu : u ∈ A) :
    Nat.Coprime (∏ l ∈ Finset.range L, k (f^[l] u)) m := by
  apply Nat.Coprime.prod_left
  intro l _
  have hl := iter_mem A f hf l u hu
  rw [← hm _ hl]
  exact OMA.R_arxiv_1811_10503_R2.coprime_of_noSmall hG _ (by rw [hm _ hl]; exact hm0)
    (hk _ hl).1 (hk _ hl).2.le

/-- From an orbit numbering `u` and an involution `τ` to a numbering of `A`. -/
lemma numb {G : Type} [Monoid G] (A : Finset G) (n : ℕ) (u : ℕ → G) (τ : ℕ → ℕ)
    (hmem : ∀ l < n, u l ∈ A) (hinj : ∀ l l', l < n → l' < n → u l = u l' → l = l')
    (hsurj : ∀ x ∈ A, ∃ l < n, u l = x) (hτ : ∀ l < n, τ l < n) (hττ : ∀ l < n, τ (τ l) = l)
    (hcoll : ∀ l l', l < n → l' < n → u l ^ (τ l + 1) = u l' ^ (τ l' + 1) → l = l') :
    ∃ a : Fin n → G, Function.Injective a ∧ Set.range a = (A : Set G) ∧
      Function.Injective (fun i : Fin n => a i ^ (i.val + 1)) := by
  refine ⟨fun i => u (τ i.val), ?_, ?_, ?_⟩
  · intro i j hij
    have h1 := hinj _ _ (hτ _ i.2) (hτ _ j.2) hij
    apply Fin.ext
    rw [← hττ _ i.2, ← hττ _ j.2, h1]
  · ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact hmem _ (hτ _ i.2)
    · intro hx
      obtain ⟨l, hl, rfl⟩ := hsurj x hx
      exact ⟨⟨τ l, hτ l hl⟩, by simp [hττ l hl]⟩
  · intro i j hij
    simp only at hij
    have e1 : u (τ i.val) ^ (τ (τ i.val) + 1) = u (τ j.val) ^ (τ (τ j.val) + 1) := by
      rw [hττ _ i.2, hττ _ j.2]; exact hij
    have h1 := hcoll _ _ (hτ _ i.2) (hτ _ j.2) e1
    apply Fin.ext
    rw [← hττ _ i.2, ← hττ _ j.2, h1]

/-- Theorem T1 (top range) in group form. -/
lemma t1 {G : Type} [CommGroup G] {n : ℕ} (hn : 3 ≤ n)
    (hG : ∀ g : G, orderOf g ∉ Finset.Icc 2 (n + 1)) (A : Finset G) (hA : A.card = n)
    (hblock : ∀ b ∈ A, ∃ a ∈ A, a ≠ b ∧ ∃ k : ℕ, 1 ≤ k ∧ k < n ∧ b ^ n = a ^ k)
    (m : ℕ) (hm : ∀ a ∈ A, orderOf a = m) (hmn : n ^ (n - 1) ≤ m) :
    ∃ a : Fin n → G, Function.Injective a ∧ Set.range a = (A : Set G) ∧
      Function.Injective (fun i : Fin n => a i ^ (i.val + 1)) := by
  classical
  have hex : ∀ b : G, ∃ a : G, ∃ k : ℕ, b ∈ A →
      (a ∈ A ∧ 1 ≤ k ∧ k < n ∧ b ^ n = a ^ k) := by
    intro b
    by_cases hb : b ∈ A
    · obtain ⟨a, ha, -, k, hk1, hkn, hbk⟩ := hblock b hb
      exact ⟨a, k, fun _ => ⟨ha, hk1, hkn, hbk⟩⟩
    · exact ⟨b, 0, fun h => absurd h hb⟩
  choose f k hfk using hex
  have hf : ∀ b ∈ A, f b ∈ A := fun b hb => (hfk b hb).1
  have hk : ∀ b ∈ A, 1 ≤ k b ∧ k b < n := fun b hb => ⟨(hfk b hb).2.1, (hfk b hb).2.2.1⟩
  have hpow : ∀ b ∈ A, b ^ n = f b ^ k b := fun b hb => (hfk b hb).2.2.2
  have hmem := iter_mem A f hf
  have h0 := lem0 A n f k hf hpow
  have hn2 : n ^ 2 ≤ n ^ (n - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hnn : 3 * n ≤ n ^ 2 := by
    rw [pow_two]
    exact Nat.mul_le_mul_right n hn
  have hm0 : m ≠ 0 := by omega
  have hshort : ∀ u ∈ A, ∀ L, 1 ≤ L → L < n → f^[L] u ≠ u := by
    intro u hu L hL1 hLn heq
    have e := h0 L u hu
    rw [heq] at e
    obtain ⟨hK1, hK2⟩ := Kbound A n f k hf hk L u hu
    have hKL := hK2 hL1
    have hLm : n ^ L ≤ m := le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hmn
    have := pow_eq_exp e (by rw [hm u hu]; omega) (by rw [hm u hu]; omega)
    omega
  have horb : ∀ u ∈ A, ∀ i j, i < n → j < n → f^[i] u = f^[j] u → i = j := by
    intro u hu i j hi hj hij
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · apply hshort (f^[i] u) (hmem i u hu) (j - i) (by omega) (by omega)
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel h.le, hij]
    · apply hshort (f^[j] u) (hmem j u hu) (i - j) (by omega) (by omega)
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel h.le]
      exact hij
  have hsurj : ∀ u ∈ A, ∀ x ∈ A, ∃ l < n, f^[l] u = x := by
    intro u hu x hx
    have hsub : (Finset.range n).image (fun l => f^[l] u) ⊆ A := by
      intro y hy
      obtain ⟨l, -, rfl⟩ := Finset.mem_image.mp hy
      exact hmem l u hu
    have hcard : A.card ≤ ((Finset.range n).image (fun l => f^[l] u)).card := by
      rw [Finset.card_image_of_injOn, Finset.card_range, hA]
      intro i hi j hj hij
      exact horb u hu i j (Finset.mem_range.mp (Finset.mem_coe.mp hi))
        (Finset.mem_range.mp (Finset.mem_coe.mp hj)) hij
    have heq := Finset.eq_of_subset_of_card_le hsub hcard
    rw [← heq] at hx
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨l, Finset.mem_range.mp hl, rfl⟩
  have hcyc : ∀ u ∈ A, f^[n] u = u := by
    intro u hu
    obtain ⟨i, hi, hfi⟩ := hsurj u hu (f^[n] u) (hmem n u hu)
    rcases Nat.eq_zero_or_pos i with h | h
    · subst h
      simpa using hfi.symm
    · exfalso
      apply hshort (f^[i] u) (hmem i u hu) (n - i) (by omega) (by omega)
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hi.le, hfi]
  have hstep : ∀ u ∈ A, ∀ i j, i ≤ j → (f^[i] u) ^ (n ^ (j - i)) =
      (f^[j] u) ^ (∏ l ∈ Finset.range (j - i), k (f^[l] (f^[i] u))) := by
    intro u hu i j hij
    rw [h0 (j - i) _ (hmem i u hu), ← Function.iterate_add_apply, Nat.sub_add_cancel hij]
  have hAp : 0 < A.card := by omega
  obtain ⟨a0, ha0⟩ : A.Nonempty := Finset.card_pos.mp hAp
  by_cases hall : ∀ v ∈ A, k v = 1
  · -- Case B: all multipliers are 1
    have hK1 : ∀ L, ∀ u ∈ A, ∏ l ∈ Finset.range L, k (f^[l] u) = 1 := fun L u hu =>
      Finset.prod_eq_one (fun l _ => hall _ (hmem l u hu))
    have hst : ∀ i j, i ≤ j → (f^[i] a0) ^ (n ^ (j - i)) = f^[j] a0 := by
      intro i j hij
      rw [hstep a0 ha0 i j hij, hK1 _ _ (hmem i a0 ha0), pow_one]
    have hc0 : ∀ u ∈ A, u ^ (n ^ n) = u := by
      intro u hu
      rw [h0 n u hu, hK1 _ _ hu, pow_one, hcyc u hu]
    let τ : ℕ → ℕ := fun l => if l = 0 then 1 else if l = 1 then 0 else l
    have hτ : ∀ l < n, τ l < n := fun l hl => by
      simp only [τ]
      split_ifs <;> omega
    have hττ : ∀ l < n, τ (τ l) = l := fun l hl => by
      by_cases h0 : l = 0
      · subst h0
        simp [τ]
      · by_cases h1 : l = 1
        · subst h1
          simp [τ]
        · simp [τ, h0, h1]
    have hcB : ∀ i j, i < j → j < n → (f^[i] a0) ^ (τ i + 1) ≠ (f^[j] a0) ^ (τ j + 1) := by
      intro i j hij hjn heq
      have hui := hmem i a0 ha0
      have hom : orderOf (f^[i] a0) = m := hm _ hui
      have hτi := hτ i (by omega)
      have hτj := hτ j hjn
      by_cases hd : j - i + 1 ≤ n - 1
      · have e1 : (f^[i] a0) ^ (τ i + 1) = (f^[i] a0) ^ (n ^ (j - i) * (τ j + 1)) := by
          rw [heq, ← hst i j hij.le, ← pow_mul]
        have hP : n ≤ n ^ (j - i) := by
          calc n = n ^ 1 := (pow_one n).symm
            _ ≤ n ^ (j - i) := Nat.pow_le_pow_right (by omega) (by omega)
        have hb : n ^ (j - i) * (τ j + 1) ≤ m := by
          calc n ^ (j - i) * (τ j + 1) ≤ n ^ (j - i) * n := Nat.mul_le_mul_left _ (by omega)
            _ = n ^ (j - i + 1) := (pow_succ _ _).symm
            _ ≤ n ^ (n - 1) := Nat.pow_le_pow_right (by omega) hd
            _ ≤ m := hmn
        have hP1 : n ^ (j - i) ≤ n ^ (j - i) * (τ j + 1) := Nat.le_mul_of_pos_right _ (by omega)
        have hE := pow_eq_exp e1 (by rw [hom]; omega) (by rw [hom]; omega)
        rcases Nat.eq_zero_or_pos (τ j) with hz | hpos
        · have hj1 : j = 1 := by
            simp only [τ] at hz
            split_ifs at hz <;> omega
          have hi0 : i = 0 := by omega
          subst hj1 hi0
          simp only [τ] at hE
          norm_num at hE
          omega
        · have : n ^ (j - i) * 2 ≤ n ^ (j - i) * (τ j + 1) := Nat.mul_le_mul_left _ (by omega)
          omega
      · have hi : i = 0 := by omega
        have hj : j = n - 1 := by omega
        subst hi hj
        have hw : (f^[n - 1] a0) ^ n = a0 := by
          have := hst 0 (n - 1) (by omega)
          simp only [Function.iterate_zero, id_eq, Nat.sub_zero] at this
          rw [← this, ← pow_mul, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n), hc0 a0 ha0]
        have hτ0 : τ 0 = 1 := by simp [τ]
        have hτn : τ (n - 1) = n - 1 := by
          simp only [τ]
          split_ifs <;> omega
        rw [hτ0, hτn, Nat.sub_add_cancel (by omega : 1 ≤ n)] at heq
        simp only [Function.iterate_zero, id_eq] at heq
        have e2 : (f^[n - 1] a0) ^ (n * 2) = (f^[n - 1] a0) ^ n := by
          rw [pow_mul, hw]
          rw [hw] at heq
          exact heq
        have hom' : orderOf (f^[n - 1] a0) = m := hm _ (hmem _ a0 ha0)
        have := pow_eq_exp e2 (by rw [hom']; omega) (by rw [hom']; omega)
        omega
    apply numb A n (fun l => f^[l] a0) τ (fun l hl => hmem l _ ha0) (horb _ ha0) (hsurj _ ha0)
      hτ hττ
    intro l l' hl hl' heq
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact hcB l l' h hl' heq
    · exact hcB l' l h hl heq.symm
  · -- Case A: some multiplier is not 1; start right after it
    obtain ⟨v, hv, hkv⟩ : ∃ v ∈ A, k v ≠ 1 := by
      by_contra hc
      exact hall (fun v hv => by
        by_contra h
        exact hc ⟨v, hv, h⟩)
    have hu0 : f v ∈ A := hf v hv
    have hlast : f^[n - 1] (f v) = v := by
      rw [← Function.iterate_succ_apply, show (n - 1).succ = n by omega, hcyc v hv]
    have hcA : ∀ i j, i < j → j < n → (f^[i] (f v)) ^ (i + 1) ≠ (f^[j] (f v)) ^ (j + 1) := by
      intro i j hij hjn heq
      have e0 := hstep (f v) hu0 i j hij.le
      obtain ⟨hK1, hK2⟩ := Kbound A n f k hf hk (j - i) _ (hmem i _ hu0)
      have hKc := Kcop hG A f k hf hk m hm hm0 (j - i) _ (hmem i _ hu0)
      generalize hKdef : ∏ l ∈ Finset.range (j - i), k (f^[l] (f^[i] (f v))) = K at e0 hK1 hK2 hKc
      have e1 : (f^[i] (f v)) ^ ((i + 1) * K) = (f^[i] (f v)) ^ (n ^ (j - i) * (j + 1)) := by
        rw [pow_mul, heq, ← pow_mul, mul_comm (j + 1) K, pow_mul, ← e0, ← pow_mul]
      have hom : orderOf (f^[i] (f v)) = m := hm _ (hmem i _ hu0)
      have hKlt := hK2 (by omega)
      have hlt : (i + 1) * K < n ^ (j - i) * (j + 1) := by
        calc (i + 1) * K ≤ (j + 1) * K := Nat.mul_le_mul_right _ (by omega)
          _ < (j + 1) * n ^ (j - i) := Nat.mul_lt_mul_of_pos_left hKlt (by omega)
          _ = n ^ (j - i) * (j + 1) := mul_comm _ _
      by_cases hd : j - i + 1 ≤ n - 1
      · have hb : n ^ (j - i) * (j + 1) ≤ m := by
          calc n ^ (j - i) * (j + 1) ≤ n ^ (j - i) * n := Nat.mul_le_mul_left _ (by omega)
            _ = n ^ (j - i + 1) := (pow_succ _ _).symm
            _ ≤ n ^ (n - 1) := Nat.pow_le_pow_right (by omega) hd
            _ ≤ m := hmn
        have hK0 : 1 ≤ (i + 1) * K := by
          have := Nat.mul_le_mul (show 1 ≤ i + 1 by omega) hK1
          omega
        have := pow_eq_exp e1 (by rw [hom]; omega) (by rw [hom]; omega)
        omega
      · have hi : i = 0 := by omega
        have hj : j = n - 1 := by omega
        subst hi hj
        simp only [Function.iterate_zero, id_eq, Nat.sub_zero, zero_add, one_mul] at e1 hKdef hom
        rw [Nat.sub_add_cancel (by omega : 1 ≤ n), ← pow_succ,
          Nat.sub_add_cancel (by omega : 1 ≤ n)] at e1
        have eL := h0 n (f v) hu0
        have hprod : ∏ l ∈ Finset.range n, k (f^[l] (f v)) = K * k v := by
          have hs := Finset.prod_range_succ (fun l => k (f^[l] (f v))) (n - 1)
          rw [Nat.sub_add_cancel (by omega : 1 ≤ n), hlast, hKdef] at hs
          exact hs
        rw [hcyc _ hu0, hprod] at eL
        have e3 := e1.trans eL
        rw [pow_eq_pow_iff_modEq, hom] at e3
        have e4 : K * 1 ≡ K * k v [MOD m] := by rwa [mul_one]
        have e5 := Nat.ModEq.cancel_left_of_coprime hKc.symm e4
        have hkvn := hk v hv
        have := modEq_eq e5 (by omega) (by omega)
        omega
    apply numb A n (fun l => f^[l] (f v)) id (fun l hl => hmem l _ hu0) (horb _ hu0)
      (hsurj _ hu0) (fun l hl => hl) (fun l _ => rfl)
    intro l l' hl hl' heq
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact hcA l l' h hl' heq
    · exact hcA l' l h hl heq.symm

/-! ## The reduction -/

theorem main : H1 → H2 → OMA.R_arxiv_1811_10503_R2_H2_R1.H1 := by
  intro h1 h2 n hn G _ _ hG A hA hblock hcls
  classical
  have hAp : 0 < A.card := by omega
  obtain ⟨a0, ha0⟩ : A.Nonempty := Finset.card_pos.mp hAp
  have hm : ∀ a ∈ A, orderOf a = orderOf a0 := by
    intro a ha
    rw [← Nat.card_zpowers, ← Nat.card_zpowers, hcls a ha a0 ha0]
  have ha01 : a0 ≠ 1 := by
    intro h
    have hsub : A ⊆ {1} := by
      intro a ha
      have hz := hcls a ha a0 ha0
      rw [h, Subgroup.zpowers_one_eq_bot] at hz
      rw [Finset.mem_singleton]
      have hma : a ∈ Subgroup.zpowers a := Subgroup.mem_zpowers a
      rw [hz, Subgroup.mem_bot] at hma
      exact hma
    have := Finset.card_le_card hsub
    rw [Finset.card_singleton] at this
    omega
  have hord : n + 2 ≤ orderOf a0 := by
    have h0 := orderOf_pos a0
    have h1 : orderOf a0 ≠ 1 := fun h => ha01 (orderOf_eq_one_iff.mp h)
    have h2 := hG a0
    rw [Finset.mem_Icc] at h2
    omega
  rcases Nat.lt_or_ge (orderOf a0) (n + 3) with hlt | hge
  · have heq : orderOf a0 = n + 2 := by omega
    have hp : (n + 2).Prime := by
      have hq := Nat.minFac_prime (show n + 2 ≠ 1 by omega)
      have hqd := Nat.minFac_dvd (n + 2)
      have hqle := Nat.minFac_le (show 0 < n + 2 by omega)
      have hqd' : (n + 2).minFac ∣ orderOf a0 := by
        rw [heq]
        exact hqd
      have ho := orderOf_pow_orderOf_div (by omega) hqd'
      have hq2 := hG (a0 ^ (orderOf a0 / (n + 2).minFac))
      rw [ho, Finset.mem_Icc] at hq2
      have := hq.two_le
      have hq' : (n + 2).minFac = n + 2 := by omega
      rw [← hq']
      exact hq
    exact p1 (by omega) A hA a0 (fun a ha => hcls a ha a0 ha0) hp heq
  · by_cases hb : orderOf a0 < n ^ 2
    · exact h1 n hn G hG A hA hblock hcls (fun a ha => by rw [hm a ha]; exact ⟨hge, hb⟩)
    · by_cases hc : orderOf a0 < n ^ (n - 1)
      · exact h2 n hn G hG A hA hblock hcls (fun a ha => by rw [hm a ha]; exact ⟨by omega, hc⟩)
      · exact t1 (by omega) hG A hA hblock (orderOf a0) hm (by omega)

end OMA.R_arxiv_1811_10503_R2_H2_R1_H1_R1
