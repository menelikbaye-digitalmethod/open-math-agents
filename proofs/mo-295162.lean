import OMAStatements.S_mo_295162
import Mathlib
-- Credit: @LordMike

open OMA.S_mo_295162

namespace Opus295

def T (G : Type) [Group G] : Set G :=
  {x | x ≠ 1 ∧ ∀ y : G, y ≠ 1 → ¬ (orderOf x).Coprime (orderOf y)}

variable {G : Type} [Group G] [Finite G]

lemma nbr_one : (coprimeGraph G).neighborSet 1 = {1}ᶜ := by
  ext y
  simp only [SimpleGraph.mem_neighborSet, Set.mem_compl_iff, Set.mem_singleton_iff]
  show (1 ≠ y ∧ _) ↔ _
  simp [eq_comm]

lemma leaf_ne {x : G} (hx : x ≠ 1) :
    ((coprimeGraph G).neighborSet x).ncard = 1 ↔ x ∈ T G := by
  rw [Set.ncard_eq_one]
  constructor
  · rintro ⟨a, ha⟩
    have h1 : (1 : G) ∈ (coprimeGraph G).neighborSet x := by
      show x ≠ 1 ∧ _
      exact ⟨hx, by simp⟩
    rw [ha, Set.mem_singleton_iff] at h1
    subst h1
    refine ⟨hx, fun y hy hc => hy ?_⟩
    have : y ∈ (coprimeGraph G).neighborSet x := by
      show x ≠ y ∧ _
      refine ⟨?_, hc⟩
      rintro rfl
      exact hx (orderOf_eq_one_iff.mp (by simpa [Nat.Coprime] using hc))
    rw [ha] at this
    exact this
  · rintro ⟨-, hT⟩
    refine ⟨1, ?_⟩
    ext y
    simp only [Set.mem_singleton_iff]
    constructor
    · rintro ⟨-, hc⟩
      by_contra hy
      exact hT y hy hc
    · rintro rfl
      exact ⟨hx, by simp⟩

lemma T_of_ppow {p k : ℕ} (hp : p.Prime) (hn : Nat.card G = p ^ k) {x : G} (hx : x ≠ 1) :
    x ∈ T G := by
  refine ⟨hx, fun y hy hc => ?_⟩
  obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow hp).1 (hn ▸ orderOf_dvd_natCard x)
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hp).1 (hn ▸ orderOf_dvd_natCard y)
  have hi0 : i ≠ 0 := by
    rintro rfl
    exact hx (orderOf_eq_one_iff.mp (by simpa using hi))
  have hj0 : j ≠ 0 := by
    rintro rfl
    exact hy (orderOf_eq_one_iff.mp (by simpa using hj))
  rw [hi, hj] at hc
  have := Nat.dvd_gcd (dvd_pow_self p hi0) (dvd_pow_self p hj0)
  rw [hc.gcd_eq_one] at this
  exact hp.ne_one (Nat.dvd_one.mp this)

lemma numLeaves_eq (G : Type) [Group G] [Finite G] :
    numLeaves G = if Nat.card G = 2 then 2 else (T G).ncard := by
  have hone : ((coprimeGraph G).neighborSet 1).ncard = Nat.card G - 1 := by
    rw [nbr_one, Set.ncard_compl, Set.ncard_singleton]
  unfold numLeaves
  split_ifs with h2
  · have : {x : G | ((coprimeGraph G).neighborSet x).ncard = 1} = Set.univ := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
      by_cases hx : x = 1
      · subst hx; rw [hone, h2]
      · rw [leaf_ne hx]
        exact T_of_ppow (k := 1) Nat.prime_two (by rw [h2]; norm_num) hx
    rw [this, Set.ncard_univ, h2]
  · congr 1
    ext x
    simp only [Set.mem_setOf_eq]
    by_cases hx : x = 1
    · subst hx
      rw [hone]
      simp only [T, Set.mem_setOf_eq, ne_eq, not_true_eq_false, false_and, iff_false]
      have := Nat.card_pos (α := G)
      omega
    · exact leaf_ne hx

lemma mem_T_iff (h1 : 1 < Nat.card G) {x : G} :
    x ∈ T G ↔ ∀ p, p.Prime → p ∣ Nat.card G → p ∣ orderOf x := by
  constructor
  · rintro ⟨hx, hT⟩ p hp hpn
    haveI := Fact.mk hp
    obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' p hpn
    have hy1 : y ≠ 1 := by
      rintro rfl
      rw [orderOf_one] at hy
      exact hp.ne_one hy.symm
    have := hT y hy1
    rw [hy, Nat.coprime_comm, hp.coprime_iff_not_dvd] at this
    exact not_not.mp this
  · intro H
    obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd (show Nat.card G ≠ 1 by omega)
    refine ⟨fun hx => ?_, fun y hy hc => ?_⟩
    · have := H p hp hpn
      rw [hx, orderOf_one] at this
      exact hp.ne_one (Nat.dvd_one.mp this)
    · obtain ⟨q, hq, hqy⟩ := Nat.exists_prime_and_dvd
        (show orderOf y ≠ 1 from fun h => hy (orderOf_eq_one_iff.mp h))
      have := Nat.dvd_gcd (H q hq (hqy.trans (orderOf_dvd_natCard y))) hqy
      rw [hc.gcd_eq_one] at this
      exact hq.ne_one (Nat.dvd_one.mp this)

lemma even_T (h : ∀ x ∈ T G, x⁻¹ ≠ x) : Even (T G).ncard := by
  classical
  obtain ⟨N, ⟨e⟩⟩ := Finite.exists_equiv_fin G
  let A : Set G := {x | x ∈ T G ∧ e x < e x⁻¹}
  let B : Set G := {x | x ∈ T G ∧ e x⁻¹ < e x}
  have hTinv : ∀ x, x ∈ T G → x⁻¹ ∈ T G := by
    rintro x ⟨hx1, hx⟩
    exact ⟨inv_ne_one.mpr hx1, by simpa using hx⟩
  have hAB : T G = A ∪ B := by
    ext x
    simp only [A, B, Set.mem_union, Set.mem_setOf_eq]
    constructor
    · intro hx
      have hne : e x ≠ e x⁻¹ := fun h' => h x hx (e.injective h').symm
      rcases lt_or_gt_of_ne hne with h' | h'
      · exact Or.inl ⟨hx, h'⟩
      · exact Or.inr ⟨hx, h'⟩
    · rintro (⟨hx, -⟩ | ⟨hx, -⟩) <;> exact hx
  have hdisj : Disjoint A B := by
    rw [Set.disjoint_left]
    rintro x ⟨-, h1⟩ ⟨-, h2⟩
    exact lt_asymm h1 h2
  have himg : (fun x : G => x⁻¹) '' A = B := by
    ext y
    simp only [A, B, Set.mem_image, Set.mem_setOf_eq]
    constructor
    · rintro ⟨x, ⟨hx, hlt⟩, rfl⟩
      exact ⟨hTinv x hx, by simpa using hlt⟩
    · rintro ⟨hy, hlt⟩
      exact ⟨y⁻¹, ⟨hTinv y hy, by simpa using hlt⟩, by simp⟩
  have hcard : B.ncard = A.ncard := by
    rw [← himg]
    exact Set.ncard_image_of_injective A inv_injective
  rw [hAB, Set.ncard_union_eq hdisj, hcard]
  exact ⟨A.ncard, rfl⟩

lemma card_pow_le (x : G) (K : Finset ℕ) (hK : ∀ k ∈ K, k < orderOf x)
    (hT : ∀ k ∈ K, x ^ k ∈ T G) : K.card ≤ (T G).ncard := by
  classical
  rw [← Finset.card_image_of_injOn (f := (x ^ ·))
    (fun a ha b hb hab => pow_injOn_Iio_orderOf (hK a ha) (hK b hb) hab),
    ← Set.ncard_coe_finset]
  apply Set.ncard_le_ncard _ (Set.toFinite _)
  intro y hy
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hy
  obtain ⟨k, hk, rfl⟩ := hy
  exact hT k hk

lemma pow_of_T (x : G) (K : Finset ℕ) (hK : ∀ k ∈ K, k < orderOf x)
    (hT : ∀ k ∈ K, x ^ k ∈ T G) (hc : (T G).ncard ≤ K.card) :
    ∀ w ∈ T G, ∃ k ∈ K, x ^ k = w := by
  classical
  have hinj : Set.InjOn (x ^ ·) (K : Set ℕ) :=
    fun a ha b hb hab => pow_injOn_Iio_orderOf (hK a ha) (hK b hb) hab
  have hsub : (fun k => x ^ k) '' (K : Set ℕ) ⊆ T G := by
    rintro y ⟨k, hk, rfl⟩
    exact hT k hk
  have heq := Set.eq_of_subset_of_ncard_le hsub (by
    rw [Set.ncard_image_of_injOn hinj, Set.ncard_coe_finset]; exact hc) (Set.toFinite _)
  intro w hw
  rw [← heq] at hw
  obtain ⟨k, hk, rfl⟩ := hw
  exact ⟨k, hk, rfl⟩

lemma totient_le_T (x : G) (hx : x ∈ T G) : Nat.totient (orderOf x) ≤ (T G).ncard := by
  classical
  rw [Nat.totient_eq_card_coprime]
  apply card_pow_le x
  · intro k hk; simp only [Finset.mem_filter, Finset.mem_range] at hk; exact hk.1
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk
    have ho : orderOf (x ^ k) = orderOf x := Nat.Coprime.orderOf_pow hk.2
    refine ⟨fun h => hx.1 ?_, fun y hy => by rw [ho]; exact hx.2 y hy⟩
    rw [h, orderOf_one] at ho
    exact orderOf_eq_one_iff.mp ho.symm

lemma dvd120 : ∀ m : ℕ, m ≠ 0 → Nat.totient m ≤ 4 → m ∣ 120 := by
  intro m
  induction m using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk =>
    intro _ ht
    rw [Nat.totient_prime_pow hp hk] at ht
    have h2 := hp.two_le
    have hp5 : p ≤ 5 := by
      have : p - 1 ≤ 4 := le_trans (Nat.le_mul_of_pos_left _ (pow_pos hp.pos _)) ht
      omega
    have hk3 : k ≤ 3 := by
      have h4 : p ^ (k - 1) ≤ 4 := le_trans (Nat.le_mul_of_pos_right _ (by omega)) ht
      have h5 : 2 ^ (k - 1) ≤ p ^ (k - 1) := Nat.pow_le_pow_left h2 _
      by_contra h
      have : 2 ^ 3 ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    interval_cases p <;> interval_cases k <;> first | (exfalso; norm_num at hp; done) | (revert ht; norm_num; done) | (revert ht; decide)
  | zero => intro h; exact absurd rfl h
  | one => intros; norm_num
  | coprime a b ha hb hab iha ihb =>
    intro _ ht
    rw [Nat.totient_mul hab] at ht
    have hta := Nat.totient_pos.2 (by omega : 0 < a)
    have htb := Nat.totient_pos.2 (by omega : 0 < b)
    exact hab.mul_dvd_of_dvd_of_dvd (iha (by omega) (by nlinarith)) (ihb (by omega) (by nlinarith))

lemma small120 : ∀ m ∈ Finset.range 121, m ∣ 120 → Nat.totient m ≤ 4 →
    m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 8 ∨ m = 10 ∨ m = 12 := by
  decide +kernel

lemma nt (m p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hpm : p ∣ m) (hqm : q ∣ m)
    (hm : m ≠ 0) (ht : Nat.totient m ≤ 4) : m = 6 ∨ m = 10 ∨ m = 12 := by
  have h120 := dvd120 m hm ht
  have key : ∀ r k, r.Prime → m = r ^ k → False := fun r k hr hmk => by
    subst hmk
    exact hpq (((Nat.prime_dvd_prime_iff_eq hp hr).1 (hp.dvd_of_dvd_pow hpm)).trans
      ((Nat.prime_dvd_prime_iff_eq hq hr).1 (hq.dvd_of_dvd_pow hqm)).symm)
  rcases small120 m (Finset.mem_range.2 (by have := Nat.le_of_dvd (by norm_num) h120; omega)) h120 ht with
    h | h | h | h | h | h | h | h | h
  · exact (key 2 0 Nat.prime_two (by rw [h]; norm_num)).elim
  · exact (key 2 1 Nat.prime_two (by rw [h]; norm_num)).elim
  · exact (key 3 1 Nat.prime_three (by rw [h]; norm_num)).elim
  · exact (key 2 2 Nat.prime_two (by rw [h]; norm_num)).elim
  · exact (key 5 1 Nat.prime_five (by rw [h]; norm_num)).elim
  · exact Or.inl h
  · exact (key 2 3 Nat.prime_two (by rw [h]; norm_num)).elim
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)


lemma conjT {x : G} (hx : x ∈ T G) (h : G) : h * x * h⁻¹ ∈ T G := by
  have ho : orderOf (h * x * h⁻¹) = orderOf x := by
    rw [← MulAut.conj_apply]; exact MulEquiv.orderOf_eq _ _
  refine ⟨fun h1 => hx.1 ?_, fun y hy => by rw [ho]; exact hx.2 y hy⟩
  rw [h1, orderOf_one] at ho
  exact orderOf_eq_one_iff.mp ho.symm

lemma not12 (hn1 : 1 < Nat.card G) (hT4 : (T G).ncard = 4) {w : G} (hw : w ∈ T G)
    (h12 : orderOf w = 12) : False := by
  have h6 : ∀ r, r.Prime → r ∣ 12 → r ∣ 6 := by
    intro r hr h
    rcases (Nat.Prime.dvd_mul hr).1 (show r ∣ 2 * 6 from h) with h' | h'
    · exact h'.trans (by norm_num)
    · exact h'
  have := card_pow_le w {1, 2, 5, 7, 11}
    (by intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rw [h12]; rcases hk with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      have hk0 : k ≠ 0 := by rcases hk with rfl | rfl | rfl | rfl | rfl <;> norm_num
      have hk6 : 6 ∣ orderOf (w ^ k) := by
        rw [orderOf_pow' _ hk0, h12]
        rcases hk with rfl | rfl | rfl | rfl | rfl <;> norm_num
      refine (mem_T_iff hn1).2 fun r hr hrn => ?_
      exact (h6 r hr (h12 ▸ (mem_T_iff hn1).1 hw r hr hrn)).trans hk6)
  rw [hT4] at this
  exact absurd this (by decide)

lemma case10 (hn1 : 1 < Nat.card G) (hT4 : (T G).ncard = 4) {x : G} (hx : x ∈ T G)
    (h10 : orderOf x = 10) : ∃ U : Subgroup G, U.Normal ∧ Nat.card U = 5 ∧
      Nat.card (Subgroup.centralizer (U : Set G)) = 10 := by
  have hP : ∀ r, r.Prime → r ∣ Nat.card G → r ∣ 10 :=
    fun r hr hrn => h10 ▸ (mem_T_iff hn1).1 hx r hr hrn
  have memT10 : ∀ w : G, 10 ∣ orderOf w → w ∈ T G :=
    fun w h => (mem_T_iff hn1).2 fun r hr hrn => (hP r hr hrn).trans h
  have hTx : ∀ w ∈ T G, ∃ k ∈ ({1, 3, 7, 9} : Finset ℕ), x ^ k = w := by
    apply pow_of_T x
    · intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rw [h10]; rcases hk with rfl | rfl | rfl | rfl <;> norm_num
    · intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      apply memT10
      rw [Nat.Coprime.orderOf_pow (by rw [h10]; rcases hk with rfl | rfl | rfl | rfl <;> norm_num), h10]
    · rw [hT4]; decide
  have ox2 : orderOf (x ^ 2) = 5 := by rw [orderOf_pow' x (by norm_num), h10]; norm_num
  have ox5 : orderOf (x ^ 5) = 2 := by rw [orderOf_pow' x (by norm_num), h10]; norm_num
  have x5ne : x ^ 5 ≠ 1 := by
    intro h; rw [h, orderOf_one] at ox5; norm_num at ox5
  -- step 1
  have step1 : ∀ z : G, Commute z (x ^ 2) → Commute z x := by
    intro z hz2
    set a := z * x ^ 5 * z⁻¹ with ha
    have ha2 : a ^ 2 = 1 := by
      rw [ha, conj_pow, ← pow_mul, show 5 * 2 = 10 from rfl, ← h10, pow_orderOf_eq_one, mul_one,
        mul_inv_cancel]
    have ha1 : a ≠ 1 := by rw [ha, Ne, conj_eq_one_iff]; exact x5ne
    have hconj2 : z * x ^ 2 * z⁻¹ = x ^ 2 := by rw [hz2.eq, mul_inv_cancel_right]
    have hac : Commute a (x ^ 2) := by
      have := (Commute.pow_pow_self x 5 2).map (MulAut.conj z)
      simp only [MulAut.conj_apply] at this
      rwa [hconj2] at this
    have hoa : orderOf a = 2 := orderOf_eq_prime ha2 ha1
    have hord : orderOf (a * x ^ 2) = 10 := by
      rw [hac.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [hoa, ox2]; norm_num), hoa, ox2]
    obtain ⟨k, hk, hkx⟩ := hTx _ (memT10 _ (by rw [hord]))
    have e1 : (a * x ^ 2) ^ 5 = a := by
      rw [hac.mul_pow, ← pow_mul, show 2 * 5 = 10 from rfl, ← h10, pow_orderOf_eq_one, mul_one,
        show 5 = 2 * 2 + 1 from rfl, pow_succ, pow_mul, ha2, one_pow, one_mul]
    have e2 : (x ^ k) ^ 5 = x ^ 5 := by
      rw [← pow_mul, ← pow_mod_orderOf, h10]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl | rfl | rfl <;> norm_num
    have hax : a = x ^ 5 := by rw [← e1, ← hkx, e2]
    have hz5 : Commute z (x ^ 5) := mul_inv_eq_iff_eq_mul.1 hax
    have : x = x ^ 5 * (x ^ 2)⁻¹ * (x ^ 2)⁻¹ := by group
    rw [this]
    exact (hz5.mul_right hz2.inv_right).mul_right hz2.inv_right
  -- step 2
  have hr10 : ∀ r, r.Prime → r ∣ 10 → r = 2 ∨ r = 5 := by
    intro r hr h
    rcases (Nat.Prime.dvd_mul hr).1 (show r ∣ 2 * 5 from h) with h' | h'
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).1 h')
    · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_five).1 h')
  have step2 : ∀ z : G, Commute z x → z ∈ Subgroup.zpowers x := by
    intro z hzx
    have hN0 : orderOf z ≠ 0 := (orderOf_pos z).ne'
    obtain ⟨a, N', hodd, hN⟩ := Nat.exists_eq_two_pow_mul_odd hN0
    have hN'0 : N' ≠ 0 := by rintro rfl; simp at hodd
    have hu_ord : orderOf (z ^ (2 ^ a)) = N' := by
      rw [orderOf_pow_of_dvd (by positivity) (hN ▸ dvd_mul_right _ _), hN,
        Nat.mul_div_cancel_left _ (by positivity)]
    have hv_ord : orderOf (z ^ N') = 2 ^ a := by
      rw [orderOf_pow_of_dvd hN'0 (hN ▸ dvd_mul_left _ _), hN,
        Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hN'0)]
    have hcop2 : Nat.Coprime 2 N' :=
      (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 (by
        rw [← even_iff_two_dvd, Nat.not_even_iff_odd]; exact hodd)
    have hu : z ^ (2 ^ a) ∈ Subgroup.zpowers x := by
      by_cases h1 : N' = 1
      · rw [orderOf_eq_one_iff.1 (hu_ord.trans h1)]; exact one_mem _
      obtain ⟨r, hr, hrN⟩ := Nat.exists_prime_and_dvd h1
      have hr5 : r = 5 := by
        rcases hr10 r hr (hP r hr ((hrN.trans (hN ▸ dvd_mul_left _ _)).trans
          (orderOf_dvd_natCard z))) with h | h
        · subst h
          exact absurd hrN ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).1 hcop2)
        · exact h
      subst hr5
      have hcomm : Commute (z ^ (2 ^ a)) (x ^ 5) := hzx.pow_pow _ _
      have hord : orderOf (z ^ (2 ^ a) * x ^ 5) = N' * 2 := by
        rw [hcomm.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [hu_ord, ox5]; exact hcop2.symm),
          hu_ord, ox5]
      obtain ⟨k, -, hk⟩ := hTx _ (memT10 _ (by rw [hord]; exact Nat.mul_dvd_mul hrN dvd_rfl))
      rw [eq_mul_inv_of_mul_eq hk.symm]
      exact Subgroup.mul_mem _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers x) k)
        (Subgroup.inv_mem _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers x) 5))
    have hv : z ^ N' ∈ Subgroup.zpowers x := by
      by_cases ha0 : a = 0
      · subst ha0
        rw [orderOf_eq_one_iff.1 (show orderOf (z ^ N') = 1 by rw [hv_ord]; rfl)]; exact one_mem _
      have hcomm : Commute (z ^ N') (x ^ 2) := hzx.pow_pow _ _
      have hord : orderOf (z ^ N' * x ^ 2) = 2 ^ a * 5 := by
        rw [hcomm.orderOf_mul_eq_mul_orderOf_of_coprime (by
          rw [hv_ord, ox2]; exact Nat.Coprime.pow_left a (by norm_num)), hv_ord, ox2]
      obtain ⟨k, -, hk⟩ := hTx _ (memT10 _ (by
        rw [hord]; exact Nat.mul_dvd_mul (dvd_pow_self 2 ha0) dvd_rfl))
      rw [eq_mul_inv_of_mul_eq hk.symm]
      exact Subgroup.mul_mem _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers x) k)
        (Subgroup.inv_mem _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers x) 2))
    have hcop : Nat.Coprime (2 ^ a) N' := Nat.Coprime.pow_left a hcop2
    have hg := Nat.gcd_eq_gcd_ab (2 ^ a) N'
    rw [hcop.gcd_eq_one, Nat.cast_one] at hg
    have : z = (z ^ (2 ^ a)) ^ (Nat.gcdA (2 ^ a) N') * (z ^ N') ^ (Nat.gcdB (2 ^ a) N') := by
      rw [← zpow_natCast z (2 ^ a), ← zpow_natCast z N', ← zpow_mul, ← zpow_mul, ← zpow_add,
        ← hg, zpow_one]
    rw [this]
    exact Subgroup.mul_mem _ (Subgroup.zpow_mem _ hu _) (Subgroup.zpow_mem _ hv _)
  -- the subgroup
  refine ⟨Subgroup.zpowers (x ^ 2), ⟨fun u hu h => ?_⟩, by rw [Nat.card_zpowers, ox2], ?_⟩
  · obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.1 hu
    obtain ⟨k, -, hk⟩ := hTx _ (conjT hx h)
    have : h * (x ^ 2) ^ i * h⁻¹ = ((x ^ 2) ^ k) ^ i := by
      rw [← MulAut.conj_apply, map_zpow, map_pow, MulAut.conj_apply, ← hk, ← pow_mul, ← pow_mul,
        Nat.mul_comm]
    rw [this]
    exact Subgroup.zpow_mem _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _) _
  · have hC : Subgroup.centralizer ((Subgroup.zpowers (x ^ 2) : Subgroup G) : Set G) =
        Subgroup.zpowers x := by
      apply le_antisymm
      · intro z hz
        apply step2
        apply step1
        exact ((Subgroup.mem_centralizer_iff.1 hz) (x ^ 2) (Subgroup.mem_zpowers _)).symm
      · rw [Subgroup.zpowers_le, Subgroup.mem_centralizer_iff]
        intro h hh
        obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.1 hh
        exact ((Commute.self_pow x 2).symm.zpow_left j).eq
    rw [hC, Nat.card_zpowers, h10]

lemma facts6 {t : G} (ht : orderOf t = 6) :
    t ^ 3 ≠ 1 ∧ t ^ 3 * t ^ 3 = 1 ∧ t ^ 4 ≠ 1 ∧ (t ^ 4) ^ 3 = 1 ∧ t ^ 3 * t ^ 4 = t ∧
    t⁻¹ ^ 3 = t ^ 3 ∧ t⁻¹ ^ 4 = (t ^ 4)⁻¹ ∧ (t ^ 4)⁻¹ ≠ t ^ 4 ∧ Commute (t ^ 3) (t ^ 4) ∧
    t⁻¹ ≠ t := by
  have hpw : ∀ k, t ^ k = 1 ↔ 6 ∣ k := fun k => by rw [← ht]; exact orderOf_dvd_iff_pow_eq_one.symm
  have h33 : t ^ 3 * t ^ 3 = 1 := by rw [← pow_add, hpw]
  refine ⟨by rw [Ne, hpw]; norm_num, h33, by rw [Ne, hpw]; norm_num,
    by rw [← pow_mul, hpw]; norm_num, ?_, ?_, by rw [inv_pow], ?_, Commute.pow_pow_self t 3 4, ?_⟩
  · rw [← pow_add, show 3 + 4 = 6 + 1 from rfl, pow_succ, (hpw 6).2 dvd_rfl, one_mul]
  · rw [inv_pow]; exact inv_eq_of_mul_eq_one_right h33
  · intro h
    have : t ^ 4 * t ^ 4 = 1 := by rw [mul_eq_one_iff_eq_inv]; exact h.symm
    rw [← pow_add, hpw] at this; norm_num at this
  · intro h
    have : t ^ 2 = 1 := by rw [pow_two, mul_eq_one_iff_eq_inv]; exact h.symm
    rw [hpw] at this; norm_num at this

lemma case6 (hn1 : 1 < Nat.card G) (hT4 : (T G).ncard = 4) {x : G} (hx : x ∈ T G)
    (hall : ∀ w ∈ T G, orderOf w = 6) : False := by
  have hP : ∀ r, r.Prime → r ∣ Nat.card G → r ∣ 6 :=
    fun r hr hrn => hall x hx ▸ (mem_T_iff hn1).1 hx r hr hrn
  have mem6 : ∀ w : G, orderOf w = 6 → w ∈ T G :=
    fun w hw => (mem_T_iff hn1).2 fun r hr hrn => hw ▸ hP r hr hrn
  have inv3 : ∀ a b : G, a ≠ 1 → a * a = 1 → b ≠ 1 → b ^ 3 = 1 → Commute a b →
      a * b ∈ T G ∧ (a * b) ^ 3 = a ∧ (a * b) ^ 4 = b := by
    intro a b ha1 ha2 hb1 hb3 hab
    have ha2' : a ^ 2 = 1 := by rw [pow_two]; exact ha2
    have oa : orderOf a = 2 := orderOf_eq_prime ha2' ha1
    have ob : orderOf b = 3 := orderOf_eq_prime hb3 hb1
    refine ⟨mem6 _ ?_, ?_, ?_⟩
    · rw [hab.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [oa, ob]; norm_num), oa, ob]
    · rw [hab.mul_pow, hb3, mul_one, pow_succ, ha2', one_mul]
    · rw [hab.mul_pow, show 4 = 2 * 2 from rfl, pow_mul, ha2', one_pow, one_mul,
        show 2 * 2 = 3 + 1 from rfl, pow_succ, hb3, one_mul]
  have hx6 := hall x hx
  obtain ⟨hx3, hx33, hx4, hx43, hx34, hxi3, hxi4, hb1i, hcx, hxinv⟩ := facts6 hx6
  have hxiT : x⁻¹ ∈ T G := mem6 _ (by rw [orderOf_inv]; exact hx6)
  obtain ⟨y, hy, hyx, hyx'⟩ : ∃ y ∈ T G, y ≠ x ∧ y ≠ x⁻¹ := by
    by_contra hcon
    push_neg at hcon
    have hsub : T G ⊆ {x, x⁻¹} := fun w hw => by
      by_cases h : w = x
      · exact Or.inl h
      · exact Or.inr (hcon w hw h)
    have h1 := Set.ncard_le_ncard hsub (Set.toFinite _)
    have h2 := Set.ncard_insert_le x {x⁻¹}
    rw [Set.ncard_singleton] at h2
    omega
  have hy6 := hall y hy
  obtain ⟨hy3, hy33, hy4, hy43, hy34, hyi3, hyi4, hb2i, hcy, hyinv⟩ := facts6 hy6
  have hyiT : y⁻¹ ∈ T G := mem6 _ (by rw [orderOf_inv]; exact hy6)
  have hfour : ∀ t ∈ T G, t = x ∨ t = x⁻¹ ∨ t = y ∨ t = y⁻¹ := by
    intro t ht
    by_contra hcon
    push_neg at hcon
    obtain ⟨h1, h2, h3, h4⟩ := hcon
    have hyix : y⁻¹ ≠ x := fun h => hyx' (by rw [← h, inv_inv])
    have hyix' : y⁻¹ ≠ x⁻¹ := fun h => hyx (inv_injective h)
    have hsub : ({t, x, x⁻¹, y, y⁻¹} : Set G) ⊆ T G := by
      intro w hw
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl <;> assumption
    have := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_insert_of_notMem (by simp [h1, h2, h3, h4]),
      Set.ncard_insert_of_notMem (by simp [hxinv.symm, hyx.symm, hyix.symm]),
      Set.ncard_insert_of_notMem (by simp [hyx'.symm, hyix'.symm]),
      Set.ncard_pair hyinv.symm, hT4] at this
    omega
  -- notation
  set a1 := x ^ 3 with ha1
  set b1 := x ^ 4 with hb1
  set a2 := y ^ 3 with ha2
  set b2 := y ^ 4 with hb2
  -- classification of involutions commuting with b1
  have classify : ∀ a : G, a ≠ 1 → a * a = 1 → Commute a b1 →
      a = a1 ∨ (a = a2 ∧ (b1 = b2 ∨ b1 = b2⁻¹)) := by
    intro a h1 h2 hc
    obtain ⟨hT, h3, h4⟩ := inv3 a b1 h1 h2 hx4 hx43 hc
    rcases hfour _ hT with h | h | h | h
    · left; rw [← h3, h]
    · exfalso; apply hb1i; rw [← hxi4, ← h, h4]
    · right; exact ⟨by rw [← h3, h], Or.inl (by rw [← h4, h])⟩
    · right; exact ⟨by rw [← h3, h, hyi3], Or.inr (by rw [← h4, h, hyi4])⟩
  have hinvsq : ∀ g : G, g * g = 1 → g⁻¹ = g := fun g h => inv_eq_of_mul_eq_one_right h
  have hb1c : b1 ^ 3 = 1 := hx43
  have hb2c : b2 ^ 3 = 1 := hy43
  by_cases hA : b1 = b2 ∨ b1 = b2⁻¹
  · -- case A
    have ha12 : a2 ≠ a1 := by
      intro h
      rcases hA with h' | h'
      · exact hyx (by rw [← hy34, ← hx34, h, h'])
      · apply hyx'
        have hb2' : b2 = b1⁻¹ := by rw [h', inv_inv]
        rw [← hy34, h, hb2', ← hxi3, ← hxi4]
        exact (facts6 (by rw [orderOf_inv]; exact hx6)).2.2.2.2.1
    have hca2 : Commute a2 b1 := by
      rcases hA with h' | h'
      · rw [h']; exact hcy
      · rw [h']; exact hcy.inv_right
    set c := a2 * a1 * a2⁻¹ with hc
    have hc1 : c ≠ 1 := by rw [hc, Ne, conj_eq_one_iff]; exact hx3
    have hc2 : c * c = 1 := by
      rw [← pow_two, hc, conj_pow, pow_two, hx33, mul_one, mul_inv_cancel]
    have hcc : Commute c b1 := by
      have := hcx.map (MulAut.conj a2)
      simp only [MulAut.conj_apply] at this
      rwa [show a2 * b1 * a2⁻¹ = b1 by rw [hca2.eq, mul_inv_cancel_right]] at this
    rcases classify c hc1 hc2 hcc with h | ⟨h, -⟩
    · -- a2 commutes with a1
      have hcomm : a2 * a1 = a1 * a2 := mul_inv_eq_iff_eq_mul.1 h
      have hd1 : a1 * a2 ≠ 1 := by
        intro h'
        apply ha12
        rw [← hinvsq a1 hx33]
        exact (inv_eq_of_mul_eq_one_right h').symm
      have hd2 : (a1 * a2) * (a1 * a2) = 1 := by
        calc (a1 * a2) * (a1 * a2) = a1 * (a2 * a1) * a2 := by group
          _ = a1 * (a1 * a2) * a2 := by rw [hcomm]
          _ = (a1 * a1) * (a2 * a2) := by group
          _ = 1 := by rw [hx33, hy33, one_mul]
      rcases classify _ hd1 hd2 (hcx.mul_left hca2) with h' | ⟨h', -⟩
      · exact hy3 (mul_eq_left.1 h')
      · exact hx3 (mul_eq_right.1 h')
    · exact ha12 (mul_left_cancel (mul_inv_eq_iff_eq_mul.1 h)).symm
  · -- case B
    push_neg at hA
    obtain ⟨hB1, hB2⟩ := hA
    have uniq : ∀ a : G, a ≠ 1 → a * a = 1 → Commute a b1 → a = a1 := by
      intro a h1 h2 hc
      rcases classify a h1 h2 hc with h | ⟨-, h | h⟩
      · exact h
      · exact absurd h hB1
      · exact absurd h hB2
    -- b1 and b2 commute
    have hconjb : b2 * b1 * b2⁻¹ = b1 ∨ b2 * b1 * b2⁻¹ = b1⁻¹ ∨ b2 * b1 * b2⁻¹ = b2 ∨
        b2 * b1 * b2⁻¹ = b2⁻¹ := by
      have hb : b2 * b1 * b2⁻¹ = (b2 * x * b2⁻¹) ^ 4 := by rw [conj_pow]
      rcases hfour _ (conjT hx b2) with h | h | h | h <;> rw [hb, h]
      · exact Or.inl rfl
      · exact Or.inr (Or.inl hxi4)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr hyi4))
    have hb12 : Commute b2 b1 := by
      rcases hconjb with h | h | h | h
      · exact mul_inv_eq_iff_eq_mul.1 h
      · exfalso
        apply hb1i
        have h' : b2 * b1⁻¹ * b2⁻¹ = b1 := by
          calc b2 * b1⁻¹ * b2⁻¹ = (b2 * b1 * b2⁻¹)⁻¹ := by group
            _ = b1 := by rw [h, inv_inv]
        have e : b1 = b1⁻¹ := by
          calc b1 = b2 ^ 3 * b1 * (b2 ^ 3)⁻¹ := by rw [hb2c, one_mul, inv_one, mul_one]
            _ = b2 * (b2 * (b2 * b1 * b2⁻¹) * b2⁻¹) * b2⁻¹ := by
                rw [show b2 ^ 3 = b2 * b2 * b2 by rw [pow_succ, pow_two]]; group
            _ = b2 * (b2 * b1⁻¹ * b2⁻¹) * b2⁻¹ := by rw [h]
            _ = b2 * b1 * b2⁻¹ := by rw [h']
            _ = b1⁻¹ := h
        exact e.symm
      · exfalso; apply hB1
        have : b2 * b1 * b2⁻¹ = b2 * b2 * b2⁻¹ := by rw [h]; group
        exact mul_left_cancel (mul_right_cancel this)
      · exfalso; apply hB2
        have : b2 * b1 * b2⁻¹ = b2 * b2⁻¹ * b2⁻¹ := by rw [h]; group
        exact mul_left_cancel (mul_right_cancel this)
    -- conjugate y by a1
    have hb : a1 * b2 * a1⁻¹ = (a1 * y * a1⁻¹) ^ 4 := by rw [conj_pow]
    have ha1i : a1⁻¹ = a1 := hinvsq a1 hx33
    rcases hfour _ (conjT hy a1) with h | h | h | h <;> rw [h] at hb
    · -- a1 b2 a1⁻¹ = b1
      apply hB1
      have : a1 * b2 * a1⁻¹ = a1 * b1 * a1⁻¹ := by rw [hb, hcx.eq, mul_inv_cancel_right]
      exact (mul_left_cancel (mul_right_cancel this)).symm
    · apply hB2
      rw [hxi4] at hb
      have : a1 * b2 * a1⁻¹ = a1 * b1⁻¹ * a1⁻¹ := by rw [hb, hcx.inv_right.eq, mul_inv_cancel_right]
      rw [mul_left_cancel (mul_right_cancel this), inv_inv]
    · -- a1 commutes with b2
      have ha1b2 : Commute a1 b2 := mul_inv_eq_iff_eq_mul.1 hb
      have hcne : b1 * b2 ≠ 1 := fun h' => hB2 (eq_inv_of_mul_eq_one_left h')
      have hc3 : (b1 * b2) ^ 3 = 1 := by rw [hb12.symm.mul_pow, hb1c, hb2c, one_mul]
      obtain ⟨hT, -, h4⟩ := inv3 a1 (b1 * b2) hx3 hx33 hcne hc3 (hcx.mul_right ha1b2)
      rcases hfour _ hT with h' | h' | h' | h' <;> rw [h'] at h4
      · exact hy4 (mul_eq_left.1 h4.symm)
      · apply hB1
        rw [hxi4] at h4
        have : b1⁻¹ * b1⁻¹ = b1 := by
          have e : b1⁻¹ * b1⁻¹ * b1 ^ 3 = b1 := by group
          rwa [hb1c, mul_one] at e
        calc b1 = b1⁻¹ * b1⁻¹ := this.symm
          _ = b1⁻¹ * (b1 * b2) := by rw [h4]
          _ = b2 := by group
      · exact hx4 (mul_eq_right.1 h4.symm)
      · apply hB1
        rw [hyi4] at h4
        calc b1 = (b1 * b2) * b2⁻¹ := by group
          _ = b2⁻¹ * b2⁻¹ := by rw [← h4]
          _ = b2 := by
            have e : b2⁻¹ * b2⁻¹ * b2 ^ 3 = b2 := by group
            rwa [hb2c, mul_one] at e
    · -- a1 b2 a1⁻¹ = b2⁻¹
      rw [hyi4] at hb
      have hd2 : (a1 * b2) * (a1 * b2) = 1 := by
        calc (a1 * b2) * (a1 * b2) = (a1 * b2 * a1⁻¹) * b2 := by rw [ha1i]; group
          _ = 1 := by rw [hb, inv_mul_cancel]
      have hd1 : a1 * b2 ≠ 1 := by
        intro h'
        have hb2a : b2 = a1 := by rw [← ha1i]; exact (eq_inv_of_mul_eq_one_right h')
        apply hy4
        calc b2 = b2 ^ 3 * (b2 * b2)⁻¹ := by group
          _ = 1 := by rw [hb2c, one_mul, hb2a, hx33, inv_one]
      have := uniq _ hd1 hd2 (hcx.mul_left hb12)
      exact hy4 (mul_eq_left.1 this)

lemma backward (U : Subgroup G) (hU : U.Normal) (h5 : Nat.card U = 5)
    (h10 : Nat.card (Subgroup.centralizer (U : Set G)) = 10) : (T G).ncard = 4 := by
  classical
  set C := Subgroup.centralizer (U : Set G) with hC
  have h10n : 10 ∣ Nat.card G := h10 ▸ Subgroup.card_subgroup_dvd_card C
  have hn1 : 1 < Nat.card G := by have := Nat.le_of_dvd Nat.card_pos h10n; omega
  obtain ⟨u, huU, hu1⟩ : ∃ u ∈ U, u ≠ 1 := by
    by_contra h
    push_neg at h
    rw [(Subgroup.eq_bot_iff_forall U).2 h, Subgroup.card_bot] at h5
    norm_num at h5
  have hou : orderOf u = 5 := by
    have := Subgroup.orderOf_dvd_natCard U huU
    rw [h5] at this
    rcases (Nat.dvd_prime Nat.prime_five).1 this with h | h
    · exact absurd (orderOf_eq_one_iff.1 h) hu1
    · exact h
  have hUz : Subgroup.zpowers u = U :=
    Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.2 huU) (by rw [h5, Nat.card_zpowers, hou])
  have memC : ∀ g : G, g ∈ C ↔ Commute g u := by
    intro g
    rw [hC, Subgroup.mem_centralizer_iff]
    constructor
    · intro h; exact (h u huU).symm
    · intro h v hv
      rw [← hUz] at hv
      obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.1 hv
      exact (h.zpow_right i).eq.symm
  have hUC : U ≤ C := fun v hv => by
    rw [memC]; rw [← hUz] at hv
    obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.1 hv
    exact (Commute.refl u).zpow_left i
  let φ : G →* MulAut U := MulAut.conjNormal
  have hker : φ.ker = C := by
    ext g
    rw [MonoidHom.mem_ker, memC]
    constructor
    · intro h
      have := congrArg (fun f : MulAut U => ((f ⟨u, huU⟩ : U) : G)) h
      simp only [φ, MulAut.conjNormal_apply, MulAut.one_apply] at this
      exact mul_inv_eq_iff_eq_mul.1 this
    · intro h
      ext ⟨v, hv⟩
      simp only [φ, MulAut.conjNormal_apply, MulAut.one_apply]
      have hgv : Commute g v := by
        rw [← memC] at h; exact ((Subgroup.mem_centralizer_iff.1 h) v hv).symm
      rw [hgv.eq, mul_inv_cancel_right]
  have hcardMA : Nat.card (MulAut U) = 4 := by
    haveI : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    haveI : IsCyclic U := isCyclic_of_prime_card h5
    rw [IsCyclic.card_mulAut, h5]; decide
  have hrange : Nat.card φ.range ∣ 4 := hcardMA ▸ Subgroup.card_subgroup_dvd_card _
  have hn : Nat.card G = 10 * Nat.card φ.range := by
    rw [← Subgroup.card_mul_index C, h10, ← hker, Subgroup.index_ker]
  have hP : ∀ r, r.Prime → r ∣ Nat.card G → r = 2 ∨ r = 5 := by
    intro r hr hrn
    have h40 : r ∣ 2 ^ 3 * 5 :=
      hrn.trans (by rw [hn]; exact (mul_dvd_mul_left 10 hrange).trans (by norm_num))
    rcases (Nat.Prime.dvd_mul hr).1 h40 with h | h
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).1 (hr.dvd_of_dvd_pow h))
    · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_five).1 h)
  have memT : ∀ w : G, w ∈ T G ↔ 2 ∣ orderOf w ∧ 5 ∣ orderOf w := by
    intro w
    rw [mem_T_iff hn1]
    constructor
    · intro h
      exact ⟨h 2 Nat.prime_two ((by norm_num : 2 ∣ 10).trans h10n),
        h 5 Nat.prime_five ((by norm_num : 5 ∣ 10).trans h10n)⟩
    · rintro ⟨h2, h5'⟩ r hr hrn
      rcases hP r hr hrn with rfl | rfl
      · exact h2
      · exact h5'
  obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' (G := C) 2 (by rw [h10]; norm_num)
  have hy' : orderOf (y : G) = 2 := by rw [Subgroup.orderOf_coe]; exact hy
  have hy2 : (y : G) ^ 2 = 1 := by rw [← hy']; exact pow_orderOf_eq_one _
  have hyu : Commute (y : G) u := (memC _).1 y.2
  set c := (y : G) * u with hc
  have hoc : orderOf c = 10 := by
    rw [hc, hyu.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [hy', hou]; norm_num), hy', hou]
  have hcC : c ∈ C := C.mul_mem y.2 (hUC huU)
  have hCz : Subgroup.zpowers c = C :=
    Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.2 hcC) (by rw [h10, Nat.card_zpowers, hoc])
  have hc2 : c ^ 2 = u ^ 2 := by rw [hc, hyu.mul_pow, hy2, one_mul]
  have powc : ∀ g ∈ C, ∃ k < 10, c ^ k = g := by
    intro g hg
    rw [← hCz, ← mem_powers_iff_mem_zpowers] at hg
    obtain ⟨k, rfl⟩ := (Submonoid.mem_powers_iff _ _).1 hg
    exact ⟨k % 10, Nat.mod_lt _ (by norm_num), by rw [← hoc, pow_mod_orderOf]⟩
  have TinC : ∀ t ∈ T G, t ∈ C := by
    intro t ht
    obtain ⟨-, h5'⟩ := (memT t).1 ht
    have ht0 : orderOf t ≠ 0 := (orderOf_pos t).ne'
    set w := t ^ (orderOf t / 5) with hw
    have how : orderOf w = 5 := orderOf_pow_orderOf_div ht0 h5'
    have hφw : φ w = 1 := by
      have h4 : orderOf (φ w) ∣ 4 := hcardMA ▸ orderOf_dvd_natCard (φ w)
      have h5'' : orderOf (φ w) ∣ 5 := how ▸ orderOf_map_dvd φ w
      have := Nat.dvd_gcd h4 h5''
      rw [show Nat.gcd 4 5 = 1 by norm_num, Nat.dvd_one, orderOf_eq_one_iff] at this
      exact this
    have hwC : w ∈ C := by rw [← hker]; exact hφw
    obtain ⟨k, -, hk⟩ := powc w hwC
    have hk2 : 2 ∣ k := by
      have : c ^ (k * 5) = 1 := by rw [pow_mul, hk, ← how, pow_orderOf_eq_one]
      rw [← orderOf_dvd_iff_pow_eq_one, hoc] at this
      omega
    obtain ⟨l, rfl⟩ := hk2
    have hwU : w ∈ U := by
      rw [← hk, pow_mul, hc2, ← pow_mul]
      exact U.pow_mem huU _
    have hUw : Subgroup.zpowers w = U :=
      Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.2 hwU) (by rw [h5, Nat.card_zpowers, how])
    rw [memC]
    have : u ∈ Subgroup.zpowers w := hUw ▸ huU
    obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.1 this
    exact (Commute.self_pow t _).zpow_right i
  have hK : ∀ k ∈ ({1, 3, 7, 9} : Finset ℕ), k < orderOf c := by
    intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rw [hoc]; rcases hk with rfl | rfl | rfl | rfl <;> norm_num
  have hKT : ∀ k ∈ ({1, 3, 7, 9} : Finset ℕ), c ^ k ∈ T G := by
    intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rw [memT, Nat.Coprime.orderOf_pow (by rw [hoc]; rcases hk with rfl | rfl | rfl | rfl <;> norm_num),
      hoc]
    norm_num
  apply le_antisymm
  · have hsub : T G ⊆ (fun k => c ^ k) '' (({1, 3, 7, 9} : Finset ℕ) : Set ℕ) := by
      intro t ht
      obtain ⟨k, hk10, rfl⟩ := powc t (TinC t ht)
      obtain ⟨h2, h5'⟩ := (memT _).1 ht
      have hk0 : k ≠ 0 := by rintro rfl; simp at h2
      rw [orderOf_pow' c hk0, hoc] at h2 h5'
      refine ⟨k, ?_, rfl⟩
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
      interval_cases k <;> revert h2 h5' <;> first | decide | norm_num
    calc (T G).ncard ≤ _ := Set.ncard_le_ncard hsub (Set.toFinite _)
      _ ≤ (({1, 3, 7, 9} : Finset ℕ) : Set ℕ).ncard := Set.ncard_image_le (Set.toFinite _)
      _ = 4 := by rw [Set.ncard_coe_finset]; decide
  · calc 4 = ({1, 3, 7, 9} : Finset ℕ).card := by decide
      _ ≤ _ := card_pow_le c _ hK hKT

theorem main_thm : ∀ (G : Type) [Group G] [Finite G],
    (numLeaves G = 3 ↔ Nat.card G = 4) ∧
    (numLeaves G = 4 ↔ Nat.card G = 5 ∨
      ∃ U : Subgroup G, U.Normal ∧ Nat.card U = 5 ∧
        Nat.card (Subgroup.centralizer (U : Set G)) = 10) := by
  intro G _ _
  rw [numLeaves_eq]
  have hpos := Nat.card_pos (α := G)
  have hU10 : (∃ U : Subgroup G, U.Normal ∧ Nat.card U = 5 ∧
        Nat.card (Subgroup.centralizer (U : Set G)) = 10) → 10 ∣ Nat.card G := by
    rintro ⟨U, -, -, h10⟩
    exact h10 ▸ Subgroup.card_subgroup_dvd_card _
  by_cases hpp : ∃ p k, p.Prime ∧ Nat.card G = p ^ k
  · obtain ⟨p, k, hp, hn⟩ := hpp
    have hTc : (T G).ncard = Nat.card G - 1 := by
      have : T G = {1}ᶜ := by
        ext x
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        exact ⟨fun h => h.1, fun h => T_of_ppow hp hn h⟩
      rw [this, Set.ncard_compl, Set.ncard_singleton]
    have hno : ¬ ∃ U : Subgroup G, U.Normal ∧ Nat.card U = 5 ∧
        Nat.card (Subgroup.centralizer (U : Set G)) = 10 := by
      intro h
      have h10 := hU10 h
      rw [hn] at h10
      have h2 : p = 2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1
        (Nat.prime_two.dvd_of_dvd_pow ((by norm_num : 2 ∣ 10).trans h10))).symm
      have h5 : p = 5 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_five hp).1
        (Nat.prime_five.dvd_of_dvd_pow ((by norm_num : 5 ∣ 10).trans h10))).symm
      omega
    rw [hTc]
    simp only [hno, or_false]
    constructor <;> split_ifs <;> constructor <;> intro <;> omega
  · push_neg at hpp
    have hn1 : 1 < Nat.card G := by
      have := hpp 2 0 Nat.prime_two
      simp at this
      omega
    obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd (show Nat.card G ≠ 1 by omega)
    obtain ⟨q, hq, hqn, hpq⟩ : ∃ q, q.Prime ∧ q ∣ Nat.card G ∧ p ≠ q := by
      by_contra hcon
      push_neg at hcon
      exact hpp p _ hp (Nat.eq_prime_pow_of_unique_prime_dvd (by omega)
        fun hd hdn => (hcon _ hd hdn).symm)
    have hn2 : Nat.card G ≠ 2 := fun h => hpp 2 1 Nat.prime_two (by rw [h]; norm_num)
    have hn4 : Nat.card G ≠ 4 := fun h => hpp 2 2 Nat.prime_two (by rw [h]; norm_num)
    have hn5 : Nat.card G ≠ 5 := fun h => hpp 5 1 Nat.prime_five (by rw [h]; norm_num)
    rw [if_neg hn2]
    have heven : Even (T G).ncard := by
      apply even_T
      intro x hx hxx
      have h2 : orderOf x ∣ 2 := orderOf_dvd_of_pow_eq_one (by
        rw [pow_two]; nth_rw 1 [← hxx]; exact inv_mul_cancel x)
      have hp2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1
        (((mem_T_iff hn1).1 hx p hp hpn).trans h2)
      have hq2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1
        (((mem_T_iff hn1).1 hx q hq hqn).trans h2)
      exact hpq (hp2.trans hq2.symm)
    refine ⟨⟨fun h => ?_, fun h => absurd h hn4⟩, ⟨fun h => Or.inr ?_, ?_⟩⟩
    · rw [h] at heven; exact absurd heven (by decide)
    · obtain ⟨x, hx⟩ := Set.nonempty_of_ncard_ne_zero (by rw [h]; norm_num : (T G).ncard ≠ 0)
      have hord : ∀ w ∈ T G, orderOf w = 6 ∨ orderOf w = 10 := by
        intro w hw
        rcases nt (orderOf w) p q hp hq hpq ((mem_T_iff hn1).1 hw p hp hpn)
          ((mem_T_iff hn1).1 hw q hq hqn) (orderOf_pos w).ne' (h ▸ totient_le_T w hw) with
          h' | h' | h'
        · exact Or.inl h'
        · exact Or.inr h'
        · exact (not12 hn1 h hw h').elim
      rcases hord x hx with h6 | h10
      · exfalso
        apply case6 hn1 h hx
        intro w hw
        rcases hord w hw with h' | h'
        · exact h'
        · exfalso
          have h3 : 3 ∣ orderOf w := (mem_T_iff hn1).1 hw 3 Nat.prime_three
            ((show 3 ∣ 6 by norm_num).trans (h6 ▸ orderOf_dvd_natCard x))
          rw [h'] at h3
          norm_num at h3
      · exact case10 hn1 h hx h10
    · rintro (h | ⟨U, hU, h5, h10⟩)
      · exact absurd h hn5
      · exact backward U hU h5 h10

end Opus295

theorem OMA.solution : type_of% @OMA.S_mo_295162.main := Opus295.main_thm
