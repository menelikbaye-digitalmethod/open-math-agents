import OMAStatements.S_mo_257555

namespace OMA_mo_257555

open Finset Polynomial
open scoped BigOperators
open OMA.S_mo_257555

-- ============================================================================
-- Step 1: Minimal-period decomposition: ∑_{d | m} primitiveWords k (d - 1) = (k * k) ^ m
-- ============================================================================

private def isPeriod {A : Type*} {m : ℕ} (hm : 0 < m) (w : Fin m → A) (d : ℕ) : Prop :=
  ∀ i : Fin m, w ⟨(i.val + d) % m, Nat.mod_lt _ hm⟩ = w i

private lemma isPeriod_self {A : Type*} {m : ℕ} (hm : 0 < m) (w : Fin m → A) :
    isPeriod hm w m := by
  intro i
  have h : (i.val + m) % m = i.val := by
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  congr 1
  exact Fin.ext h

private lemma isPeriod_mul {A : Type*} {m : ℕ} (hm : 0 < m) (w : Fin m → A)
    {d : ℕ} (hd : isPeriod hm w d) (q : ℕ) :
    isPeriod hm w (q * d) := by
  induction q with
  | zero =>
    intro i
    simp only [zero_mul, add_zero]
    congr 1
    exact Fin.ext (Nat.mod_eq_of_lt i.isLt)
  | succ q ih =>
    intro i
    have h1 : (i.val + (q + 1) * d) % m = ((i.val + q * d) % m + d) % m := by
      rw [Nat.add_mul, one_mul, ← add_assoc, Nat.mod_add_mod]
    have hstep := hd ⟨(i.val + q * d) % m, Nat.mod_lt _ hm⟩
    have hih := ih i
    calc w ⟨(i.val + (q + 1) * d) % m, Nat.mod_lt _ hm⟩
        = w ⟨((i.val + q * d) % m + d) % m, Nat.mod_lt _ hm⟩ := by congr 1; exact Fin.ext h1
      _ = w ⟨(i.val + q * d) % m, Nat.mod_lt _ hm⟩ := hstep
      _ = w i := hih

private lemma isPeriod_mod {A : Type*} {m : ℕ} (hm : 0 < m) (w : Fin m → A)
    {d : ℕ} (hd : isPeriod hm w d) :
    isPeriod hm w (m % d) := by
  intro i
  have hdiv : m = d * (m / d) + m % d := (Nat.div_add_mod m d).symm
  have hq := isPeriod_mul hm w hd (m / d)
  have h1 : (i.val + m % d + (m / d) * d) % m = i.val := by
    have heq : i.val + m % d + (m / d) * d = i.val + m := by
      rw [add_assoc, add_comm (m % d), mul_comm (m / d) d, ← hdiv]
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  have hstep := hq ⟨(i.val + m % d) % m, Nat.mod_lt _ hm⟩
  have h2 : ((i.val + m % d) % m + (m / d) * d) % m = (i.val + m % d + (m / d) * d) % m := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  calc w ⟨(i.val + m % d) % m, Nat.mod_lt _ hm⟩
      = w ⟨((i.val + m % d) % m + (m / d) * d) % m, Nat.mod_lt _ hm⟩ := hstep.symm
    _ = w ⟨(i.val + m % d + (m / d) * d) % m, Nat.mod_lt _ hm⟩ := by congr 1; exact Fin.ext h2
    _ = w i := by congr 1; exact Fin.ext h1

private noncomputable def minPeriod {A : Type*} {m : ℕ} (hm : 0 < m)
    (w : Fin m → A) : ℕ := by
  classical
  exact Nat.find (⟨m, hm, isPeriod_self hm w⟩ : ∃ d, 0 < d ∧ isPeriod hm w d)

private lemma minPeriod_pos {A : Type*} {m : ℕ} (hm : 0 < m) (w : Fin m → A) :
    0 < minPeriod hm w := by
  classical
  exact (Nat.find_spec (⟨m, hm, isPeriod_self hm w⟩ : ∃ d, 0 < d ∧ isPeriod hm w d)).1

private lemma minPeriod_isPeriod {A : Type*} {m : ℕ} (hm : 0 < m) (w : Fin m → A) :
    isPeriod hm w (minPeriod hm w) := by
  classical
  exact (Nat.find_spec (⟨m, hm, isPeriod_self hm w⟩ : ∃ d, 0 < d ∧ isPeriod hm w d)).2

private lemma minPeriod_le {A : Type*} {m : ℕ} (hm : 0 < m) (w : Fin m → A)
    {d : ℕ} (hd0 : 0 < d) (hd : isPeriod hm w d) :
    minPeriod hm w ≤ d := by
  classical
  exact Nat.find_min' (⟨m, hm, isPeriod_self hm w⟩ : ∃ d, 0 < d ∧ isPeriod hm w d) ⟨hd0, hd⟩

private lemma minPeriod_dvd {A : Type*} {m : ℕ} (hm : 0 < m) (w : Fin m → A) :
    minPeriod hm w ∣ m := by
  rw [Nat.dvd_iff_mod_eq_zero]
  by_contra hne
  have hpos : 0 < m % minPeriod hm w := Nat.pos_of_ne_zero hne
  have hper : isPeriod hm w (m % minPeriod hm w) := isPeriod_mod hm w (minPeriod_isPeriod hm w)
  have hle := minPeriod_le hm w hpos hper
  have hlt := Nat.mod_lt m (minPeriod_pos hm w)
  omega

private lemma isPeriod_mod_eq {A : Type*} {m d : ℕ} (hm : 0 < m) (hd : 0 < d) (hdvd : d ∣ m)
    (w : Fin m → A) (hper : isPeriod hm w d) (i : Fin m) :
    w ⟨i.val % d, lt_of_lt_of_le (Nat.mod_lt _ hd) (Nat.le_of_dvd hm hdvd)⟩ = w i := by
  have hq := isPeriod_mul hm w hper (i.val / d)
  have h := hq ⟨i.val % d, lt_of_lt_of_le (Nat.mod_lt _ hd) (Nat.le_of_dvd hm hdvd)⟩
  have heq : (i.val % d + i.val / d * d) % m = i.val := by
    have hdiv : i.val % d + i.val / d * d = i.val := by
      rw [add_comm, mul_comm]; exact Nat.div_add_mod i.val d
    rw [hdiv, Nat.mod_eq_of_lt i.isLt]
  have hfin : (⟨(i.val % d + i.val / d * d) % m, Nat.mod_lt _ hm⟩ : Fin m) = i := Fin.ext heq
  rw [hfin] at h
  exact h.symm

private lemma card_minPeriod_eq (k m d : ℕ) (hm : 0 < m) (hd : 0 < d) (hdvd : d ∣ m) :
    (Finset.univ.filter fun w : Fin m → Fin k × Fin k => minPeriod hm w = d).card =
      primitiveWords k (d - 1) := by
  cases d with
  | zero => omega
  | succ d' =>
  simp only [Nat.add_sub_cancel]
  unfold primitiveWords
  refine Finset.card_bij
    (fun (w : Fin m → Fin k × Fin k) _ => fun i : Fin (d' + 1) =>
      w ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_dvd hm hdvd)⟩)
    ?_ ?_ ?_
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    intro s hs0
    by_contra hall
    push Not at hall
    have hspos : 0 < s.val := by
      rcases Nat.eq_zero_or_pos s.val with h0 | hp
      · exfalso; exact hs0 (Fin.ext h0)
      · exact hp
    have hper_d : isPeriod hm w (d' + 1) := by rw [← hw]; exact minPeriod_isPeriod hm w
    have hper_s : isPeriod hm w s.val := by
      intro i
      let r : Fin (d' + 1) := ⟨i.val % (d' + 1), Nat.mod_lt _ (Nat.succ_pos d')⟩
      have h1 := isPeriod_mod_eq hm (Nat.succ_pos d') hdvd w hper_d i
      have h2 := isPeriod_mod_eq hm (Nat.succ_pos d') hdvd w hper_d
        ⟨(i.val + s.val) % m, Nat.mod_lt _ hm⟩
      have hmod : ((i.val + s.val) % m) % (d' + 1) = (i.val % (d' + 1) + s.val) % (d' + 1) := by
        rw [Nat.mod_mod_of_dvd _ hdvd, ← Nat.mod_add_mod]
      have hrs : (r + s).val = (i.val % (d' + 1) + s.val) % (d' + 1) := rfl
      have h3 := hall r
      have hfin : (⟨((i.val + s.val) % m) % (d' + 1),
          lt_of_lt_of_le (Nat.mod_lt _ (Nat.succ_pos d')) (Nat.le_of_dvd hm hdvd)⟩ : Fin m) =
          ⟨(r + s).val, lt_of_lt_of_le (r + s).isLt (Nat.le_of_dvd hm hdvd)⟩ := by
        exact Fin.ext (hmod.trans hrs.symm)
      rw [← h2, hfin, h3, h1]
    have hle := minPeriod_le hm w hspos hper_s
    have hlt := s.isLt
    omega
  · intro w1 hw1 w2 hw2 heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw1 hw2
    have hp1 : isPeriod hm w1 (d' + 1) := by rw [← hw1]; exact minPeriod_isPeriod hm w1
    have hp2 : isPeriod hm w2 (d' + 1) := by rw [← hw2]; exact minPeriod_isPeriod hm w2
    funext i
    have h1 := isPeriod_mod_eq hm (Nat.succ_pos d') hdvd w1 hp1 i
    have h2 := isPeriod_mod_eq hm (Nat.succ_pos d') hdvd w2 hp2 i
    have h3 := congrFun heq ⟨i.val % (d' + 1), Nat.mod_lt _ (Nat.succ_pos d')⟩
    rw [← h1, ← h2]
    exact h3
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    let w : Fin m → Fin k × Fin k := fun i => u ⟨i.val % (d' + 1), Nat.mod_lt _ (Nat.succ_pos d')⟩
    refine ⟨w, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hper_d : isPeriod hm w (d' + 1) := by
        intro i
        dsimp only [w]
        congr 1
        refine Fin.ext ?_
        dsimp only
        rw [Nat.mod_mod_of_dvd _ hdvd, Nat.add_mod_right]
      have hle : minPeriod hm w ≤ d' + 1 := minPeriod_le hm w (Nat.succ_pos d') hper_d
      by_contra hne
      have hlt : minPeriod hm w < d' + 1 := lt_of_le_of_ne hle hne
      let s : Fin (d' + 1) := ⟨minPeriod hm w, hlt⟩
      have hs0 : s ≠ 0 := by
        intro hs
        have hv : minPeriod hm w = 0 := congrArg Fin.val hs
        have hp := minPeriod_pos hm w
        omega
      obtain ⟨i, hi⟩ := hu s hs0
      have hper := minPeriod_isPeriod hm w
        ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_dvd hm hdvd)⟩
      dsimp only [w] at hper
      have h1 : (i.val + minPeriod hm w) % m % (d' + 1) = (i + s).val := by
        rw [Nat.mod_mod_of_dvd _ hdvd]; rfl
      have h2 : i.val % (d' + 1) = i.val := Nat.mod_eq_of_lt i.isLt
      have hf1 : (⟨(i.val + minPeriod hm w) % m % (d' + 1), Nat.mod_lt _ (Nat.succ_pos d')⟩ : Fin (d' + 1)) = i + s :=
        Fin.ext h1
      have hf2 : (⟨i.val % (d' + 1), Nat.mod_lt _ (Nat.succ_pos d')⟩ : Fin (d' + 1)) = i :=
        Fin.ext h2
      rw [hf1, hf2] at hper
      exact hi hper
    · funext i
      dsimp only [w]
      congr 1
      exact Fin.ext (Nat.mod_eq_of_lt i.isLt)

private lemma sum_divisors_primitiveWords (k m : ℕ) (hm : 0 < m) :
    ∑ d ∈ m.divisors, primitiveWords k (d - 1) = (k * k) ^ m := by
  have hcard :
      (Finset.univ : Finset (Fin m → Fin k × Fin k)).card = (k * k) ^ m := by
    simp [Fintype.card_prod, Fintype.card_fin]
  rw [← hcard]
  have hpart :
      (Finset.univ : Finset (Fin m → Fin k × Fin k)).card =
      ∑ d ∈ m.divisors, (Finset.univ.filter fun w : Fin m → Fin k × Fin k => minPeriod hm w = d).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext w
      simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff]
      exact ⟨minPeriod hm w, Nat.mem_divisors.mpr ⟨minPeriod_dvd hm w, Nat.ne_of_gt hm⟩, rfl⟩
    · intro d1 _ d2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw1 hw2
      exact hne (hw1.symm.trans hw2)
  rw [hpart]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdvd : d ∣ m := (Nat.mem_divisors.mp hd).1
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd hm
  exact (card_minPeriod_eq k m d hm hdpos hdvd).symm

-- ============================================================================
-- Step 2: Exact divisibility ((j + 1) * k) ∣ primitiveWords k j
-- ============================================================================

private lemma length_dvd_primitiveWords (k j : ℕ) :
    (j + 1) ∣ primitiveWords k j := by
  classical
  let W := Fin (j + 1) → Fin k × Fin k
  let S : Finset W := Finset.univ.filter fun w : W =>
    ∀ s : Fin (j + 1), s ≠ 0 → ∃ i : Fin (j + 1), w (i + s) ≠ w i
  let rot (s : Fin (j + 1)) (w : W) : W := fun i => w (i + s)
  let orb (w : W) : Finset W := Finset.univ.image (fun s => rot s w)
  have hrot_mem : ∀ w ∈ S, ∀ s : Fin (j + 1), rot s w ∈ S := by
    intro w hw s
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    intro t ht
    obtain ⟨i, hi⟩ := hw t ht
    refine ⟨i - s, ?_⟩
    dsimp only [rot]
    have h1 : i - s + t + s = i + t := by abel
    have h2 : i - s + s = i := by abel
    rw [h1, h2]
    exact hi
  have horb_card : ∀ w ∈ S, (orb w).card = j + 1 := by
    intro w hw
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    dsimp only [orb]
    rw [Finset.card_image_of_injective]
    · simp
    · intro s1 s2 heq
      by_contra hne
      have hdiff : s1 - s2 ≠ 0 := sub_ne_zero.mpr hne
      obtain ⟨i, hi⟩ := hw (s1 - s2) hdiff
      have hfun := congrFun heq (i - s2)
      dsimp only [rot] at hfun
      have h1 : i - s2 + s1 = i + (s1 - s2) := by abel
      have h2 : i - s2 + s2 = i := by abel
      rw [h1, h2] at hfun
      exact hi hfun
  have horb_eq_or_disj : ∀ w1 w2 : W, orb w1 = orb w2 ∨ Disjoint (orb w1) (orb w2) := by
    intro w1 w2
    by_cases h : (orb w1 ∩ orb w2).Nonempty
    · left
      obtain ⟨u, hu⟩ := h
      rw [Finset.mem_inter] at hu
      obtain ⟨s1, _, rfl⟩ := Finset.mem_image.mp hu.1
      obtain ⟨s2, _, hs2⟩ := Finset.mem_image.mp hu.2
      ext v
      simp only [orb, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨t, rfl⟩
        refine ⟨t - s1 + s2, ?_⟩
        funext i
        have hfun := congrFun hs2 (i + (t - s1))
        dsimp only [rot] at hfun ⊢
        have h1 : i + (t - s1) + s2 = i + (t - s1 + s2) := by abel
        have h2 : i + (t - s1) + s1 = i + t := by abel
        rw [h1, h2] at hfun
        exact hfun
      · rintro ⟨t, rfl⟩
        refine ⟨t - s2 + s1, ?_⟩
        funext i
        have hfun := congrFun hs2 (i + (t - s2))
        dsimp only [rot] at hfun ⊢
        have h1 : i + (t - s2) + s2 = i + t := by abel
        have h2 : i + (t - s2) + s1 = i + (t - s2 + s1) := by abel
        rw [h1, h2] at hfun
        exact hfun.symm
    · right
      rw [Finset.disjoint_iff_inter_eq_empty]
      exact Finset.not_nonempty_iff_eq_empty.mp h
  have hS_eq : S = (S.image orb).biUnion id := by
    ext w
    simp only [Finset.mem_biUnion, Finset.mem_image, id_eq]
    constructor
    · intro hw
      refine ⟨orb w, ⟨w, hw, rfl⟩, ?_⟩
      simp only [orb, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨0, by funext i; simp [rot]⟩
    · rintro ⟨O, ⟨u, hu, rfl⟩, hwu⟩
      obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hwu
      exact hrot_mem u hu s
  have hS_card : S.card = (S.image orb).card * (j + 1) := by
    conv_lhs => rw [hS_eq]
    rw [Finset.card_biUnion]
    · have hconst : ∀ O ∈ S.image orb, (id O).card = j + 1 := by
        intro O hO
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hO
        exact horb_card w hw
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
    · intro O1 hO1 O2 hO2 hne
      obtain ⟨w1, _, rfl⟩ := Finset.mem_image.mp hO1
      obtain ⟨w2, _, rfl⟩ := Finset.mem_image.mp hO2
      exact (horb_eq_or_disj w1 w2).resolve_left hne
  change (j + 1) ∣ S.card
  exact ⟨(S.image orb).card, by rw [hS_card, mul_comm]⟩

private lemma prime_pow_dvd_primitiveWords (k p : ℕ) (hk : 0 < k) (hp : p.Prime) (hpk : p ∣ k) :
    ∀ m : ℕ, 0 < m → p ^ (m.factorization p + k.factorization p) ∣ primitiveWords k (m - 1) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    by_cases hpm : p ∣ m
    · let m' := m / p
      have hm_eq : m = p * m' := (Nat.mul_div_cancel' hpm).symm
      have hm'pos : 0 < m' := by
        rcases Nat.eq_zero_or_pos m' with h0 | hpos
        · rw [h0, mul_zero] at hm_eq; omega
        · exact hpos
      have hm'lt : m' < m := by
        have hp2 : 2 ≤ p := hp.two_le
        nlinarith
      have hsub : m'.divisors ⊆ m.divisors :=
        Nat.divisors_subset_of_dvd (Nat.ne_of_gt hm) ⟨p, by rw [hm_eq, mul_comm]⟩
      have hsum_m := sum_divisors_primitiveWords k m hm
      have hsum_m' := sum_divisors_primitiveWords k m' hm'pos
      have hsplit :
          (∑ d ∈ m'.divisors, primitiveWords k (d - 1)) +
          (∑ d ∈ m.divisors \ m'.divisors, primitiveWords k (d - 1)) = (k * k) ^ m := by
        rw [add_comm, Finset.sum_sdiff hsub, hsum_m]
      rw [hsum_m'] at hsplit
      have hm_mem : m ∈ m.divisors \ m'.divisors := by
        rw [Finset.mem_sdiff, Nat.mem_divisors, Nat.mem_divisors]
        refine ⟨⟨dvd_refl m, Nat.ne_of_gt hm⟩, ?_⟩
        intro ⟨hdvd, _⟩
        have := Nat.le_of_dvd hm'pos hdvd
        omega
      rw [← Finset.add_sum_erase _ _ hm_mem] at hsplit
      -- Let E = m.factorization p + k.factorization p
      let a := m.factorization p
      let b := k.factorization p
      have ha1 : 1 ≤ a := by
        have := hp.dvd_iff_one_le_factorization (Nat.ne_of_gt hm)
        exact this.mp hpm
      have hb1 : 1 ≤ b := by
        have := hp.dvd_iff_one_le_factorization (Nat.ne_of_gt hk)
        exact this.mp hpk
      have hdvd_pow_m' : p ^ (a + b) ∣ (k * k) ^ m' := by
        have hpkb : p ^ b ∣ k := Nat.ordProj_dvd k p
        have hkk : p ^ (2 * b) ∣ k * k := by
          rw [two_mul, pow_add]; exact mul_dvd_mul hpkb hpkb
        have hkk_m' : p ^ (2 * b * m') ∣ (k * k) ^ m' := by
          rw [pow_mul]; exact pow_dvd_pow_of_dvd hkk m'
        have hexp : a + b ≤ 2 * b * m' := by
          have hpa : p ^ a ∣ m := Nat.ordProj_dvd m p
          have hpa1 : p ^ (a - 1) ∣ m' := by
            have h1 : p * p ^ (a - 1) = p ^ a := by
              rw [← pow_succ', show a - 1 + 1 = a by omega]
            rw [hm_eq, ← h1] at hpa
            exact (mul_dvd_mul_iff_left hp.ne_zero).mp hpa
          have hle1 : p ^ (a - 1) ≤ m' := Nat.le_of_dvd hm'pos hpa1
          have hle2 : 2 ^ (a - 1) ≤ p ^ (a - 1) := Nat.pow_le_pow_left hp.two_le (a - 1)
          have h2a : a + 1 ≤ 2 ^ a := by
            have := Nat.lt_two_pow_self (n := a)
            omega
          have h2a' : 2 ^ a = 2 * 2 ^ (a - 1) := by
            rw [← pow_succ', show a - 1 + 1 = a by omega]
          have h2m' : a + 1 ≤ 2 * m' := by omega
          nlinarith
        exact dvd_trans (Nat.pow_dvd_pow p hexp) hkk_m'
      have hdvd_pow_m : p ^ (a + b) ∣ (k * k) ^ m :=
        dvd_trans hdvd_pow_m' (Nat.pow_dvd_pow (k * k) (le_of_lt hm'lt))
      have hdvd_rest : p ^ (a + b) ∣
          ∑ d ∈ (m.divisors \ m'.divisors).erase m, primitiveWords k (d - 1) := by
        refine Finset.dvd_sum fun d hd => ?_
        have hd_ne : d ≠ m := (Finset.mem_erase.mp hd).1
        have hd_sdiff := (Finset.mem_erase.mp hd).2
        have hd_m := (Finset.mem_sdiff.mp hd_sdiff).1
        have hd_not_m' := (Finset.mem_sdiff.mp hd_sdiff).2
        have hdvd_m : d ∣ m := (Nat.mem_divisors.mp hd_m).1
        have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd_m hm
        have hdlt : d < m := lt_of_le_of_ne (Nat.le_of_dvd hm hdvd_m) hd_ne
        have hdfac : d.factorization p = a := by
          have hle : d.factorization p ≤ a :=
            (Nat.factorization_le_iff_dvd (Nat.ne_of_gt hdpos) (Nat.ne_of_gt hm)).mpr hdvd_m p
          by_contra hne
          have hlt_fac : d.factorization p < a := lt_of_le_of_ne hle hne
          have hdvd_m' : d ∣ m' := by
            rw [← Nat.factorization_le_iff_dvd (Nat.ne_of_gt hdpos) (Nat.ne_of_gt hm'pos)]
            intro q
            have hmf : m.factorization q = p.factorization q + m'.factorization q := by
              rw [hm_eq, Nat.factorization_mul hp.ne_zero (Nat.ne_of_gt hm'pos)]
              rfl
            have hdm : d.factorization q ≤ m.factorization q :=
              (Nat.factorization_le_iff_dvd (Nat.ne_of_gt hdpos) (Nat.ne_of_gt hm)).mpr hdvd_m q
            by_cases hqp : q = p
            · subst hqp
              rw [hp.factorization_self] at hmf
              change d.factorization q ≤ m'.factorization q
              dsimp only [a] at hlt_fac
              omega
            · have hpq : p.factorization q = 0 := by
                rw [hp.factorization, Finsupp.single_eq_of_ne hqp]
              rw [hpq, zero_add] at hmf
              omega
          exact hd_not_m' (Nat.mem_divisors.mpr ⟨hdvd_m', Nat.ne_of_gt hm'pos⟩)
        have hih := ih d hdlt hdpos
        rwa [hdfac] at hih
      have hsum_eq :
          ((k * k) ^ m' + ∑ d ∈ (m.divisors \ m'.divisors).erase m, primitiveWords k (d - 1)) +
            primitiveWords k (m - 1) = (k * k) ^ m := by linarith
      exact (Nat.dvd_add_right (dvd_add hdvd_pow_m' hdvd_rest)).mp (hsum_eq.symm ▸ hdvd_pow_m)
    · have ha0 : m.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hpm
      rw [ha0, zero_add]
      have hsum_m := sum_divisors_primitiveWords k m hm
      have hm_mem : m ∈ m.divisors := Nat.mem_divisors.mpr ⟨dvd_refl m, Nat.ne_of_gt hm⟩
      rw [← Finset.add_sum_erase _ _ hm_mem] at hsum_m
      have hpkb : p ^ (k.factorization p) ∣ k := Nat.ordProj_dvd k p
      have hdvd_rhs : p ^ (k.factorization p) ∣ (k * k) ^ m := by
        have h1 : k ∣ k * k := dvd_mul_right k k
        have h2 : k * k ∣ (k * k) ^ m := dvd_pow_self (k * k) (Nat.ne_of_gt hm)
        exact dvd_trans hpkb (dvd_trans h1 h2)
      have hdvd_rest : p ^ (k.factorization p) ∣
          ∑ d ∈ m.divisors.erase m, primitiveWords k (d - 1) := by
        refine Finset.dvd_sum fun d hd => ?_
        have hd_ne : d ≠ m := (Finset.mem_erase.mp hd).1
        have hdvd_m : d ∣ m := (Nat.mem_divisors.mp (Finset.mem_erase.mp hd).2).1
        have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd_m hm
        have hdlt : d < m := lt_of_le_of_ne (Nat.le_of_dvd hm hdvd_m) hd_ne
        have hih := ih d hdlt hdpos
        exact dvd_trans (Nat.pow_dvd_pow p (Nat.le_add_left _ _)) hih
      exact (Nat.dvd_add_left hdvd_rest).mp (hsum_m.symm ▸ hdvd_rhs)

private lemma mul_dvd_primitiveWords (k j : ℕ) (hk : 0 < k) :
    ((j + 1) * k) ∣ primitiveWords k j := by
  by_cases h0 : primitiveWords k j = 0
  · rw [h0]; exact dvd_zero _
  · have hmk : (j + 1) * k ≠ 0 := Nat.mul_ne_zero (Nat.succ_ne_zero j) (Nat.ne_of_gt hk)
    rw [← Nat.factorization_le_iff_dvd hmk h0]
    intro p
    by_cases hp : p.Prime
    · rw [Nat.factorization_mul (Nat.succ_ne_zero j) (Nat.ne_of_gt hk)]
      change (j + 1).factorization p + k.factorization p ≤ (primitiveWords k j).factorization p
      by_cases hpk : p ∣ k
      · have hdvd := prime_pow_dvd_primitiveWords k p hk hp hpk (j + 1) (Nat.succ_pos j)
        rw [Nat.add_sub_cancel] at hdvd
        exact (hp.pow_dvd_iff_le_factorization h0).mp hdvd
      · have hkf : k.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hpk
        rw [hkf, add_zero]
        have hlen := length_dvd_primitiveWords k j
        exact (Nat.factorization_le_iff_dvd (Nat.succ_ne_zero j) h0).mpr hlen p
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
      exact Nat.zero_le _

private lemma colors_mul_eq (k j : ℕ) (hk : 0 < k) :
    colors k j * (j + 1) * k = primitiveWords k j := by
  unfold colors
  rw [mul_assoc]
  exact Nat.div_mul_cancel (mul_dvd_primitiveWords k j hk)

-- ============================================================================
-- Step 3: Finite Euler product polynomial F_N in ℚ[X] and ColoredPartition count
-- ============================================================================

private noncomputable def geomPoly (N m : ℕ) : ℚ[X] :=
  ∑ r ∈ Finset.range (N + 1), (X : ℚ[X]) ^ (m * r)

private noncomputable def eulerPoly (k N : ℕ) : ℚ[X] :=
  ∏ j ∈ Finset.range N, (geomPoly N (j + 1)) ^ (colors k j)

private lemma eulerPoly_coeff_eq_card (k N n : ℕ) (hn : n ≤ N) :
    (eulerPoly k N).coeff n = (Nat.card (ColoredPartition k n) : ℚ) := by
  classical
  -- Rewrite eulerPoly k N as a product over (j : Fin N) × (c : Fin (colors k j.val))
  have hprod1 : eulerPoly k N =
      ∏ j : Fin N, ∏ _c : Fin (colors k j.val), ∑ r : Fin (N + 1), (X : ℚ[X]) ^ ((j.val + 1) * r.val) := by
    unfold eulerPoly geomPoly
    rw [← Fin.prod_univ_eq_prod_range]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    rw [← Fin.sum_univ_eq_sum_range]
  -- Expand nested Fintype.prod_sum!
  have hprod2 : eulerPoly k N =
      ∑ a : (j : Fin N) → Fin (colors k j.val) → Fin (N + 1),
        (X : ℚ[X]) ^ (∑ j : Fin N, (j.val + 1) * ∑ c : Fin (colors k j.val), (a j c).val) := by
    rw [hprod1]
    have hinner : ∀ j : Fin N,
        (∏ _c : Fin (colors k j.val), ∑ r : Fin (N + 1), (X : ℚ[X]) ^ ((j.val + 1) * r.val)) =
        ∑ f : Fin (colors k j.val) → Fin (N + 1),
          (X : ℚ[X]) ^ ((j.val + 1) * ∑ c : Fin (colors k j.val), (f c).val) := by
      intro j
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [Finset.prod_pow_eq_pow_sum, Finset.mul_sum]
    simp_rw [hinner]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.prod_pow_eq_pow_sum]
  rw [hprod2, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_X_pow]
  have hsum_card :
      (∑ a : (j : Fin N) → Fin (colors k j.val) → Fin (N + 1),
        if n = ∑ j : Fin N, (j.val + 1) * ∑ c : Fin (colors k j.val), (a j c).val then (1 : ℚ) else 0) =
      ((Finset.univ.filter fun a : (j : Fin N) → Fin (colors k j.val) → Fin (N + 1) =>
        ∑ j : Fin N, (j.val + 1) * ∑ c : Fin (colors k j.val), (a j c).val = n).card : ℚ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h : ∑ j : Fin N, (j.val + 1) * ∑ c : Fin (colors k j.val), (a j c).val = n
    · rw [if_pos h.symm, if_pos h, Nat.cast_one]
    · rw [if_neg (fun h' => h h'.symm), if_neg h, Nat.cast_zero]
  rw [hsum_card]
  congr 1
  -- Show the filtered finset has cardinality equal to Nat.card (ColoredPartition k n)
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  refine Nat.card_congr ?_
  -- Build an explicit Equiv between the subtype over Fin N and ColoredPartition k n!
  refine
    { toFun := fun ⟨a, ha⟩ =>
        ⟨fun j c => ⟨(a ⟨j.val, lt_of_lt_of_le j.isLt hn⟩ c).val, ?_⟩, ?_⟩
      invFun := fun ⟨b, hb⟩ =>
        ⟨fun j c => if hj : j.val < n then ⟨(b ⟨j.val, hj⟩ c).val, by omega⟩ else ⟨0, Nat.succ_pos N⟩, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · -- bound (a j c).val < n + 1
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    have h1 : (a ⟨j.val, lt_of_lt_of_le j.isLt hn⟩ c).val ≤
        ∑ c' : Fin (colors k j.val), (a ⟨j.val, lt_of_lt_of_le j.isLt hn⟩ c').val :=
      Finset.single_le_sum (f := fun c' : Fin (colors k j.val) => (a ⟨j.val, lt_of_lt_of_le j.isLt hn⟩ c').val)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)
    have h2 : ∑ c' : Fin (colors k j.val), (a ⟨j.val, lt_of_lt_of_le j.isLt hn⟩ c').val ≤
        (j.val + 1) * ∑ c' : Fin (colors k j.val), (a ⟨j.val, lt_of_lt_of_le j.isLt hn⟩ c').val :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    have h3 : (j.val + 1) * ∑ c' : Fin (colors k j.val), (a ⟨j.val, lt_of_lt_of_le j.isLt hn⟩ c').val ≤
        ∑ j' : Fin N, (j'.val + 1) * ∑ c' : Fin (colors k j'.val), (a j' c').val :=
      Finset.single_le_sum (f := fun j' : Fin N => (j'.val + 1) * ∑ c' : Fin (colors k j'.val), (a j' c').val)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨j.val, lt_of_lt_of_le j.isLt hn⟩ : Fin N))
    omega
  · -- sum equals n
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    refine Eq.trans ?_ ha
    have hhigh : ∀ j : Fin N, ¬ (j.val < n) →
        (j.val + 1) * ∑ c : Fin (colors k j.val), (a j c).val = 0 := by
      intro j hj
      have hle : (j.val + 1) * ∑ c : Fin (colors k j.val), (a j c).val ≤ n := by
        rw [← ha]
        exact Finset.single_le_sum (f := fun j' : Fin N => (j'.val + 1) * ∑ c' : Fin (colors k j'.val), (a j' c').val)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      rcases Nat.eq_zero_or_pos (∑ c : Fin (colors k j.val), (a j c).val) with h0 | hpos
      · rw [h0, mul_zero]
      · nlinarith
    refine Eq.trans ?_ (Finset.sum_subset
      (Finset.subset_univ (Finset.univ.filter fun j : Fin N => j.val < n)) ?_)
    · refine Finset.sum_bij (fun (j : Fin n) _ => (⟨j.val, lt_of_lt_of_le j.isLt hn⟩ : Fin N)) ?_ ?_ ?_ ?_
      · intro j _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩
      · intro j1 _ j2 _ h; exact Fin.ext (congrArg (Fin.val (n := N)) h)
      · intro j hj
        have hjn : j.val < n := (Finset.mem_filter.mp hj).2
        exact ⟨⟨j.val, hjn⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · intro j _; rfl
    · intro j _ hj
      rw [Finset.mem_filter] at hj
      exact hhigh j (fun hlt => hj ⟨Finset.mem_univ _, hlt⟩)
  · -- invFun mem filter
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine Eq.trans ?_ hb
    have hzero : ∀ j : Fin N, ¬ (j.val < n) →
        (j.val + 1) * ∑ c : Fin (colors k j.val),
          (if hj : j.val < n then (⟨(b ⟨j.val, hj⟩ c).val, by omega⟩ : Fin (N + 1)) else ⟨0, Nat.succ_pos N⟩).val = 0 := by
      intro j hj
      simp [hj]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun j : Fin N => j.val < n))]
    · symm
      refine Finset.sum_bij (fun (j : Fin n) _ => (⟨j.val, lt_of_lt_of_le j.isLt hn⟩ : Fin N)) ?_ ?_ ?_ ?_
      · intro j _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩
      · intro j1 _ j2 _ h; exact Fin.ext (congrArg (Fin.val (n := N)) h)
      · intro j hj
        have hjn : j.val < n := (Finset.mem_filter.mp hj).2
        exact ⟨⟨j.val, hjn⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · intro j _
        congr 1
        refine Finset.sum_congr rfl fun c _ => ?_
        simp [j.isLt]
    · intro j _ hj
      rw [Finset.mem_filter] at hj
      exact hzero j (fun hlt => hj ⟨Finset.mem_univ _, hlt⟩)
  · intro ⟨a, ha⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    apply Subtype.ext
    funext j c
    by_cases hj : j.val < n
    · simp only [dif_pos hj]
    · simp only [dif_neg hj]
      have hle : (j.val + 1) * ∑ c' : Fin (colors k j.val), (a j c').val ≤ n := by
        rw [← ha]
        exact Finset.single_le_sum (f := fun j' : Fin N => (j'.val + 1) * ∑ c' : Fin (colors k j'.val), (a j' c').val)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      have hsum0 : ∑ c' : Fin (colors k j.val), (a j c').val = 0 := by
        rcases Nat.eq_zero_or_pos (∑ c' : Fin (colors k j.val), (a j c').val) with h0 | hpos
        · exact h0
        · nlinarith
      have hc0 : (a j c).val = 0 := by
        have := Finset.single_le_sum (f := fun c' : Fin (colors k j.val) => (a j c').val)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)
        omega
      exact Fin.ext hc0.symm
  · intro ⟨b, hb⟩
    apply Subtype.ext
    funext j c
    simp only [dif_pos j.isLt]

-- ============================================================================
-- Step 4: Mod-X^N logarithmic derivative identity in ℚ[X]
-- ============================================================================

private def PolyEqMod (N : ℕ) (p q : ℚ[X]) : Prop :=
  ∀ i < N, p.coeff i = q.coeff i

private lemma PolyEqMod.refl (N : ℕ) (p : ℚ[X]) : PolyEqMod N p p := fun _ _ => rfl

private lemma PolyEqMod.symm {N : ℕ} {p q : ℚ[X]} (h : PolyEqMod N p q) : PolyEqMod N q p :=
  fun i hi => (h i hi).symm

private lemma PolyEqMod.trans {N : ℕ} {p q r : ℚ[X]}
    (h1 : PolyEqMod N p q) (h2 : PolyEqMod N q r) : PolyEqMod N p r :=
  fun i hi => (h1 i hi).trans (h2 i hi)

private lemma PolyEqMod.mono {M N : ℕ} (hMN : M ≤ N) {p q : ℚ[X]} (h : PolyEqMod N p q) :
    PolyEqMod M p q := fun i hi => h i (lt_of_lt_of_le hi hMN)

private lemma PolyEqMod.add {N : ℕ} {p1 q1 p2 q2 : ℚ[X]}
    (h1 : PolyEqMod N p1 q1) (h2 : PolyEqMod N p2 q2) : PolyEqMod N (p1 + p2) (q1 + q2) := by
  intro i hi
  rw [Polynomial.coeff_add, Polynomial.coeff_add, h1 i hi, h2 i hi]

private lemma PolyEqMod.mul {N : ℕ} {p1 q1 p2 q2 : ℚ[X]}
    (h1 : PolyEqMod N p1 q1) (h2 : PolyEqMod N p2 q2) : PolyEqMod N (p1 * p2) (q1 * q2) := by
  intro i hi
  rw [Polynomial.coeff_mul, Polynomial.coeff_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hxsum : x.1 + x.2 = i := by simpa using hx
  rw [h1 x.1 (by omega), h2 x.2 (by omega)]

private lemma PolyEqMod.deriv {N : ℕ} {p q : ℚ[X]} (h : PolyEqMod (N + 1) p q) :
    PolyEqMod N (derivative p) (derivative q) := by
  intro i hi
  rw [Polynomial.coeff_derivative, Polynomial.coeff_derivative, h (i + 1) (by omega)]

private lemma one_sub_X_pow_mul_geomPoly (N m : ℕ) (hm : 0 < m) :
    PolyEqMod (N + 1) ((1 - (X : ℚ[X]) ^ m) * geomPoly N m) 1 := by
  have htele : (1 - (X : ℚ[X]) ^ m) * geomPoly N m = 1 - (X : ℚ[X]) ^ (m * (N + 1)) := by
    unfold geomPoly
    have h : ∀ K : ℕ, (1 - (X : ℚ[X]) ^ m) * ∑ r ∈ Finset.range K, (X : ℚ[X]) ^ (m * r) =
        1 - (X : ℚ[X]) ^ (m * K) := by
      intro K
      induction K with
      | zero => simp
      | succ K ih =>
        rw [Finset.sum_range_succ, mul_add, ih, Nat.mul_succ, pow_add]
        ring
    exact h (N + 1)
  intro i hi
  rw [htele, Polynomial.coeff_sub, Polynomial.coeff_X_pow]
  have hne : i ≠ m * (N + 1) := by nlinarith
  rw [if_neg hne, sub_zero]

private lemma deriv_geomPoly (N m : ℕ) (hm : 0 < m) :
    PolyEqMod N (derivative (geomPoly N m))
      (geomPoly N m * (C (m : ℚ) * X ^ (m - 1) * geomPoly N m)) := by
  have h1 := (one_sub_X_pow_mul_geomPoly N m hm).deriv
  have hder : derivative ((1 - (X : ℚ[X]) ^ m) * geomPoly N m) =
      (1 - X ^ m) * derivative (geomPoly N m) - C (m : ℚ) * X ^ (m - 1) * geomPoly N m := by
    rw [derivative_mul, derivative_sub, derivative_one, derivative_X_pow]
    ring
  rw [hder, derivative_one] at h1
  -- h1 says: (1 - X^m) * G' - C m * X^(m-1) * G ≡ 0 (mod X^N)
  -- So (1 - X^m) * G' ≡ C m * X^(m-1) * G (mod X^N)
  have h2 : PolyEqMod N ((1 - (X : ℚ[X]) ^ m) * derivative (geomPoly N m))
      (C (m : ℚ) * X ^ (m - 1) * geomPoly N m) := by
    intro i hi
    have hi' := h1 i hi
    rw [Polynomial.coeff_sub, Polynomial.coeff_zero] at hi'
    exact sub_eq_zero.mp hi'
  -- Multiply both sides by geomPoly N m!
  have h3 := (PolyEqMod.refl N (geomPoly N m)).mul h2
  have hunit := (one_sub_X_pow_mul_geomPoly N m hm).mono (Nat.le_succ N)
  have hleft : PolyEqMod N (geomPoly N m * ((1 - (X : ℚ[X]) ^ m) * derivative (geomPoly N m)))
      (derivative (geomPoly N m)) := by
    have hrw : geomPoly N m * ((1 - (X : ℚ[X]) ^ m) * derivative (geomPoly N m)) =
        ((1 - X ^ m) * geomPoly N m) * derivative (geomPoly N m) := by ring
    rw [hrw]
    simpa [one_mul] using hunit.mul (PolyEqMod.refl N (derivative (geomPoly N m)))
  exact hleft.symm.trans h3

private lemma deriv_pow_mod {N : ℕ} {p L : ℚ[X]} (h : PolyEqMod N (derivative p) (p * L)) (c : ℕ) :
    PolyEqMod N (derivative (p ^ c)) (p ^ c * (C (c : ℚ) * L)) := by
  induction c with
  | zero => simp [PolyEqMod]
  | succ c ih =>
    rw [pow_succ, derivative_mul]
    have h1 := ih.mul (PolyEqMod.refl N p)
    have h2 := (PolyEqMod.refl N (p ^ c)).mul h
    have hsum := h1.add h2
    refine hsum.trans ?_
    have heq : p ^ c * (C (c : ℚ) * L) * p + p ^ c * (p * L) =
        p ^ c * p * (C ((c + 1 : ℕ) : ℚ) * L) := by
      push_cast
      rw [map_add, map_one]
      ring
    rw [heq]
    exact PolyEqMod.refl N _

private lemma deriv_prod_mod {ι : Type*} {N : ℕ} (s : Finset ι) (p L : ι → ℚ[X])
    (h : ∀ x ∈ s, PolyEqMod N (derivative (p x)) (p x * L x)) :
    PolyEqMod N (derivative (∏ x ∈ s, p x)) ((∏ x ∈ s, p x) * ∑ x ∈ s, L x) := by
  classical
  induction s using Finset.induction with
  | empty => simp [PolyEqMod]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, derivative_mul]
    have ha' := h a (Finset.mem_insert_self a s)
    have ih' := ih (fun x hx => h x (Finset.mem_insert_of_mem hx))
    have hsum := (ha'.mul (PolyEqMod.refl N (∏ x ∈ s, p x))).add
      ((PolyEqMod.refl N (p a)).mul ih')
    refine hsum.trans ?_
    have heq : p a * L a * ∏ x ∈ s, p x + p a * ((∏ x ∈ s, p x) * ∑ x ∈ s, L x) =
        p a * (∏ x ∈ s, p x) * (L a + ∑ x ∈ s, L x) := by ring
    rw [heq]
    exact PolyEqMod.refl N _

private lemma logDeriv_eulerPoly (k N : ℕ) (hk : 0 < k) :
    PolyEqMod N (derivative (eulerPoly k N))
      (eulerPoly k N * (C (k : ℚ) * ∑ t ∈ Finset.range N, C ((k : ℚ) ^ 2) ^ t * X ^ t)) := by
  let L (j : ℕ) : ℚ[X] :=
    C (colors k j : ℚ) * (C ((j + 1 : ℕ) : ℚ) * X ^ j * geomPoly N (j + 1))
  have hprod : PolyEqMod N (derivative (eulerPoly k N))
      (eulerPoly k N * ∑ j ∈ Finset.range N, L j) := by
    unfold eulerPoly
    refine deriv_prod_mod (Finset.range N)
      (fun j => (geomPoly N (j + 1)) ^ (colors k j)) L ?_
    intro j _
    exact deriv_pow_mod (deriv_geomPoly N (j + 1) (Nat.succ_pos j)) (colors k j)
  refine hprod.trans ((PolyEqMod.refl N (eulerPoly k N)).mul ?_)
  intro t ht
  -- Compute coeff t of ∑ j ∈ range N, L j and show it equals k * (k^2)^t!
  rw [Polynomial.finsetSum_coeff]
  have hLcoeff : ∀ j ∈ Finset.range N,
      (L j).coeff t = if (j + 1) ∣ (t + 1) then (colors k j : ℚ) * ((j + 1 : ℕ) : ℚ) else 0 := by
    intro j _
    dsimp only [L, geomPoly]
    rw [← mul_assoc, ← mul_assoc, ← C_mul, mul_assoc, Polynomial.coeff_C_mul]
    rw [Finset.mul_sum, Polynomial.finsetSum_coeff]
    have hterm : ∀ r ∈ Finset.range (N + 1),
        ((X : ℚ[X]) ^ j * (X : ℚ[X]) ^ ((j + 1) * r)).coeff t =
        if j + (j + 1) * r = t then 1 else 0 := by
      intro r _
      rw [← pow_add, Polynomial.coeff_X_pow]
      by_cases h : j + (j + 1) * r = t
      · rw [if_pos h.symm, if_pos h]
      · rw [if_neg (fun h' => h h'.symm), if_neg h]
    rw [Finset.sum_congr rfl hterm]
    by_cases hdiv : (j + 1) ∣ (t + 1)
    · rw [if_pos hdiv]
      obtain ⟨q, hq⟩ := hdiv
      have hq1 : 1 ≤ q := by
        rcases Nat.eq_zero_or_pos q with rfl | hpos
        · simp at hq
        · exact hpos
      have hq_le : q ≤ t + 1 := by nlinarith
      have hqN : q - 1 < N + 1 := by omega
      rw [Finset.sum_eq_single (q - 1)]
      · rw [if_pos, mul_one]
        have : (j + 1) * (q - 1) + (j + 1) = (j + 1) * q := by
          rw [← Nat.mul_succ, show (q - 1).succ = q by omega]
        omega
      · intro r _ hr
        rw [if_neg]
        intro heq
        have : (j + 1) * (r + 1) = (j + 1) * q := by linarith
        have := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos j) this
        omega
      · intro h; exfalso; exact h (Finset.mem_range.mpr hqN)
    · rw [if_neg hdiv]
      have h0 : ∑ r ∈ Finset.range (N + 1), (if j + (j + 1) * r = t then (1 : ℚ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun r _ => ?_
        rw [if_neg]
        intro heq
        apply hdiv
        exact ⟨r + 1, by linarith⟩
      rw [h0, mul_zero]
  rw [Finset.sum_congr rfl hLcoeff]
  -- Reindex sum over j ∈ range N with (j + 1) ∣ (t + 1) to sum over d ∈ (t + 1).divisors!
  have hsum_div :
      (∑ j ∈ Finset.range N, if (j + 1) ∣ (t + 1) then (colors k j : ℚ) * ((j + 1 : ℕ) : ℚ) else 0) =
      ∑ d ∈ (t + 1).divisors, (colors k (d - 1) : ℚ) * (d : ℚ) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_filter] at hj
      exact Nat.mem_divisors.mpr ⟨hj.2, Nat.succ_ne_zero t⟩
    · intro a _ b _ h; omega
    · intro d hd
      have hdvd : d ∣ (t + 1) := (Nat.mem_divisors.mp hd).1
      have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd (Nat.succ_pos t)
      have hdle : d ≤ t + 1 := Nat.le_of_dvd (Nat.succ_pos t) hdvd
      refine ⟨d - 1, ?_, by omega⟩
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, by rwa [show d - 1 + 1 = d by omega]⟩
    · intro j _
      simp
  rw [hsum_div]
  have hk_ne : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)
  have hdiv_sum :
      (∑ d ∈ (t + 1).divisors, (colors k (d - 1) : ℚ) * (d : ℚ)) * (k : ℚ) =
      ((k * k) ^ (t + 1) : ℚ) := by
    rw [Finset.sum_mul]
    have hterm : ∀ d ∈ (t + 1).divisors,
        (colors k (d - 1) : ℚ) * (d : ℚ) * (k : ℚ) = (primitiveWords k (d - 1) : ℚ) := by
      intro d hd
      have hdpos : 0 < d := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 (Nat.succ_pos t)
      have hmul := colors_mul_eq k (d - 1) hk
      have hd1 : d - 1 + 1 = d := by omega
      rw [hd1] at hmul
      exact_mod_cast hmul
    rw [Finset.sum_congr rfl hterm]
    have hnat := sum_divisors_primitiveWords k (t + 1) (Nat.succ_pos t)
    exact_mod_cast hnat
  have hrhs :
      (C (k : ℚ) * ∑ r ∈ Finset.range N, C ((k : ℚ) ^ 2) ^ r * X ^ r).coeff t =
      (k : ℚ) * ((k : ℚ) ^ 2) ^ t := by
    rw [Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
    congr 1
    rw [Finset.sum_eq_single t]
    · rw [← map_pow, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_pos rfl, mul_one]
    · intro r _ hrt
      rw [← map_pow, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (Ne.symm hrt), mul_zero]
    · intro h; exfalso; exact h (Finset.mem_range.mpr ht)
  rw [hrhs]
  apply mul_right_cancel₀ hk_ne
  rw [hdiv_sum]
  ring

private lemma ode_eulerPoly (k N : ℕ) (hk : 0 < k) :
    PolyEqMod N ((1 - C ((k : ℚ) ^ 2) * X) * derivative (eulerPoly k N))
      (C (k : ℚ) * eulerPoly k N) := by
  have h1 := (PolyEqMod.refl N (1 - C ((k : ℚ) ^ 2) * X)).mul (logDeriv_eulerPoly k N hk)
  have hgeom : PolyEqMod N
      ((1 - C ((k : ℚ) ^ 2) * X) * ∑ t ∈ Finset.range N, C ((k : ℚ) ^ 2) ^ t * X ^ t) 1 := by
    have htele :
        (1 - C ((k : ℚ) ^ 2) * X) * ∑ t ∈ Finset.range N, C ((k : ℚ) ^ 2) ^ t * X ^ t =
        1 - (C ((k : ℚ) ^ 2) * X) ^ N := by
      have h : ∀ K : ℕ,
          (1 - C ((k : ℚ) ^ 2) * X) * ∑ t ∈ Finset.range K, C ((k : ℚ) ^ 2) ^ t * X ^ t =
          1 - (C ((k : ℚ) ^ 2) * X) ^ K := by
        intro K
        induction K with
        | zero => simp
        | succ K ih =>
          rw [Finset.sum_range_succ, mul_add, ih, mul_pow, pow_succ, pow_succ]
          ring
      exact h N
    intro i hi
    rw [htele, Polynomial.coeff_sub, mul_pow, ← map_pow, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, if_neg (by omega), mul_zero, sub_zero]
  refine h1.trans ?_
  have hrw :
      (1 - C ((k : ℚ) ^ 2) * X) *
        (eulerPoly k N * (C (k : ℚ) * ∑ t ∈ Finset.range N, C ((k : ℚ) ^ 2) ^ t * X ^ t)) =
      (C (k : ℚ) * eulerPoly k N) *
        ((1 - C ((k : ℚ) ^ 2) * X) * ∑ t ∈ Finset.range N, C ((k : ℚ) ^ 2) ^ t * X ^ t) := by
    ring
  rw [hrw]
  simpa [mul_one] using (PolyEqMod.refl N (C (k : ℚ) * eulerPoly k N)).mul hgeom

private lemma card_coloredPartition_zero (k : ℕ) : Nat.card (ColoredPartition k 0) = 1 := by
  have : Unique (ColoredPartition k 0) :=
    { default := ⟨fun j => Fin.elim0 j, by simp⟩
      uniq := fun ⟨a, _⟩ => by
        apply Subtype.ext
        funext j
        exact Fin.elim0 j }
  exact Nat.card_unique

private lemma card_coloredPartition_recurrence (k m : ℕ) (hk : 0 < k) :
    (m + 1) * Nat.card (ColoredPartition k (m + 1)) =
      k * (1 + k * m) * Nat.card (ColoredPartition k m) := by
  have hode := ode_eulerPoly k (m + 1) hk m (Nat.lt_succ_self m)
  rw [sub_mul, one_mul, Polynomial.coeff_sub, mul_assoc, Polynomial.coeff_C_mul,
    Polynomial.coeff_C_mul] at hode
  have hX : (X * derivative (eulerPoly k (m + 1))).coeff m =
      (m : ℚ) * (eulerPoly k (m + 1)).coeff m := by
    cases m with
    | zero => simp
    | succ m' =>
      rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative]
      push_cast
      ring
  rw [Polynomial.coeff_derivative, hX,
    eulerPoly_coeff_eq_card k (m + 1) (m + 1) le_rfl,
    eulerPoly_coeff_eq_card k (m + 1) m (Nat.le_succ m)] at hode
  have hq : ((m + 1 : ℕ) : ℚ) * (Nat.card (ColoredPartition k (m + 1)) : ℚ) =
      (k : ℚ) * (1 + (k : ℚ) * (m : ℚ)) * (Nat.card (ColoredPartition k m) : ℚ) := by
    push_cast at hode ⊢
    linarith
  exact_mod_cast hq

theorem main_proof : ∀ k n : ℕ, 0 < k →
    n.factorial * Nat.card (ColoredPartition k n) =
      k ^ n * ∏ m ∈ Finset.range n, (1 + k * m) := by
  intro k n hk
  induction n with
  | zero =>
    simp [card_coloredPartition_zero]
  | succ n ih =>
    rw [Nat.factorial_succ, Finset.prod_range_succ, pow_succ]
    have hrec := card_coloredPartition_recurrence k n hk
    calc (n + 1) * n.factorial * Nat.card (ColoredPartition k (n + 1))
        = n.factorial * ((n + 1) * Nat.card (ColoredPartition k (n + 1))) := by ring
      _ = n.factorial * (k * (1 + k * n) * Nat.card (ColoredPartition k n)) := by rw [hrec]
      _ = (n.factorial * Nat.card (ColoredPartition k n)) * (k * (1 + k * n)) := by ring
      _ = (k ^ n * ∏ m ∈ Finset.range n, (1 + k * m)) * (k * (1 + k * n)) := by rw [ih]
      _ = k ^ n * k * ((∏ m ∈ Finset.range n, (1 + k * m)) * (1 + k * n)) := by ring

end OMA_mo_257555

theorem OMA.solution : type_of% @OMA.S_mo_257555.main := OMA_mo_257555.main_proof
