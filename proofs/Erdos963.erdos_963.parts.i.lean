import FormalConjectures.ErdosProblems.«963»

-- Problem: Erdős Problem 963, part i (it asks for a value). Answer: n ↦ log₂ n, that is f(n) ~ log₂ n.
-- Credit: @PostRoadDotDev. Written with Claude Code (AI-assisted); no human has reviewed the argument.
--
-- A shorter proof by a different route from the merged one (a port of Manuel Lopez's formalization
-- of the Fourier argument from the erdosproblems.com thread). The lower bound here is elementary:
-- a set of 2^m nonzero integers has a dissociated subset of size at least m - log₂(m+1).
-- Take a chain z, x_1, .., x_m in the set whose differences x_i - z have pairwise different
-- 2-adic valuations (lemma chain), and drop the x_i whose valuation lies in the window
-- [v(z), v(z) + L] with L = log₂(m+1). A relation among the rest with coefficient sum c gives
-- v(c z) = v(x_i - z) for the x_i of least valuation, so 2^(L+1) divides c, which is impossible
-- since |c| is at most m + 1 (lemma diss). A real set is sent to integers by a rational linear
-- functional that is injective on it (lemma realMain). The upper bound is the usual count of
-- subset sums of {1, .., n}, as in the merged proof.

namespace OMA

open Finset Filter Asymptotics

lemma par {k : ℕ} {a b : ℤ} (ha : (2 : ℤ) ^ k ∣ a) (hb : (2 : ℤ) ^ k ∣ b)
    (ha' : ¬ (2 : ℤ) ^ (k + 1) ∣ a) (hb' : ¬ (2 : ℤ) ^ (k + 1) ∣ b) :
    (2 : ℤ) ^ (k + 1) ∣ a - b := by
  obtain ⟨a, rfl⟩ := ha
  obtain ⟨b, rfl⟩ := hb
  rw [pow_succ, mul_dvd_mul_iff_left (by positivity)] at ha' hb'
  rw [pow_succ, ← mul_sub]
  exact mul_dvd_mul_left _ (by omega)

lemma ext {k m : ℕ} {X Y T : Finset ℤ} {s z : ℤ} (hYX : Y ⊆ X) (hs : s ∈ X)
    (hY : ∀ x ∈ Y, ∀ y ∈ Y, (2 : ℤ) ^ (k + 1) ∣ x - y)
    (hsY : ∀ y ∈ Y, ¬ (2 : ℤ) ^ (k + 1) ∣ s - y)
    (hz : z ∈ Y) (hT : T ⊆ Y.erase z) (hc : T.card = m)
    (hi : Set.InjOn (fun x => padicValInt 2 (x - z)) T) :
    ∃ z ∈ X, ∃ T ⊆ X.erase z, T.card = m + 1 ∧
      Set.InjOn (fun x => padicValInt 2 (x - z)) T := by
  have hsT : s ∉ T := fun h => hsY s (mem_of_mem_erase (hT h)) (by simp)
  have hlow : padicValInt 2 (s - z) < k + 1 := by
    by_contra h
    exact hsY z hz (by
      have := (padicValInt_dvd_iff (p := 2) (k + 1) (s - z)).2 (Or.inr (not_lt.1 h))
      exact_mod_cast this)
  have hhigh : ∀ x ∈ T, k + 1 ≤ padicValInt 2 (x - z) := fun x hx => by
    have hx' := mem_erase.1 (hT hx)
    have := (padicValInt_dvd_iff (p := 2) (k + 1) (x - z)).1 (by exact_mod_cast hY x hx'.2 z hz)
    exact this.resolve_left (sub_ne_zero.2 hx'.1)
  refine ⟨z, hYX hz, insert s T, ?_, ?_, ?_⟩
  · intro x hx
    rcases mem_insert.1 hx with rfl | hx
    · exact mem_erase.2 ⟨fun h => hsY z hz (by simp [h]), hs⟩
    · have := mem_erase.1 (hT hx)
      exact mem_erase.2 ⟨this.1, hYX this.2⟩
  · rw [card_insert_of_notMem hsT, hc]
  · rw [coe_insert]
    refine (Set.injOn_insert (by simpa using hsT)).2 ⟨hi, ?_⟩
    rintro ⟨x, hx, hxe⟩
    have := hhigh x hx
    simp only at hxe
    omega

lemma chain (j : ℕ) : ∀ (k : ℕ) (X : Finset ℤ), (∀ x ∈ X, ∀ y ∈ X, (2 : ℤ) ^ k ∣ x - y) →
    (∀ x ∈ X, ∀ y ∈ X, (2 : ℤ) ^ (k + j) ∣ x - y → x = y) → ∀ m, 2 ^ m ≤ X.card →
    ∃ z ∈ X, ∃ T ⊆ X.erase z, T.card = m ∧
      Set.InjOn (fun x => padicValInt 2 (x - z)) T := by
  induction j with
  | zero =>
    intro k X h1 h2 m hm
    have hc : X.card ≤ 1 := card_le_one.2 fun x hx y hy => h2 x hx y hy (h1 x hx y hy)
    obtain ⟨z, hz⟩ : X.Nonempty := card_pos.1 (lt_of_lt_of_le (by positivity) hm)
    have : m = 0 := by
      by_contra h
      have : 2 ≤ 2 ^ m := Nat.le_self_pow h 2
      omega
    subst this
    exact ⟨z, hz, ∅, empty_subset _, rfl, by simp⟩
  | succ j ih =>
    intro k X h1 h2 m hm
    obtain ⟨x₀, hx₀⟩ : X.Nonempty := card_pos.1 (lt_of_lt_of_le (by positivity) hm)
    rcases m with _ | m
    · exact ⟨x₀, hx₀, ∅, empty_subset _, rfl, by simp⟩
    set X₀ := X.filter (fun x => (2 : ℤ) ^ (k + 1) ∣ x - x₀) with hX₀
    set X₁ := X.filter (fun x => ¬ (2 : ℤ) ^ (k + 1) ∣ x - x₀) with hX₁
    have hcard : X₀.card + X₁.card = X.card := card_filter_add_card_filter_not _
    have h0 : ∀ x ∈ X₀, ∀ y ∈ X₀, (2 : ℤ) ^ (k + 1) ∣ x - y := fun x hx y hy => by
      have := dvd_sub (mem_filter.1 hx).2 (mem_filter.1 hy).2
      simpa using this
    have h1' : ∀ x ∈ X₁, ∀ y ∈ X₁, (2 : ℤ) ^ (k + 1) ∣ x - y := fun x hx y hy => by
      have := par (h1 x (mem_filter.1 hx).1 x₀ hx₀) (h1 y (mem_filter.1 hy).1 x₀ hx₀)
        (mem_filter.1 hx).2 (mem_filter.1 hy).2
      simpa using this
    have hd : ∀ Y : Finset ℤ, Y ⊆ X → ∀ x ∈ Y, ∀ y ∈ Y, (2 : ℤ) ^ (k + 1 + j) ∣ x - y → x = y :=
      fun Y hY x hx y hy h => h2 x (hY hx) y (hY hy) (by rwa [add_right_comm] at h)
    by_cases hE : X₁ = ∅
    · have hXX : X₀ = X :=
        eq_of_subset_of_card_le (filter_subset _ _) (by rw [← hcard, hE]; simp)
      have := ih (k + 1) X₀ h0 (hd X₀ (filter_subset _ _)) (m + 1) (by rw [hXX]; exact hm)
      rwa [hXX] at this
    · obtain ⟨s, hs⟩ := nonempty_iff_ne_empty.2 hE
      have hpow : 2 ^ m ≤ X₀.card ∨ 2 ^ m ≤ X₁.card := by
        rw [pow_succ] at hm
        omega
      rcases hpow with hp | hp
      · obtain ⟨z, hz, T, hT, hc, hi⟩ := ih (k + 1) X₀ h0 (hd X₀ (filter_subset _ _)) m hp
        exact ext (filter_subset _ _) (mem_filter.1 hs).1 h0 (fun y hy h => (mem_filter.1 hs).2 (by
          have := dvd_add h (mem_filter.1 hy).2
          simpa using this)) hz hT hc hi
      · obtain ⟨z, hz, T, hT, hc, hi⟩ := ih (k + 1) X₁ h1' (hd X₁ (filter_subset _ _)) m hp
        exact ext (filter_subset _ _) hx₀ h1'
          (fun y hy h => (mem_filter.1 hy).2 (dvd_sub_comm.1 h)) hz hT hc hi

lemma key {z x₀ : ℤ} {t u : Finset ℤ} {n : ℕ} (hx : x₀ ∈ t) (hxu : x₀ ∉ u)
    (h1 : ¬ (2 : ℤ) ^ (n + 1) ∣ x₀ - z)
    (h2 : ∀ d ∈ t ∪ u, d ≠ x₀ → (2 : ℤ) ^ (n + 1) ∣ d - z) :
    ¬ (2 : ℤ) ^ (n + 1) ∣ (∑ d ∈ t, (d - z) - ∑ d ∈ u, (d - z)) := by
  intro h
  rw [← add_sum_erase t _ hx] at h
  have a1 : (2 : ℤ) ^ (n + 1) ∣ ∑ d ∈ t.erase x₀, (d - z) := dvd_sum fun d hd =>
    h2 d (mem_union_left _ (mem_of_mem_erase hd)) (ne_of_mem_erase hd)
  have a2 : (2 : ℤ) ^ (n + 1) ∣ ∑ d ∈ u, (d - z) := dvd_sum fun d hd =>
    h2 d (mem_union_right _ hd) (fun e => hxu (e ▸ hd))
  have h' := dvd_add (dvd_sub h a1) a2
  rw [show x₀ - z + ∑ d ∈ t.erase x₀, (d - z) - ∑ d ∈ u, (d - z) - ∑ d ∈ t.erase x₀, (d - z) +
    ∑ d ∈ u, (d - z) = x₀ - z by ring] at h'
  exact h1 h'

lemma diss {z : ℤ} {T : Finset ℤ} {L : ℕ} (hz : z ≠ 0)
    (hi : Set.InjOn (fun x => padicValInt 2 (x - z)) T)
    (hw : ∀ x ∈ T, padicValInt 2 (x - z) < padicValInt 2 z ∨
      padicValInt 2 z + L < padicValInt 2 (x - z))
    (hL : T.card + 1 < 2 ^ (L + 1)) : AddDissociated ((insert z T : Finset ℤ) : Set ℤ) := by
  by_contra hnd
  obtain ⟨t, u, ht, hu, hdis, hne, hsum⟩ := not_addDissociated_iff_exists_disjoint.1 hnd
  have hsub : ∀ d ∈ t ∪ u, d = z ∨ d ∈ T := fun d hd => by
    rcases mem_union.1 hd with h | h
    · simpa using ht (mem_coe.2 h)
    · simpa using hu (mem_coe.2 h)
  have hW : ∑ d ∈ t, (d - z) - ∑ d ∈ u, (d - z) = -(((t.card : ℤ) - u.card) * z) := by
    simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, hsum]
    ring
  have h6 : t.card + u.card ≤ T.card + 1 := by
    rw [← card_union_of_disjoint hdis]
    exact (card_le_card (fun d hd => by
      rcases hsub d hd with rfl | h
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem h)).trans (card_insert_le _ _)
  by_cases hPe : (t ∪ u).erase z = ∅
  · have hall : ∀ d ∈ t ∪ u, d = z := fun d hd => by
      by_contra h
      exact notMem_empty d (hPe ▸ mem_erase.2 ⟨h, hd⟩)
    have h0 : ∑ d ∈ t, (d - z) - ∑ d ∈ u, (d - z) = 0 := by
      rw [sum_eq_zero (fun d hd => by rw [hall d (mem_union_left _ hd)]; simp),
        sum_eq_zero (fun d hd => by rw [hall d (mem_union_right _ hd)]; simp)]
      simp
    rw [hW] at h0
    have hc : t.card = u.card := by
      rcases mul_eq_zero.1 (neg_eq_zero.1 h0) with h | h
      · exact_mod_cast sub_eq_zero.1 h
      · exact absurd h hz
    have h1 : t.card + u.card ≤ 1 := by
      rw [← card_union_of_disjoint hdis]
      exact (card_le_card (fun d hd => mem_singleton.2 (hall d hd))).trans (by simp)
    exact hne (by rw [card_eq_zero.1 (by omega : t.card = 0), card_eq_zero.1 (by omega : u.card = 0)])
  · obtain ⟨x₀, hx₀, hmin⟩ := exists_min_image _ (fun x => padicValInt 2 (x - z))
      (nonempty_iff_ne_empty.2 hPe)
    have hx₀' := mem_erase.1 hx₀
    have hx₀T : x₀ ∈ T := (hsub x₀ hx₀'.2).resolve_left hx₀'.1
    have hlev : ¬ (2 : ℤ) ^ (padicValInt 2 (x₀ - z) + 1) ∣ x₀ - z := fun h => by
      rcases (padicValInt_dvd_iff (p := 2) _ (x₀ - z)).1 (by exact_mod_cast h) with h | h
      · exact hx₀'.1 (sub_eq_zero.1 h)
      · omega
    have hoth : ∀ d ∈ t ∪ u, d ≠ x₀ → (2 : ℤ) ^ (padicValInt 2 (x₀ - z) + 1) ∣ d - z :=
      fun d hd hne' => by
        rcases eq_or_ne d z with rfl | hdz
        · simp
        · have hdT : d ∈ T := (hsub d hd).resolve_left hdz
          have h1 : padicValInt 2 (x₀ - z) ≤ padicValInt 2 (d - z) := hmin d (mem_erase.2 ⟨hdz, hd⟩)
          have h2 : padicValInt 2 (d - z) ≠ padicValInt 2 (x₀ - z) := fun e => hne' (hi hdT hx₀T e)
          have := (padicValInt_dvd_iff (p := 2) (padicValInt 2 (x₀ - z) + 1) (d - z)).2
            (Or.inr (by omega))
          exact_mod_cast this
    have hnd' : ¬ (2 : ℤ) ^ (padicValInt 2 (x₀ - z) + 1) ∣ ((t.card : ℤ) - u.card) * z := by
      intro h
      have h' : (2 : ℤ) ^ (padicValInt 2 (x₀ - z) + 1) ∣
          ∑ d ∈ t, (d - z) - ∑ d ∈ u, (d - z) := by rw [hW]; exact dvd_neg.2 h
      rcases mem_union.1 hx₀'.2 with hxt | hxu
      · exact key hxt (disjoint_left.1 hdis hxt) hlev hoth h'
      · exact key hxu (disjoint_right.1 hdis hxu) hlev (by rwa [union_comm])
          (by have := dvd_neg.2 h'; rwa [neg_sub] at this)
    have hdn : (2 : ℤ) ^ padicValInt 2 (x₀ - z) ∣ ((t.card : ℤ) - u.card) * z := by
      have hall : ∀ d ∈ t ∪ u, (2 : ℤ) ^ padicValInt 2 (x₀ - z) ∣ d - z := fun d hd => by
        rcases eq_or_ne d x₀ with rfl | h
        · exact_mod_cast padicValInt_dvd (p := 2) (d - z)
        · exact (pow_dvd_pow 2 (Nat.le_succ _)).trans (hoth d hd h)
      have : (2 : ℤ) ^ padicValInt 2 (x₀ - z) ∣ ∑ d ∈ t, (d - z) - ∑ d ∈ u, (d - z) :=
        dvd_sub (dvd_sum fun d hd => hall d (mem_union_left _ hd))
          (dvd_sum fun d hd => hall d (mem_union_right _ hd))
      rw [hW] at this
      exact dvd_neg.1 this
    have hc0 : (t.card : ℤ) - u.card ≠ 0 := fun h => hnd' (by simp [h])
    rcases hw x₀ hx₀T with h | h
    · exact hnd' (Dvd.dvd.mul_left ((pow_dvd_pow 2 h).trans
        (by exact_mod_cast padicValInt_dvd (p := 2) z)) _)
    · have h2 := ((padicValInt_dvd_iff (p := 2) _ _).1 (by exact_mod_cast hdn)).resolve_left
        (mul_ne_zero hc0 hz)
      rw [padicValInt.mul hc0 hz] at h2
      have h3 : (2 : ℤ) ^ (L + 1) ∣ (t.card : ℤ) - u.card := by
        have := (padicValInt_dvd_iff (p := 2) (L + 1) ((t.card : ℤ) - u.card)).2 (Or.inr (by omega))
        exact_mod_cast this
      have h4 := Int.le_of_dvd (abs_pos.2 hc0) ((dvd_abs _ _).2 h3)
      have h5 : |(t.card : ℤ) - u.card| ≤ t.card + u.card := by
        rw [abs_le]; constructor <;> linarith [Int.natCast_nonneg t.card, Int.natCast_nonneg u.card]
      have h7 : ((2 ^ (L + 1) : ℕ) : ℤ) ≤ ((T.card + 1 : ℕ) : ℤ) := by
        push_cast
        have : ((t.card + u.card : ℕ) : ℤ) ≤ ((T.card + 1 : ℕ) : ℤ) := by exact_mod_cast h6
        push_cast at this
        linarith
      have := Int.ofNat_le.1 h7
      omega

lemma drop {T : Finset ℤ} {ℓ : ℤ → ℕ} (hi : Set.InjOn ℓ T) (a L : ℕ) :
    T.card ≤ (T.filter (fun x => ℓ x < a ∨ a + L < ℓ x)).card + (L + 1) := by
  have h := card_le_card_of_injOn (s := T.filter (fun x => ¬ (ℓ x < a ∨ a + L < ℓ x)))
    (t := Icc a (a + L)) ℓ (fun x hx => by
      have := (mem_filter.1 (mem_coe.1 hx)).2
      simp only [coe_Icc, Set.mem_Icc]
      omega) (hi.mono (fun x hx => (mem_filter.1 (mem_coe.1 hx)).1))
  rw [Nat.card_Icc] at h
  have := card_filter_add_card_filter_not (s := T) (fun x => ℓ x < a ∨ a + L < ℓ x)
  omega

lemma intMain (X : Finset ℤ) (h0 : (0 : ℤ) ∉ X) (m : ℕ) (hm : 2 ^ m ≤ X.card) :
    ∃ D ⊆ X, AddDissociated (D : Set ℤ) ∧ m ≤ D.card + Nat.log 2 (m + 1) := by
  obtain ⟨z, hz, T, hT, hc, hi⟩ := chain (2 * (∑ x ∈ X, x.natAbs) + 1) 0 X
    (fun _ _ _ _ => by simp) (fun x hx y hy h => by
      refine sub_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd h ?_)
      have hx' := single_le_sum (f := fun x : ℤ => x.natAbs) (fun _ _ => Nat.zero_le _) hx
      have hy' := single_le_sum (f := fun x : ℤ => x.natAbs) (fun _ _ => Nat.zero_le _) hy
      have h3 := Nat.lt_two_pow_self (n := 0 + (2 * (∑ x ∈ X, x.natAbs) + 1))
      have h4 : ((0 + (2 * (∑ x ∈ X, x.natAbs) + 1) : ℕ) : ℤ) <
          (2 : ℤ) ^ (0 + (2 * (∑ x ∈ X, x.natAbs) + 1)) := by exact_mod_cast h3
      have h5 := abs_sub x y
      have h6 : ((x.natAbs : ℕ) : ℤ) ≤ ((∑ x ∈ X, x.natAbs : ℕ) : ℤ) := by exact_mod_cast hx'
      have h7 : ((y.natAbs : ℕ) : ℤ) ≤ ((∑ x ∈ X, x.natAbs : ℕ) : ℤ) := by exact_mod_cast hy'
      push_cast at h4 h6 h7 ⊢
      linarith) m hm
  have hz0 : z ≠ 0 := fun h => h0 (h ▸ hz)
  set T' := T.filter (fun x => padicValInt 2 (x - z) < padicValInt 2 z ∨
    padicValInt 2 z + Nat.log 2 (m + 1) < padicValInt 2 (x - z)) with hT'
  have hdrop : T.card ≤ T'.card + (Nat.log 2 (m + 1) + 1) := drop hi _ _
  have hzT : z ∉ T' := fun h => (mem_erase.1 (hT (mem_filter.1 h).1)).1 rfl
  refine ⟨insert z T', insert_subset hz (fun x hx => mem_of_mem_erase (hT (mem_filter.1 hx).1)),
    diss hz0 (hi.mono (fun x hx => (mem_filter.1 (mem_coe.1 hx)).1))
      (fun x hx => (mem_filter.1 hx).2) ?_, ?_⟩
  · have := Nat.lt_pow_succ_log_self one_lt_two (m + 1)
    have : T'.card ≤ T.card := card_filter_le _ _
    omega
  · rw [card_insert_of_notMem hzT]
    omega

lemma realMain (A : Finset ℝ) (m : ℕ) (hm : 2 ^ m + 1 ≤ A.card) :
    ∃ B ⊆ A, m - Nat.log 2 (m + 1) ≤ B.card ∧ AddDissociated (B : Set ℝ) := by
  classical
  have hA' : 2 ^ m ≤ (A.erase 0).card := by
    have := pred_card_le_card_erase (s := A) (a := (0 : ℝ))
    omega
  set A' := A.erase 0
  obtain ⟨f, hf⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℚ)
    (fun i : ((A' ∪ (A' ×ˢ A').image (fun p => p.1 - p.2)).erase 0 : Finset ℝ) => (i : ℝ))
    (fun i => (mem_erase.1 i.2).1)
  have hfi : ∀ a ∈ A', ∀ b ∈ A', f a = f b → a = b := fun a ha b hb h => by
    by_contra hne
    exact hf ⟨a - b, mem_erase.2 ⟨sub_ne_zero.2 hne, mem_union_right _
      (mem_image.2 ⟨(a, b), mem_product.2 ⟨ha, hb⟩, rfl⟩)⟩⟩ (by simp [map_sub, h])
  have hfa : ∀ a ∈ A', f a ≠ 0 := fun a ha =>
    hf ⟨a, mem_erase.2 ⟨(mem_erase.1 ha).1, mem_union_left _ ha⟩⟩
  set D : ℕ := ∏ a ∈ A', (f a).den with hD
  have hD0 : (D : ℚ) ≠ 0 := by
    have : D ≠ 0 := prod_ne_zero_iff.2 fun a _ => (f a).den_nz
    exact_mod_cast this
  have hg : ∀ a ∈ A', ((⌊f a * D⌋ : ℤ) : ℚ) = f a * D := fun a ha => by
    obtain ⟨e, he⟩ := dvd_prod_of_mem (fun a => (f a).den) ha
    have : f a * D = (((f a).num * e : ℤ) : ℚ) := by
      rw [hD, he]
      push_cast
      rw [← mul_assoc, Rat.mul_den_eq_num]
    rw [this, Int.floor_intCast]
  set g : ℝ → ℤ := fun a => ⌊f a * D⌋ with hgdef
  have hginj : Set.InjOn g A' := fun a ha b hb h => hfi a ha b hb (by
    have := congrArg (fun k : ℤ => (k : ℚ)) h
    simp only [hgdef, hg a ha, hg b hb] at this
    exact mul_right_cancel₀ hD0 this)
  have h0 : (0 : ℤ) ∉ A'.image g := fun h => by
    obtain ⟨a, ha, hga⟩ := mem_image.1 h
    have := hg a ha
    rw [show ⌊f a * D⌋ = 0 from hga] at this
    exact hfa a ha ((mul_eq_zero.1 this.symm).resolve_right hD0)
  obtain ⟨Dz, hDz, hdis, hcard⟩ := intMain (A'.image g) h0 m
    (by rw [card_image_of_injOn hginj]; exact hA')
  have himg : (A'.filter (fun a => g a ∈ Dz)).image g = Dz := by
    ext x
    constructor
    · intro hx
      obtain ⟨a, ha, rfl⟩ := mem_image.1 hx
      exact (mem_filter.1 ha).2
    · intro hx
      obtain ⟨a, ha, rfl⟩ := mem_image.1 (hDz hx)
      exact mem_image_of_mem g (mem_filter.2 ⟨ha, hx⟩)
  refine ⟨A'.filter (fun a => g a ∈ Dz), (filter_subset _ _).trans (erase_subset _ _), ?_, ?_⟩
  · rw [← card_image_of_injOn (hginj.mono (coe_subset.2 (filter_subset _ _))), himg]
    omega
  · intro t ht u hu hsum
    have ht' : ∀ a ∈ t, a ∈ A' ∧ g a ∈ Dz := fun a ha => mem_filter.1 (ht (mem_coe.2 ha))
    have hu' : ∀ a ∈ u, a ∈ A' ∧ g a ∈ Dz := fun a ha => mem_filter.1 (hu (mem_coe.2 ha))
    have key : ∑ x ∈ t.image g, x = ∑ x ∈ u.image g, x := by
      rw [sum_image (fun a ha b hb h => hginj (ht' a ha).1 (ht' b hb).1 h),
        sum_image (fun a ha b hb h => hginj (hu' a ha).1 (hu' b hb).1 h)]
      have : ((∑ a ∈ t, g a : ℤ) : ℚ) = ((∑ a ∈ u, g a : ℤ) : ℚ) := by
        push_cast
        rw [sum_congr rfl (fun a ha => hg a (ht' a ha).1),
          sum_congr rfl (fun a ha => hg a (hu' a ha).1), ← sum_mul, ← sum_mul, ← map_sum,
          ← map_sum]
        exact congrArg (fun r => f r * D) hsum
      exact_mod_cast this
    have hi := hdis (show (↑(t.image g) : Set ℤ) ⊆ ↑Dz from fun x hx => by
        obtain ⟨a, ha, rfl⟩ := mem_image.1 (mem_coe.1 hx)
        exact (ht' a ha).2) (show (↑(u.image g) : Set ℤ) ⊆ ↑Dz from fun x hx => by
        obtain ⟨a, ha, rfl⟩ := mem_image.1 (mem_coe.1 hx)
        exact (hu' a ha).2) key
    apply Subset.antisymm
    · intro a ha
      obtain ⟨b, hb, hbe⟩ := mem_image.1 (hi ▸ mem_image_of_mem g ha)
      exact hginj (hu' b hb).1 (ht' a ha).1 hbe ▸ hb
    · intro a ha
      obtain ⟨b, hb, hbe⟩ := mem_image.1 (hi.symm ▸ mem_image_of_mem g ha)
      exact hginj (ht' b hb).1 (hu' a ha).1 hbe ▸ hb

lemma lower (n m : ℕ) (hm : 2 ^ m + 1 ≤ n) : m - Nat.log 2 (m + 1) ≤ Erdos963.f n :=
  Erdos963.le_f fun A hA => realMain A m (hA ▸ hm)

lemma upper (n : ℕ) : Erdos963.f n ≤ Nat.log 2 (Nat.log 2 (n * n + 1) * n + 1) := by
  classical
  refine Erdos963.f_le ((Icc 1 n).image (Nat.cast : ℕ → ℝ))
    (by rw [card_image_of_injective _ Nat.cast_injective]; simp) fun B hB hd => ?_
  obtain ⟨B₀, hB₀, rfl⟩ := subset_image_iff.1 hB
  rw [card_image_of_injective _ Nat.cast_injective]
  have h1 : 2 ^ B₀.card ≤ B₀.card * n + 1 := by
    rw [← card_powerset, ← card_range (B₀.card * n + 1)]
    refine card_le_card_of_injOn (fun t => ∑ y ∈ t, y) (fun t ht => ?_) (fun t ht u hu h => ?_)
    · have ht' := mem_powerset.1 (mem_coe.1 ht)
      refine mem_coe.2 (mem_range.2 (Nat.lt_succ_of_le ?_))
      calc ∑ y ∈ t, y ≤ ∑ _y ∈ t, n := sum_le_sum fun y hy => (mem_Icc.1 (hB₀ (ht' hy))).2
        _ = t.card * n := by rw [sum_const, smul_eq_mul]
        _ ≤ B₀.card * n := Nat.mul_le_mul_right _ (card_le_card ht')
    · have := hd (coe_subset.2 (image_subset_image (mem_powerset.1 (mem_coe.1 ht))))
        (coe_subset.2 (image_subset_image (mem_powerset.1 (mem_coe.1 hu)))) (by
          simp only [sum_image Nat.cast_injective.injOn]
          have h' : ∑ y ∈ t, y = ∑ y ∈ u, y := h
          rw [← Nat.cast_sum, ← Nat.cast_sum, h'])
      exact image_injective Nat.cast_injective this
  have hBn : B₀.card ≤ n := by simpa using card_le_card hB₀
  have h3 : B₀.card ≤ Nat.log 2 (n * n + 1) :=
    Nat.le_log_of_pow_le (by norm_num) (h1.trans (by nlinarith))
  exact Nat.le_log_of_pow_le (by norm_num)
    (h1.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ h3) 1))

lemma natLog_le (x : ℕ) (hx : 1 ≤ x) : (Nat.log 2 x : ℝ) ≤ Real.logb 2 x := by
  have := Real.natFloor_logb_natCast 2 x
  simp only [Nat.cast_ofNat] at this
  rw [← this]
  exact Nat.floor_le (Real.logb_nonneg one_lt_two (by exact_mod_cast hx))

lemma lt_natLog (x : ℕ) : Real.logb 2 x < Nat.log 2 x + 1 := by
  have := Real.natFloor_logb_natCast 2 x
  simp only [Nat.cast_ofNat] at this
  rw [← this]
  exact Nat.lt_floor_add_one _

theorem main : (fun n : ℕ => (Erdos963.f n : ℝ)) ~[atTop] fun n : ℕ => Real.logb 2 n := by
  have hl : Tendsto (fun n : ℕ => Real.logb 2 (n : ℝ)) atTop atTop :=
    (Real.tendsto_logb_atTop one_lt_two).comp tendsto_natCast_atTop_atTop
  have hE : (fun x : ℝ => 2 + Real.logb 2 (2 * x + 2)) =o[atTop] id := by
    refine (isLittleO_const_id_atTop (2 : ℝ)).add ?_
    have h1 : Tendsto (fun x : ℝ => 2 * x + 2) atTop atTop :=
      tendsto_atTop_add_const_right _ _ (tendsto_id.const_mul_atTop two_pos)
    have h2 : (fun x : ℝ => 2 * x + 2) =O[atTop] id := IsBigO.of_bound 4 (by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      rw [Real.norm_of_nonneg (by linarith), id, Real.norm_of_nonneg (by linarith)]
      linarith)
    have h3 := ((Real.isLittleO_log_id_atTop.comp_tendsto h1).trans_isBigO h2).const_mul_left
      (Real.log 2)⁻¹
    simpa [Real.logb, div_eq_inv_mul] using h3
  refine IsBigO.trans_isLittleO (IsBigO.of_bound 1 ?_) (hE.comp_tendsto hl)
  filter_upwards [eventually_ge_atTop 3] with n hn
  show ‖(Erdos963.f n : ℝ) - Real.logb 2 n‖ ≤ 1 * ‖2 + Real.logb 2 (2 * Real.logb 2 n + 2)‖
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hl0 : 0 ≤ Real.logb 2 (n : ℝ) := Real.logb_nonneg one_lt_two (by linarith)
  set l := Real.logb 2 (n : ℝ) with hl'
  have hL : 0 ≤ Real.logb 2 (2 * l + 2) := Real.logb_nonneg one_lt_two (by linarith)
  have hu : (Erdos963.f n : ℝ) ≤ l + Real.logb 2 (2 * l + 2) := by
    have h1 : (Erdos963.f n : ℝ) ≤ (Nat.log 2 (Nat.log 2 (n * n + 1) * n + 1) : ℕ) := by
      exact_mod_cast upper n
    have h2 := natLog_le (Nat.log 2 (n * n + 1) * n + 1) (by omega)
    have h3 := natLog_le (n * n + 1) (by omega)
    have h4 : Real.logb 2 ((n * n + 1 : ℕ) : ℝ) ≤ 1 + 2 * l := by
      have : ((n * n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) ^ 2 := by
        push_cast
        nlinarith
      calc Real.logb 2 ((n * n + 1 : ℕ) : ℝ) ≤ Real.logb 2 (2 * (n : ℝ) ^ 2) :=
            Real.logb_le_logb_of_le one_lt_two (by positivity) this
        _ = 1 + 2 * l := by
            rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_self_eq_one one_lt_two,
              Real.logb_pow]
            push_cast
            ring
    have h5 : ((Nat.log 2 (n * n + 1) * n + 1 : ℕ) : ℝ) ≤ (2 * l + 2) * n := by
      push_cast
      nlinarith [mul_nonneg (sub_nonneg.2 (h3.trans h4)) (by linarith : (0 : ℝ) ≤ n)]
    calc (Erdos963.f n : ℝ) ≤ Real.logb 2 ((Nat.log 2 (n * n + 1) * n + 1 : ℕ) : ℝ) := h1.trans h2
      _ ≤ Real.logb 2 ((2 * l + 2) * n) :=
          Real.logb_le_logb_of_le one_lt_two (by positivity) h5
      _ = l + Real.logb 2 (2 * l + 2) := by
          rw [Real.logb_mul (by positivity) (by positivity)]
          ring
  have hlo : l - 2 - Real.logb 2 (2 * l + 2) ≤ (Erdos963.f n : ℝ) := by
    have hm1 : 2 ^ Nat.log 2 (n - 1) + 1 ≤ n := by
      have := Nat.pow_log_le_self 2 (by omega : n - 1 ≠ 0)
      omega
    have h1 : (Nat.log 2 (n - 1) : ℝ) ≤
        Erdos963.f n + (Nat.log 2 (Nat.log 2 (n - 1) + 1) : ℕ) := by
      exact_mod_cast Nat.sub_le_iff_le_add.1 (lower n _ hm1)
    have h2 := lt_natLog (n - 1)
    have h3 := natLog_le (n - 1) (by omega)
    have hc : ((n - 1 : ℕ) : ℝ) = n - 1 := by
      rw [Nat.cast_sub (by omega)]
      simp
    have h4 : l - 1 ≤ Real.logb 2 ((n - 1 : ℕ) : ℝ) := by
      have : Real.logb 2 ((n : ℝ) / 2) = l - 1 := by
        rw [Real.logb_div (by positivity) (by norm_num), Real.logb_self_eq_one one_lt_two]
      rw [← this]
      exact Real.logb_le_logb_of_le one_lt_two (by positivity) (by rw [hc]; linarith)
    have h5 : Real.logb 2 ((n - 1 : ℕ) : ℝ) ≤ l :=
      Real.logb_le_logb_of_le one_lt_two (by rw [hc]; linarith) (by rw [hc]; linarith)
    have h6 := natLog_le (Nat.log 2 (n - 1) + 1) (by omega)
    have h7 : Real.logb 2 ((Nat.log 2 (n - 1) + 1 : ℕ) : ℝ) ≤ Real.logb 2 (2 * l + 2) :=
      Real.logb_le_logb_of_le one_lt_two (by positivity) (by push_cast; linarith)
    linarith
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (show (0 : ℝ) ≤ 2 + Real.logb 2 (2 * l + 2) by linarith), abs_le]
  constructor <;> linarith

end OMA

noncomputable def OMA.answer : ℕ → ℝ := fun n => Real.logb 2 n

theorem OMA.solution : Erdos963.erdos_963.parts.i.answer = OMA.answer →
    type_of% @Erdos963.erdos_963.parts.i := by
  intro h
  rw [h]
  exact OMA.main
