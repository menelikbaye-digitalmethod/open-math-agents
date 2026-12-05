import OMAStatements.S_oeis_a378944

/-!
# OEIS A378944: counting stamp foldings with one fold over stamp two

Target: `OMA.S_oeis_a378944.main`.

For integers `k ≥ 2` and `n ≥ 2 * k + 1`, set `m = k - 1` and `r = n + 1 - 2 * k`.
We establish two explicit bijections:
1. `meanderPathEquiv`: a meander pair `(a, b)` of order `m` corresponds bijectively
   to an alternating noncrossing path `u` of length `2 * m` starting at the smaller
   fixed point of `b` and ending at the larger fixed point of `b`.
2. `coveredEquiv`: a rooted folding `p` of length `n` whose unique arc strictly
   covering `p[1]` is `(p[2 * k - 1], p[2 * k])` separates the stamps `p[2..2 * k - 1]`
   and `p[2 * k..n - 1]` onto opposite sides of `p[1]`, yielding a bijection with
   `Bool × SemiSet r × MeanderPathSet m`.

Taking `Nat.card` across both equivalences gives
`coveredCount n k = 2 * semiMeanders (n + 1 - 2 * k) * meanders (k - 1)`.
-/

namespace OMA.Proof_oeis_a378944

open OMA.S_oeis_a378944

/-! ### Elementary lemmas on `Between` and `Crosses` -/

private lemma between_comm (x a b : ℕ) : Between x a b ↔ Between x b a := by
  unfold Between; omega

private lemma between_self_false (x a : ℕ) : ¬ Between x a a := by
  unfold Between; omega

private lemma crosses_comm_left (a b c d : ℕ) : Crosses a b c d ↔ Crosses b a c d := by
  unfold Crosses Between; omega

private lemma crosses_comm_right (a b c d : ℕ) : Crosses a b c d ↔ Crosses a b d c := by
  unfold Crosses Between; omega

private lemma crosses_symm (a b c d : ℕ) : Crosses a b c d ↔ Crosses c d a b := by
  unfold Crosses Between; omega

private lemma crosses_self_left (a c d : ℕ) : ¬ Crosses a a c d := by
  unfold Crosses Between; omega

private lemma crosses_self_right (a b c : ℕ) : ¬ Crosses a b c c := by
  unfold Crosses Between; omega

private lemma crosses_refl (a b : ℕ) : ¬ Crosses a b a b := by
  unfold Crosses Between; omega

private lemma crosses_add_left (t a b c d : ℕ) :
    Crosses (t + a) (t + b) (t + c) (t + d) ↔ Crosses a b c d := by
  unfold Crosses Between; omega

private lemma crosses_sub_right (M a b c d : ℕ) (ha : a ≤ M) (hb : b ≤ M) (hc : c ≤ M)
    (hd : d ≤ M) : Crosses (M - a) (M - b) (M - c) (M - d) ↔ Crosses a b c d := by
  unfold Crosses Between; omega

private lemma between_add_left (t x a b : ℕ) : Between (t + x) (t + a) (t + b) ↔ Between x a b := by
  unfold Between; omega

private lemma between_sub_right (M x a b : ℕ) (hx : x ≤ M) (ha : a ≤ M) (hb : b ≤ M) :
    Between (M - x) (M - a) (M - b) ↔ Between x a b := by
  unfold Between; omega

private lemma not_crosses_of_le_le (a b c d B : ℕ) (ha : a ≤ B) (hb : b ≤ B)
    (hc : B ≤ c) (hd : B ≤ d) : ¬ Crosses a b c d := by
  unfold Crosses Between; omega

private lemma not_crosses_of_nested (a b c d : ℕ) (hc1 : a ≤ c) (hc2 : c ≤ b)
    (hd1 : a ≤ d) (hd2 : d ≤ b) : ¬ Crosses a b c d := by
  unfold Crosses Between; omega

private lemma crosses_endpoint_lt (a b c d x : ℕ)
    (ha : a < x) (hb : b < x) (hd : x ≤ d) :
    Crosses a b c d ↔ Between c a b := by
  unfold Crosses Between; omega

private lemma crosses_endpoint_gt (a b c d x : ℕ)
    (ha : x < a) (hb : x < b) (hd : d ≤ x) :
    Crosses a b c d ↔ Between c a b := by
  unfold Crosses Between; omega

private lemma crosses_replace_min (a a' b c d : ℕ)
    (hac : a < c) (had : a < d) (hac' : a' < c) (had' : a' < d) :
    Crosses a b c d ↔ Crosses a' b c d := by
  unfold Crosses Between; omega

private lemma crosses_replace_max (a a' b c d : ℕ)
    (hac : c < a) (had : d < a) (hac' : c < a') (had' : d < a') :
    Crosses a b c d ↔ Crosses a' b c d := by
  unfold Crosses Between; omega

private lemma getElem!_of_lt {l : List ℕ} {i : ℕ} (hi : i < l.length) :
    l[i]! = l[i] := by
  simp [getElem!_pos, hi]

private lemma getElem!_ofFn {n : ℕ} (f : Fin n → ℕ) {i : ℕ} (hi : i < n) :
    (List.ofFn f)[i]! = f ⟨i, hi⟩ := by
  have hlen : i < (List.ofFn f).length := by simpa using hi
  rw [getElem!_of_lt hlen, List.getElem_ofFn]

private lemma list_nodup_inj {l : List ℕ} (hnd : l.Nodup) {i j : ℕ}
    (hi : i < l.length) (hj : j < l.length) (h : l[i]! = l[j]!) : i = j := by
  rw [getElem!_of_lt hi, getElem!_of_lt hj] at h
  have hfin : (⟨i, hi⟩ : Fin l.length) = ⟨j, hj⟩ :=
    List.nodup_iff_injective_getElem.mp hnd h
  exact congrArg Fin.val hfin

/-! ### Sets and intermediate `MeanderPath` definition -/

private def SemiSet (r : ℕ) : Set (List ℕ) :=
  {q : List ℕ | RootedFolding r q}

private def MeanderSet (m : ℕ) : Set (Equiv.Perm (Fin (2 * m)) × Equiv.Perm (Fin (2 * m))) :=
  {pair | NoncrossingInvolution pair.1 ∧ NoncrossingInvolution pair.2 ∧
    (∀ i, pair.1 i ≠ i) ∧
    Set.ncard {i | pair.2 i = i} = 2 ∧
    (∀ i j, pair.2 i = i → ¬ Between i.val j.val (pair.2 j).val) ∧
    ∀ i j, Relation.ReflTransGen (fun a b => pair.1 a = b ∨ pair.2 a = b) i j}

private def CoveredSet (n k : ℕ) : Set (List ℕ) :=
  {p : List ℕ | RootedFolding n p ∧
    ∀ i : ℕ, i + 1 < n → (Between p[1]! p[i]! p[i + 1]! ↔ i + 1 = 2 * k)}

private def IsMeanderPath (m : ℕ) (u : List ℕ) : Prop :=
  u.length = 2 * m ∧ u.Nodup ∧ (∀ x ∈ u, x < 2 * m) ∧
    u[0]! < u[2 * m - 1]! ∧
    (∀ i j : ℕ, i + 1 < 2 * m → j + 1 < 2 * m → i % 2 = j % 2 →
      ¬ Crosses u[i]! u[i + 1]! u[j]! u[j + 1]!) ∧
    (∀ j : ℕ, j + 1 < 2 * m → j % 2 = 1 →
      ¬ Between u[0]! u[j]! u[j + 1]! ∧ ¬ Between u[2 * m - 1]! u[j]! u[j + 1]!)

private def MeanderPathSet (m : ℕ) : Set (List ℕ) :=
  {u : List ℕ | IsMeanderPath m u}

/-! ### Part 1: Bijection `MeanderSet m ≃ MeanderPathSet m` for `1 ≤ m` -/

private def altWalk {m : ℕ} (a b : Equiv.Perm (Fin (2 * m))) (start : Fin (2 * m)) :
    ℕ → Fin (2 * m)
  | 0 => start
  | t + 1 => if t % 2 = 0 then a (altWalk a b start t) else b (altWalk a b start t)

private lemma altWalk_step_even {m : ℕ} (a b : Equiv.Perm (Fin (2 * m)))
    (start : Fin (2 * m)) {t : ℕ} (ht : t % 2 = 0) :
    altWalk a b start (t + 1) = a (altWalk a b start t) := by
  simp [altWalk, ht]

private lemma altWalk_step_odd {m : ℕ} (a b : Equiv.Perm (Fin (2 * m)))
    (start : Fin (2 * m)) {t : ℕ} (ht : t % 2 = 1) :
    altWalk a b start (t + 1) = b (altWalk a b start t) := by
  have h0 : t % 2 ≠ 0 := by omega
  simp [altWalk, h0]

private def fixFinset {m : ℕ} (b : Equiv.Perm (Fin (2 * m))) : Finset (Fin (2 * m)) :=
  Finset.univ.filter (fun i => b i = i)

private lemma fixFinset_card {m : ℕ} {b : Equiv.Perm (Fin (2 * m))}
    (hcard : Set.ncard {i | b i = i} = 2) :
    (fixFinset b).card = 2 := by
  have hset : (fixFinset b : Set (Fin (2 * m))) = {i | b i = i} := by
    ext i; simp [fixFinset]
  rw [← Set.ncard_coe_finset (fixFinset b), hset, hcard]

private def minFix {m : ℕ} (b : Equiv.Perm (Fin (2 * m)))
    (hcard : Set.ncard {i | b i = i} = 2) : Fin (2 * m) :=
  (fixFinset b).min' (Finset.card_pos.mp (by rw [fixFinset_card hcard]; omega))

private def maxFix {m : ℕ} (b : Equiv.Perm (Fin (2 * m)))
    (hcard : Set.ncard {i | b i = i} = 2) : Fin (2 * m) :=
  (fixFinset b).max' (Finset.card_pos.mp (by rw [fixFinset_card hcard]; omega))

private lemma minFix_lt_maxFix {m : ℕ} {b : Equiv.Perm (Fin (2 * m))}
    (hcard : Set.ncard {i | b i = i} = 2) :
    minFix b hcard < maxFix b hcard := by
  have hc := fixFinset_card hcard
  rw [Finset.card_eq_two] at hc
  rcases hc with ⟨u, v, huv, hF⟩
  have hu : u ∈ fixFinset b := by rw [hF]; simp
  have hv : v ∈ fixFinset b := by rw [hF]; simp
  have hmin_le_u : minFix b hcard ≤ u := Finset.min'_le _ _ hu
  have hmin_le_v : minFix b hcard ≤ v := Finset.min'_le _ _ hv
  have hu_le_max : u ≤ maxFix b hcard := Finset.le_max' _ _ hu
  have hv_le_max : v ≤ maxFix b hcard := Finset.le_max' _ _ hv
  rcases lt_or_gt_of_ne huv with hlt | hgt
  · exact lt_of_le_of_lt hmin_le_u (lt_of_lt_of_le hlt hv_le_max)
  · exact lt_of_le_of_lt hmin_le_v (lt_of_lt_of_le hgt hu_le_max)

private lemma fix_iff_min_or_max {m : ℕ} {b : Equiv.Perm (Fin (2 * m))}
    (hcard : Set.ncard {i | b i = i} = 2) (i : Fin (2 * m)) :
    b i = i ↔ i = minFix b hcard ∨ i = maxFix b hcard := by
  have hc := fixFinset_card hcard
  have hmin_mem : minFix b hcard ∈ fixFinset b := Finset.min'_mem _ _
  have hmax_mem : maxFix b hcard ∈ fixFinset b := Finset.max'_mem _ _
  have hne : minFix b hcard ≠ maxFix b hcard := ne_of_lt (minFix_lt_maxFix hcard)
  have hsub : ({minFix b hcard, maxFix b hcard} : Finset (Fin (2 * m))) ⊆ fixFinset b := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hmin_mem
    · exact hmax_mem
  have heq : ({minFix b hcard, maxFix b hcard} : Finset (Fin (2 * m))) = fixFinset b :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hc, Finset.card_pair hne])
  have hi : b i = i ↔ i ∈ fixFinset b := by simp [fixFinset]
  rw [hi, ← heq, Finset.mem_insert, Finset.mem_singleton]

private lemma altWalk_bij_of_meander {m : ℕ} (_hm : 1 ≤ m)
    {a b : Equiv.Perm (Fin (2 * m))}
    (ha_inv : Function.Involutive a) (hb_inv : Function.Involutive b)
    (ha_fpf : ∀ i, a i ≠ i)
    {x₀ x₁ : Fin (2 * m)} (_hxlt : x₀ < x₁)
    (hfix : ∀ i, b i = i ↔ i = x₀ ∨ i = x₁)
    (hconn : ∀ i j, Relation.ReflTransGen (fun x y => a x = y ∨ b x = y) i j) :
    (∀ i j : ℕ, i < 2 * m → j < 2 * m → altWalk a b x₀ i = altWalk a b x₀ j → i = j) ∧
    altWalk a b x₀ (2 * m - 1) = x₁ := by
  let w := altWalk a b x₀
  have hx0_fix : b x₀ = x₀ := (hfix x₀).mpr (Or.inl rfl)
  have hx1_fix : b x₁ = x₁ := (hfix x₁).mpr (Or.inr rfl)
  have hPex : ∃ T : ℕ, ∃ i j : ℕ, i < j ∧ j ≤ T ∧ w i = w j := by
    have hlt : Fintype.card (Fin (2 * m)) < Fintype.card (Fin (2 * m + 1)) := by
      simp
    obtain ⟨u, v, huv, hwuv⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun k : Fin (2 * m + 1) => w k.val) hlt
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne huv) with h | h
    · exact ⟨2 * m, u.val, v.val, h, by omega, hwuv⟩
    · exact ⟨2 * m, v.val, u.val, h, by omega, hwuv.symm⟩
  classical
  let T := Nat.find hPex
  have hTspec : ∃ i j : ℕ, i < j ∧ j ≤ T ∧ w i = w j := Nat.find_spec hPex
  have hTmin : ∀ T' < T, ¬ ∃ i j : ℕ, i < j ∧ j ≤ T' ∧ w i = w j := fun T' h =>
    Nat.find_min hPex h
  rcases hTspec with ⟨s, j, hsj, hjT, hwsj⟩
  have hj_eq : j = T := by
    by_contra hne
    have hjlt : j < T := lt_of_le_of_ne hjT hne
    exact hTmin j hjlt ⟨s, j, hsj, le_rfl, hwsj⟩
  subst hj_eq
  have hTpos : 0 < T := by omega
  have hinjT : ∀ i₁ i₂ : ℕ, i₁ < T → i₂ < T → w i₁ = w i₂ → i₁ = i₂ := by
    intro i₁ i₂ hi₁ hi₂ heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact hTmin (T - 1) (by omega) ⟨i₁, i₂, h, by omega, heq⟩
    · exact hTmin (T - 1) (by omega) ⟨i₂, i₁, h, by omega, heq.symm⟩
  have hs_eq : s = T - 1 := by
    by_contra hs_ne
    have hslt : s < T - 1 := by omega
    by_cases hTpar : (T - 1) % 2 = 0
    · have hwT : w T = a (w (T - 1)) := by
        have hstep := altWalk_step_even a b x₀ hTpar
        simpa [w, Nat.sub_add_cancel hTpos] using hstep
      by_cases hs0 : s = 0
      · subst hs0
        have hw1 : w 1 = a (w 0) := altWalk_step_even a b x₀ (by decide)
        have haeq : a (w (T - 1)) = a (w 1) := by
          rw [← hwT, ← hwsj, hw1, ha_inv]
        have heq1 : w (T - 1) = w 1 := a.injective haeq
        have h1lt : 1 < T := by omega
        have hidx := hinjT (T - 1) 1 (by omega) h1lt heq1
        omega
      · by_cases hspar : s % 2 = 0
        · have hws1 : w (s + 1) = a (w s) := altWalk_step_even a b x₀ hspar
          have heq : w (s + 1) = w (T - 1) := by
            rw [hws1, hwsj, hwT, ha_inv]
          have hidx := hinjT (s + 1) (T - 1) (by omega) (by omega) heq
          omega
        · have hsp1 : (s - 1) % 2 = 0 := by omega
          have hws : w s = a (w (s - 1)) := by
            have hstep := altWalk_step_even a b x₀ hsp1
            simpa [w, Nat.sub_add_cancel (show 0 < s by omega)] using hstep
          have haeq : a (w (s - 1)) = a (w (T - 1)) := by
            rw [← hws, hwsj, hwT]
          have hidx := hinjT (s - 1) (T - 1) (by omega) (by omega) (a.injective haeq)
          omega
    · have hTodd : (T - 1) % 2 = 1 := by omega
      have hwT : w T = b (w (T - 1)) := by
        have hstep := altWalk_step_odd a b x₀ hTodd
        simpa [w, Nat.sub_add_cancel hTpos] using hstep
      by_cases hs0 : s = 0
      · subst hs0
        have hbeq : b (w (T - 1)) = b (w 0) := by
          rw [← hwT, ← hwsj]; exact hx0_fix.symm
        have hidx := hinjT (T - 1) 0 (by omega) hTpos (b.injective hbeq)
        omega
      · by_cases hspar : s % 2 = 1
        · have hws1 : w (s + 1) = b (w s) := altWalk_step_odd a b x₀ hspar
          have heq : w (s + 1) = w (T - 1) := by
            rw [hws1, hwsj, hwT, hb_inv]
          have hidx := hinjT (s + 1) (T - 1) (by omega) (by omega) heq
          omega
        · have hsp1 : (s - 1) % 2 = 1 := by omega
          have hws : w s = b (w (s - 1)) := by
            have hstep := altWalk_step_odd a b x₀ hsp1
            simpa [w, Nat.sub_add_cancel (show 0 < s by omega)] using hstep
          have hbeq : b (w (s - 1)) = b (w (T - 1)) := by
            rw [← hws, hwsj, hwT]
          have hidx := hinjT (s - 1) (T - 1) (by omega) (by omega) (b.injective hbeq)
          omega
  subst hs_eq
  have hTodd : (T - 1) % 2 = 1 := by
    by_contra hne
    have hTeven : (T - 1) % 2 = 0 := by omega
    have hwT : w T = a (w (T - 1)) := by
      have hstep := altWalk_step_even a b x₀ hTeven
      simpa [w, Nat.sub_add_cancel hTpos] using hstep
    exact ha_fpf (w (T - 1)) (hwT.symm.trans hwsj.symm)
  have hwT_fix : b (w (T - 1)) = w (T - 1) := by
    have hwT : w T = b (w (T - 1)) := by
      have hstep := altWalk_step_odd a b x₀ hTodd
      simpa [w, Nat.sub_add_cancel hTpos] using hstep
    exact hwT.symm.trans hwsj.symm
  have hwTm1_eq : w (T - 1) = x₁ := by
    rcases (hfix (w (T - 1))).mp hwT_fix with h0 | h1
    · exfalso
      have hidx := hinjT (T - 1) 0 (by omega) hTpos h0
      omega
    · exact h1
  let S : Set (Fin (2 * m)) := {y | ∃ t < T, w t = y}
  have hSa : ∀ y ∈ S, a y ∈ S := by
    rintro y ⟨t, ht, rfl⟩
    by_cases htpar : t % 2 = 0
    · refine ⟨t + 1, by omega, ?_⟩
      exact altWalk_step_even a b x₀ htpar
    · refine ⟨t - 1, by omega, ?_⟩
      have htm1 : (t - 1) % 2 = 0 := by omega
      have hstep : w t = a (w (t - 1)) := by
        have h := altWalk_step_even a b x₀ htm1
        simpa [w, Nat.sub_add_cancel (show 0 < t by omega)] using h
      rw [hstep, ha_inv]
  have hSb : ∀ y ∈ S, b y ∈ S := by
    rintro y ⟨t, ht, rfl⟩
    by_cases ht0 : t = 0
    · subst ht0; exact ⟨0, hTpos, hx0_fix.symm⟩
    · by_cases htlast : t = T - 1
      · subst htlast; exact ⟨T - 1, by omega, hwT_fix.symm⟩
      · by_cases htpar : t % 2 = 1
        · refine ⟨t + 1, by omega, ?_⟩
          exact altWalk_step_odd a b x₀ htpar
        · refine ⟨t - 1, by omega, ?_⟩
          have htm1 : (t - 1) % 2 = 1 := by omega
          have hstep : w t = b (w (t - 1)) := by
            have h := altWalk_step_odd a b x₀ htm1
            simpa [w, Nat.sub_add_cancel (show 0 < t by omega)] using h
          rw [hstep, hb_inv]
  have hSuniv : ∀ y : Fin (2 * m), y ∈ S := by
    intro y
    have hreach := hconn x₀ y
    have hx0S : x₀ ∈ S := ⟨0, hTpos, rfl⟩
    induction hreach with
    | refl => exact hx0S
    | tail _ hstep ih =>
      rcases hstep with rfl | rfl
      · exact hSa _ ih
      · exact hSb _ ih
  have hT_eq : T = 2 * m := by
    have hbij : Function.Bijective (fun i : Fin T => w i.val) := by
      constructor
      · intro i j hij
        exact Fin.ext (hinjT i.val j.val i.isLt j.isLt hij)
      · intro y
        rcases hSuniv y with ⟨t, ht, rfl⟩
        exact ⟨⟨t, ht⟩, rfl⟩
    have hcard := Fintype.card_of_bijective hbij
    simpa using hcard
  rw [hT_eq] at hinjT hwTm1_eq
  exact ⟨hinjT, hwTm1_eq⟩

private def σEvenFun (m : ℕ) (i : Fin (2 * m)) : Fin (2 * m) :=
  if h : i.val % 2 = 0 then ⟨i.val + 1, by omega⟩ else ⟨i.val - 1, by omega⟩

private def σEven (m : ℕ) : Equiv.Perm (Fin (2 * m)) where
  toFun := σEvenFun m
  invFun := σEvenFun m
  left_inv i := by
    ext
    by_cases h : i.val % 2 = 0
    · have h1 : ¬ ((i.val + 1) % 2 = 0) := by omega
      simp [σEvenFun, h, h1]
    · have h1 : (i.val - 1) % 2 = 0 := by omega
      simp [σEvenFun, h, h1]; omega
  right_inv i := by
    ext
    by_cases h : i.val % 2 = 0
    · have h1 : ¬ ((i.val + 1) % 2 = 0) := by omega
      simp [σEvenFun, h, h1]
    · have h1 : (i.val - 1) % 2 = 0 := by omega
      simp [σEvenFun, h, h1]; omega

private def σOddFun (m : ℕ) (i : Fin (2 * m)) : Fin (2 * m) :=
  if h0 : i.val = 0 ∨ i.val = 2 * m - 1 then i
  else if h1 : i.val % 2 = 1 then ⟨i.val + 1, by omega⟩
  else ⟨i.val - 1, by omega⟩

private def σOdd (m : ℕ) : Equiv.Perm (Fin (2 * m)) where
  toFun := σOddFun m
  invFun := σOddFun m
  left_inv i := by
    ext
    by_cases h0 : i.val = 0 ∨ i.val = 2 * m - 1
    · simp [σOddFun, h0]
    · by_cases h1 : i.val % 2 = 1
      · have hne1 : i.val + 1 ≠ 2 * m - 1 := by omega
        have hne2 : ¬ ((i.val + 1) % 2 = 1) := by omega
        simp [σOddFun, h0, h1, hne1, hne2]
      · have hne1 : ¬ (i.val - 1 = 0 ∨ i.val - 1 = 2 * m - 1) := by omega
        have hne2 : (i.val - 1) % 2 = 1 := by omega
        simp [σOddFun, h0, h1, hne1, hne2]; omega
  right_inv i := by
    ext
    by_cases h0 : i.val = 0 ∨ i.val = 2 * m - 1
    · simp [σOddFun, h0]
    · by_cases h1 : i.val % 2 = 1
      · have hne1 : i.val + 1 ≠ 2 * m - 1 := by omega
        have hne2 : ¬ ((i.val + 1) % 2 = 1) := by omega
        simp [σOddFun, h0, h1, hne1, hne2]
      · have hne1 : ¬ (i.val - 1 = 0 ∨ i.val - 1 = 2 * m - 1) := by omega
        have hne2 : (i.val - 1) % 2 = 1 := by omega
        simp [σOddFun, h0, h1, hne1, hne2]; omega

private lemma σEven_involutive (m : ℕ) : Function.Involutive (σEven m) :=
  (σEven m).left_inv

private lemma σOdd_involutive (m : ℕ) : Function.Involutive (σOdd m) :=
  (σOdd m).left_inv

private lemma σEven_fpf (m : ℕ) (i : Fin (2 * m)) : σEven m i ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  by_cases h0 : i.val % 2 = 0
  · simp [σEven, σEvenFun, h0] at hv
  · simp [σEven, σEvenFun, h0] at hv; omega

private lemma σOdd_fix_iff (m : ℕ) (i : Fin (2 * m)) :
    σOdd m i = i ↔ i.val = 0 ∨ i.val = 2 * m - 1 := by
  constructor
  · intro h
    by_contra hne
    have hv := congrArg Fin.val h
    by_cases h1 : i.val % 2 = 1
    · simp [σOdd, σOddFun, hne, h1] at hv
    · simp [σOdd, σOddFun, hne, h1] at hv; omega
  · intro h
    ext; simp [σOdd, σOddFun, h]

private lemma σ_connected {m : ℕ} (i j : Fin (2 * m)) :
    Relation.ReflTransGen (fun x y => σEven m x = y ∨ σOdd m x = y) i j := by
  let R : Fin (2 * m) → Fin (2 * m) → Prop := fun x y => σEven m x = y ∨ σOdd m x = y
  have hsymm : ∀ x y, R x y → R y x := by
    intro x y h
    rcases h with rfl | rfl
    · exact Or.inl (σEven_involutive m x)
    · exact Or.inr (σOdd_involutive m x)
  have hstep : ∀ t : ℕ, ∀ ht : t + 1 < 2 * m,
      R ⟨t, by omega⟩ ⟨t + 1, ht⟩ := by
    intro t ht
    by_cases hpar : t % 2 = 0
    · left; ext; simp [σEven, σEvenFun, hpar]
    · right; ext
      have hne : ¬ (t = 0 ∨ t = 2 * m - 1) := by omega
      have h1 : t % 2 = 1 := by omega
      simp [σOdd, σOddFun, hne, h1]
  have hfrom0 : ∀ t : ℕ, ∀ ht : t < 2 * m,
      Relation.ReflTransGen R ⟨0, by omega⟩ ⟨t, ht⟩ := by
    intro t
    induction t with
    | zero => intro _; exact .refl
    | succ t ih =>
      intro ht
      exact (ih (by omega)).tail (hstep t ht)
  have hrev : ∀ x y, Relation.ReflTransGen R x y → Relation.ReflTransGen R y x := by
    intro x y h
    induction h with
    | refl => exact .refl
    | tail _ hxy ih => exact (Relation.ReflTransGen.single (hsymm _ _ hxy)).trans ih
  exact (hrev _ _ (hfrom0 i.val i.isLt)).trans (hfrom0 j.val j.isLt)

private def meanderToPathList {m : ℕ} (pair : ↥(MeanderSet m)) : List ℕ :=
  List.ofFn (fun i : Fin (2 * m) =>
    (altWalk pair.1.1 pair.1.2 (minFix pair.1.2 pair.2.2.2.2.1) i.val).val)

private lemma meanderToPathList_mem {m : ℕ} (hm : 1 ≤ m) (pair : ↥(MeanderSet m)) :
    meanderToPathList pair ∈ MeanderPathSet m := by
  rcases pair with ⟨⟨a, b⟩, ha_nc, hb_nc, ha_fpf, hfix_card, hunenc, hconn⟩
  let x₀ := minFix b hfix_card
  let x₁ := maxFix b hfix_card
  have hxlt : x₀ < x₁ := minFix_lt_maxFix hfix_card
  have hfix : ∀ i, b i = i ↔ i = x₀ ∨ i = x₁ := fix_iff_min_or_max hfix_card
  have hwbij := altWalk_bij_of_meander hm ha_nc.1 hb_nc.1 ha_fpf hxlt hfix hconn
  refine ⟨by simp [meanderToPathList], ?_, ?_, ?_, ?_, ?_⟩
  · rw [meanderToPathList, List.nodup_ofFn]
    intro i j hij
    exact Fin.ext (hwbij.1 i.val j.val i.isLt j.isLt (Fin.ext hij))
  · intro x hx
    rw [meanderToPathList, List.mem_ofFn] at hx
    rcases hx with ⟨i, rfl⟩
    exact (altWalk a b x₀ i.val).isLt
  · rw [meanderToPathList, getElem!_ofFn _ (by omega), getElem!_ofFn _ (by omega)]
    show (altWalk a b x₀ 0).val < (altWalk a b x₀ (2 * m - 1)).val
    rw [hwbij.2]
    exact hxlt
  · intro i j hi hj hpar
    rw [meanderToPathList, getElem!_ofFn _ (by omega), getElem!_ofFn _ (by omega),
        getElem!_ofFn _ (by omega), getElem!_ofFn _ (by omega)]
    by_cases hip : i % 2 = 0
    · have hjp : j % 2 = 0 := by omega
      show ¬ Crosses (altWalk a b x₀ i).val (altWalk a b x₀ (i + 1)).val
        (altWalk a b x₀ j).val (altWalk a b x₀ (j + 1)).val
      rw [altWalk_step_even a b x₀ hip, altWalk_step_even a b x₀ hjp]
      exact ha_nc.2 (altWalk a b x₀ i) (altWalk a b x₀ j)
    · have hip1 : i % 2 = 1 := by omega
      have hjp1 : j % 2 = 1 := by omega
      show ¬ Crosses (altWalk a b x₀ i).val (altWalk a b x₀ (i + 1)).val
        (altWalk a b x₀ j).val (altWalk a b x₀ (j + 1)).val
      rw [altWalk_step_odd a b x₀ hip1, altWalk_step_odd a b x₀ hjp1]
      exact hb_nc.2 (altWalk a b x₀ i) (altWalk a b x₀ j)
  · intro j hj hjp
    rw [meanderToPathList, getElem!_ofFn _ (by omega), getElem!_ofFn _ (by omega),
        getElem!_ofFn _ (by omega), getElem!_ofFn _ (by omega)]
    show ¬ Between (altWalk a b x₀ 0).val (altWalk a b x₀ j).val (altWalk a b x₀ (j + 1)).val ∧
      ¬ Between (altWalk a b x₀ (2 * m - 1)).val (altWalk a b x₀ j).val (altWalk a b x₀ (j + 1)).val
    rw [altWalk_step_odd a b x₀ hjp, hwbij.2]
    exact ⟨hunenc x₀ (altWalk a b x₀ j) ((hfix x₀).mpr (Or.inl rfl)),
           hunenc x₁ (altWalk a b x₀ j) ((hfix x₁).mpr (Or.inr rfl))⟩

private def meanderToPath {m : ℕ} (hm : 1 ≤ m)
    (pair : ↥(MeanderSet m)) : ↥(MeanderPathSet m) :=
  ⟨meanderToPathList pair, meanderToPathList_mem hm pair⟩

private noncomputable def pathToEquiv {m : ℕ} (u : ↥(MeanderPathSet m)) :
    Fin (2 * m) ≃ Fin (2 * m) :=
  Equiv.ofBijective
    (fun i : Fin (2 * m) =>
      ⟨u.1[i.val]!, u.2.2.2.1 _ (by
        have hi : i.val < u.1.length := by rw [u.2.1]; exact i.isLt
        rw [getElem!_of_lt hi]
        exact List.getElem_mem hi)⟩)
    (Finite.injective_iff_bijective.mp fun i j hij =>
      Fin.ext (list_nodup_inj u.2.2.1 (by rw [u.2.1]; exact i.isLt)
        (by rw [u.2.1]; exact j.isLt) (congrArg Fin.val hij)))

private noncomputable def pathA {m : ℕ} (u : ↥(MeanderPathSet m)) : Equiv.Perm (Fin (2 * m)) :=
  (pathToEquiv u).symm.trans ((σEven m).trans (pathToEquiv u))

private noncomputable def pathB {m : ℕ} (u : ↥(MeanderPathSet m)) : Equiv.Perm (Fin (2 * m)) :=
  (pathToEquiv u).symm.trans ((σOdd m).trans (pathToEquiv u))

private lemma pathToMeander_mem {m : ℕ} (hm : 1 ≤ m) (u : ↥(MeanderPathSet m)) :
    (pathA u, pathB u) ∈ MeanderSet m := by
  let e := pathToEquiv u
  have hu := u.2
  have he_val : ∀ i : Fin (2 * m), (e i).val = u.1[i.val]! := fun _ => rfl
  have ha_app : ∀ i : Fin (2 * m), pathA u (e i) = e (σEven m i) := fun i => by
    simp [pathA, e]
  have hb_app : ∀ i : Fin (2 * m), pathB u (e i) = e (σOdd m i) := fun i => by
    simp [pathB, e]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- NoncrossingInvolution (pathA u)
    refine ⟨fun x => by
      obtain ⟨i, rfl⟩ := e.surjective x
      rw [ha_app, ha_app, σEven_involutive], ?_⟩
    intro x y
    obtain ⟨i, rfl⟩ := e.surjective x
    obtain ⟨j, rfl⟩ := e.surjective y
    rw [ha_app, ha_app, he_val, he_val, he_val, he_val]
    by_cases hip : i.val % 2 = 0 <;> by_cases hjp : j.val % 2 = 0
    · have h1 : (σEven m i).val = i.val + 1 := by simp [σEven, σEvenFun, hip]
      have h2 : (σEven m j).val = j.val + 1 := by simp [σEven, σEvenFun, hjp]
      rw [h1, h2]
      exact hu.2.2.2.2.1 i.val j.val (by omega) (by omega) (by omega)
    · have h1 : (σEven m i).val = i.val + 1 := by simp [σEven, σEvenFun, hip]
      have h2 : (σEven m j).val = j.val - 1 := by simp [σEven, σEvenFun, hjp]
      rw [h1, h2, crosses_comm_right]
      have hsub : j.val - 1 + 1 = j.val := by omega
      have hnc := hu.2.2.2.2.1 i.val (j.val - 1) (by omega) (by omega) (by omega)
      simpa [hsub] using hnc
    · have h1 : (σEven m i).val = i.val - 1 := by simp [σEven, σEvenFun, hip]
      have h2 : (σEven m j).val = j.val + 1 := by simp [σEven, σEvenFun, hjp]
      rw [h1, h2, crosses_comm_left]
      have hsub : i.val - 1 + 1 = i.val := by omega
      have hnc := hu.2.2.2.2.1 (i.val - 1) j.val (by omega) (by omega) (by omega)
      simpa [hsub] using hnc
    · have h1 : (σEven m i).val = i.val - 1 := by simp [σEven, σEvenFun, hip]
      have h2 : (σEven m j).val = j.val - 1 := by simp [σEven, σEvenFun, hjp]
      rw [h1, h2, crosses_comm_left, crosses_comm_right]
      have hsub1 : i.val - 1 + 1 = i.val := by omega
      have hsub2 : j.val - 1 + 1 = j.val := by omega
      have hnc := hu.2.2.2.2.1 (i.val - 1) (j.val - 1) (by omega) (by omega) (by omega)
      simpa [hsub1, hsub2] using hnc
  · -- NoncrossingInvolution (pathB u)
    refine ⟨fun x => by
      obtain ⟨i, rfl⟩ := e.surjective x
      rw [hb_app, hb_app, σOdd_involutive], ?_⟩
    intro x y
    obtain ⟨i, rfl⟩ := e.surjective x
    obtain ⟨j, rfl⟩ := e.surjective y
    rw [hb_app, hb_app, he_val, he_val, he_val, he_val]
    by_cases hi0 : i.val = 0 ∨ i.val = 2 * m - 1
    · have h1 : (σOdd m i).val = i.val := by simp [σOdd, σOddFun, hi0]
      rw [h1]; exact crosses_self_left _ _ _
    · by_cases hj0 : j.val = 0 ∨ j.val = 2 * m - 1
      · have h2 : (σOdd m j).val = j.val := by simp [σOdd, σOddFun, hj0]
        rw [h2]; exact crosses_self_right _ _ _
      · by_cases hip : i.val % 2 = 1 <;> by_cases hjp : j.val % 2 = 1
        · have h1 : (σOdd m i).val = i.val + 1 := by simp [σOdd, σOddFun, hi0, hip]
          have h2 : (σOdd m j).val = j.val + 1 := by simp [σOdd, σOddFun, hj0, hjp]
          rw [h1, h2]
          exact hu.2.2.2.2.1 i.val j.val (by omega) (by omega) (by omega)
        · have h1 : (σOdd m i).val = i.val + 1 := by simp [σOdd, σOddFun, hi0, hip]
          have h2 : (σOdd m j).val = j.val - 1 := by simp [σOdd, σOddFun, hj0, hjp]
          rw [h1, h2, crosses_comm_right]
          have hsub : j.val - 1 + 1 = j.val := by omega
          have hnc := hu.2.2.2.2.1 i.val (j.val - 1) (by omega) (by omega) (by omega)
          simpa [hsub] using hnc
        · have h1 : (σOdd m i).val = i.val - 1 := by simp [σOdd, σOddFun, hi0, hip]
          have h2 : (σOdd m j).val = j.val + 1 := by simp [σOdd, σOddFun, hj0, hjp]
          rw [h1, h2, crosses_comm_left]
          have hsub : i.val - 1 + 1 = i.val := by omega
          have hnc := hu.2.2.2.2.1 (i.val - 1) j.val (by omega) (by omega) (by omega)
          simpa [hsub] using hnc
        · have h1 : (σOdd m i).val = i.val - 1 := by simp [σOdd, σOddFun, hi0, hip]
          have h2 : (σOdd m j).val = j.val - 1 := by simp [σOdd, σOddFun, hj0, hjp]
          rw [h1, h2, crosses_comm_left, crosses_comm_right]
          have hsub1 : i.val - 1 + 1 = i.val := by omega
          have hsub2 : j.val - 1 + 1 = j.val := by omega
          have hnc := hu.2.2.2.2.1 (i.val - 1) (j.val - 1) (by omega) (by omega) (by omega)
          simpa [hsub1, hsub2] using hnc
  · -- pathA u has no fixed points
    intro x
    obtain ⟨i, rfl⟩ := e.surjective x
    rw [ha_app]
    intro h
    exact σEven_fpf m i (e.injective h)
  · -- pathB u has exactly 2 fixed points
    have hset : {x : Fin (2 * m) | pathB u x = x} =
        ({e ⟨0, by omega⟩, e ⟨2 * m - 1, by omega⟩} : Set (Fin (2 * m))) := by
      ext x
      obtain ⟨i, rfl⟩ := e.surjective x
      rw [Set.mem_ofPred_eq, hb_app, e.injective.eq_iff, σOdd_fix_iff]
      simp [Fin.ext_iff]
    rw [hset]
    have hne : e ⟨0, by omega⟩ ≠ e ⟨2 * m - 1, by omega⟩ := by
      intro h
      have hv := congrArg Fin.val (e.injective h)
      simp at hv; omega
    exact Set.ncard_pair hne
  · -- Fixed points of pathB u are unenclosed
    intro x y hx
    obtain ⟨i, rfl⟩ := e.surjective x
    obtain ⟨j, rfl⟩ := e.surjective y
    rw [hb_app, e.injective.eq_iff, σOdd_fix_iff] at hx
    rw [hb_app, he_val, he_val, he_val]
    by_cases hj0 : j.val = 0 ∨ j.val = 2 * m - 1
    · have h2 : (σOdd m j).val = j.val := by simp [σOdd, σOddFun, hj0]
      rw [h2]; exact between_self_false _ _
    · by_cases hjp : j.val % 2 = 1
      · have h2 : (σOdd m j).val = j.val + 1 := by simp [σOdd, σOddFun, hj0, hjp]
        rw [h2]
        rcases hx with h0 | hlast
        · rw [h0]; exact (hu.2.2.2.2.2 j.val (by omega) hjp).1
        · rw [hlast]; exact (hu.2.2.2.2.2 j.val (by omega) hjp).2
      · have h2 : (σOdd m j).val = j.val - 1 := by simp [σOdd, σOddFun, hj0, hjp]
        rw [h2, between_comm]
        have hsub : j.val - 1 + 1 = j.val := by omega
        have hodd : (j.val - 1) % 2 = 1 := by omega
        rcases hx with h0 | hlast
        · rw [h0]
          simpa [hsub] using (hu.2.2.2.2.2 (j.val - 1) (by omega) hodd).1
        · rw [hlast]
          simpa [hsub] using (hu.2.2.2.2.2 (j.val - 1) (by omega) hodd).2
  · -- Connectedness
    intro x y
    obtain ⟨i, rfl⟩ := e.surjective x
    obtain ⟨j, rfl⟩ := e.surjective y
    have hconn := σ_connected i j
    induction hconn with
    | refl => exact .refl
    | tail _ hstep ih =>
      refine ih.tail ?_
      rcases hstep with rfl | rfl
      · exact Or.inl (ha_app _)
      · exact Or.inr (hb_app _)

private noncomputable def pathToMeander {m : ℕ} (hm : 1 ≤ m)
    (u : ↥(MeanderPathSet m)) : ↥(MeanderSet m) :=
  ⟨(pathA u, pathB u), pathToMeander_mem hm u⟩

private noncomputable def meanderPathEquiv {m : ℕ} (hm : 1 ≤ m) :
    ↥(MeanderSet m) ≃ ↥(MeanderPathSet m) where
  toFun := meanderToPath hm
  invFun := pathToMeander hm
  left_inv pair := by
    apply Subtype.ext
    rcases pair with ⟨⟨a, b⟩, hmem⟩
    have hmem' := hmem
    rcases hmem' with ⟨ha_nc, hb_nc, ha_fpf, hfix_card, hunenc, hconn⟩
    let u := meanderToPath hm ⟨(a, b), hmem⟩
    let e := pathToEquiv u
    let x₀ := minFix b hfix_card
    let x₁ := maxFix b hfix_card
    have hwbij := altWalk_bij_of_meander hm ha_nc.1 hb_nc.1 ha_fpf
      (minFix_lt_maxFix hfix_card) (fix_iff_min_or_max hfix_card) hconn
    have he_eq : ∀ i : Fin (2 * m), e i = altWalk a b x₀ i.val := by
      intro i
      ext
      change (meanderToPathList ⟨(a, b), hmem⟩)[i.val]! = (altWalk a b x₀ i.val).val
      rw [meanderToPathList, getElem!_ofFn _ i.isLt]
    have ha_eq : pathA u = a := by
      apply Equiv.ext
      intro x
      obtain ⟨i, rfl⟩ := e.surjective x
      simp only [pathA, e, Equiv.trans_apply, Equiv.symm_apply_apply]
      rw [he_eq, he_eq]
      by_cases hip : i.val % 2 = 0
      · have h1 : (σEven m i).val = i.val + 1 := by simp [σEven, σEvenFun, hip]
        rw [h1]
        exact altWalk_step_even a b x₀ hip
      · have h1 : (σEven m i).val = i.val - 1 := by simp [σEven, σEvenFun, hip]
        have hprev : (i.val - 1) % 2 = 0 := by omega
        have hstep := altWalk_step_even a b x₀ hprev
        have hsub : i.val - 1 + 1 = i.val := by omega
        rw [hsub] at hstep
        rw [h1, hstep, ha_nc.1]
    have hb_eq : pathB u = b := by
      apply Equiv.ext
      intro x
      obtain ⟨i, rfl⟩ := e.surjective x
      simp only [pathB, e, Equiv.trans_apply, Equiv.symm_apply_apply]
      rw [he_eq, he_eq]
      by_cases hi0 : i.val = 0
      · have h1 : (σOdd m i).val = 0 := by simp [σOdd, σOddFun, hi0]
        rw [h1, hi0]
        exact ((fix_iff_min_or_max hfix_card x₀).mpr (Or.inl rfl)).symm
      · by_cases hilast : i.val = 2 * m - 1
        · have h1 : (σOdd m i).val = 2 * m - 1 := by simp [σOdd, σOddFun, hilast]
          rw [h1, hilast, hwbij.2]
          exact ((fix_iff_min_or_max hfix_card x₁).mpr (Or.inr rfl)).symm
        · have hne : ¬ (i.val = 0 ∨ i.val = 2 * m - 1) := by omega
          by_cases hip : i.val % 2 = 1
          · have h1 : (σOdd m i).val = i.val + 1 := by simp [σOdd, σOddFun, hne, hip]
            rw [h1]
            exact altWalk_step_odd a b x₀ hip
          · have h1 : (σOdd m i).val = i.val - 1 := by simp [σOdd, σOddFun, hne, hip]
            have hprev : (i.val - 1) % 2 = 1 := by omega
            have hstep := altWalk_step_odd a b x₀ hprev
            have hsub : i.val - 1 + 1 = i.val := by omega
            rw [hsub] at hstep
            rw [h1, hstep, hb_nc.1]
    exact Prod.ext ha_eq hb_eq
  right_inv u := by
    apply Subtype.ext
    let pair := pathToMeander hm u
    let e := pathToEquiv u
    have hu := u.2
    have hcard := pair.2.2.2.2.1
    let x₀ := minFix (pathB u) hcard
    have hx0_eq : x₀ = e ⟨0, by omega⟩ := by
      have h0fix : pathB u (e ⟨0, by omega⟩) = e ⟨0, by omega⟩ := by
        simp only [pathB, e, Equiv.trans_apply, Equiv.symm_apply_apply]
        congr 1
      have h1fix : pathB u (e ⟨2 * m - 1, by omega⟩) = e ⟨2 * m - 1, by omega⟩ := by
        simp only [pathB, e, Equiv.trans_apply, Equiv.symm_apply_apply]
        congr 1; ext; simp [σOdd, σOddFun]
      have h0lt1 : e ⟨0, by omega⟩ < e ⟨2 * m - 1, by omega⟩ := hu.2.2.2.1
      rcases (fix_iff_min_or_max hcard _).mp h0fix with h0a | h0b
      · exact h0a.symm
      · rcases (fix_iff_min_or_max hcard _).mp h1fix with h1a | h1b
        · exfalso
          have hlt := minFix_lt_maxFix hcard
          rw [← h0b, ← h1a] at hlt
          exact lt_asymm h0lt1 hlt
        · exfalso
          exact ne_of_lt h0lt1 (h0b.trans h1b.symm)
    have hwalk_eq : ∀ t : ℕ, ∀ ht : t < 2 * m, altWalk (pathA u) (pathB u) x₀ t = e ⟨t, ht⟩ := by
      intro t
      induction t with
      | zero => intro _; exact hx0_eq
      | succ t ih =>
        intro ht
        by_cases htpar : t % 2 = 0
        · rw [altWalk_step_even _ _ _ htpar, ih (by omega)]
          simp only [pathA, e, Equiv.trans_apply, Equiv.symm_apply_apply]
          congr 1; ext; simp [σEven, σEvenFun, htpar]
        · have ht1 : t % 2 = 1 := by omega
          rw [altWalk_step_odd _ _ _ ht1, ih (by omega)]
          simp only [pathB, e, Equiv.trans_apply, Equiv.symm_apply_apply]
          congr 1; ext
          have hne : ¬ (t = 0 ∨ t = 2 * m - 1) := by omega
          simp [σOdd, σOddFun, hne, ht1]
    apply List.ext_getElem
    · change (meanderToPathList pair).length = u.1.length
      simp [meanderToPathList, hu.1]
    · intro i h1 h2
      have hi : i < 2 * m := by
        have hlen : (meanderToPath hm (pathToMeander hm u)).1.length = 2 * m := by
          simp [meanderToPath, meanderToPathList]
        omega
      rw [← getElem!_of_lt h1, ← getElem!_of_lt h2]
      change (meanderToPathList pair)[i]! = u.1[i]!
      rw [meanderToPathList, getElem!_ofFn _ hi]
      exact congrArg Fin.val (hwalk_eq i hi)

/-! ### Part 2: Structure of `CoveredSet n k` and bijection `Bool × SemiSet r × MeanderPathSet m ≃ CoveredSet n k` -/

private def mkCoveredFn (n k : ℕ) (side : Bool) (q u : List ℕ) (i : Fin n) : ℕ :=
  let r := n + 1 - 2 * k
  if i.val = 0 then 0
  else if i.val = 1 then (if side then r else 2 * k - 1)
  else if i.val < 2 * k then
    if side then (r + 1) + u[i.val - 2]!
    else (2 * k - 2) - u[i.val - 2]!
  else
    if side then r - q[i.val - 2 * k + 1]!
    else (2 * k - 1) + q[i.val - 2 * k + 1]!

private def mkCovered (n k : ℕ) (side : Bool) (q u : List ℕ) : List ℕ :=
  List.ofFn (mkCoveredFn n k side q u)

private def splitSide (p : List ℕ) : Bool :=
  decide (p[1]! < p[2]!)

private def splitQ (n k : ℕ) (p : List ℕ) : List ℕ :=
  let r := n + 1 - 2 * k
  List.ofFn fun i : Fin r =>
    if i.val = 0 then 0
    else if splitSide p then r - p[2 * k + i.val - 1]!
    else p[2 * k + i.val - 1]! - (2 * k - 1)

private def splitU (n k : ℕ) (p : List ℕ) : List ℕ :=
  let r := n + 1 - 2 * k
  List.ofFn fun i : Fin (2 * (k - 1)) =>
    if splitSide p then p[i.val + 2]! - (r + 1)
    else (2 * k - 2) - p[i.val + 2]!

private lemma covered_separation {n k : ℕ} (hk : 2 ≤ k) (hn : 2 * k + 1 ≤ n)
    {p : List ℕ} (hp : p ∈ CoveredSet n k) :
    let r := n + 1 - 2 * k
    (splitSide p = false →
      p[1]! = 2 * k - 1 ∧
      (∀ i : ℕ, 2 ≤ i → i < 2 * k → 1 ≤ p[i]! ∧ p[i]! ≤ 2 * k - 2) ∧
      (∀ i : ℕ, 2 * k ≤ i → i < n → 2 * k ≤ p[i]! ∧ p[i]! < n) ∧
      p[2 * k - 1]! < p[2]!) ∧
    (splitSide p = true →
      p[1]! = r ∧
      (∀ i : ℕ, 2 ≤ i → i < 2 * k → r + 1 ≤ p[i]! ∧ p[i]! < n) ∧
      (∀ i : ℕ, 2 * k ≤ i → i < n → 1 ≤ p[i]! ∧ p[i]! ≤ r - 1) ∧
      p[2]! < p[2 * k - 1]!) := by
  intro r
  rcases hp with ⟨⟨hlen, hnd, hlt, hp0, hnc⟩, hcov⟩
  have hpi_lt : ∀ i : ℕ, i < n → p[i]! < n := by
    intro i hi
    have hi' : i < p.length := by omega
    rw [getElem!_of_lt hi']
    exact hlt _ (List.getElem_mem hi')
  have hpi_ne : ∀ i j : ℕ, i < n → j < n → i ≠ j → p[i]! ≠ p[j]! := by
    intro i j hi hj hne heq
    exact hne (list_nodup_inj hnd (by omega) (by omega) heq)
  have hp1_pos : 0 < p[1]! := by
    have hne := hpi_ne 1 0 (by omega) (by omega) (by omega)
    omega
  have hmid : ∀ i : ℕ, 2 ≤ i → i < 2 * k → (p[i]! < p[1]! ↔ p[2]! < p[1]!) := by
    intro i hi2 hik
    induction i with
    | zero => omega
    | succ t ih =>
      by_cases ht1 : t = 1
      · subst ht1; rfl
      · have hnot : ¬ Between p[1]! p[t]! p[t + 1]! := by
          rw [hcov t (by omega)]; omega
        have hne1 : p[t]! ≠ p[1]! := hpi_ne t 1 (by omega) (by omega) (by omega)
        have hne2 : p[t + 1]! ≠ p[1]! := hpi_ne (t + 1) 1 (by omega) (by omega) (by omega)
        have hstep : p[t + 1]! < p[1]! ↔ p[t]! < p[1]! := by
          unfold Between at hnot; omega
        exact hstep.trans (ih (by omega) (by omega))
  have hbridge : Between p[1]! p[2 * k - 1]! p[2 * k]! := by
    have hb := (hcov (2 * k - 1) (by omega)).mpr (by omega)
    have hsub : 2 * k - 1 + 1 = 2 * k := by omega
    simpa [hsub] using hb
  have hflip : p[2 * k]! < p[1]! ↔ ¬ (p[2]! < p[1]!) := by
    have h1 := hmid (2 * k - 1) (by omega) (by omega)
    have hne : p[2 * k - 1]! ≠ p[1]! := hpi_ne (2 * k - 1) 1 (by omega) (by omega) (by omega)
    have hne2 : p[2 * k]! ≠ p[1]! := hpi_ne (2 * k) 1 (by omega) (by omega) (by omega)
    unfold Between at hbridge
    omega
  have htail : ∀ i : ℕ, 2 * k ≤ i → i < n → (p[i]! < p[1]! ↔ p[2 * k]! < p[1]!) := by
    intro i hi2k hin
    induction i with
    | zero => omega
    | succ t ih =>
      by_cases hteq : t + 1 = 2 * k
      · rw [hteq]
      · have hnot : ¬ Between p[1]! p[t]! p[t + 1]! := by
          rw [hcov t (by omega)]; omega
        have hne1 : p[t]! ≠ p[1]! := hpi_ne t 1 (by omega) (by omega) (by omega)
        have hne2 : p[t + 1]! ≠ p[1]! := hpi_ne (t + 1) 1 (by omega) (by omega) (by omega)
        have hstep : p[t + 1]! < p[1]! ↔ p[t]! < p[1]! := by
          unfold Between at hnot; omega
        exact hstep.trans (ih (by omega) (by omega))
  let e : Fin n ≃ Fin n := Equiv.ofBijective
    (fun i : Fin n => ⟨p[i.val]!, hpi_lt i.val i.isLt⟩)
    (Finite.injective_iff_bijective.mp fun i j hij =>
      Fin.ext (list_nodup_inj hnd (by omega) (by omega) (congrArg Fin.val hij)))
  have hcard_lt : (Finset.univ.filter (fun i : Fin n => p[i.val]! < p[1]!)).card = p[1]! := by
    have h1 : (Finset.univ.filter (fun i : Fin n => p[i.val]! < p[1]!)).card =
        (Finset.univ.filter (fun y : Fin n => y.val < p[1]!)).card := by
      refine Finset.card_nbij (fun i => e i) ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact hi
      · intro i _ j _ hij; exact e.injective hij
      · intro y hy
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hy
        refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        have hvy : (e (e.symm y)).val = y.val := congrArg Fin.val (e.apply_symm_apply y)
        change (e (e.symm y)).val < p[1]!
        rw [hvy]; exact hy
    have h2 : (Finset.univ.filter (fun y : Fin n => y.val < p[1]!)).card =
        (Finset.range p[1]!).card := by
      refine Finset.card_nbij (fun y => y.val) ?_ ?_ ?_
      · intro y hy
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hy
        simp only [Finset.mem_coe, Finset.mem_range]
        exact hy
      · intro x _ y _ hxy; exact Fin.ext hxy
      · intro x hx
        simp only [Finset.mem_coe, Finset.mem_range] at hx
        have hxn : x < n := lt_trans hx (hpi_lt 1 (by omega))
        refine ⟨⟨x, hxn⟩, ?_, rfl⟩
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hx
    rw [h1, h2, Finset.card_range]
  have hnc_1_bridge : ¬ Crosses p[1]! p[2]! p[2 * k - 1]! p[2 * k]! := by
    have h := hnc 1 (2 * k - 1) (by omega) (by omega) (by omega)
    have hsub : 2 * k - 1 + 1 = 2 * k := by omega
    rwa [hsub] at h
  constructor
  · -- Case A: splitSide p = false, so p[2]! < p[1]!
    intro hside
    have hp2_lt : p[2]! < p[1]! := by
      have hnot : ¬ (p[1]! < p[2]!) := by
        unfold splitSide at hside; exact of_decide_eq_false hside
      have hne := hpi_ne 1 2 (by omega) (by omega) (by omega)
      omega
    have hflt : Finset.univ.filter (fun i : Fin n => p[i.val]! < p[1]!) =
        Finset.univ.filter (fun i : Fin n => i.val = 0 ∨ (2 ≤ i.val ∧ i.val < 2 * k)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hi0 : i.val = 0
      · constructor
        · intro _; exact Or.inl hi0
        · intro _; rw [hi0, hp0]; exact hp1_pos
      · by_cases hi1 : i.val = 1
        · constructor
          · intro h; rw [hi1] at h; omega
          · intro h; omega
        · by_cases hik : i.val < 2 * k
          · have h2 : 2 ≤ i.val := by omega
            constructor
            · intro _; exact Or.inr ⟨h2, hik⟩
            · intro _; exact (hmid i.val h2 hik).mpr hp2_lt
          · have hge : 2 * k ≤ i.val := by omega
            have hnotlt : ¬ (p[i.val]! < p[1]!) := by
              rw [htail i.val hge i.isLt, hflip]; exact not_not.mpr hp2_lt
            constructor
            · intro h; exact absurd h hnotlt
            · intro h; omega
    have hp1_eq : p[1]! = 2 * k - 1 := by
      rw [← hcard_lt, hflt]
      have hcnt : (Finset.univ.filter (fun i : Fin n =>
          i.val = 0 ∨ (2 ≤ i.val ∧ i.val < 2 * k))).card =
          (Finset.range (2 * k - 1)).card := by
        refine Finset.card_nbij (fun i => if i.val = 0 then 0 else i.val - 1) ?_ ?_ ?_
        · intro i hi
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          simp only [Finset.mem_coe, Finset.mem_range]
          rcases hi with h0 | ⟨h2, hk'⟩
          · simp only [h0, ↓reduceIte]; omega
          · have hne0 : i.val ≠ 0 := by omega
            simp only [hne0, ↓reduceIte]; omega
        · intro i hi j hj hij
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
          ext
          by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0 <;>
            simp only [hi0, hj0, ↓reduceIte] at hij <;> omega
        · intro x hx
          simp only [Finset.mem_coe, Finset.mem_range] at hx
          by_cases hx0 : x = 0
          · refine ⟨⟨0, by omega⟩, ?_, ?_⟩
            · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]; exact Or.inl trivial
            · simp only [↓reduceIte]; exact hx0.symm
          · refine ⟨⟨x + 1, by omega⟩, ?_, ?_⟩
            · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
              right; omega
            · have hne0 : x + 1 ≠ 0 := by omega
              simp only [hne0, ↓reduceIte]; omega
      rw [hcnt, Finset.card_range]
    refine ⟨hp1_eq, ?_, ?_, ?_⟩
    · intro i hi2 hik
      have h1 := (hmid i hi2 hik).mpr hp2_lt
      have hne0 := hpi_ne i 0 (by omega) (by omega) (by omega)
      omega
    · intro i hi2k hin
      have hnotlt : ¬ (p[i]! < p[1]!) := by
        rw [htail i hi2k hin, hflip]; exact not_not.mpr hp2_lt
      have hne1 := hpi_ne i 1 (by omega) (by omega) (by omega)
      have hlti := hpi_lt i hin
      omega
    · have hlt2 := (hmid 2 (by omega) (by omega)).mpr hp2_lt
      have hltm := (hmid (2 * k - 1) (by omega) (by omega)).mpr hp2_lt
      have hgt2k : p[1]! < p[2 * k]! := by
        have hnotlt : ¬ (p[2 * k]! < p[1]!) := by rw [hflip]; exact not_not.mpr hp2_lt
        have hne1 := hpi_ne (2 * k) 1 (by omega) (by omega) (by omega)
        omega
      have hne := hpi_ne (2 * k - 1) 2 (by omega) (by omega) (by omega)
      unfold Crosses Between at hnc_1_bridge
      omega
  · -- Case B: splitSide p = true, so p[1]! < p[2]!
    intro hside
    have hp2_gt : p[1]! < p[2]! := by
      unfold splitSide at hside; exact of_decide_eq_true hside
    have hnot_hp2_lt : ¬ (p[2]! < p[1]!) := by omega
    have hflt : Finset.univ.filter (fun i : Fin n => p[i.val]! < p[1]!) =
        Finset.univ.filter (fun i : Fin n => i.val = 0 ∨ 2 * k ≤ i.val) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hi0 : i.val = 0
      · constructor
        · intro _; exact Or.inl hi0
        · intro _; rw [hi0, hp0]; exact hp1_pos
      · by_cases hi1 : i.val = 1
        · constructor
          · intro h; rw [hi1] at h; omega
          · intro h; omega
        · by_cases hik : i.val < 2 * k
          · have h2 : 2 ≤ i.val := by omega
            have hnotlt : ¬ (p[i.val]! < p[1]!) := by
              rw [hmid i.val h2 hik]; exact hnot_hp2_lt
            constructor
            · intro h; exact absurd h hnotlt
            · intro h; omega
          · have hge : 2 * k ≤ i.val := by omega
            have hlti : p[i.val]! < p[1]! := by
              rw [htail i.val hge i.isLt, hflip]; exact hnot_hp2_lt
            constructor
            · intro _; exact Or.inr hge
            · intro _; exact hlti
    have hp1_eq : p[1]! = r := by
      rw [← hcard_lt, hflt]
      have hcnt : (Finset.univ.filter (fun i : Fin n =>
          i.val = 0 ∨ 2 * k ≤ i.val)).card = (Finset.range r).card := by
        refine Finset.card_nbij (fun i => if i.val = 0 then 0 else i.val - 2 * k + 1) ?_ ?_ ?_
        · intro i hi
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          simp only [Finset.mem_coe, Finset.mem_range]
          rcases hi with h0 | hge
          · simp only [h0, ↓reduceIte]; omega
          · have hne0 : i.val ≠ 0 := by omega
            have hil := i.isLt
            simp only [hne0, ↓reduceIte]; omega
        · intro i hi j hj hij
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
          ext
          by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0 <;>
            simp only [hi0, hj0, ↓reduceIte] at hij <;> omega
        · intro x hx
          simp only [Finset.mem_coe, Finset.mem_range] at hx
          by_cases hx0 : x = 0
          · refine ⟨⟨0, by omega⟩, ?_, ?_⟩
            · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]; exact Or.inl trivial
            · simp only [↓reduceIte]; exact hx0.symm
          · refine ⟨⟨2 * k + x - 1, by omega⟩, ?_, ?_⟩
            · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
              right; omega
            · have hne0 : 2 * k + x - 1 ≠ 0 := by omega
              simp only [hne0, ↓reduceIte]; omega
      rw [hcnt, Finset.card_range]
    refine ⟨hp1_eq, ?_, ?_, ?_⟩
    · intro i hi2 hik
      have hnotlt : ¬ (p[i]! < p[1]!) := by rw [hmid i hi2 hik]; exact hnot_hp2_lt
      have hne1 := hpi_ne i 1 (by omega) (by omega) (by omega)
      have hlti := hpi_lt i (by omega)
      omega
    · intro i hi2k hin
      have hlti : p[i]! < p[1]! := by rw [htail i hi2k hin, hflip]; exact hnot_hp2_lt
      have hne0 := hpi_ne i 0 (by omega) (by omega) (by omega)
      omega
    · have hgtm : p[1]! < p[2 * k - 1]! := by
        have hnotlt : ¬ (p[2 * k - 1]! < p[1]!) := by
          rw [hmid (2 * k - 1) (by omega) (by omega)]; exact hnot_hp2_lt
        have hne1 := hpi_ne (2 * k - 1) 1 (by omega) (by omega) (by omega)
        omega
      have hlt2k : p[2 * k]! < p[1]! := by rw [hflip]; exact hnot_hp2_lt
      have hne := hpi_ne 2 (2 * k - 1) (by omega) (by omega) (by omega)
      unfold Crosses Between at hnc_1_bridge
      omega

private lemma mkCovered_mem {n k : ℕ} (hk : 2 ≤ k) (hn : 2 * k + 1 ≤ n)
    (side : Bool) {q u : List ℕ}
    (hq : q ∈ SemiSet (n + 1 - 2 * k)) (hu : u ∈ MeanderPathSet (k - 1)) :
    mkCovered n k side q u ∈ CoveredSet n k := by
  let r := n + 1 - 2 * k
  let m := k - 1
  rcases hq with ⟨hqlen, hqnd, hqlt, hq0, hqnc⟩
  rcases hu with ⟨hulen, hund, hult, hu0lt, hunc, huunenc⟩
  have hqi_lt : ∀ i : ℕ, i < r → q[i]! < r := by
    intro i hi
    have hi' : i < q.length := by omega
    rw [getElem!_of_lt hi']
    exact hqlt _ (List.getElem_mem hi')
  have hqi_pos : ∀ i : ℕ, 0 < i → i < r → 0 < q[i]! := by
    intro i hi0 hir
    have hne : q[i]! ≠ q[0]! := by
      intro h
      have := list_nodup_inj hqnd (by omega) (by omega) h
      omega
    omega
  have hui_lt : ∀ i : ℕ, i < 2 * m → u[i]! < 2 * m := by
    intro i hi
    have hi' : i < u.length := by omega
    rw [getElem!_of_lt hi']
    exact hult _ (List.getElem_mem hi')
  let p := mkCovered n k side q u
  have hp_at : ∀ i : ℕ, ∀ hi : i < n, p[i]! = mkCoveredFn n k side q u ⟨i, hi⟩ :=
    fun i hi => getElem!_ofFn _ hi
  have hp_p0 : p[0]! = 0 := by rw [hp_at 0 (by omega)]; simp [mkCoveredFn]
  have hp_p1 : p[1]! = if side then r else 2 * k - 1 := by
    rw [hp_at 1 (by omega)]; simp [mkCoveredFn, r]
  have hp_mid : ∀ i : ℕ, 2 ≤ i → i < 2 * k →
      p[i]! = if side then (r + 1) + u[i - 2]! else (2 * k - 2) - u[i - 2]! := by
    intro i hi2 hik
    rw [hp_at i (by omega)]
    have h0 : i ≠ 0 := by omega
    have h1 : i ≠ 1 := by omega
    simp only [mkCoveredFn, h0, h1, hik, ↓reduceIte, r]
  have hp_tail : ∀ i : ℕ, 2 * k ≤ i → i < n →
      p[i]! = if side then r - q[i - 2 * k + 1]! else (2 * k - 1) + q[i - 2 * k + 1]! := by
    intro i hi2k hin
    rw [hp_at i (by omega)]
    have h0 : i ≠ 0 := by omega
    have h1 : i ≠ 1 := by omega
    have hnk : ¬ (i < 2 * k) := by omega
    simp only [mkCoveredFn, h0, h1, hnk, ↓reduceIte, r]
  have hp_mid_range : ∀ i : ℕ, 2 ≤ i → i < 2 * k →
      if side then r + 1 ≤ p[i]! ∧ p[i]! < n else 1 ≤ p[i]! ∧ p[i]! ≤ 2 * k - 2 := by
    intro i hi2 hik
    rw [hp_mid i hi2 hik]
    have h := hui_lt (i - 2) (by omega)
    cases side <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  have hp_tail_range : ∀ i : ℕ, 2 * k ≤ i → i < n →
      if side then 1 ≤ p[i]! ∧ p[i]! ≤ r - 1 else 2 * k ≤ p[i]! ∧ p[i]! < n := by
    intro i hi2k hin
    rw [hp_tail i hi2k hin]
    have h1 := hqi_pos (i - 2 * k + 1) (by omega) (by omega)
    have h2 := hqi_lt (i - 2 * k + 1) (by omega)
    cases side <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  refine ⟨⟨by simp [mkCovered], ?_, ?_, hp_p0, ?_⟩, ?_⟩
  · -- p.Nodup
    rw [mkCovered, List.nodup_ofFn]
    intro i j hij
    have hpij : p[i.val]! = p[j.val]! := by
      rw [hp_at i.val i.isLt, hp_at j.val j.isLt]; exact hij
    ext
    by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0
    · omega
    · exfalso
      rw [hi0, hp_p0] at hpij
      by_cases hj1 : j.val = 1
      · rw [hj1, hp_p1] at hpij
        cases side <;> simp only [Bool.false_eq_true, ↓reduceIte] at hpij <;> omega
      · by_cases hjk : j.val < 2 * k
        · have hr := hp_mid_range j.val (by omega) hjk
          cases side <;> simp only [Bool.false_eq_true, ↓reduceIte] at hr <;> omega
        · have hr := hp_tail_range j.val (by omega) j.isLt
          cases side <;> simp only [Bool.false_eq_true, ↓reduceIte] at hr <;> omega
    · exfalso
      rw [hj0, hp_p0] at hpij
      by_cases hi1 : i.val = 1
      · rw [hi1, hp_p1] at hpij
        cases side <;> simp only [Bool.false_eq_true, ↓reduceIte] at hpij <;> omega
      · by_cases hik : i.val < 2 * k
        · have hr := hp_mid_range i.val (by omega) hik
          cases side <;> simp only [Bool.false_eq_true, ↓reduceIte] at hr <;> omega
        · have hr := hp_tail_range i.val (by omega) i.isLt
          cases side <;> simp only [Bool.false_eq_true, ↓reduceIte] at hr <;> omega
    · by_cases hi1 : i.val = 1 <;> by_cases hj1 : j.val = 1
      · omega
      · exfalso
        rw [hi1, hp_p1] at hpij
        by_cases hjk : j.val < 2 * k
        · have hr := hp_mid_range j.val (by omega) hjk
          cases side <;> simp only [Bool.false_eq_true, ↓reduceIte] at hpij hr <;> omega
        · have hr := hp_tail_range j.val (by omega) j.isLt
          cases side <;> simp only [Bool.false_eq_true, ↓reduceIte] at hpij hr <;> omega
      · exfalso
        rw [hj1, hp_p1] at hpij
        by_cases hik : i.val < 2 * k
        · have hr := hp_mid_range i.val (by omega) hik
          cases side <;> simp only [Bool.false_eq_true, ↓reduceIte] at hpij hr <;> omega
        · have hr := hp_tail_range i.val (by omega) i.isLt
          cases side <;> simp only [Bool.false_eq_true, ↓reduceIte] at hpij hr <;> omega
      · by_cases hik : i.val < 2 * k <;> by_cases hjk : j.val < 2 * k
        · rw [hp_mid i.val (by omega) hik, hp_mid j.val (by omega) hjk] at hpij
          have hui := hui_lt (i.val - 2) (by omega)
          have huj := hui_lt (j.val - 2) (by omega)
          have hueq : u[i.val - 2]! = u[j.val - 2]! := by
            cases side <;> simp only [Bool.false_eq_true, ↓reduceIte] at hpij <;> omega
          have hidx := list_nodup_inj hund (by omega) (by omega) hueq
          omega
        · exfalso
          have hri := hp_mid_range i.val (by omega) hik
          have hrj := hp_tail_range j.val (by omega) j.isLt
          cases side <;> simp only [Bool.false_eq_true, ↓reduceIte] at hri hrj <;> omega
        · exfalso
          have hri := hp_tail_range i.val (by omega) i.isLt
          have hrj := hp_mid_range j.val (by omega) hjk
          cases side <;> simp only [Bool.false_eq_true, ↓reduceIte] at hri hrj <;> omega
        · rw [hp_tail i.val (by omega) i.isLt, hp_tail j.val (by omega) j.isLt] at hpij
          have hqi := hqi_lt (i.val - 2 * k + 1) (by omega)
          have hqj := hqi_lt (j.val - 2 * k + 1) (by omega)
          have hqeq : q[i.val - 2 * k + 1]! = q[j.val - 2 * k + 1]! := by
            cases side <;> simp only [Bool.false_eq_true, ↓reduceIte] at hpij <;> omega
          have hidx := list_nodup_inj hqnd (by omega) (by omega) hqeq
          omega
  · -- ∀ x ∈ p, x < n
    intro x hx
    rw [mkCovered, List.mem_ofFn] at hx
    rcases hx with ⟨i, rfl⟩
    rw [← hp_at i.val i.isLt]
    by_cases hi0 : i.val = 0
    · rw [hi0, hp_p0]; omega
    · by_cases hi1 : i.val = 1
      · rw [hi1, hp_p1]; cases side <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
      · by_cases hik : i.val < 2 * k
        · have hr := hp_mid_range i.val (by omega) hik
          cases side <;> simp only [Bool.false_eq_true, ↓reduceIte] at hr <;> omega
        · have hr := hp_tail_range i.val (by omega) i.isLt
          cases side <;> simp only [Bool.false_eq_true, ↓reduceIte] at hr <;> omega
  · -- Noncrossing of arcs of same parity
    intro i j hi hj hpar
    by_cases hip : i % 2 = 0
    · -- EVEN arcs
      have hjp : j % 2 = 0 := by omega
      have h0_any : ∀ t : ℕ, 2 ≤ t → t + 1 < n → t % 2 = 0 →
          ¬ Crosses p[0]! p[1]! p[t]! p[t + 1]! := by
        intro t ht2 htn htp
        rw [hp_p0, hp_p1]
        by_cases htk : t < 2 * k
        · have hr1 := hp_mid_range t ht2 htk
          have hr2 := hp_mid_range (t + 1) (by omega) (by omega)
          cases side <;> simp only [Bool.false_eq_true, ↓reduceIte] at hr1 hr2 ⊢
          · exact not_crosses_of_nested _ _ _ _ (by omega) (by omega) (by omega) (by omega)
          · exact not_crosses_of_le_le _ _ _ _ r (by omega) (by omega) (by omega) (by omega)
        · have hr1 := hp_tail_range t (by omega) (by omega)
          have hr2 := hp_tail_range (t + 1) (by omega) (by omega)
          cases side <;> simp only [Bool.false_eq_true, ↓reduceIte] at hr1 hr2 ⊢
          · exact not_crosses_of_le_le _ _ _ _ (2 * k - 1) (by omega) (by omega) (by omega) (by omega)
          · exact not_crosses_of_nested _ _ _ _ (by omega) (by omega) (by omega) (by omega)
      have hmid_tail : ∀ s t : ℕ, 2 ≤ s → s + 1 < 2 * k → 2 * k ≤ t → t + 1 < n →
          ¬ Crosses p[s]! p[s + 1]! p[t]! p[t + 1]! := by
        intro s t hs2 hsk ht2k htn
        have hrs1 := hp_mid_range s hs2 (by omega)
        have hrs2 := hp_mid_range (s + 1) (by omega) hsk
        have hrt1 := hp_tail_range t ht2k (by omega)
        have hrt2 := hp_tail_range (t + 1) (by omega) htn
        cases side <;> simp only [Bool.false_eq_true, ↓reduceIte] at hrs1 hrs2 hrt1 hrt2
        · exact not_crosses_of_le_le _ _ _ _ (2 * k - 1) (by omega) (by omega) (by omega) (by omega)
        · rw [crosses_symm]
          exact not_crosses_of_le_le _ _ _ _ r (by omega) (by omega) (by omega) (by omega)
      by_cases hi0 : i = 0
      · subst hi0
        by_cases hj0 : j = 0
        · subst hj0; exact crosses_refl _ _
        · exact h0_any j (by omega) hj hjp
      · by_cases hj0 : j = 0
        · subst hj0; rw [crosses_symm]; exact h0_any i (by omega) hi hip
        · by_cases hik : i < 2 * k <;> by_cases hjk : j < 2 * k
          · rw [hp_mid i (by omega) hik, hp_mid (i + 1) (by omega) (by omega),
                hp_mid j (by omega) hjk, hp_mid (j + 1) (by omega) (by omega)]
            have hi1 : i + 1 - 2 = (i - 2) + 1 := by omega
            have hj1 : j + 1 - 2 = (j - 2) + 1 := by omega
            rw [hi1, hj1]
            have h1 := hui_lt (i - 2) (by omega)
            have h2 := hui_lt ((i - 2) + 1) (by omega)
            have h3 := hui_lt (j - 2) (by omega)
            have h4 := hui_lt ((j - 2) + 1) (by omega)
            have hnc_u := hunc (i - 2) (j - 2) (by omega) (by omega) (by omega)
            cases side <;> simp only [Bool.false_eq_true, ↓reduceIte]
            · rwa [crosses_sub_right (2 * k - 2) _ _ _ _ (by omega) (by omega) (by omega) (by omega)]
            · rwa [crosses_add_left]
          · exact hmid_tail i j (by omega) (by omega) (by omega) hj
          · rw [crosses_symm]; exact hmid_tail j i (by omega) (by omega) (by omega) hi
          · rw [hp_tail i (by omega) (by omega), hp_tail (i + 1) (by omega) hi,
                hp_tail j (by omega) (by omega), hp_tail (j + 1) (by omega) hj]
            have hi1 : i + 1 - 2 * k + 1 = (i - 2 * k + 1) + 1 := by omega
            have hj1 : j + 1 - 2 * k + 1 = (j - 2 * k + 1) + 1 := by omega
            rw [hi1, hj1]
            have h1 := hqi_lt (i - 2 * k + 1) (by omega)
            have h2 := hqi_lt ((i - 2 * k + 1) + 1) (by omega)
            have h3 := hqi_lt (j - 2 * k + 1) (by omega)
            have h4 := hqi_lt ((j - 2 * k + 1) + 1) (by omega)
            have hnc_q := hqnc (i - 2 * k + 1) (j - 2 * k + 1) (by omega) (by omega) (by omega)
            cases side <;> simp only [Bool.false_eq_true, ↓reduceIte]
            · rwa [crosses_add_left]
            · rwa [crosses_sub_right r _ _ _ _ (by omega) (by omega) (by omega) (by omega)]
    · -- ODD arcs
      have hip1 : i % 2 = 1 := by omega
      have hjp1 : j % 2 = 1 := by omega
      have h1_mid : ∀ t : ℕ, 3 ≤ t → t + 1 < 2 * k → t % 2 = 1 →
          ¬ Crosses p[1]! p[2]! p[t]! p[t + 1]! := by
        intro t ht3 htk htp
        rw [crosses_symm, crosses_comm_right, hp_p1, hp_mid 2 (by omega) (by omega),
            hp_mid t (by omega) (by omega), hp_mid (t + 1) (by omega) htk]
        have ht1 : t + 1 - 2 = (t - 2) + 1 := by omega
        rw [ht1, Nat.sub_self]
        have h0 := hui_lt 0 (by omega)
        have h1 := hui_lt (t - 2) (by omega)
        have h2 := hui_lt ((t - 2) + 1) (by omega)
        have hun := (huunenc (t - 2) (by omega) (by omega)).1
        cases side <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · rw [crosses_endpoint_lt _ _ _ _ (2 * k - 1) (by omega) (by omega) (by omega)]
          rwa [between_sub_right (2 * k - 2) _ _ _ (by omega) (by omega) (by omega)]
        · rw [crosses_endpoint_gt _ _ _ _ r (by omega) (by omega) (by omega)]
          rwa [between_add_left]
      have h1_bridge : ¬ Crosses p[1]! p[2]! p[2 * k - 1]! p[2 * k]! := by
        rw [hp_p1, hp_mid 2 (by omega) (by omega),
            hp_mid (2 * k - 1) (by omega) (by omega),
            hp_tail (2 * k) (by omega) (by omega)]
        have hsub1 : 2 * k - 1 - 2 = 2 * m - 1 := by omega
        have hsub2 : 2 * k - 2 * k + 1 = 1 := by omega
        rw [hsub1, hsub2, Nat.sub_self]
        have h0 := hui_lt 0 (by omega)
        have hm1 := hui_lt (2 * m - 1) (by omega)
        have hu0lt' : u[0]! < u[2 * m - 1]! := hu0lt
        have hq1_pos := hqi_pos 1 (by omega) (by omega)
        have hq1_lt := hqi_lt 1 (by omega)
        cases side <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · rw [crosses_symm]
          exact not_crosses_of_nested _ _ _ _ (by omega) (by omega) (by omega) (by omega)
        · rw [crosses_symm, crosses_comm_left]
          exact not_crosses_of_nested _ _ _ _ (by omega) (by omega) (by omega) (by omega)
      have h1_tail : ∀ t : ℕ, 2 * k + 1 ≤ t → t + 1 < n →
          ¬ Crosses p[1]! p[2]! p[t]! p[t + 1]! := by
        intro t ht2k htn
        rw [hp_p1]
        have hr2 := hp_mid_range 2 (by omega) (by omega)
        have hrt1 := hp_tail_range t (by omega) (by omega)
        have hrt2 := hp_tail_range (t + 1) (by omega) htn
        cases side <;> simp only [Bool.false_eq_true, ↓reduceIte] at hr2 hrt1 hrt2 ⊢
        · exact not_crosses_of_le_le _ _ _ _ (2 * k - 1) (by omega) (by omega) (by omega) (by omega)
        · rw [crosses_symm]
          exact not_crosses_of_le_le _ _ _ _ r (by omega) (by omega) (by omega) (by omega)
      have hmid_bridge : ∀ t : ℕ, 3 ≤ t → t + 1 < 2 * k → t % 2 = 1 →
          ¬ Crosses p[t]! p[t + 1]! p[2 * k - 1]! p[2 * k]! := by
        intro t ht3 htk htp
        have hrt := hp_tail_range (2 * k) (by omega) (by omega)
        rw [hp_mid t (by omega) (by omega), hp_mid (t + 1) (by omega) htk,
            hp_mid (2 * k - 1) (by omega) (by omega)]
        have ht1 : t + 1 - 2 = (t - 2) + 1 := by omega
        have hsub1 : 2 * k - 1 - 2 = 2 * m - 1 := by omega
        rw [ht1, hsub1]
        have h1 := hui_lt (t - 2) (by omega)
        have h2 := hui_lt ((t - 2) + 1) (by omega)
        have hm1 := hui_lt (2 * m - 1) (by omega)
        have hun := (huunenc (t - 2) (by omega) (by omega)).2
        cases side <;> simp only [Bool.false_eq_true, ↓reduceIte] at hrt ⊢
        · rw [crosses_endpoint_lt _ _ _ _ (2 * k - 1) (by omega) (by omega) (by omega)]
          rwa [between_sub_right (2 * k - 2) _ _ _ (by omega) (by omega) (by omega)]
        · rw [crosses_endpoint_gt _ _ _ _ r (by omega) (by omega) (by omega)]
          rwa [between_add_left]
      have hmid_tail : ∀ s t : ℕ, 3 ≤ s → s + 1 < 2 * k → 2 * k + 1 ≤ t → t + 1 < n →
          ¬ Crosses p[s]! p[s + 1]! p[t]! p[t + 1]! := by
        intro s t hs3 hsk ht2k htn
        have hrs1 := hp_mid_range s (by omega) (by omega)
        have hrs2 := hp_mid_range (s + 1) (by omega) hsk
        have hrt1 := hp_tail_range t (by omega) (by omega)
        have hrt2 := hp_tail_range (t + 1) (by omega) htn
        cases side <;> simp only [Bool.false_eq_true, ↓reduceIte] at hrs1 hrs2 hrt1 hrt2
        · exact not_crosses_of_le_le _ _ _ _ (2 * k - 1) (by omega) (by omega) (by omega) (by omega)
        · rw [crosses_symm]
          exact not_crosses_of_le_le _ _ _ _ r (by omega) (by omega) (by omega) (by omega)
      have hbridge_tail : ∀ t : ℕ, 2 * k + 1 ≤ t → t + 1 < n → t % 2 = 1 →
          ¬ Crosses p[2 * k - 1]! p[2 * k]! p[t]! p[t + 1]! := by
        intro t ht2k htn htp
        have hrm := hp_mid_range (2 * k - 1) (by omega) (by omega)
        rw [hp_tail (2 * k) (by omega) (by omega),
            hp_tail t (by omega) (by omega), hp_tail (t + 1) (by omega) htn]
        have hsub0 : 2 * k - 2 * k + 1 = 1 := by omega
        have ht1 : t + 1 - 2 * k + 1 = (t - 2 * k + 1) + 1 := by omega
        rw [hsub0, ht1]
        have hq1_pos := hqi_pos 1 (by omega) (by omega)
        have hq1_lt := hqi_lt 1 (by omega)
        have hqt_pos := hqi_pos (t - 2 * k + 1) (by omega) (by omega)
        have hqt_lt := hqi_lt (t - 2 * k + 1) (by omega)
        have hqt1_pos := hqi_pos ((t - 2 * k + 1) + 1) (by omega) (by omega)
        have hqt1_lt := hqi_lt ((t - 2 * k + 1) + 1) (by omega)
        have hnc_q := hqnc 0 (t - 2 * k + 1) (by omega) (by omega) (by omega)
        cases side <;> simp only [Bool.false_eq_true, ↓reduceIte] at hrm ⊢
        · rw [crosses_replace_min _ ((2 * k - 1) + q[0]!) _ _ _
              (by omega) (by omega) (by omega) (by omega)]
          rwa [crosses_add_left]
        · rw [crosses_replace_max _ (r - q[0]!) _ _ _
              (by omega) (by omega) (by omega) (by omega)]
          rwa [crosses_sub_right r _ _ _ _ (by omega) (by omega) (by omega) (by omega)]
      have h2k_sub : 2 * k - 1 + 1 = 2 * k := by omega
      by_cases hi1 : i = 1
      · subst hi1
        by_cases hj1 : j = 1
        · subst hj1; exact crosses_refl _ _
        · by_cases hjm : j + 1 < 2 * k
          · exact h1_mid j (by omega) hjm hjp1
          · by_cases hjb : j = 2 * k - 1
            · subst hjb; rw [h2k_sub]; exact h1_bridge
            · exact h1_tail j (by omega) hj
      · by_cases hj1 : j = 1
        · subst hj1; rw [crosses_symm]
          by_cases him : i + 1 < 2 * k
          · exact h1_mid i (by omega) him hip1
          · by_cases hib : i = 2 * k - 1
            · subst hib; rw [h2k_sub]; exact h1_bridge
            · exact h1_tail i (by omega) hi
        · by_cases him : i + 1 < 2 * k <;> by_cases hjm : j + 1 < 2 * k
          · rw [hp_mid i (by omega) (by omega), hp_mid (i + 1) (by omega) him,
                hp_mid j (by omega) (by omega), hp_mid (j + 1) (by omega) hjm]
            have hi1' : i + 1 - 2 = (i - 2) + 1 := by omega
            have hj1' : j + 1 - 2 = (j - 2) + 1 := by omega
            rw [hi1', hj1']
            have h1 := hui_lt (i - 2) (by omega)
            have h2 := hui_lt ((i - 2) + 1) (by omega)
            have h3 := hui_lt (j - 2) (by omega)
            have h4 := hui_lt ((j - 2) + 1) (by omega)
            have hnc_u := hunc (i - 2) (j - 2) (by omega) (by omega) (by omega)
            cases side <;> simp only [Bool.false_eq_true, ↓reduceIte]
            · rwa [crosses_sub_right (2 * k - 2) _ _ _ _ (by omega) (by omega) (by omega) (by omega)]
            · rwa [crosses_add_left]
          · by_cases hjb : j = 2 * k - 1
            · subst hjb; rw [h2k_sub]; exact hmid_bridge i (by omega) him hip1
            · exact hmid_tail i j (by omega) him (by omega) hj
          · rw [crosses_symm]
            by_cases hib : i = 2 * k - 1
            · subst hib; rw [h2k_sub]; exact hmid_bridge j (by omega) hjm hjp1
            · exact hmid_tail j i (by omega) hjm (by omega) hi
          · by_cases hib : i = 2 * k - 1 <;> by_cases hjb : j = 2 * k - 1
            · subst hib; subst hjb; exact crosses_refl _ _
            · subst hib; rw [h2k_sub]; exact hbridge_tail j (by omega) hj hjp1
            · subst hjb; rw [crosses_symm, h2k_sub]; exact hbridge_tail i (by omega) hi hip1
            · rw [hp_tail i (by omega) (by omega), hp_tail (i + 1) (by omega) hi,
                  hp_tail j (by omega) (by omega), hp_tail (j + 1) (by omega) hj]
              have hi1' : i + 1 - 2 * k + 1 = (i - 2 * k + 1) + 1 := by omega
              have hj1' : j + 1 - 2 * k + 1 = (j - 2 * k + 1) + 1 := by omega
              rw [hi1', hj1']
              have h1 := hqi_lt (i - 2 * k + 1) (by omega)
              have h2 := hqi_lt ((i - 2 * k + 1) + 1) (by omega)
              have h3 := hqi_lt (j - 2 * k + 1) (by omega)
              have h4 := hqi_lt ((j - 2 * k + 1) + 1) (by omega)
              have hnc_q := hqnc (i - 2 * k + 1) (j - 2 * k + 1) (by omega) (by omega) (by omega)
              cases side <;> simp only [Bool.false_eq_true, ↓reduceIte]
              · rwa [crosses_add_left]
              · rwa [crosses_sub_right r _ _ _ _ (by omega) (by omega) (by omega) (by omega)]
  · -- Unique covering arc: Between p[1]! p[i]! p[i + 1]! ↔ i + 1 = 2 * k
    intro i hi
    change Between p[1]! p[i]! p[i + 1]! ↔ i + 1 = 2 * k
    rw [hp_p1]
    by_cases hi0 : i = 0
    · subst hi0; rw [hp_p0, hp_p1]; unfold Between; omega
    · by_cases hi1 : i = 1
      · subst hi1; rw [hp_p1]; unfold Between; omega
      · by_cases him : i + 1 < 2 * k
        · have hr1 := hp_mid_range i (by omega) (by omega)
          have hr2 := hp_mid_range (i + 1) (by omega) him
          cases side <;> simp only [Bool.false_eq_true, ↓reduceIte] at hr1 hr2 ⊢ <;>
            unfold Between <;> omega
        · by_cases hib : i + 1 = 2 * k
          · have hrm := hp_mid_range i (by omega) (by omega)
            have hrt := hp_tail_range (i + 1) (by omega) hi
            cases side <;> simp only [Bool.false_eq_true, ↓reduceIte] at hrm hrt ⊢ <;>
              unfold Between <;> omega
          · have hr1 := hp_tail_range i (by omega) (by omega)
            have hr2 := hp_tail_range (i + 1) (by omega) hi
            cases side <;> simp only [Bool.false_eq_true, ↓reduceIte] at hr1 hr2 ⊢ <;>
              unfold Between <;> omega

private lemma splitQ_mem {n k : ℕ} (hk : 2 ≤ k) (hn : 2 * k + 1 ≤ n)
    {p : List ℕ} (hp : p ∈ CoveredSet n k) :
    splitQ n k p ∈ SemiSet (n + 1 - 2 * k) := by
  let r := n + 1 - 2 * k
  have hsep := covered_separation hk hn hp
  rcases hp with ⟨⟨hlen, hnd, hlt, hp0, hnc⟩, hcov⟩
  let q := splitQ n k p
  have hq_at : ∀ i : ℕ, ∀ hi : i < r,
      q[i]! = if i = 0 then 0 else if splitSide p then r - p[2 * k + i - 1]!
        else p[2 * k + i - 1]! - (2 * k - 1) :=
    fun i hi => getElem!_ofFn _ hi
  refine ⟨by simp [splitQ], ?_, ?_, ?_, ?_⟩
  · -- q.Nodup
    rw [splitQ, List.nodup_ofFn]
    intro i j hij
    ext
    by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0
    · omega
    · exfalso
      cases hs : splitSide p
      · have hr := (hsep.1 hs).2.2.1 (2 * k + j.val - 1) (by omega) (by omega)
        simp only [hi0, hj0, hs, Bool.false_eq_true, ↓reduceIte] at hij; omega
      · have hr := (hsep.2 hs).2.2.1 (2 * k + j.val - 1) (by omega) (by omega)
        simp only [hi0, hj0, hs, ↓reduceIte] at hij; omega
    · exfalso
      cases hs : splitSide p
      · have hr := (hsep.1 hs).2.2.1 (2 * k + i.val - 1) (by omega) (by omega)
        simp only [hi0, hj0, hs, Bool.false_eq_true, ↓reduceIte] at hij; omega
      · have hr := (hsep.2 hs).2.2.1 (2 * k + i.val - 1) (by omega) (by omega)
        simp only [hi0, hj0, hs, ↓reduceIte] at hij; omega
    · cases hs : splitSide p
      · have hri := (hsep.1 hs).2.2.1 (2 * k + i.val - 1) (by omega) (by omega)
        have hrj := (hsep.1 hs).2.2.1 (2 * k + j.val - 1) (by omega) (by omega)
        simp only [hi0, hj0, hs, Bool.false_eq_true, ↓reduceIte] at hij
        have hpeq : p[2 * k + i.val - 1]! = p[2 * k + j.val - 1]! := by omega
        have hidx := list_nodup_inj hnd (by omega) (by omega) hpeq
        omega
      · have hri := (hsep.2 hs).2.2.1 (2 * k + i.val - 1) (by omega) (by omega)
        have hrj := (hsep.2 hs).2.2.1 (2 * k + j.val - 1) (by omega) (by omega)
        simp only [hi0, hj0, hs, ↓reduceIte] at hij
        have hpeq : p[2 * k + i.val - 1]! = p[2 * k + j.val - 1]! := by omega
        have hidx := list_nodup_inj hnd (by omega) (by omega) hpeq
        omega
  · -- ∀ x ∈ q, x < r
    intro x hx
    rw [splitQ, List.mem_ofFn] at hx
    rcases hx with ⟨i, rfl⟩
    by_cases hi0 : i.val = 0
    · simp only [hi0, ↓reduceIte]; omega
    · cases hs : splitSide p
      · have hr := (hsep.1 hs).2.2.1 (2 * k + i.val - 1) (by omega) (by omega)
        simp only [hi0, Bool.false_eq_true, ↓reduceIte]; omega
      · have hr := (hsep.2 hs).2.2.1 (2 * k + i.val - 1) (by omega) (by omega)
        simp only [hi0, ↓reduceIte]; omega
  · rw [hq_at 0 (by omega)]; simp only [↓reduceIte]
  · -- Noncrossing of q
    intro i j hi hj hpar
    have h0_any : ∀ t : ℕ, 2 ≤ t → t + 1 < r → t % 2 = 0 →
        ¬ Crosses q[0]! q[1]! q[t]! q[t + 1]! := by
      intro t ht2 htr htp
      rw [hq_at 0 (by omega), hq_at 1 (by omega), hq_at t (by omega), hq_at (t + 1) (by omega)]
      have hnc_p := hnc (2 * k - 1) (2 * k + t - 1) (by omega) (by omega) (by omega)
      have hs1 : 2 * k - 1 + 1 = 2 * k := by omega
      have hs2 : 2 * k + t - 1 + 1 = 2 * k + (t + 1) - 1 := by omega
      rw [hs1, hs2] at hnc_p
      have ht0 : t ≠ 0 := by omega
      have ht10 : t + 1 ≠ 0 := by omega
      have h10 : (1 : ℕ) ≠ 0 := by omega
      have hs0 : 2 * k + 1 - 1 = 2 * k := by omega
      cases hs : splitSide p
      · have hrm := (hsep.1 hs).2.1 (2 * k - 1) (by omega) (by omega)
        have hrt0 := (hsep.1 hs).2.2.1 (2 * k) (by omega) (by omega)
        have hrt1 := (hsep.1 hs).2.2.1 (2 * k + t - 1) (by omega) (by omega)
        have hrt2 := (hsep.1 hs).2.2.1 (2 * k + (t + 1) - 1) (by omega) (by omega)
        simp only [↓reduceIte, h10, ht0, ht10, Bool.false_eq_true, hs0]
        rw [← crosses_add_left (2 * k - 1)]
        have ha0 : 2 * k - 1 + 0 = 2 * k - 1 := by omega
        have ha1 : 2 * k - 1 + (p[2 * k]! - (2 * k - 1)) = p[2 * k]! := by omega
        have ha2 : 2 * k - 1 + (p[2 * k + t - 1]! - (2 * k - 1)) = p[2 * k + t - 1]! := by omega
        have ha3 : 2 * k - 1 + (p[2 * k + (t + 1) - 1]! - (2 * k - 1)) =
            p[2 * k + (t + 1) - 1]! := by omega
        rw [ha0, ha1, ha2, ha3]
        rwa [crosses_replace_min (2 * k - 1) p[2 * k - 1]! _ _ _
          (by omega) (by omega) (by omega) (by omega)]
      · have hrm := (hsep.2 hs).2.1 (2 * k - 1) (by omega) (by omega)
        have hrt0 := (hsep.2 hs).2.2.1 (2 * k) (by omega) (by omega)
        have hrt1 := (hsep.2 hs).2.2.1 (2 * k + t - 1) (by omega) (by omega)
        have hrt2 := (hsep.2 hs).2.2.1 (2 * k + (t + 1) - 1) (by omega) (by omega)
        simp only [↓reduceIte, h10, ht0, ht10, hs0]
        rw [← crosses_sub_right r _ _ _ _ (by omega) (by omega) (by omega) (by omega)]
        have ha0 : r - 0 = r := by omega
        have ha1 : r - (r - p[2 * k]!) = p[2 * k]! := by omega
        have ha2 : r - (r - p[2 * k + t - 1]!) = p[2 * k + t - 1]! := by omega
        have ha3 : r - (r - p[2 * k + (t + 1) - 1]!) = p[2 * k + (t + 1) - 1]! := by omega
        rw [ha0, ha1, ha2, ha3]
        rwa [crosses_replace_max r p[2 * k - 1]! _ _ _
          (by omega) (by omega) (by omega) (by omega)]
    by_cases hi0 : i = 0
    · subst hi0
      by_cases hj0 : j = 0
      · subst hj0; exact crosses_refl _ _
      · exact h0_any j (by omega) hj (by omega)
    · by_cases hj0 : j = 0
      · subst hj0; rw [crosses_symm]; exact h0_any i (by omega) hi (by omega)
      · rw [hq_at i (by omega), hq_at (i + 1) (by omega),
            hq_at j (by omega), hq_at (j + 1) (by omega)]
        have hnc_p := hnc (2 * k + i - 1) (2 * k + j - 1) (by omega) (by omega) (by omega)
        have hs1 : 2 * k + i - 1 + 1 = 2 * k + (i + 1) - 1 := by omega
        have hs2 : 2 * k + j - 1 + 1 = 2 * k + (j + 1) - 1 := by omega
        rw [hs1, hs2] at hnc_p
        have hi10 : i + 1 ≠ 0 := by omega
        have hj10 : j + 1 ≠ 0 := by omega
        cases hs : splitSide p
        · have h1 := (hsep.1 hs).2.2.1 (2 * k + i - 1) (by omega) (by omega)
          have h2 := (hsep.1 hs).2.2.1 (2 * k + (i + 1) - 1) (by omega) (by omega)
          have h3 := (hsep.1 hs).2.2.1 (2 * k + j - 1) (by omega) (by omega)
          have h4 := (hsep.1 hs).2.2.1 (2 * k + (j + 1) - 1) (by omega) (by omega)
          simp only [hi0, hj0, hi10, hj10, Bool.false_eq_true, ↓reduceIte]
          rw [← crosses_add_left (2 * k - 1)]
          have ha1 : 2 * k - 1 + (p[2 * k + i - 1]! - (2 * k - 1)) = p[2 * k + i - 1]! := by omega
          have ha2 : 2 * k - 1 + (p[2 * k + (i + 1) - 1]! - (2 * k - 1)) =
              p[2 * k + (i + 1) - 1]! := by omega
          have ha3 : 2 * k - 1 + (p[2 * k + j - 1]! - (2 * k - 1)) = p[2 * k + j - 1]! := by omega
          have ha4 : 2 * k - 1 + (p[2 * k + (j + 1) - 1]! - (2 * k - 1)) =
              p[2 * k + (j + 1) - 1]! := by omega
          rw [ha1, ha2, ha3, ha4]; exact hnc_p
        · have h1 := (hsep.2 hs).2.2.1 (2 * k + i - 1) (by omega) (by omega)
          have h2 := (hsep.2 hs).2.2.1 (2 * k + (i + 1) - 1) (by omega) (by omega)
          have h3 := (hsep.2 hs).2.2.1 (2 * k + j - 1) (by omega) (by omega)
          have h4 := (hsep.2 hs).2.2.1 (2 * k + (j + 1) - 1) (by omega) (by omega)
          simp only [hi0, hj0, hi10, hj10, ↓reduceIte]
          rw [← crosses_sub_right r _ _ _ _ (by omega) (by omega) (by omega) (by omega)]
          have ha1 : r - (r - p[2 * k + i - 1]!) = p[2 * k + i - 1]! := by omega
          have ha2 : r - (r - p[2 * k + (i + 1) - 1]!) = p[2 * k + (i + 1) - 1]! := by omega
          have ha3 : r - (r - p[2 * k + j - 1]!) = p[2 * k + j - 1]! := by omega
          have ha4 : r - (r - p[2 * k + (j + 1) - 1]!) = p[2 * k + (j + 1) - 1]! := by omega
          rw [ha1, ha2, ha3, ha4]; exact hnc_p

private lemma splitU_mem {n k : ℕ} (hk : 2 ≤ k) (hn : 2 * k + 1 ≤ n)
    {p : List ℕ} (hp : p ∈ CoveredSet n k) :
    splitU n k p ∈ MeanderPathSet (k - 1) := by
  let r := n + 1 - 2 * k
  let m := k - 1
  have hsep := covered_separation hk hn hp
  rcases hp with ⟨⟨hlen, hnd, hlt, hp0, hnc⟩, hcov⟩
  let u := splitU n k p
  have hu_at : ∀ i : ℕ, ∀ hi : i < 2 * m,
      u[i]! = if splitSide p then p[i + 2]! - (r + 1) else (2 * k - 2) - p[i + 2]! :=
    fun i hi => getElem!_ofFn _ hi
  refine ⟨by simp [splitU], ?_, ?_, ?_, ?_, ?_⟩
  · -- u.Nodup
    rw [splitU, List.nodup_ofFn]
    intro i j hij
    ext
    cases hs : splitSide p
    · have hri := (hsep.1 hs).2.1 (i.val + 2) (by omega) (by omega)
      have hrj := (hsep.1 hs).2.1 (j.val + 2) (by omega) (by omega)
      simp only [hs, Bool.false_eq_true, ↓reduceIte] at hij
      have hpeq : p[i.val + 2]! = p[j.val + 2]! := by omega
      have hidx := list_nodup_inj hnd (by omega) (by omega) hpeq
      omega
    · have hri := (hsep.2 hs).2.1 (i.val + 2) (by omega) (by omega)
      have hrj := (hsep.2 hs).2.1 (j.val + 2) (by omega) (by omega)
      simp only [hs, ↓reduceIte] at hij
      have hpeq : p[i.val + 2]! = p[j.val + 2]! := by omega
      have hidx := list_nodup_inj hnd (by omega) (by omega) hpeq
      omega
  · -- ∀ x ∈ u, x < 2 * m
    intro x hx
    rw [splitU, List.mem_ofFn] at hx
    rcases hx with ⟨i, rfl⟩
    cases hs : splitSide p
    · have hr := (hsep.1 hs).2.1 (i.val + 2) (by omega) (by omega)
      simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · have hr := (hsep.2 hs).2.1 (i.val + 2) (by omega) (by omega)
      simp only [↓reduceIte]; omega
  · -- u[0]! < u[2 * m - 1]!
    rw [hu_at 0 (by omega), hu_at (2 * m - 1) (by omega)]
    have hsub : 2 * m - 1 + 2 = 2 * k - 1 := by omega
    rw [hsub, Nat.zero_add]
    cases hs : splitSide p
    · have h1 := (hsep.1 hs).2.1 2 (by omega) (by omega)
      have h2 := (hsep.1 hs).2.1 (2 * k - 1) (by omega) (by omega)
      have hord := (hsep.1 hs).2.2.2
      simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · have h1 := (hsep.2 hs).2.1 2 (by omega) (by omega)
      have h2 := (hsep.2 hs).2.1 (2 * k - 1) (by omega) (by omega)
      have hord := (hsep.2 hs).2.2.2
      simp only [↓reduceIte]; omega
  · -- Noncrossing of u
    intro i j hi hj hpar
    rw [hu_at i (by omega), hu_at (i + 1) (by omega),
        hu_at j (by omega), hu_at (j + 1) (by omega)]
    have hnc_p := hnc (i + 2) (j + 2) (by omega) (by omega) (by omega)
    have hs1 : i + 2 + 1 = i + 1 + 2 := by omega
    have hs2 : j + 2 + 1 = j + 1 + 2 := by omega
    rw [hs1, hs2] at hnc_p
    cases hs : splitSide p
    · have h1 := (hsep.1 hs).2.1 (i + 2) (by omega) (by omega)
      have h2 := (hsep.1 hs).2.1 (i + 1 + 2) (by omega) (by omega)
      have h3 := (hsep.1 hs).2.1 (j + 2) (by omega) (by omega)
      have h4 := (hsep.1 hs).2.1 (j + 1 + 2) (by omega) (by omega)
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [← crosses_sub_right (2 * k - 2) _ _ _ _ (by omega) (by omega) (by omega) (by omega)]
      have ha1 : 2 * k - 2 - (2 * k - 2 - p[i + 2]!) = p[i + 2]! := by omega
      have ha2 : 2 * k - 2 - (2 * k - 2 - p[i + 1 + 2]!) = p[i + 1 + 2]! := by omega
      have ha3 : 2 * k - 2 - (2 * k - 2 - p[j + 2]!) = p[j + 2]! := by omega
      have ha4 : 2 * k - 2 - (2 * k - 2 - p[j + 1 + 2]!) = p[j + 1 + 2]! := by omega
      rw [ha1, ha2, ha3, ha4]; exact hnc_p
    · have h1 := (hsep.2 hs).2.1 (i + 2) (by omega) (by omega)
      have h2 := (hsep.2 hs).2.1 (i + 1 + 2) (by omega) (by omega)
      have h3 := (hsep.2 hs).2.1 (j + 2) (by omega) (by omega)
      have h4 := (hsep.2 hs).2.1 (j + 1 + 2) (by omega) (by omega)
      simp only [↓reduceIte]
      rw [← crosses_add_left (r + 1)]
      have ha1 : r + 1 + (p[i + 2]! - (r + 1)) = p[i + 2]! := by omega
      have ha2 : r + 1 + (p[i + 1 + 2]! - (r + 1)) = p[i + 1 + 2]! := by omega
      have ha3 : r + 1 + (p[j + 2]! - (r + 1)) = p[j + 2]! := by omega
      have ha4 : r + 1 + (p[j + 1 + 2]! - (r + 1)) = p[j + 1 + 2]! := by omega
      rw [ha1, ha2, ha3, ha4]; exact hnc_p
  · -- Endpoints u[0]! and u[2 * m - 1]! are unenclosed by odd arcs of u
    intro j hj hjp
    rw [hu_at 0 (by omega), hu_at (2 * m - 1) (by omega),
        hu_at j (by omega), hu_at (j + 1) (by omega)]
    have hsub : 2 * m - 1 + 2 = 2 * k - 1 := by omega
    rw [hsub]
    have hnc1 := hnc (j + 2) 1 (by omega) (by omega) (by omega)
    have hnc2 := hnc (j + 2) (2 * k - 1) (by omega) (by omega) (by omega)
    have hs1 : j + 2 + 1 = j + 1 + 2 := by omega
    have hs2 : 2 * k - 1 + 1 = 2 * k := by omega
    rw [hs1] at hnc1 hnc2
    rw [hs2] at hnc2
    rw [crosses_comm_right] at hnc1
    cases hs : splitSide p
    · have hp1 := (hsep.1 hs).1
      have h0 := (hsep.1 hs).2.1 2 (by omega) (by omega)
      have hm1 := (hsep.1 hs).2.1 (2 * k - 1) (by omega) (by omega)
      have hj1 := (hsep.1 hs).2.1 (j + 2) (by omega) (by omega)
      have hj2 := (hsep.1 hs).2.1 (j + 1 + 2) (by omega) (by omega)
      have h2k := (hsep.1 hs).2.2.1 (2 * k) (by omega) (by omega)
      simp only [Bool.false_eq_true, ↓reduceIte]
      constructor
      · rw [← between_sub_right (2 * k - 2) _ _ _ (by omega) (by omega) (by omega)]
        have ha0 : 2 * k - 2 - (2 * k - 2 - p[2]!) = p[2]! := by omega
        have ha1 : 2 * k - 2 - (2 * k - 2 - p[j + 2]!) = p[j + 2]! := by omega
        have ha2 : 2 * k - 2 - (2 * k - 2 - p[j + 1 + 2]!) = p[j + 1 + 2]! := by omega
        rw [ha0, ha1, ha2]
        rwa [← crosses_endpoint_lt _ _ _ p[1]! (2 * k - 1)
          (by omega) (by omega) (by omega)]
      · rw [← between_sub_right (2 * k - 2) _ _ _ (by omega) (by omega) (by omega)]
        have ha0 : 2 * k - 2 - (2 * k - 2 - p[2 * k - 1]!) = p[2 * k - 1]! := by omega
        have ha1 : 2 * k - 2 - (2 * k - 2 - p[j + 2]!) = p[j + 2]! := by omega
        have ha2 : 2 * k - 2 - (2 * k - 2 - p[j + 1 + 2]!) = p[j + 1 + 2]! := by omega
        rw [ha0, ha1, ha2]
        rwa [← crosses_endpoint_lt _ _ _ p[2 * k]! (2 * k - 1)
          (by omega) (by omega) (by omega)]
    · have hp1 := (hsep.2 hs).1
      have h0 := (hsep.2 hs).2.1 2 (by omega) (by omega)
      have hm1 := (hsep.2 hs).2.1 (2 * k - 1) (by omega) (by omega)
      have hj1 := (hsep.2 hs).2.1 (j + 2) (by omega) (by omega)
      have hj2 := (hsep.2 hs).2.1 (j + 1 + 2) (by omega) (by omega)
      have h2k := (hsep.2 hs).2.2.1 (2 * k) (by omega) (by omega)
      simp only [↓reduceIte]
      constructor
      · rw [← between_add_left (r + 1)]
        have ha0 : r + 1 + (p[2]! - (r + 1)) = p[2]! := by omega
        have ha1 : r + 1 + (p[j + 2]! - (r + 1)) = p[j + 2]! := by omega
        have ha2 : r + 1 + (p[j + 1 + 2]! - (r + 1)) = p[j + 1 + 2]! := by omega
        rw [ha0, ha1, ha2]
        rwa [← crosses_endpoint_gt _ _ _ p[1]! r (by omega) (by omega) (by omega)]
      · rw [← between_add_left (r + 1)]
        have ha0 : r + 1 + (p[2 * k - 1]! - (r + 1)) = p[2 * k - 1]! := by omega
        have ha1 : r + 1 + (p[j + 2]! - (r + 1)) = p[j + 2]! := by omega
        have ha2 : r + 1 + (p[j + 1 + 2]! - (r + 1)) = p[j + 1 + 2]! := by omega
        rw [ha0, ha1, ha2]
        rwa [← crosses_endpoint_gt _ _ _ p[2 * k]! r (by omega) (by omega) (by omega)]

private def coveredEquiv {n k : ℕ} (hk : 2 ≤ k) (hn : 2 * k + 1 ≤ n) :
    (Bool × ↥(SemiSet (n + 1 - 2 * k)) × ↥(MeanderPathSet (k - 1))) ≃ ↥(CoveredSet n k) where
  toFun x := ⟨mkCovered n k x.1 x.2.1.1 x.2.2.1, mkCovered_mem hk hn x.1 x.2.1.2 x.2.2.2⟩
  invFun p :=
    (splitSide p.1,
     ⟨splitQ n k p.1, splitQ_mem hk hn p.2⟩,
     ⟨splitU n k p.1, splitU_mem hk hn p.2⟩)
  left_inv x := by
    rcases x with ⟨side, ⟨q, hq⟩, ⟨u, hu⟩⟩
    let r := n + 1 - 2 * k
    let m := k - 1
    have hside_eq : splitSide (mkCovered n k side q u) = side := by
      unfold splitSide
      rw [mkCovered, getElem!_ofFn _ (by omega), getElem!_ofFn _ (by omega)]
      have h0lt : u[0]! < 2 * m := by
        have hlen : 0 < u.length := by rw [hu.1]; omega
        rw [getElem!_of_lt hlen]
        exact hu.2.2.1 _ (List.getElem_mem hlen)
      have h2lt : 2 < 2 * k := by omega
      cases side
      · simp only [mkCoveredFn, Bool.false_eq_true, ↓reduceIte, Nat.one_ne_zero,
          show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, h2lt, Nat.sub_self,
          decide_eq_false_iff_not]
        omega
      · simp only [mkCoveredFn, ↓reduceIte, Nat.one_ne_zero,
          show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, h2lt, Nat.sub_self,
          decide_eq_true_eq]
        omega
    have hq_eq : splitQ n k (mkCovered n k side q u) = q := by
      apply List.ext_getElem
      · simp [splitQ, hq.1]
      · intro i h1 h2
        have hi : i < r := by simpa [splitQ] using h1
        simp only [splitQ, List.getElem_ofFn, hside_eq]
        by_cases hi0 : i = 0
        · subst hi0
          have hq0 := hq.2.2.2.1
          rw [getElem!_of_lt h2] at hq0
          simp only [↓reduceIte]; exact hq0.symm
        · rw [mkCovered, getElem!_ofFn _ (by omega)]
          have h0 : 2 * k + i - 1 ≠ 0 := by omega
          have h1' : 2 * k + i - 1 ≠ 1 := by omega
          have hnk : ¬ (2 * k + i - 1 < 2 * k) := by omega
          have hsub : 2 * k + i - 1 - 2 * k + 1 = i := by omega
          have hqi : q[i]! = q[i] := getElem!_of_lt h2
          have hqlt : q[i] < r := hq.2.2.1 _ (List.getElem_mem h2)
          cases side <;>
            simp only [hi0, mkCoveredFn, h0, h1', hnk, hsub, hqi, Bool.false_eq_true, ↓reduceIte] <;>
            omega
    have hu_eq : splitU n k (mkCovered n k side q u) = u := by
      apply List.ext_getElem
      · simp [splitU, hu.1]
      · intro i h1 h2
        have hi : i < 2 * m := by simpa [splitU] using h1
        simp only [splitU, List.getElem_ofFn, hside_eq]
        rw [mkCovered, getElem!_ofFn _ (by omega)]
        have h0 : i + 2 ≠ 0 := by omega
        have h1' : i + 2 ≠ 1 := by omega
        have hlt2k : i + 2 < 2 * k := by omega
        have hsub : i + 2 - 2 = i := by omega
        have hui : u[i]! = u[i] := getElem!_of_lt h2
        have hult : u[i] < 2 * m := hu.2.2.1 _ (List.getElem_mem h2)
        cases side <;>
          simp only [mkCoveredFn, h0, h1', hlt2k, hsub, hui, Bool.false_eq_true, ↓reduceIte] <;>
          omega
    exact Prod.ext hside_eq (Prod.ext (Subtype.ext hq_eq) (Subtype.ext hu_eq))
  right_inv p := by
    rcases p with ⟨p, hp⟩
    apply Subtype.ext
    let r := n + 1 - 2 * k
    have hsep := covered_separation hk hn hp
    have hlen : p.length = n := hp.1.1
    apply List.ext_getElem
    · simp [mkCovered, hlen]
    · intro i h1 h2
      have hi : i < n := by simpa [mkCovered] using h1
      simp only [mkCovered, List.getElem_ofFn, mkCoveredFn]
      have hpi : p[i]! = p[i] := getElem!_of_lt h2
      by_cases hi0 : i = 0
      · subst hi0
        have hp0 := hp.1.2.2.2.1
        rw [hpi] at hp0
        simp only [↓reduceIte]; exact hp0.symm
      · by_cases hi1 : i = 1
        · subst hi1
          cases hs : splitSide p
          · have hp1 := (hsep.1 hs).1
            rw [hpi] at hp1
            simp only [Nat.one_ne_zero, ↓reduceIte, Bool.false_eq_true]
            exact hp1.symm
          · have hp1 := (hsep.2 hs).1
            rw [hpi] at hp1
            simp only [Nat.one_ne_zero, ↓reduceIte]
            exact hp1.symm
        · by_cases hik : i < 2 * k
          · simp only [hi0, hi1, hik, ↓reduceIte]
            rw [show (splitU n k p)[i - 2]! = _ from getElem!_ofFn _ (by omega)]
            have hsub : i - 2 + 2 = i := by omega
            rw [hsub, hpi]
            cases hs : splitSide p
            · have hr := (hsep.1 hs).2.1 i (by omega) hik
              rw [hpi] at hr
              simp only [Bool.false_eq_true, ↓reduceIte]; omega
            · have hr := (hsep.2 hs).2.1 i (by omega) hik
              rw [hpi] at hr
              simp only [↓reduceIte]; omega
          · simp only [hi0, hi1, hik, ↓reduceIte]
            rw [show (splitQ n k p)[i - 2 * k + 1]! = _ from getElem!_ofFn _ (by omega)]
            have hne0 : i - 2 * k + 1 ≠ 0 := by omega
            have hsub : 2 * k + (i - 2 * k + 1) - 1 = i := by omega
            rw [hsub, hpi]
            cases hs : splitSide p
            · have hr := (hsep.1 hs).2.2.1 i (by omega) hi
              rw [hpi] at hr
              simp only [hne0, Bool.false_eq_true, ↓reduceIte]; omega
            · have hr := (hsep.2 hs).2.2.1 i (by omega) hi
              rw [hpi] at hr
              simp only [hne0, ↓reduceIte]; omega

/-! ### Main theorem -/

theorem main_proof : ∀ n k : ℕ, 2 ≤ k → 2 * k + 1 ≤ n →
    coveredCount n k = 2 * semiMeanders (n + 1 - 2 * k) * meanders (k - 1) := by
  intro n k hk hn
  have hm : 1 ≤ k - 1 := by omega
  change Set.ncard (CoveredSet n k) =
    2 * Set.ncard (SemiSet (n + 1 - 2 * k)) * Set.ncard (MeanderSet (k - 1))
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  have h1 : Nat.card ↥(CoveredSet n k) =
      Nat.card (Bool × ↥(SemiSet (n + 1 - 2 * k)) × ↥(MeanderPathSet (k - 1))) :=
    Nat.card_congr (coveredEquiv hk hn).symm
  have h2 : Nat.card ↥(MeanderPathSet (k - 1)) = Nat.card ↥(MeanderSet (k - 1)) :=
    Nat.card_congr (meanderPathEquiv hm).symm
  rw [h1, Nat.card_prod, Nat.card_prod, h2, Nat.card_eq_fintype_card (α := Bool),
      Fintype.card_bool, mul_assoc]

end OMA.Proof_oeis_a378944

theorem OMA.solution : type_of% @OMA.S_oeis_a378944.main :=
  OMA.Proof_oeis_a378944.main_proof
