import OMAStatements.S_mo_101362

open scoped BigOperators
open Finset

/- Evaluate low-degree Boolean polynomials on the nonzero points of a cube.
A single additional orthogonality condition prescribes the dual distance. -/

namespace OMA.Mo101362

abbrev Cube (m : ℕ) := Fin m → ZMod 2

def mono {m : ℕ} (t : Finset (Fin m)) (x : Cube m) : ZMod 2 :=
  ∏ i ∈ t, x i

abbrev Gen (m r : ℕ) := {t : Finset (Fin m) // t.Nonempty ∧ t.card ≤ r}

def fullCode (m r : ℕ) : Submodule (ZMod 2) (Cube m → ZMod 2) :=
  Submodule.span (ZMod 2) (Set.range fun t : Gen m r => mono t.val)

theorem mono_mem {m r : ℕ} {t : Finset (Fin m)} (hne : t.Nonempty) (ht : t.card ≤ r) :
    mono t ∈ fullCode m r :=
  Submodule.subset_span ⟨⟨t, hne, ht⟩, rfl⟩

theorem bit_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  have h := ZMod.val_lt a
  have hv : a.val = 0 ∨ a.val = 1 := by omega
  rcases hv with hv | hv
  · exact Or.inl (ZMod.val_injective 2 hv)
  · exact Or.inr (ZMod.val_injective 2 hv)

def liftBit (a : ZMod 2) : ZMod 8 := if a = 0 then 0 else 1

theorem lift_mul (a b : ZMod 2) : liftBit (a * b) = liftBit a * liftBit b := by
  rcases bit_cases a with rfl | rfl <;> rcases bit_cases b with rfl | rfl <;> simp [liftBit]

theorem lift_add (a b : ZMod 2) :
    liftBit (a + b) = liftBit a + liftBit b + (-2) * (liftBit a * liftBit b) := by
  fin_cases a <;> fin_cases b <;> decide

theorem lift_mono {m : ℕ} (t : Finset (Fin m)) (x : Cube m) :
    liftBit (mono t x) = ∏ i ∈ t, liftBit (x i) := by
  induction t using Finset.induction_on with
  | empty => simp [mono, liftBit]
  | insert a t ha ih => simp [mono, ha, lift_mul, ← ih]

theorem mono_mul {m : ℕ} (s t : Finset (Fin m)) (x : Cube m) :
    mono s x * mono t x = mono (s ∪ t) x := by
  by_cases h : ∃ i ∈ s ∪ t, x i = 0
  · obtain ⟨i, hi, hz⟩ := h
    have hst : mono (s ∪ t) x = 0 := Finset.prod_eq_zero hi hz
    rw [hst]
    rcases Finset.mem_union.mp hi with hs | ht
    · rw [show mono s x = 0 from Finset.prod_eq_zero hs hz, zero_mul]
    · rw [show mono t x = 0 from Finset.prod_eq_zero ht hz, mul_zero]
  · have h1 : ∀ i ∈ s ∪ t, x i = 1 := by
      intro i hi
      exact (bit_cases (x i)).resolve_left fun hz => h ⟨i, hi, hz⟩
    rw [show mono s x = 1 from Finset.prod_eq_one fun i hi => h1 i (mem_union_left _ hi),
      show mono t x = 1 from Finset.prod_eq_one fun i hi => h1 i (mem_union_right _ hi),
      show mono (s ∪ t) x = 1 from Finset.prod_eq_one h1, one_mul]

theorem sum_lift_mono {m : ℕ} (t : Finset (Fin m)) (ht : t.card + 3 ≤ m) :
    (∑ x : Cube m, liftBit (mono t x)) = 0 := by
  calc
    (∑ x : Cube m, liftBit (mono t x)) =
        ∑ x : Cube m, ∏ i, if i ∈ t then liftBit (x i) else 1 := by
      apply Finset.sum_congr rfl
      intro x _
      rw [lift_mono, Finset.prod_ite_mem_eq]
    _ = 0 := ?_
  have h := Finset.sum_prod_piFinset (univ : Finset (ZMod 2))
    (fun (i : Fin m) (b : ZMod 2) => if i ∈ t then liftBit b else 1)
  rw [Fintype.piFinset_univ] at h
  rw [h]
  have hsum : (∑ b : ZMod 2, liftBit b) = 1 := by
    have huniv : (univ : Finset (ZMod 2)) = {0, 1} := by
      ext b
      rcases bit_cases b with rfl | rfl <;> simp
    rw [huniv, Finset.sum_insert (by decide), Finset.sum_singleton]
    decide
  have hi (i : Fin m) : (∑ b : ZMod 2, if i ∈ t then liftBit b else 1) =
      if i ∈ t then 1 else 2 := by
    by_cases hit : i ∈ t <;> simp [hit, hsum, ZMod.card]
  simp_rw [hi]
  rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
  have hc : (univ.filter fun i : Fin m => i ∉ t).card = m - t.card := by
    rw [← Finset.sdiff_eq_filter, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  rw [hc, show m - t.card = 3 + (m - t.card - 3) by omega, pow_add]
  rw [show (2 : ZMod 8)^3 = 0 by decide, zero_mul]

-- At level k, the coefficient (-2)^k permits k additional monomial factors.
theorem sum_lift_combo {m r : ℕ} (hm : 3 * r + 3 ≤ m)
    (a : Gen m r → ZMod 2) (u : Finset (Gen m r)) (k : ℕ)
    (t : Finset (Fin m)) (ht : t.card ≤ k * r) :
    (-2 : ZMod 8)^k * (∑ x : Cube m,
      liftBit (∑ g ∈ u, a g * mono g.val x) * liftBit (mono t x)) = 0 := by
  induction u using Finset.induction_on generalizing k t with
  | empty => simp [liftBit]
  | insert g u hg ih =>
    by_cases hk : k < 3
    · rcases bit_cases (a g) with ha | ha
      · simpa [ha, Finset.sum_insert hg] using ih k t ht
      · have hcard : (g.val ∪ t).card ≤ (k + 1) * r := by
          have := Finset.card_union_le g.val t
          have := g.property.2
          rw [Nat.add_mul, one_mul]
          omega
        have hsize : (g.val ∪ t).card + 3 ≤ m := by
          have hkr := Nat.mul_le_mul_right r (show k + 1 ≤ 3 by omega)
          omega
        have he (x : Cube m) :
            liftBit (∑ j ∈ insert g u, a j * mono j.val x) * liftBit (mono t x) =
            liftBit (mono (g.val ∪ t) x) +
              liftBit (∑ j ∈ u, a j * mono j.val x) * liftBit (mono t x) +
              (-2) * (liftBit (∑ j ∈ u, a j * mono j.val x) * liftBit (mono (g.val ∪ t) x)) := by
          rw [Finset.sum_insert hg, ha, one_mul, lift_add, ← mono_mul, lift_mul]
          ring
        simp_rw [he, Finset.sum_add_distrib, ← Finset.mul_sum, mul_add]
        rw [sum_lift_mono _ hsize]
        simp only [mul_zero, zero_add]
        rw [ih k t ht, zero_add, ← mul_assoc, ← pow_succ]
        exact ih (k + 1) (g.val ∪ t) hcard
    · have he : (-2 : ZMod 8)^k = 0 := by
        rw [show k = 3 + (k - 3) by omega, pow_add]
        rw [show (-2 : ZMod 8)^3 = 0 by decide, zero_mul]
      simp [he]

theorem fullCode_weight {m r : ℕ} (hm : 3 * r + 3 ≤ m)
    {f : Cube m → ZMod 2} (hf : f ∈ fullCode m r) :
    (∑ x : Cube m, liftBit (f x)) = 0 := by
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).mp hf
  rw [← ha]
  have hone : liftBit (1 : ZMod 2) = 1 := by decide
  simpa only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, pow_zero, one_mul, mul_one,
    mono, Finset.prod_empty, hone] using sum_lift_combo hm a Finset.univ 0 ∅ (by simp)

theorem fullCode_zero {m r : ℕ} {f : Cube m → ZMod 2} (hf : f ∈ fullCode m r) :
    f 0 = 0 := by
  classical
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).mp hf
  rw [← ha, Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro g _
  obtain ⟨i, hi⟩ := g.property.1
  have hz : mono g.val (0 : Cube m) = 0 := Finset.prod_eq_zero hi rfl
  simp [Pi.smul_apply, hz]


theorem literal_mem {m r : ℕ} (t : Finset (Fin m)) (p : Cube m)
    (ht : t.card ≤ r) (hp : ∃ i ∈ t, p i = 1) :
    (fun x : Cube m => ∏ i ∈ t, (x i + (p i + 1))) ∈ fullCode m r := by
  classical
  have hfun : (fun x : Cube m => ∏ i ∈ t, (x i + (p i + 1))) =
      ∑ s ∈ t.powerset, (∏ i ∈ t \ s, (p i + 1)) • mono s := by
    funext x
    rw [Finset.sum_apply, Finset.prod_add]
    apply Finset.sum_congr rfl
    intro s _
    simp only [Pi.smul_apply, smul_eq_mul, mono]
    exact mul_comm _ _
  rw [hfun]
  apply Submodule.sum_mem
  intro s hs
  by_cases hn : s.Nonempty
  · exact Submodule.smul_mem _ _ (mono_mem hn
      ((Finset.card_le_card (Finset.mem_powerset.mp hs)).trans ht))
  · have he : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    subst s
    obtain ⟨i, hi, hpi⟩ := hp
    have hz : (∏ j ∈ t \ ∅, (p j + 1)) = 0 :=
      Finset.prod_eq_zero (by simpa using hi : i ∈ t \ ∅)
        (by rw [hpi]; decide)
    rw [hz, zero_smul]
    exact Submodule.zero_mem _

abbrev NonzeroCube (m : ℕ) := {x : Cube m // x ≠ 0}

def restrictMap {m n : ℕ} (e : Fin n ≃ NonzeroCube m) :
    (Cube m → ZMod 2) →ₗ[ZMod 2] S_mo_101362.Word n where
  toFun f i := f (e i).val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def restrictedCode {m n : ℕ} (e : Fin n ≃ NonzeroCube m) (r : ℕ) :
    Submodule (ZMod 2) (S_mo_101362.Word n) :=
  (fullCode m r).map (restrictMap e)

theorem separate {m n r : ℕ} (e : Fin n ≃ NonzeroCube m)
    (s : Finset (Fin n)) (hs : s.card ≤ r) (p : Fin n) (hp : p ∈ s) :
    ∃ c ∈ restrictedCode e r, ∀ q ∈ s, c q = if q = p then 1 else 0 := by
  classical
  have hchoose (q : Fin n) :
      ∃ i : Fin m, if q = p then (e p).val i = 1 else (e q).val i ≠ (e p).val i := by
    by_cases h : q = p
    · simp only [h, if_true]
      have hn : ∃ i, (e p).val i ≠ 0 := by
        by_contra! hz
        exact (e p).property (funext hz)
      obtain ⟨i, hi⟩ := hn
      exact ⟨i, (bit_cases _).resolve_left hi⟩
    · simp only [h, if_false]
      by_contra! hz
      exact h (e.injective (Subtype.ext (funext hz)))
  choose a ha using hchoose
  let t := s.image a
  have ht : t.card ≤ r := Finset.card_image_le.trans hs
  have hpos : ∃ i ∈ t, (e p).val i = 1 :=
    ⟨a p, Finset.mem_image.mpr ⟨p, hp, rfl⟩, by simpa using ha p⟩
  let f : Cube m → ZMod 2 := fun x => ∏ i ∈ t, (x i + ((e p).val i + 1))
  refine ⟨restrictMap e f, ⟨f, literal_mem t _ ht hpos, rfl⟩, ?_⟩
  intro q hq
  change (∏ i ∈ t, ((e q).val i + ((e p).val i + 1))) = _
  by_cases h : q = p
  · subst q
    simp only [if_true]
    apply Finset.prod_eq_one
    intro i _
    rcases bit_cases ((e p).val i) with h | h <;> rw [h] <;> decide
  · rw [if_neg h]
    refine Finset.prod_eq_zero (Finset.mem_image.mpr ⟨q, hq, rfl⟩) ?_
    have hne : (e q).val (a q) ≠ (e p).val (a q) := by simpa [h] using ha q
    rcases bit_cases ((e q).val (a q)) with hq' | hq' <;>
      rcases bit_cases ((e p).val (a q)) with hp' | hp' <;>
      rw [hq', hp'] at hne ⊢ <;> first | contradiction | decide

def dot {n : ℕ} (w : S_mo_101362.Word n) : S_mo_101362.Word n →ₗ[ZMod 2] ZMod 2 where
  toFun c := ∑ i, w i * c i
  map_add' u v := by simp [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' a u := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

def support {n : ℕ} (w : S_mo_101362.Word n) : Finset (Fin n) :=
  univ.filter fun i => w i ≠ 0

theorem mem_support {n : ℕ} {w : S_mo_101362.Word n} {i : Fin n} :
    i ∈ support w ↔ w i ≠ 0 := by simp [support]

theorem dot_separate {n : ℕ} (w c : S_mo_101362.Word n)
    (s : Finset (Fin n)) (p : Fin n) (hp : p ∈ s) (hw : support w ⊆ s)
    (hc : ∀ q ∈ s, c q = if q = p then 1 else 0) :
    dot w c = w p := by
  change (∑ i, w i * c i) = w p
  rw [Finset.sum_eq_single p, hc p hp, if_pos rfl, mul_one]
  · intro q _ hqp
    by_cases hq : w q = 0
    · rw [hq, zero_mul]
    · rw [hc q (hw (mem_support.mpr hq)), if_neg hqp, mul_zero]
  · simp

theorem exact_distance {m n d : ℕ} (e : Fin n ≃ NonzeroCube m)
    (hd : 0 < d) (hn : d ≤ n) :
    ∃ code : Submodule (ZMod 2) (S_mo_101362.Word n),
      code ≤ restrictedCode e (2 * d) ∧ IsLeast (S_mo_101362.dualWeights code) d := by
  classical
  let t : Finset (Fin n) := (univ : Finset (Fin d)).map (Fin.castLEEmb hn)
  have ht : t.card = d := by simp [t]
  let w₀ : S_mo_101362.Word n := fun i => if i ∈ t then 1 else 0
  have hs₀ : support w₀ = t := by
    ext i
    simp only [mem_support, w₀]
    by_cases h : i ∈ t <;> simp [h]
  have hw₀ : w₀ ≠ 0 := by
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (ht.symm ▸ hd)
    intro he
    have : w₀ i ≠ 0 := mem_support.mp (hs₀.symm ▸ hi)
    exact this (congrFun he i)
  let big := restrictedCode e (2 * d)
  let code := big ⊓ LinearMap.ker (dot w₀)
  refine ⟨code, inf_le_left, ⟨?_, ?_⟩⟩
  · refine ⟨w₀, hw₀, ?_, ?_⟩
    · exact fun c hc => (LinearMap.mem_ker.mp hc.2)
    · change (support w₀).card = d
      rw [hs₀, ht]
  · intro j hj
    obtain ⟨w, hw, horth, hj⟩ := hj
    by_contra! hlt
    let s := support w ∪ t
    have hsw : (support w).card = j := hj
    have hs : s.card ≤ 2 * d := by
      have hcard := Finset.card_union_le (support w) t
      change (support w ∪ t).card ≤ _
      omega
    have hp : ∃ p, w p ≠ 0 := by
      by_contra! hz
      exact hw (funext hz)
    obtain ⟨p, hp⟩ := hp
    have hq : ∃ q ∈ t, q ∉ support w := by
      by_contra! hz
      have := Finset.card_le_card (show t ⊆ support w from hz)
      omega
    obtain ⟨q, hqt, hqw⟩ := hq
    have hwsub : support w ⊆ s := Finset.subset_union_left
    have h₀sub : support w₀ ⊆ s := hs₀ ▸ Finset.subset_union_right
    obtain ⟨cp, hcp, hcpsep⟩ := separate e s hs p (hwsub (mem_support.mpr hp))
    obtain ⟨cq, hcq, hcqsep⟩ := separate e s hs q (h₀sub (hs₀.symm ▸ hqt))
    have hwp : dot w cp = w p :=
      dot_separate w cp s p (hwsub (mem_support.mpr hp)) hwsub hcpsep
    have hwq : dot w cq = 0 := by
      rw [dot_separate w cq s q (h₀sub (hs₀.symm ▸ hqt)) hwsub hcqsep]
      exact not_ne_iff.mp (fun hh => hqw (mem_support.mpr hh))
    have h₀q : dot w₀ cq = 1 := by
      rw [dot_separate w₀ cq s q (h₀sub (hs₀.symm ▸ hqt)) h₀sub hcqsep]
      simp [w₀, hqt]
    let c := cp - (dot w₀ cp) • cq
    have hc : c ∈ code := by
      refine ⟨big.sub_mem hcp (big.smul_mem _ hcq), LinearMap.mem_ker.mpr ?_⟩
      simp [c, h₀q]
    have hz : dot w c = 0 := horth c hc
    simp [c, hwp, hwq] at hz
    exact hp hz


theorem restrict_weight {m n r : ℕ} (e : Fin n ≃ NonzeroCube m)
    (hm : 3 * r + 3 ≤ m) {w : S_mo_101362.Word n} (hw : w ∈ restrictedCode e r) :
    8 ∣ S_mo_101362.weight w := by
  classical
  obtain ⟨f, hf, rfl⟩ := hw
  apply (ZMod.natCast_eq_zero_iff _ 8).mp
  have hsum : (S_mo_101362.weight (restrictMap e f) : ZMod 8) =
      ∑ i : Fin n, liftBit (restrictMap e f i) := by
    rw [S_mo_101362.weight, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    simp [liftBit, ite_not]
  rw [hsum]
  change (∑ i : Fin n, liftBit (f (e i).val)) = 0
  rw [Equiv.sum_comp e (fun x : NonzeroCube m => liftBit (f x.val))]
  have hfilter :
      (∑ x : NonzeroCube m, liftBit (f x.val)) =
        ∑ x ∈ (univ : Finset (Cube m)).filter (· ≠ 0), liftBit (f x) := by
    simpa only [Finset.subtype_univ] using
      (Finset.sum_subtype_eq_sum_filter (s := (univ : Finset (Cube m))) (p := (· ≠ 0))
        (fun x => liftBit (f x)))
  rw [hfilter, Finset.sum_filter_of_ne]
  · exact fullCode_weight hm hf
  · intro x _ hnz
    by_contra! hx
    exact hnz (by simp [hx, fullCode_zero hf, liftBit])

end OMA.Mo101362

theorem OMA.solution : type_of% @OMA.S_mo_101362.main := by
  classical
  intro d hd
  let m := 3 * (2 * d) + 3
  let n := Fintype.card (Mo101362.NonzeroCube m)
  let e : Fin n ≃ Mo101362.NonzeroCube m := (Fintype.equivFin _).symm
  have hcard : n = 2 ^ m - 1 := by
    change Fintype.card {x : Mo101362.Cube m // ¬ x = 0} = _
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fun,
      ZMod.card, Fintype.card_fin]
  have hm : d ≤ m := by dsimp [m]; omega
  have hn : d ≤ n := by
    have hpow : m < 2 ^ m := Nat.lt_two_pow_self
    omega
  have hodd : Odd n := by
    have hpow : Even (2 ^ m) := Nat.even_pow.mpr ⟨by decide, by dsimp [m]; omega⟩
    have hpos : 0 < 2 ^ m := pow_pos (by decide) _
    rw [Nat.odd_iff, hcard]
    obtain ⟨k, hk⟩ := hpow
    omega
  obtain ⟨code, hle, hdist⟩ := Mo101362.exact_distance e hd hn
  exact ⟨n, code, hodd, fun w hw => Mo101362.restrict_weight e le_rfl (hle hw), hdist⟩
