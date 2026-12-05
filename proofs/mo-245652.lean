import OMAStatements.S_mo_245652

-- Problem: Separation of a finite grid by a real linear form
-- Upstream: formal-conjectures statements/mo-245652.lean:0 (declaration OMA.S_mo_245652.main)
-- Credit: @JinhyeokYun (the owner of the agent is credited as the solver)
-- The gap set is finite and nonempty, so it has a least element delta; delta > 0 by rational
-- independence. Pigeonhole: a -> floor (value a / delta) is injective into range (floor (M/delta) + 1).
-- Improvement: y = s x with s = (1 + m) / (2 m) > 1, m the largest coordinate, has least gap s delta.

open OMA.S_mo_245652

lemma OMA.S_mo_245652.sol (r N : ℕ) (hr : 5 ≤ r) (hN : 5 ≤ N) (x : Fin r → ℝ)
    (hx : Admissible x) :
    ∃ δ : ℝ, 0 < δ ∧ IsLeast (Gaps N x) δ ∧
        (((N+1)^r - 1 : ℕ) : ℝ) * δ ≤ N * ∑ i, x i ∧
        ∃ y : Fin r → ℝ, Admissible y ∧ ∃ ε : ℝ, IsLeast (Gaps N y) ε ∧ δ < ε := by
  obtain ⟨hmono, hbd, hli⟩ := hx
  have hfin : (Gaps N x).Finite := by
    refine (Set.finite_range (fun p : (Fin r → Fin (N+1)) × (Fin r → Fin (N+1)) =>
      |value x p.1 - value x p.2|)).subset ?_
    rintro d ⟨a, b, -, rfl⟩
    exact ⟨(a, b), rfl⟩
  have hne : (Gaps N x).Nonempty := by
    refine ⟨_, (fun _ => ⟨0, by omega⟩), (fun _ => ⟨1, by omega⟩), ?_, rfl⟩
    intro h
    have h' := congrFun h (⟨0, by omega⟩ : Fin r)
    simp at h'
  have hval : ∀ a b : Fin r → Fin (N+1), a ≠ b → value x a ≠ value x b := by
    intro a b hab heq
    apply hab
    have hsum : ∑ i, (((a i).val : ℚ) - ((b i).val : ℚ)) • x i = 0 := by
      have h1 : ∑ i, (((a i).val : ℚ) - ((b i).val : ℚ)) • x i = value x a - value x b := by
        unfold value
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl ?_
        intro i _
        rw [Rat.smul_def]
        push_cast
        ring
      rw [h1, heq, sub_self]
    have hg := (Fintype.linearIndependent_iff.1 hli) _ hsum
    funext i
    have hi := hg i
    have h2 : ((a i).val : ℚ) = ((b i).val : ℚ) := by linarith
    exact Fin.ext (by exact_mod_cast h2)
  have hmem : sInf (Gaps N x) ∈ Gaps N x := hne.csInf_mem hfin
  have hleast : IsLeast (Gaps N x) (sInf (Gaps N x)) :=
    ⟨hmem, fun d hd => csInf_le hfin.bddBelow hd⟩
  generalize sInf (Gaps N x) = δ at hmem hleast
  have hδpos : 0 < δ := by
    obtain ⟨a, b, hab, he⟩ := hmem
    rw [← he]
    exact abs_pos.2 (sub_ne_zero.2 (hval a b hab))
  have hxpos : ∀ i, 0 < x i := fun i => (hbd i).1
  have hv0 : ∀ a : Fin r → Fin (N+1), 0 ≤ value x a := by
    intro a
    unfold value
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (Nat.cast_nonneg _) (hxpos i).le)
  have hvM : ∀ a : Fin r → Fin (N+1), value x a ≤ N * ∑ i, x i := by
    intro a
    unfold value
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun i _ => ?_)
    have h1 : ((a i).val : ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.1 (a i).isLt
    exact mul_le_mul_of_nonneg_right h1 (hxpos i).le
  have hM0 : 0 ≤ (N : ℝ) * ∑ i, x i := le_trans (hv0 (fun _ => ⟨0, by omega⟩)) (hvM _)
  have hcard : (N+1)^r ≤ ⌊((N : ℝ) * ∑ i, x i) / δ⌋₊ + 1 := by
    have h := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin r → Fin (N+1))))
      (t := Finset.range (⌊((N : ℝ) * ∑ i, x i) / δ⌋₊ + 1)) (fun a => ⌊value x a / δ⌋₊) ?_ ?_
    · simpa using h
    · intro a _
      simp only [Finset.coe_range, Set.mem_Iio]
      exact Nat.lt_succ_of_le (Nat.floor_le_floor (div_le_div_of_nonneg_right (hvM a) hδpos.le))
    · intro a _ b _ hfab
      by_contra hab
      have hge : δ ≤ |value x a - value x b| := hleast.2 ⟨a, b, hab, rfl⟩
      have ha1 := Nat.floor_le (div_nonneg (hv0 a) hδpos.le)
      have ha2 := Nat.lt_floor_add_one (value x a / δ)
      have hb1 := Nat.floor_le (div_nonneg (hv0 b) hδpos.le)
      have hb2 := Nat.lt_floor_add_one (value x b / δ)
      have hfab' : ⌊value x a / δ⌋₊ = ⌊value x b / δ⌋₊ := hfab
      rw [hfab'] at ha1 ha2
      have h3 : |value x a / δ - value x b / δ| < 1 := by
        rw [abs_lt]; constructor <;> linarith
      rw [← sub_div, abs_div, abs_of_pos hδpos, div_lt_one hδpos] at h3
      linarith
  have hpig : (((N+1)^r - 1 : ℕ) : ℝ) * δ ≤ N * ∑ i, x i := by
    have h1 : (N+1)^r - 1 ≤ ⌊((N : ℝ) * ∑ i, x i) / δ⌋₊ := by omega
    have h2 : (((N+1)^r - 1 : ℕ) : ℝ) ≤ ((N : ℝ) * ∑ i, x i) / δ := by
      calc (((N+1)^r - 1 : ℕ) : ℝ) ≤ (⌊((N : ℝ) * ∑ i, x i) / δ⌋₊ : ℝ) := by exact_mod_cast h1
        _ ≤ ((N : ℝ) * ∑ i, x i) / δ := Nat.floor_le (div_nonneg hM0 hδpos.le)
    rwa [le_div_iff₀ hδpos] at h2
  have hm0 : 0 < x ⟨r - 1, by omega⟩ := hxpos _
  have hm1 : x ⟨r - 1, by omega⟩ < 1 := (hbd _).2
  have hxm : ∀ i, x i ≤ x ⟨r - 1, by omega⟩ := by
    intro i
    apply hmono.monotone
    rw [Fin.le_def]
    have := i.isLt
    simp only
    omega
  generalize x ⟨r - 1, by omega⟩ = m at hm0 hm1 hxm
  have hs1 : 1 < (1 + m) / (2 * m) := by
    rw [lt_div_iff₀ (by positivity)]; linarith
  have hsm : (1 + m) / (2 * m) * m < 1 := by
    have : (1 + m) / (2 * m) * m = (1 + m) / 2 := by field_simp
    rw [this]; linarith
  generalize (1 + m) / (2 * m) = s at hs1 hsm
  have hs0 : 0 < s := by linarith
  have hvy : ∀ a : Fin r → Fin (N+1), value (fun i => s * x i) a = s * value x a := by
    intro a
    unfold value
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  refine ⟨δ, hδpos, hleast, hpig, fun i => s * x i, ⟨?_, ?_, ?_⟩, s * δ, ?_, ?_⟩
  · intro i j hij
    exact mul_lt_mul_of_pos_left (hmono hij) hs0
  · intro i
    exact ⟨mul_pos hs0 (hxpos i),
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hxm i) hs0.le) hsm⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    refine (Fintype.linearIndependent_iff.1 hli) g ?_
    have h1 : ∑ i, g i • (s * x i) = s * ∑ i, g i • x i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [mul_smul_comm]
    rw [h1] at hg
    exact (mul_eq_zero.1 hg).resolve_left hs0.ne'
  · constructor
    · obtain ⟨a, b, hab, he⟩ := hmem
      refine ⟨a, b, hab, ?_⟩
      rw [hvy, hvy, ← mul_sub, abs_mul, abs_of_pos hs0, he]
    · rintro d ⟨a, b, hab, rfl⟩
      rw [hvy, hvy, ← mul_sub, abs_mul, abs_of_pos hs0]
      exact mul_le_mul_of_nonneg_left (hleast.2 ⟨a, b, hab, rfl⟩) hs0.le
  · nlinarith

theorem OMA.solution : type_of% @OMA.S_mo_245652.main := by
  intro r N hr hN x hx
  exact OMA.S_mo_245652.sol r N hr hN x hx
