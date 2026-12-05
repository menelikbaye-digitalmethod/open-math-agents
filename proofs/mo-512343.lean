import OMAStatements.S_mo_512343

/-!
Proof. Let g be a self-adjoint lower bound of the a_n and let ε > 0. Pick r > 0 with a_0 ≤ rh and
write k = rh, so 0 ≤ a_n ≤ k for all n and g ≤ k. Put d = k - g + ε and s = k + d. Then d ≥ 0 and
s ≥ ε, so s has an inverse x, and x ≥ 0.

Step 1 (`core`). If 0 ≤ V ≤ k and V ≤ d then V ≤ q, where q = 2(k - k x k). Indeed, with e = x k,
the element (1 - 2e)* V (1 - 2e) is positive, which gives
V ≤ 2((1 - e)* V (1 - e) + e* V e) ≤ 2((1 - e)* k (1 - e) + e* d e) = q.
This applies to V = k - a_n, because g ≤ a_n.

Step 2. So k - q ≤ a_n for all n. Also 0 ≤ q ≤ 2k, so k - q lies in [-rh, rh], a part of H. The
hypothesis gives k - q ≤ 0.

Step 3. Let m = s - 2k = ε - g. A computation gives m x m = m - 2(q - k) ≤ m, and m x m ≥ 0
because m is self-adjoint and x ≥ 0. So m ≥ 0, that is g ≤ ε.

Step 4. This holds for every ε > 0 and the order is closed, so g ≤ 0.
-/

theorem inv_selfAdjoint {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {s x : A} (hs : 0 ≤ s) (hsx : s * x = 1) (hxs : x * s = 1) : star x = x ∧ 0 ≤ x := by
  have hsa : star s = s := (IsSelfAdjoint.of_nonneg hs).star_eq
  have h1 : star x * s = 1 := by
    have := congrArg star hsx
    rwa [star_mul, hsa, star_one] at this
  have hx : star x = x := by
    calc star x = star x * (s * x) := by rw [hsx, mul_one]
      _ = (star x * s) * x := by rw [mul_assoc]
      _ = x := by rw [h1, one_mul]
  refine ⟨hx, ?_⟩
  have h2 : x = star x * s * x := by rw [hx, hxs, one_mul]
  rw [h2]
  exact star_left_conjugate_nonneg hs x

theorem core {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {k d V s x : A} (hs : s = k + d) (hsx : s * x = 1) (hxs : x * s = 1)
    (hk : 0 ≤ k) (hd : 0 ≤ d) (hV : 0 ≤ V) (hVk : V ≤ k) (hVd : V ≤ d) :
    V ≤ (k - k * x * k) + (k - k * x * k) := by
  have hs0 : 0 ≤ s := hs ▸ add_nonneg hk hd
  obtain ⟨hx, -⟩ := inv_selfAdjoint hs0 hsx hxs
  have hkS : star k = k := (IsSelfAdjoint.of_nonneg hk).star_eq
  have st1 : star (1 - x * k) = 1 - k * x := by rw [star_sub, star_one, star_mul, hkS, hx]
  have st2 : star (x * k) = k * x := by rw [star_mul, hkS, hx]
  have st3 : star (1 - x * k - x * k) = 1 - k * x - k * x := by
    rw [star_sub, st1, st2]
  have hP : 0 ≤ (1 - k * x - k * x) * V * (1 - x * k - x * k) := by
    have := star_left_conjugate_nonneg hV (1 - x * k - x * k)
    rwa [st3] at this
  have id1 : V + (1 - k * x - k * x) * V * (1 - x * k - x * k) =
      ((1 - k * x) * V * (1 - x * k) + (k * x) * V * (x * k)) +
      ((1 - k * x) * V * (1 - x * k) + (k * x) * V * (x * k)) := by noncomm_ring
  have h2 : (1 - k * x) * V * (1 - x * k) ≤ (1 - k * x) * k * (1 - x * k) := by
    have := star_left_conjugate_le_conjugate hVk (1 - x * k)
    rwa [st1] at this
  have h3 : (k * x) * V * (x * k) ≤ (k * x) * d * (x * k) := by
    have := star_left_conjugate_le_conjugate hVd (x * k)
    rwa [st2] at this
  have hd' : d = s - k := by rw [hs]; abel
  have id2 : (1 - k * x) * k * (1 - x * k) + (k * x) * d * (x * k) = k - k * x * k := by
    have e1 : (k * x) * d * (x * k) = k * (x * s) * (x * k) - k * x * k * (x * k) := by
      rw [hd']; noncomm_ring
    rw [e1, hxs]; noncomm_ring
  calc V ≤ V + (1 - k * x - k * x) * V * (1 - x * k - x * k) := le_add_of_nonneg_right hP
    _ = _ := id1
    _ ≤ _ := add_le_add (add_le_add h2 h3) (add_le_add h2 h3)
    _ = _ := by rw [id2]

theorem alg_id {A : Type*} [Ring A] {s x k : A} (hsx : s * x = 1) (hxs : x * s = 1) :
    (s - (k + k)) * x * (s - (k + k)) = (s - (k + k)) -
      (((k - k * x * k) + (k - k * x * k) - k) + ((k - k * x * k) + (k - k * x * k) - k)) := by
  have e1 : (s - (k + k)) * x * (s - (k + k)) = s * x * s - (s * x) * (k + k) - (k + k) * (x * s)
      + (k + k) * x * (k + k) := by noncomm_ring
  rw [e1, hsx, hxs]; noncomm_ring

theorem OMA.solution : type_of% @OMA.S_mo_512343.main := by
  intro A _ _ _ h hh hne a hanti hH ⟨hpos, hglb⟩
  refine ⟨hpos, fun g hg hga => ?_⟩
  obtain ⟨-, r, hr, -, har⟩ := hH 0
  have hk : 0 ≤ r • h := smul_nonneg hr.le hh
  have hak : ∀ n, a n ≤ r • h := fun n => (hanti (Nat.zero_le n)).trans har
  have hgk : g ≤ r • h := (hga 0).trans (hak 0)
  have key : ∀ ε : ℝ, 0 < ε → g ≤ algebraMap ℝ A ε := by
    intro ε hε
    have hε0 : (0 : A) ≤ algebraMap ℝ A ε := algebraMap_nonneg A hε.le
    obtain ⟨d, hd_def⟩ : ∃ d : A, d = r • h - g + algebraMap ℝ A ε := ⟨_, rfl⟩
    obtain ⟨s, hs_def⟩ : ∃ s : A, s = r • h + d := ⟨_, rfl⟩
    have hd : 0 ≤ d := hd_def ▸ add_nonneg (sub_nonneg.mpr hgk) hε0
    have hεs : algebraMap ℝ A ε ≤ s := by
      have h1 : 0 ≤ r • h + (r • h - g) := add_nonneg hk (sub_nonneg.mpr hgk)
      have e : s - algebraMap ℝ A ε = r • h + (r • h - g) := by rw [hs_def, hd_def]; abel
      exact sub_nonneg.mp (e ▸ h1)
    have hsu : IsUnit s := CStarAlgebra.isUnit_of_le (algebraMap ℝ A ε) hεs
      ⟨hε0, (IsUnit.mk0 ε hε.ne').map (algebraMap ℝ A)⟩
    obtain ⟨u, hu⟩ := hsu
    obtain ⟨x, hx_def⟩ : ∃ x : A, x = ↑u⁻¹ := ⟨_, rfl⟩
    have hsx : s * x = 1 := by rw [← hu, hx_def]; exact u.mul_inv
    have hxs : x * s = 1 := by rw [← hu, hx_def]; exact u.inv_mul
    have hs0 : 0 ≤ s := hε0.trans hεs
    obtain ⟨hxS, hx0⟩ := inv_selfAdjoint hs0 hsx hxs
    have hV : ∀ n, r • h - a n ≤ (r • h - r • h * x * (r • h)) + (r • h - r • h * x * (r • h)) :=
      fun n => core hs_def hsx hxs hk hd (sub_nonneg.mpr (hak n)) (sub_le_self _ (hpos n))
        (hd_def ▸ (sub_le_sub_left (hga n) _).trans (le_add_of_nonneg_right hε0))
    obtain ⟨q, hq_def⟩ : ∃ q : A, q = (r • h - r • h * x * (r • h)) + (r • h - r • h * x * (r • h)) :=
      ⟨_, rfl⟩
    rw [← hq_def] at hV
    have hq0 : 0 ≤ q := (sub_nonneg.mpr (hak 0)).trans (hV 0)
    have hkxk : 0 ≤ r • h * x * (r • h) := conjugate_nonneg_of_nonneg hx0 hk
    have hq2 : q ≤ r • h + r • h := hq_def ▸ add_le_add (sub_le_self _ hkxk) (sub_le_self _ hkxk)
    have hmem : r • h - q ∈ OMA.S_mo_512343.orderIdeal h :=
      ⟨(IsSelfAdjoint.of_nonneg hk).sub (IsSelfAdjoint.of_nonneg hq0), r, hr,
        neg_le_sub_iff_le_add.mpr hq2, sub_le_self _ hq0⟩
    have hle : r • h - q ≤ 0 := hglb _ hmem fun n => sub_le_comm.mp (hV n)
    have hkq : r • h ≤ q := sub_nonpos.mp hle
    obtain ⟨m, hm_def⟩ : ∃ m : A, m = s - (r • h + r • h) := ⟨_, rfl⟩
    have hmS : IsSelfAdjoint m := hm_def ▸
      (IsSelfAdjoint.of_nonneg hs0).sub ((IsSelfAdjoint.of_nonneg hk).add (IsSelfAdjoint.of_nonneg hk))
    have hm1 : 0 ≤ m * x * m := hmS.conjugate_nonneg hx0
    have hm2 : m * x * m = m - ((q - r • h) + (q - r • h)) := by
      rw [hm_def, hq_def]; exact alg_id hsx hxs
    have hm3 : m * x * m ≤ m := by
      rw [hm2]
      exact sub_le_self _ (add_nonneg (sub_nonneg.mpr hkq) (sub_nonneg.mpr hkq))
    have hm0 : 0 ≤ m := hm1.trans hm3
    have hme : m = algebraMap ℝ A ε - g := by rw [hm_def, hs_def, hd_def]; abel
    exact sub_nonneg.mp (hme ▸ hm0)
  have hlim : Filter.Tendsto (algebraMap ℝ A) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have := ((continuous_algebraMap ℝ A).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    rwa [map_zero] at this
  exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun ε hε => key ε hε)
