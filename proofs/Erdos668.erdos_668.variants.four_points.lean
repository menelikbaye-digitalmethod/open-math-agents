import FormalConjectures.ErdosProblems.«668»

/-!
Erdos 668, four points. The rhombus R = {e w, e 0, e 1, e w'} (two unit equilateral triangles; e : C -> R2 is the
standard isometry, w = 1/2 + i sqrt3/2) has card 4 and five unit pairs. For |S| = 4, having at least five unit pairs
means at most one of the 6 off-diagonal pairs is non-unit (counting, lemma C); naming that pair s t and the other two
points u v, the complex rigid motion z -> u + (v - u) z (conjugated by e) sends 0, 1 to u, v and the remaining two
points to e w, e w' (lemma Q). unitDistNum is isometry invariant, so every 4-set has at most max 5 and unitDistNum R
unit pairs, giving unitDistNum R = maxUnitDistances 4 and the characterization.
Reused from the incumbent proof (credited there to @TheWaler): the overall strategy (rhombus reference set, rigid
motion fixing a unit pair, isometry invariance, sSup comparison against 5 without computing the maximum), and the
Sym2.out distance lemma D with its Quot.out_eq / Sym2.eq_iff proof.
-/

namespace Q77

open Erdos668 Erdos90
open scoped EuclideanGeometry

noncomputable def e : ℂ ≃ᵢ ℝ² := Complex.orthonormalBasisOneI.repr.toIsometryEquiv

noncomputable def w : ℂ := ⟨1 / 2, √3 / 2⟩

noncomputable def w' : ℂ := ⟨1 / 2, -(√3 / 2)⟩

noncomputable def R : Finset ℝ² := {e w, e 0, e 1, e w'}

lemma N (z y : ℂ) : dist (e z) (e y) = 1 ↔ (z.re - y.re) ^ 2 + (z.im - y.im) ^ 2 = 1 := by
  rw [e.dist_eq, Complex.dist_eq_re_im, Real.sqrt_eq_one]

lemma D (a b : ℝ²) : dist (s(a, b)).out.1 (s(a, b)).out.2 = dist a b := by
  have h : s((s(a, b)).out.1, (s(a, b)).out.2) = s(a, b) := Quot.out_eq _
  rcases Sym2.eq_iff.1 h with ⟨h, h'⟩ | ⟨h, h'⟩ <;>
    rw [h, h', dist_comm]

lemma Q (x : ℝ²) (h0 : dist (e 0) x = 1) (h1 : dist (e 1) x = 1) : x = e w ∨ x = e w' := by
  obtain ⟨z, rfl⟩ := e.surjective x
  rw [N] at h0 h1
  simp at h0 h1
  have hr : z.re = 1 / 2 := by linear_combination (h0 - h1) / 2
  have hi : z.im ^ 2 = (√3 / 2) ^ 2 := by nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hi with h | h <;> [left; right] <;>
    exact congrArg e (Complex.ext hr h)

lemma M (u v : ℝ²) (h : dist u v = 1) : ∃ f : ℝ² ≃ᵢ ℝ², f (e 0) = u ∧ f (e 1) = v := by
  have hb : ‖e.symm v - e.symm u‖ = 1 := by rw [← dist_eq_norm, e.symm.dist_eq, dist_comm, h]
  exact ⟨e.symm.trans ((⟨(Equiv.mulLeft₀ (e.symm v - e.symm u)
    (norm_ne_zero_iff.1 (hb ▸ one_ne_zero))).trans (Equiv.addLeft (e.symm u)),
    isometry_iff_dist_eq.2 fun x y => by simp [dist_eq_norm, ← mul_sub, hb]⟩ : ℂ ≃ᵢ ℂ).trans e),
    by simp, by simp⟩

lemma C (S : Finset ℝ²) (hS : S.card = 4) : 5 ≤ unitDistNum S ↔
    ((S.offDiag.image Sym2.mk.uncurry).filter fun p => ¬dist p.out.1 p.out.2 = 1).card ≤ 1 := by
  have := Finset.card_filter_add_card_filter_not (s := S.offDiag.image Sym2.mk.uncurry)
    fun p : Sym2 ℝ² => dist p.out.1 p.out.2 = 1
  rw [Sym2.card_image_offDiag, hS, Nat.choose_two_right] at this
  rw [unitDistNum, show S.sym2.filter (fun p => dist p.out.1 p.out.2 = 1) =
    (S.offDiag.image Sym2.mk.uncurry).filter fun p => dist p.out.1 p.out.2 = 1 by
      ext p
      induction p with | _ x y => ?_
      have : dist x y = 1 → x ≠ y := by rintro h rfl; simp at h
      simp [D]
      aesop]
  omega

lemma I (f : ℝ² ≃ᵢ ℝ²) (A B : Finset ℝ²) (h : f '' A = B) : unitDistNum B = unitDistNum A := by
  obtain rfl : B = A.image f := Finset.coe_injective (by simp [h])
  rw [unitDistNum, unitDistNum, Finset.sym2_image, Finset.filter_image,
    Finset.card_image_of_injective _ (Sym2.map.injective f.injective)]
  congr 1
  refine Finset.filter_congr fun p _ => ?_
  induction p
  simp [D, f.dist_eq]

lemma G (S : Finset ℝ²) (hS : S.card = 4) (h5 : 5 ≤ unitDistNum S) :
    ∃ f : ℝ² ≃ᵢ ℝ², f '' {e w, e 0, e 1, e w'} = S := by
  have key := Finset.card_le_one.1 ((C S hS).1 h5)
  obtain ⟨s, hs, t, ht, hst, hP⟩ : ∃ s ∈ S, ∃ t ∈ S, s ≠ t ∧
      ∀ a ∈ S, a ≠ s → a ≠ t → ∀ b ∈ S, a ≠ b → dist a b = 1 := by
    by_cases h : ∃ s ∈ S, ∃ t ∈ S, s ≠ t ∧ ¬dist s t = 1
    · obtain ⟨s, hs, t, ht, hst, h⟩ := h
      refine ⟨s, hs, t, ht, hst, fun a ha h1 h2 b hb hab => by_contra fun h' => ?_⟩
      exact (Sym2.eq_iff.1 (key s(a, b) (Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _
        (Finset.mem_offDiag.2 ⟨ha, hb, hab⟩), by rwa [D]⟩) s(s, t) (Finset.mem_filter.2
        ⟨Finset.mem_image_of_mem _ (Finset.mem_offDiag.2 ⟨hs, ht, hst⟩), by rwa [D]⟩))).elim
        (fun h => h1 h.1) fun h => h2 h.1
    · obtain ⟨s, hs, t, ht, hst⟩ := Finset.one_lt_card.1 (by omega : 1 < S.card)
      exact ⟨s, hs, t, ht, hst, fun a ha _ _ b hb hab => by_contra fun h' => h ⟨a, ha, b, hb, hab, h'⟩⟩
  have ht' : t ∈ S.erase s := Finset.mem_erase.2 ⟨hst.symm, ht⟩
  obtain ⟨u, v, huv, he⟩ := Finset.card_eq_two.1 (by
    rw [Finset.card_erase_of_mem ht', Finset.card_erase_of_mem hs, hS] : ((S.erase s).erase t).card = 2)
  have hu : u ∈ (S.erase s).erase t := by simp [he]
  have hv : v ∈ (S.erase s).erase t := by simp [he]
  have hSe : S = {s, t, u, v} := by rw [← he, Finset.insert_erase ht', Finset.insert_erase hs]
  simp only [Finset.mem_erase] at hu hv
  have hU := hP _ hu.2.2 hu.2.1 hu.1
  have hV := hP _ hv.2.2 hv.2.1 hv.1
  obtain ⟨f, rfl, rfl⟩ := M _ _ (hU _ hv.2.2 huv)
  obtain ⟨s, rfl⟩ := f.surjective s
  obtain ⟨t, rfl⟩ := f.surjective t
  refine ⟨f, hSe ▸ ?_⟩
  rcases Q s (by rw [← f.dist_eq]; exact hU _ hs hu.2.1)
    (by rw [← f.dist_eq]; exact hV _ hs hv.2.1) with rfl | rfl <;>
  rcases Q t (by rw [← f.dist_eq]; exact hU _ ht hu.1)
    (by rw [← f.dist_eq]; exact hV _ ht hv.1) with rfl | rfl <;>
  first | exact absurd rfl hst | (ext; simp; tauto)

end Q77

open Q77 Erdos668 Erdos90

theorem OMA.solution : type_of% @Erdos668.erdos_668.variants.four_points := by
  have h3 := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have d : dist (e w) (e 0) = 1 ∧ dist (e w) (e 1) = 1 ∧ dist (e 0) (e 1) = 1 ∧
      dist (e 0) (e w') = 1 ∧ dist (e 1) (e w') = 1 := by norm_num [N, w, w', h3, div_pow]
  have hR : R.card = 4 := by norm_num [R, Complex.ext_iff, w, w', CharZero.eq_neg_self_iff]
  have h5 : 5 ≤ unitDistNum R := by
    refine (C R hR).2 ((Finset.card_le_card (t := {s(e w, e w')}) fun p hp => ?_).trans
      (Finset.card_singleton _).le)
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hp).1
    have hd := (Finset.mem_filter.1 hp).2
    simp only [Finset.mem_offDiag, R, Finset.mem_insert, Finset.mem_singleton] at hab
    rcases hab with ⟨rfl | rfl | rfl | rfl, rfl | rfl | rfl | rfl, hne⟩ <;>
      simp_all [D, dist_comm, Sym2.eq_swap]
  have hm : unitDistNum R = maxUnitDistances 4 := by
    refine le_antisymm (le_csSup (unitDistanceCounts_BddAbove 4) ⟨R, hR, rfl⟩)
      (csSup_le ⟨_, R, hR, rfl⟩ ?_)
    rintro _ ⟨S, hS, rfl⟩
    by_cases h : 5 ≤ unitDistNum S
    · obtain ⟨f, hf⟩ := G S hS h
      rw [I f R S (by rw [← hf]; simp [R])]
    · omega
  exact ⟨e w, e 0, e 1, e w', d.1, d.2.1, d.2.2.1, d.2.2.2.1, d.2.2.2.2, hR, fun B hB =>
    ⟨fun h => G B hB (by omega), fun ⟨f, hf⟩ => (I f R B (by rw [← hf]; simp [R])).trans hm⟩⟩
