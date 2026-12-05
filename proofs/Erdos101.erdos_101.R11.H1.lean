import OMAReductions.R_Erdos101_erdos_101_R11

/-! Maximize the number of retained quadruples minus a fixed charge per vertex.
Deleting one vertex gives the minimum degree. Quadruples through a fixed
vertex use distinct second vertices by the five-point exclusion. -/

open Finset OMA.R_Erdos101_erdos_101_R11

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R11.H1 := by
  classical
  intro δ hδ
  refine ⟨δ / 2, by positivity, 1, ?_⟩
  intro Z Q hn hfive hquad hdense
  let family (W : Finset ℂ) := Q.filter (fun F => F ⊆ W)
  let charge : ℝ := δ / 2 * Z.card
  let score (W : Finset ℂ) : ℝ := (family W).card - charge * W.card
  obtain ⟨W, hWsub, hmax⟩ := Z.powerset.exists_max_image score ⟨Z, mem_powerset.mpr Subset.rfl⟩
  have hWZ := mem_powerset.mp hWsub
  have hfull : family Z = Q := filter_true_of_mem (fun F hF => (hquad F hF).1)
  have hbest := hmax Z (mem_powerset.mpr Subset.rfl)
  change ((family Z).card : ℝ) - charge * Z.card ≤ ((family W).card : ℝ) - charge * W.card at hbest
  rw [hfull] at hbest
  have hcharge : 0 ≤ charge := by dsimp [charge]; positivity
  have hZn : (0 : ℝ) < Z.card := by exact_mod_cast (show 0 < Z.card by omega)
  have hret : δ / 2 * (Z.card : ℝ)^2 ≤ (family W).card := by
    dsimp [charge] at hbest
    nlinarith [mul_nonneg hcharge (Nat.cast_nonneg W.card)]
  have hQpos : 0 < (family W).card := by
    exact_mod_cast (lt_of_lt_of_le (show 0 < δ / 2 * (Z.card : ℝ)^2 by positivity) hret)
  have hdegree (z : ℂ) (hz : z ∈ W) :
      charge ≤ ((family W).filter (fun F => z ∈ F)).card := by
    have hdel := hmax (W.erase z) (mem_powerset.mpr ((erase_subset z W).trans hWZ))
    have heq : family (W.erase z) = (family W).filter (fun F => z ∉ F) := by
      ext F
      simp only [family, mem_filter]
      constructor
      · rintro ⟨hF, hsub⟩
        exact ⟨⟨hF, hsub.trans (erase_subset z W)⟩, fun hzF => (mem_erase.mp (hsub hzF)).1 rfl⟩
      · rintro ⟨⟨hF, hsub⟩, hnot⟩
        exact ⟨hF, fun x hx => mem_erase.mpr ⟨fun he => hnot (he ▸ hx), hsub hx⟩⟩
    change ((family (W.erase z)).card : ℝ) - charge * (W.erase z).card ≤
      ((family W).card : ℝ) - charge * W.card at hdel
    rw [heq] at hdel
    have hsum := (family W).card_filter_add_card_filter_not (fun F => z ∈ F)
    have hcount : ((W.erase z).card : ℝ) + 1 = W.card := by exact_mod_cast card_erase_add_one hz
    have hsplit : (((family W).filter (fun F => z ∈ F)).card : ℝ) +
        ((family W).filter (fun F => z ∉ F)).card = (family W).card := by exact_mod_cast hsum
    nlinarith [congrArg (fun x : ℝ => charge*x) hcount]
  obtain ⟨F₀, hF₀⟩ := card_pos.mp hQpos
  obtain ⟨hFQ, hFW⟩ := mem_filter.mp hF₀
  have hFpos : 0 < F₀.card := by rw [(hquad F₀ hFQ).2.1]; decide
  obtain ⟨z, hzF⟩ := card_pos.mp hFpos
  let other (F : Finset ℂ) := if h : 1 < F.card then Classical.choose (exists_mem_ne h z) else z
  have hother {F : Finset ℂ} (h : F ∈ family W) : other F ∈ F ∧ other F ≠ z := by
    have h4 := (hquad F (mem_filter.mp h).1).2.1
    have hgt : 1 < F.card := by omega
    simpa [other, hgt] using Classical.choose_spec (exists_mem_ne hgt z)
  have hcap : ((family W).filter (fun F => z ∈ F)).card ≤ W.card := by
    apply card_le_card_of_injOn other
    · intro F hF
      obtain ⟨hq, _⟩ := mem_filter.mp hF
      exact (mem_filter.mp hq).2 (hother hq).1
    · intro F hF G hG hEq
      obtain ⟨hf, hzf⟩ := mem_filter.mp hF
      obtain ⟨hg, hzg⟩ := mem_filter.mp hG
      obtain ⟨hfZ, hf4, hfc⟩ := hquad F (mem_filter.mp hf).1
      obtain ⟨hgZ, hg4, hgc⟩ := hquad G (mem_filter.mp hg).1
      exact complex_quad_unique_of_two_pts hfive hfZ hf4 hfc hgZ hg4 hgc
        (Ne.symm (hother hf).2) hzf (hother hf).1 hzg (hEq.symm ▸ (hother hg).1)
  have hsize : (W.card : ℝ) ≤ Z.card := by exact_mod_cast card_le_card hWZ
  refine ⟨W, family W, hWZ, filter_subset _ _, (hdegree z (hFW hzF)).trans (by exact_mod_cast hcap),
    ?_, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_left (by gcongr) (by positivity : 0 ≤ δ / 2)).trans hret
  · intro F hF
    exact ⟨(mem_filter.mp hF).2, (hquad F (mem_filter.mp hF).1).2⟩
  · intro v hv
    exact (mul_le_mul_of_nonneg_left hsize (by positivity : 0 ≤ δ / 2)).trans (hdegree v hv)

