import OMAReductions.R_Erdos101_erdos_101_R6

/-! Fourfold vertices determine pairs of lines injectively. Maximize the number of
surviving vertices minus a linear penalty on the number of retained lines. -/

open EuclideanGeometry
open scoped Classical
namespace OMA.DualCore

private def onLine (a q : ℝ²) : Prop := q 1 = a 0 * q 0 - a 1

private theorem eq_of_coords {u v : ℝ²} (h : u 0 = v 0) (h' : u 1 = v 1) : u = v := by
  apply WithLp.ofLp_injective
  funext i
  fin_cases i <;> assumption

private theorem unique_crossing {a b q r : ℝ²} (hne : a ≠ b)
    (haq : onLine a q) (hbq : onLine b q) (har : onLine a r) (hbr : onLine b r) : q = r := by
  unfold onLine at *
  have hdiff : a 0 - b 0 ≠ 0 := by
    intro h
    have he : a 0 = b 0 := sub_eq_zero.mp h
    rw [he] at haq
    exact hne (eq_of_coords he (by linarith))
  have hprod : (a 0 - b 0) * (q 0 - r 0) = 0 := by linarith [haq,hbq,har,hbr]
  have hx := sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hdiff)
  exact eq_of_coords hx (by rw [haq, har, hx])

private theorem pair_bound (B U : Finset ℝ²)
    (rich : ∀ q ∈ U, (B.filter (fun a => onLine a q)).card = 4) :
    U.card ≤ B.card * B.card := by
  classical
  have witnesses (q : U) : ∃ w : ↥(B ×ˢ B),
      w.val.1 ≠ w.val.2 ∧ onLine w.val.1 q ∧ onLine w.val.2 q := by
    have two : 1 < (B.filter (fun a => onLine a q)).card := by rw [rich q q.property]; decide
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp two
    obtain ⟨haB, haq⟩ := Finset.mem_filter.mp ha
    obtain ⟨hbB, hbq⟩ := Finset.mem_filter.mp hb
    exact ⟨⟨(a,b), Finset.mem_product.mpr ⟨haB,hbB⟩⟩, hab, haq, hbq⟩
  choose pair spec using witnesses
  rw [← Finset.card_product]
  apply Finset.card_le_card_of_injective (f := pair)
  intro q r he
  have hr := spec r
  rw [← he] at hr
  exact Subtype.ext (unique_crossing (spec q).1 (spec q).2.1 (spec q).2.2 hr.2.1 hr.2.2)

theorem extraction : OMA.R_Erdos101_erdos_101_R6.H1 := by
  classical
  intro δ hd
  refine ⟨δ/2, by positivity, 1, ?_⟩
  intro A Q hne _ four dense
  let keep (B : Finset ℝ²) := Q.filter (fun q => ∀ a ∈ A, onLine a q → a ∈ B)
  let t : ℝ := δ/2 * A.card
  let score (B : Finset ℝ²) : ℝ := (keep B).card - t * B.card
  obtain ⟨B, hB, best⟩ := Finset.exists_max_image A.powerset score ⟨A, Finset.mem_powerset.mpr (fun _ h => h)⟩
  have hBA := Finset.mem_powerset.mp hB
  have keepA : keep A = Q := by
    apply Finset.filter_true_of_mem
    exact fun _ _ _ ha _ => ha
  have hscore := best A (Finset.mem_powerset.mpr (fun _ h => h))
  dsimp only [score] at hscore
  rw [keepA] at hscore
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hdense : δ/2 * (A.card : ℝ)^2 ≤ (keep B).card := by
    have hmul := mul_nonneg ht (Nat.cast_nonneg B.card : 0 ≤ (B.card : ℝ))
    dsimp only [t] at hscore hmul
    nlinarith
  have rich (q : ℝ²) (hq : q ∈ keep B) : (B.filter (fun a => onLine a q)).card = 4 := by
    obtain ⟨hqQ,allB⟩ := Finset.mem_filter.mp hq
    rw [← four q hqQ]
    congr 1
    ext a
    simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨hBA h.1,h.2⟩, fun h => ⟨allB a h.1 h.2,h.2⟩⟩
  have hba : (B.card : ℝ) ≤ A.card := by exact_mod_cast Finset.card_le_card hBA
  have hbound : ((keep B).card : ℝ) ≤ B.card * A.card := by
    exact_mod_cast (pair_bound B (keep B) rich).trans (Nat.mul_le_mul_left _ (Finset.card_le_card hBA))
  have hpos : 0 < (A.card : ℝ) := by exact_mod_cast hne
  refine ⟨B,keep B,hBA,Finset.filter_subset _ _, ?_,?_,rich,?_⟩
  · apply (le_of_mul_le_mul_right (a := (A.card : ℝ)) ?_ hpos)
    nlinarith
  · exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hba 2) (by positivity)).trans hdense
  · intro a ha
    have hopt := best (B.erase a) (Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans hBA))
    have hpart : keep (B.erase a) = (keep B).filter (fun q => ¬ onLine a q) := by
      ext q
      simp only [keep, Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨hq, hm⟩
        exact ⟨⟨hq, fun b hb hl => (hm b hb hl).2⟩, fun hl => (hm a (hBA ha) hl).1 rfl⟩
      · rintro ⟨⟨hq, hm⟩, hn⟩
        exact ⟨hq, fun b hb hl => ⟨fun h => hn (h ▸ hl), hm b hb hl⟩⟩
    have hsum := Finset.card_filter_add_card_filter_not (s := keep B) (fun q => onLine a q)
    rw [← hpart] at hsum
    have hsum' : (((keep B).filter (fun q => onLine a q)).card : ℝ) + (keep (B.erase a)).card = (keep B).card := by exact_mod_cast hsum
    have hcard : ((B.erase a).card : ℝ) + 1 = B.card := by exact_mod_cast Finset.card_erase_add_one ha
    dsimp only [score] at hopt
    have ht' : t ≤ (((keep B).filter (fun q => onLine a q)).card : ℝ) := by nlinarith [congrArg (fun x : ℝ => t*x) hcard]
    exact (mul_le_mul_of_nonneg_left hba (by positivity : 0 ≤ δ/2)).trans ht'

end OMA.DualCore

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R6.H1 := OMA.DualCore.extraction
