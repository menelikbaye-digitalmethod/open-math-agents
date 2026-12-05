import OMAStatements.S_mo_301079
import Mathlib
open OMA.S_mo_301079 Finset
theorem OMA.solution : type_of% @OMA.S_mo_301079.main := by
 intro B _ _ i k hk hT r hr
 classical
 have hm (s : Finset B) : 0 ≤ mass k s := sum_nonneg fun j _ => hk j
 have hd (s : Finset B) : 0 < total k + 9*r*mass k s := by have := hm s; positivity
 have screen (s : Finset B) : willing k r s ↔ ∀ j ∈ s, k j * (total k + 9 * mass k s) ≤ total k * mass k s := by
  unfold willing share
  constructor <;> intro h j hj
  · have H := (div_le_div_iff₀ hT (hd s)).mp (h j hj)
    apply le_of_not_gt; intro hn
    nlinarith [mul_pos hr (sub_pos.mpr hn)]
  · apply (div_le_div_iff₀ hT (hd s)).mpr
    nlinarith [mul_nonneg hr.le (sub_nonneg.mpr (h j hj))]
 have cmp (s t : Finset B) (ho : offer i s) (hw : willing k r s) : share k r t i ≤ share k r s i ↔ mass k t ≤ mass k s := by
   have hc := (screen s).mp hw i ho.1
   have hb : 0 < total k - 9*k i := by
    by_contra! hn
    have hi : 0 < k i := by linarith
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hn (hm s), mul_pos hi hT]
   have hpos : 0 < r * ((total k - 9*k i) + 9*r*k i) := by have := hk i; positivity
   unfold share
   rw [div_le_div_iff₀ (hd t) (hd s)]
   constructor
   · intro h
     by_contra! hn
     nlinarith only [h, mul_pos hpos (sub_pos.mpr hn)]
   · intro h
     nlinarith only [mul_nonneg hpos.le (sub_nonneg.mpr h)]
 refine ⟨screen, fun s t hs hw _ _ => cmp s t hs hw, ?_⟩
 by_cases H : ∃ s, offer i s ∧ willing k r s
 · right
   let F := univ.filter (fun s : Finset B => offer i s ∧ willing k r s)
   have hf (s : Finset B) : s ∈ F ↔ offer i s ∧ willing k r s := by simp [F]
   obtain ⟨a,ha⟩ := H
   obtain ⟨s,hs,hmax⟩ := F.exists_max_image (mass k) ⟨a,(hf a).mpr ha⟩
   obtain ⟨ho,hw⟩ := (hf s).mp hs
   refine ⟨s, ho, hw, ?_⟩
   intro t ht wt
   have hle := hmax t ((hf t).mpr ⟨ht,wt⟩)
   exact ⟨hle,(cmp s t ho hw).mpr hle⟩
 · exact Or.inl H
