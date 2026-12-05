import OMAStatements.S_mo_209709
import Mathlib

open Finset Filter Topology
open OMA.S_mo_209709
namespace Multicast

variable {n m : ℕ} {k : Fin n → ℕ}

private noncomputable def charge (w : ℝ) : ℕ → ℝ
  | 0 => 0
  | j+1 => charge w j + w / (j+1 : ℕ)

private def others (a : Routes k m) (p : Profile k) (e : Fin m) (i : Fin n) :=
  (users a p e).erase i

private lemma edge_split (a : Routes k m) (p : Profile k) (e : Fin m) (i : Fin n) (x : ℝ) :
    charge x (users a p e).card =
      charge x (others a p e i).card +
      (if e ∈ a i (p i) then x / (users a p e).card else 0) := by
  by_cases h : e ∈ a i (p i)
  · have hi : i ∈ users a p e := by simpa [users] using h
    have hc := Finset.card_erase_add_one hi
    change charge x (users a p e).card = charge x ((users a p e).erase i).card + _
    rw [if_pos h, ← hc, charge]
  · have hi : i ∉ users a p e := by simpa [users] using h
    simp [others, h, Finset.erase_eq_of_notMem hi]

private noncomputable def potential (a : Routes k m) (w : Fin m → ℝ) (p : Profile k) :=
  ∑ e, charge (w e) (users a p e).card

private lemma split_bill (a : Routes k m) (w : Fin m → ℝ) (p : Profile k) (i : Fin n) :
    potential a w p = (∑ e, charge (w e) (others a p e i).card) + bill a w p i := by
  simp only [potential, fun e ↦ edge_split a p e i (w e), Finset.sum_add_distrib,
    bill, Finset.sum_ite_mem, Finset.univ_inter]

private lemma nash_exists (a : Routes k m) (w : Fin m → ℝ) (o : Profile k) :
    ∃ p, Nash a w p := by
  classical
  obtain ⟨p, _, hp⟩ := Finset.exists_min_image univ (potential a w) ⟨o, mem_univ _⟩
  refine ⟨p, fun i b ↦ ?_⟩
  let q := Function.update p i b
  have h (e : Fin m) : others a q e i = others a p e i := by
    ext j
    by_cases hj : j = i
    · subst j
      simp [others]
    · simp [others, users, q, hj]
  have := hp q (mem_univ _)
  rw [split_bill a w p i, split_bill a w q i] at this
  simpa only [h, add_le_add_iff_left] using this

private lemma stable (a : Routes k m) (w : Fin m → ℝ) (d : Fin m → ℝ) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ p, Nash a (fun e ↦ w e + t * d e) p → Nash a w p := by
  classical
  apply Filter.eventually_all.mpr
  intro p
  by_cases hn : Nash a w p
  · exact Filter.Eventually.of_forall (fun _ _ ↦ hn)
  · obtain ⟨i,b,h⟩ : ∃ i b, bill a w (Function.update p i b) i < bill a w p i := by
      simpa [Nash, not_forall] using hn
    let cost (q : Profile k) (t : ℝ) := bill a (fun e ↦ w e + t * d e) q i
    have cont (q : Profile k) : Continuous (cost q) := by
      dsimp [cost, bill]
      fun_prop
    have h0 : cost (Function.update p i b) 0 < cost p 0 := by simpa [cost] using h
    filter_upwards [(cont _).continuousAt.eventually_lt (cont p).continuousAt h0] with t ht
    intro htN
    exact False.elim (ht.not_ge (htN i b))

private theorem improve (a : Routes k m) (w : Fin m → ℝ) (r : ℝ)
    (hw : ∀ e, 0 ≤ w e) (hr : BestRatio a w r) (hlt : 1 < r) :
    ∃ (v : Fin m → ℝ) (s : ℝ), (∀ e, w e ≤ v e) ∧ BestRatio a v s ∧ r < s ∧
        (∀ q, Nash a v q → Nash a w q) := by
  classical
  obtain ⟨o,p,ho,hmin,hp,hbest,rfl⟩ := hr
  let d (e : Fin m) : ℝ := if e ∈ used a o then 0 else 1
  have hev := (stable a w d).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))
  obtain ⟨t, ht, hstab⟩ := (Filter.Eventually.and (show ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Set.Ioi 0 from self_mem_nhdsWithin) hev).exists
  have ht' : 0 < t := ht
  let v (e : Fin m) := w e + t * d e
  have hle (e : Fin m) : w e ≤ v e := by
    dsimp [v,d]
    split <;> simp [ht'.le]
  have heq : social a v o = social a w o := by
    apply Finset.sum_congr rfl
    intro e he
    simp [v,d,he]
  have hopt (q : Profile k) : social a v o ≤ social a v q := by
    rw [heq]
    exact (hmin q).trans (Finset.sum_le_sum (fun e _ ↦ hle e))
  obtain ⟨q,hq⟩ := nash_exists a v o
  let ns := Finset.univ.filter (Nash a v)
  have hn : q ∈ ns := by simpa [ns] using hq
  obtain ⟨b,hb,hbmin⟩ := Finset.exists_min_image ns (social a v) ⟨_,hn⟩
  have hbN : Nash a v b := (Finset.mem_filter.mp hb).2
  have hbw := hbest b (hstab b hbN)
  have hpo : social a w o < social a w p := by
    simpa using (lt_div_iff₀ ho).mp hlt
  have hsub : ¬ used a b ⊆ used a o := by
    intro h
    have h' : social a w b ≤ social a w o :=
      Finset.sum_le_sum_of_subset_of_nonneg h (fun e _ _ ↦ hw e)
    linarith
  obtain ⟨e, heb, heo⟩ := Finset.not_subset.mp hsub
  have hg : social a w b < social a v b := by
    apply Finset.sum_lt_sum (fun e _ ↦ hle e)
    exact ⟨e,heb,by simpa [v,d,heo] using ht'⟩
  refine ⟨v, social a v b / social a v o, hle, ⟨o,b,heq ▸ ho,hopt,hbN,?_,rfl⟩,?_,hstab⟩
  · intro j hj
    exact hbmin j (by simp [ns,hj])
  · rw [heq]
    exact (div_lt_div_iff_of_pos_right ho).mpr (hbw.trans_lt hg)

private def priceQ (e : Fin 3) : ℚ := if e = 2 then 3/4 else 1
private abbrev Play := Profile (fun _ : Fin 2 ↦ 2)
private def socialQ (p : Play) := ∑ e ∈ used triangle p, priceQ e
private def billQ (p : Play) (i : Fin 2) :=
  ∑ e ∈ triangle i (p i), priceQ e / (users triangle p e).card

private lemma price_cast (e : Fin 3) : (priceQ e : ℝ) = triangleCost e := by
  simp only [priceQ, triangleCost]
  split <;> norm_num

private lemma example_ratio : BestRatio triangle triangleCost (8/7) := by
  have hs (p : Play) : social triangle triangleCost p = (socialQ p : ℝ) := by
    simp [socialQ, social, price_cast]
  have hb (p : Play) (i : Fin 2) : bill triangle triangleCost p i = (billQ p i : ℝ) := by
    simp [billQ, bill, price_cast]
  have opt : socialQ ![0,1] = 7/4 := by decide +kernel
  have direct : socialQ ![0,0] = 2 := by decide +kernel
  refine ⟨![0,1], ![0,0], ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp only [Nash, hs, hb, Rat.cast_le]
  all_goals first | decide +kernel | norm_num [opt, direct]

end Multicast

theorem OMA.solution : type_of% @OMA.S_mo_209709.main :=
  ⟨Multicast.example_ratio, fun _ _ _ a w r ↦ Multicast.improve a w r⟩