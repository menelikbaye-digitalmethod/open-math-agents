import FormalConjectures.GreensOpenProblems.«87»
import Mathlib.GroupTheory.Perm.Centralizer

open Equiv Finset Filter
open scoped BigOperators Nat Topology Classical

private abbrev SC (V : Type*) := {f : Perm V // ∀ x y, f.SameCycle x y}
private def HK {V : Type*} (f : Perm V) (k : ℕ) := ∃ B : Finset V, B.card = k ∧ ∀ x, f x ∈ B ↔ x ∈ B
private noncomputable def sc {V : Type*} (f : Perm V) (k : ℕ) : ℝ := if HK f k then 1 else 0

private lemma hk_iff {n k : ℕ} {f : Perm (Fin n)} : HK f k ↔ Green87.FixesSet f k :=
  ⟨fun ⟨s, hs, h⟩ => ⟨s, hs, by
      ext x; simp only [mem_image]
      exact ⟨fun ⟨a, ha, e⟩ => e ▸ (h a).mpr ha, fun hx => ⟨f.symm x, (h _).mp (by simpa using hx), f.apply_symm_apply _⟩⟩⟩,
   fun ⟨s, hs, he⟩ => ⟨s, hs, fun x => by nth_rw 1 [← he]; simp [f.injective.eq_iff]⟩⟩

private lemma sc_sum {V : Type*} [Fintype V] [DecidableEq V] (k : ℕ) :
    ∑ f : Perm V, sc f k = (Fintype.card V)! * Green87.i (Fintype.card V) k := by
  let e := Fintype.equivFin V
  have hcon (f : Perm V) : sc (e.permCongr f) k = sc f k := by
    unfold sc; refine if_congr ⟨fun ⟨B, hB, hin⟩ => ⟨B.map e.symm.toEmbedding, by simpa, fun y => ?_⟩,
      fun ⟨B, hB, hin⟩ => ⟨B.map e.toEmbedding, by simpa, fun y => ?_⟩⟩ rfl rfl
    · simpa [Equiv.permCongr_apply, Finset.mem_map_equiv] using hin (e y)
    · simpa [Equiv.permCongr_apply, Finset.mem_map_equiv] using hin (e.symm y)
  calc _ = ∑ f : Perm (Fin (Fintype.card V)), sc f k := by
        rw [← (Equiv.permCongr e).sum_comp fun f => sc f k]
        exact sum_congr rfl fun f _ => (hcon f).symm
    _ = _ := by
        unfold Green87.i sc
        simp only [hk_iff, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
        rw [mul_div_cancel₀ _ (by positivity)]; simp [Fintype.card_subtype, Finset.sum_boole]

private lemma inv_cyc {V : Type*} {f : Perm V} {S : Finset V} (h : ∀ y, f y ∈ S ↔ y ∈ S)
    {x y : V} (hc : f.SameCycle x y) (hx : x ∈ S) : y ∈ S := by
  obtain ⟨i, rfl⟩ := hc
  simpa only [Perm.subtypePerm_zpow, Perm.subtypePerm_apply] using ((f.subtypePerm h ^ i) (⟨x, hx⟩ : S)).2

private lemma cyc_card (W : Type*) [Fintype W] [Nonempty W] : Nat.card (SC W) = (Fintype.card W - 1)! := by
  by_cases h : 2 ≤ Fintype.card W
  · have : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp h
    have ic (f : Perm W) : (∀ x y, f.SameCycle x y) ↔ f.cycleType = {Fintype.card W} :=
      ⟨fun hf => by
        have hnf (x : W) : f x ≠ x := by
          obtain ⟨y, hy⟩ := exists_ne x
          exact fun he => hy (Perm.SameCycle.eq_of_left (hf x y) he).symm
        let x : W := Classical.choice inferInstance
        have hcy : f.IsCycle := ⟨x, hnf x, fun b _ => hf x b⟩
        simp [hcy.cycleType, eq_univ_of_forall fun y => Perm.mem_support.mpr (hnf y)],
       fun hf => by
        have hcy : f.IsCycle := Perm.card_cycleType_eq_one.mp (by simp [hf])
        have hcard := f.sum_cycleType; rw [hf, Multiset.sum_singleton] at hcard
        have hs : f.support = univ := eq_univ_of_card f.support hcard.symm
        exact fun x y => hcy.isCycleOn.2 (Perm.mem_support.mp (hs ▸ mem_univ x)) (Perm.mem_support.mp (hs ▸ mem_univ y))⟩
    rw [show Nat.card (SC W) = Fintype.card {f : Perm W // f.cycleType = {Fintype.card W}} from
      (Nat.card_congr (Equiv.subtypeEquivRight ic)).trans Nat.card_eq_fintype_card]
    simpa [Fintype.card_subtype] using Perm.card_of_cycleType_singleton (α := W) h le_rfl
  · have hc : Fintype.card W = 1 := by have := Fintype.card_pos (α := W); omega
    obtain ⟨w, hw⟩ := Fintype.card_eq_one_iff.mp hc
    letI : Unique W := ⟨⟨w⟩, hw⟩
    letI : Unique (SC W) := ⟨⟨⟨1, fun x y => (Subsingleton.elim x y).sameCycle _⟩⟩, fun _ => Subtype.ext (Subsingleton.elim _ _)⟩
    simp [hc]

theorem OMA.solution : type_of% @Green87.green_87.variants.exists_tendsto := fun k => by
  have hrec (n : ℕ) : (∑ m ∈ range (n + 1), Green87.i m k) ≤ (n + 1 : ℝ) * Green87.i (n + 1) k ∧
      (n + 1 : ℝ) * Green87.i (n + 1) k ≤ (∑ m ∈ range (n + 1), Green87.i m k) + k := by
    let x : Fin (n + 1) := 0
    let rest (f : Perm (Fin (n + 1))) : Finset (Fin (n + 1)) := univ.filter fun y => ¬ f.SameCycle x y
    let P := (univ.erase x).powerset
    let sl (S : Finset (Fin (n + 1))) : ℝ := ∑ f ∈ univ.filter fun f => rest f = S, sc f k
    let err (m : ℕ) : ℝ := if n + 1 - m ≤ k then 1 else 0
    let wt (m : ℕ) : ℝ := (m ! : ℝ) * (n - m)!
    have hsub (f : Perm (Fin (n + 1))) : rest f ∈ P := mem_powerset.mpr fun y hy => by
      simp only [mem_erase, mem_univ, and_true]; rintro rfl
      exact (mem_filter.mp hy).2 (Perm.SameCycle.refl _ _)
    have hsum : ∑ S ∈ P, sl S = ((n + 1)! : ℝ) * Green87.i (n + 1) k := by
      dsimp [sl]; rw [sum_fiberwise_of_maps_to fun f _ => hsub f, sc_sum]; simp
    have hsh (a : ℕ → ℝ) : ∑ S ∈ P, wt S.card * a S.card = (n ! : ℝ) * ∑ m ∈ range (n + 1), a m := by
      have hc : (univ.erase x).card = n := by simp
      dsimp [P]; rw [sum_powerset, hc, mul_sum]
      refine sum_congr rfl fun m hm => ?_
      rw [Finset.sum_powersetCard m _ fun l => wt l * a l, hc, nsmul_eq_mul]
      have h : (n.choose m : ℝ) * (m ! : ℝ) * ((n - m)! : ℝ) = n ! := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by have := mem_range.mp hm; omega : m ≤ n)
      rw [← h]; dsimp [wt]; ring
    have hsl (S : Finset (Fin (n + 1))) (hS : S ∈ P) :
        wt S.card * Green87.i S.card k ≤ sl S ∧ sl S ≤ wt S.card * (Green87.i S.card k + err S.card) := by
      have hx : x ∉ S := fun hx => (mem_erase.mp (mem_powerset.mp hS hx)).1 rfl
      let W := {y : Fin (n + 1) // y ∉ S}
      letI : Nonempty W := ⟨⟨x, hx⟩⟩
      let jn (g : Perm S) (c : Perm W) : Perm (Fin (n + 1)) := Perm.subtypeCongr (p := (· ∈ S)) g c
      have jmem (g : Perm S) (c : Perm W) (y : Fin (n + 1)) : jn g c y ∈ S ↔ y ∈ S := by
        by_cases h : y ∈ S
        · simpa [jn, h] using (g ⟨y, h⟩).2
        · simpa [jn, h] using (c ⟨y, h⟩).2
      have jL (g : Perm S) (c : Perm W) : (jn g c).subtypePerm (jmem g c) = g := by ext z; simp [jn]
      have jR (g : Perm S) (c : Perm W) : (jn g c).subtypePerm (fun y => not_congr (jmem g c y)) = c := by ext z; simp [jn]
      have rjn (g : Perm S) (c : SC W) : rest (jn g c.1) = S := by
        ext y; simp only [rest, mem_filter, mem_univ, true_and]
        by_cases hy : y ∈ S
        · exact iff_of_true (fun h => hx (inv_cyc (jmem g c.1) h.symm hy)) hy
        · refine iff_of_false (not_not_intro ?_) hy
          have h := c.2 ⟨x, hx⟩ ⟨y, hy⟩; rw [← jR g c.1] at h; exact Perm.sameCycle_subtypePerm.mp h
      have hfm (f : {f : Perm (Fin (n + 1)) // rest f = S}) (y : Fin (n + 1)) : f.1 y ∈ S ↔ y ∈ S := by
        obtain ⟨f, rfl⟩ := f; simp [rest]
      let feq : (Perm S × SC W) ≃ {f : Perm (Fin (n + 1)) // rest f = S} :=
        ⟨fun a => ⟨jn a.1 a.2.1, rjn a.1 a.2⟩,
         fun f => (f.1.subtypePerm (hfm f), ⟨f.1.subtypePerm fun y => not_congr (hfm f y), fun y z => by
           apply Perm.sameCycle_subtypePerm.mpr
           have hr (w : W) : f.1.SameCycle x w := by
             by_contra h; exact w.2 (by have hw : w.1 ∈ rest f.1 := mem_filter.mpr ⟨mem_univ _, h⟩; rwa [f.2] at hw)
           exact (hr y).symm.trans (hr z)⟩),
         fun ⟨_, _⟩ => Prod.ext (jL _ _) (Subtype.ext (jR _ _)),
         fun f => Subtype.ext <| Equiv.ext fun y => by by_cases hy : y ∈ S <;> simp [jn, hy]⟩
      have hW : Fintype.card W = n + 1 - S.card := by rw [Fintype.card_subtype_compl]; simp
      have hC : (Fintype.card (SC W) : ℝ) = ((n - S.card)! : ℕ) := by
        rw [← Nat.card_eq_fintype_card, cyc_card, hW, show n + 1 - S.card - 1 = n - S.card by omega]
      have hsf : sl S = ∑ g : Perm S, ∑ c : SC W, sc (jn g c.1) k := by
        dsimp [sl]; rw [Finset.sum_subtype (p := fun f => rest f = S) _ (by simp) _, ← feq.sum_comp, Fintype.sum_prod_type]; rfl
      have hkj (g : Perm S) (c : SC W) : (HK g k → HK (jn g c.1) k) ∧ (k < Sᶜ.card → HK (jn g c.1) k → HK g k) :=
        ⟨fun ⟨T, hT, hi⟩ => ⟨T.map (Function.Embedding.subtype _), by simpa, fun y => by
          by_cases hy : y ∈ S
          · rw [show jn g c.1 y = (g ⟨y, hy⟩).1 by simp [jn, hy]]
            change (Function.Embedding.subtype _) (g ⟨y, hy⟩) ∈ _ ↔ (Function.Embedding.subtype _) (⟨y, hy⟩ : S) ∈ _
            simpa only [Finset.mem_map'] using hi ⟨y, hy⟩
          · have hf := (jmem g c.1 y).not.mpr hy
            exact iff_of_false (fun h => hf (T.property_of_mem_map_subtype h)) (fun h => hy (T.property_of_mem_map_subtype h))⟩,
         fun hk ⟨B, hB, hin⟩ => by
          have hb : ∀ z ∈ B, z ∈ S := fun z hz => by
            by_contra hzs
            have hsub : Sᶜ ⊆ B := fun y hy => by
              have hc := c.2 ⟨z, hzs⟩ ⟨y, mem_compl.mp hy⟩; rw [← jR g c.1] at hc
              exact inv_cyc hin (Perm.sameCycle_subtypePerm.mp hc) hz
            exact (not_le_of_gt hk) (hB ▸ card_le_card hsub)
          exact ⟨B.subtype (· ∈ S), by rw [← card_map (Function.Embedding.subtype _)]; exact (congrArg card (subtype_map_of_mem hb)).trans hB,
            fun y => by simpa [jn] using hin (y : Fin (n + 1))⟩⟩
      have hb (g : Perm S) (c : SC W) : sc g k ≤ sc (jn g c.1) k ∧ sc (jn g c.1) k ≤ sc g k + err S.card := by
        have h := hkj g c
        by_cases h1 : HK g k
        · simp [sc, h1, h.1 h1, err]; split_ifs <;> norm_num
        · by_cases h2 : HK (jn g c.1) k
          · have hh' : n + 1 - S.card ≤ k := by simpa [card_compl] using le_of_not_gt fun hk => h1 (h.2 hk h2)
            simp [sc, h1, h2, err]; split_ifs <;> [rfl; omega]
          · simp [sc, h1, h2, err]; split_ifs <;> norm_num
      have ev (d : ℝ) : (∑ g : Perm S, ∑ _c : SC W, (sc g k + d)) = wt S.card * (Green87.i S.card k + d) := by
        simp only [sum_const, card_univ, nsmul_eq_mul, hC, ← mul_sum, sum_add_distrib]
        rw [sc_sum (V := S)]; simp only [Fintype.card_coe, Fintype.card_perm]; dsimp [wt]; ring
      rw [hsf]
      exact ⟨by rw [← add_zero (Green87.i S.card k), ← ev]; exact sum_le_sum fun g _ => sum_le_sum fun c _ => by simpa using (hb g c).1,
        by rw [← ev]; exact sum_le_sum fun g _ => sum_le_sum fun c _ => (hb g c).2⟩
    have hlow := sum_le_sum (s := P) fun S hS => (hsl S hS).1
    have hupp := sum_le_sum (s := P) fun S hS => (hsl S hS).2
    rw [hsum, hsh fun m => Green87.i m k] at hlow
    rw [hsum, hsh fun m => Green87.i m k + err m, sum_add_distrib] at hupp
    have herr : (∑ m ∈ range (n + 1), err m) ≤ k := by
      simp only [err, sum_boole]
      exact_mod_cast ((card_le_card fun m hm => by simp_all [mem_filter, mem_range, mem_Ico]; omega :
        ((range (n + 1)).filter fun m => n + 1 - m ≤ k).card ≤ (Ico (n + 1 - k) (n + 1)).card).trans (by rw [Nat.card_Ico]; omega))
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hlow hupp
    have hn : (0 : ℝ) < n ! := by positivity
    exact ⟨le_of_mul_le_mul_left (by nlinarith only [hlow]) hn,
      le_of_mul_le_mul_left (by nlinarith only [hupp, mul_le_mul_of_nonneg_left herr hn.le]) hn⟩
  let avg (n : ℕ) := (∑ m ∈ range (n + 1), Green87.i m k) / (n + 1 : ℝ)
  have hav (n : ℕ) : avg n ≤ Green87.i (n + 1) k ∧ Green87.i (n + 1) k ≤ avg n + (k : ℝ) / (n + 1) := by
    have hpos : 0 < (n : ℝ) + 1 := by positivity
    obtain ⟨hl, hu⟩ := hrec n
    exact ⟨(div_le_iff₀ hpos).mpr (by linarith), by dsimp [avg]; rw [← add_div]; exact (le_div_iff₀ hpos).mpr (by linarith)⟩
  have hm : Monotone avg := monotone_nat_of_le_succ fun n => by
    have h := (hav n).1; dsimp [avg] at h ⊢
    rw [sum_range_succ _ (n + 1), Nat.cast_add, Nat.cast_one]
    have hh := (div_le_iff₀ (by positivity : 0 < (n : ℝ) + 1)).mp h
    exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by nlinarith only [hh])
  have hb : BddAbove (Set.range avg) := ⟨1, by
    rintro _ ⟨n, rfl⟩
    refine (hav n).1.trans ?_
    unfold Green87.i; rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact (div_le_one (by positivity)).mpr (by exact_mod_cast Fintype.card_subtype_le _)⟩
  have hlim := tendsto_atTop_ciSup hm hb
  have herr : Tendsto (fun n : ℕ => (k : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  exact ⟨⨆ n, avg n, (tendsto_add_atTop_iff_nat 1).mp <|
    tendsto_of_tendsto_of_tendsto_of_le_of_le hlim (by simpa using hlim.add herr) (fun n => (hav n).1) (fun n => (hav n).2)⟩
