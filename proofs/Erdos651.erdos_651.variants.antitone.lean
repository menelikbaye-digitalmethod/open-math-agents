import FormalConjectures.ErdosProblems.«651»
import Mathlib.Algebra.Module.Submodule.Union

open Finset
open scoped EuclideanGeometry Classical

theorem OMA.solution : type_of% @Erdos651.erdos_651.variants.antitone := by
  have hproj {k n N : ℕ} (hk : 1 ≤ k) (hN : N ∈ Erdos651.cardSet k n) : N ∈ Erdos651.cardSet (k + 1) n := by
    intro X hX hcard
    have hpb {α β : Type} [DecidableEq β] (L : α → β) (A : Finset α) (Z : Finset β)
        (hZ : Z ⊆ A.image L) (hL : Set.InjOn L (A : Set α)) : ∃ Y ⊆ A, Y.image L = Z ∧ Y.card = Z.card := by
      let Y := A.filter fun y => L y ∈ Z
      have hYZ : Y.image L = Z := by
        ext z; exact ⟨fun hz => let ⟨_, hy, e⟩ := mem_image.mp hz; e ▸ (mem_filter.mp hy).2,
          fun hz => let ⟨y, hy, e⟩ := mem_image.mp (hZ hz); mem_image.mpr ⟨y, mem_filter.mpr ⟨hy, e.symm ▸ hz⟩, e⟩⟩
      exact ⟨Y, filter_subset _ _, hYZ, by rw [← hYZ, card_image_of_injOn (hL.mono (filter_subset _ _))]⟩
    let T := X.powerset.filter fun Y => Y.card ≤ k + 1
    let W (Y : T) : Submodule ℝ (ℝ^(k + 1)) := vectorSpan ℝ (Y.1 : Set (ℝ^(k + 1)))
    have hW (Y : T) : W Y ≠ ⊤ := fun htop => by
      have hsmall : Y.1.card ≤ k + 1 := (mem_filter.mp Y.2).2
      have hdim : Module.finrank ℝ (W Y) ≤ k := by
        rcases Y.1.eq_empty_or_nonempty with hY | hY
        · change Module.finrank ℝ (vectorSpan ℝ (Y.1 : Set (ℝ^(k + 1)))) ≤ k
          rw [hY, coe_empty, vectorSpan_empty, finrank_bot]; exact Nat.zero_le _
        · have hc : Y.1.card = (Y.1.card - 1) + 1 := by have := card_pos.mpr hY; omega
          have h := finrank_vectorSpan_image_finset_le ℝ id Y.1 hc; rw [image_id] at h
          have : Module.finrank ℝ (W Y) ≤ Y.1.card - 1 := h; omega
      rw [htop, finrank_top, finrank_euclideanSpace_fin] at hdim; omega
    obtain ⟨v, hv⟩ := Submodule.exists_forall_notMem_of_forall_ne_top W hW
    have hv0 : v ≠ 0 := fun h => hv ⟨∅, by simp [T]⟩ (h.symm ▸ (W ⟨∅, by simp [T]⟩).zero_mem)
    let U := ℝ ∙ v
    have hdim : Module.finrank ℝ ((ℝ^(k + 1)) ⧸ U) = Module.finrank ℝ (ℝ^k) := by
      have h := U.finrank_quotient_add_finrank
      rw [show Module.finrank ℝ U = 1 from finrank_span_singleton hv0, finrank_euclideanSpace_fin] at h
      rw [finrank_euclideanSpace_fin]; omega
    let e := LinearEquiv.ofFinrankEq _ _ hdim
    let L : (ℝ^(k + 1)) →ₗ[ℝ] (ℝ^k) := e.toLinearMap.comp U.mkQ
    have hker (Y : Finset (ℝ^(k + 1))) (hYX : Y ⊆ X) (hY : Y.card ≤ k + 1) :
        Disjoint (vectorSpan ℝ (Y : Set (ℝ^(k + 1)))) (LinearMap.ker L) :=
      Submodule.disjoint_def.mpr fun u hu hlu => by
        have hU : u ∈ U := Submodule.ker_mkQ U ▸ LinearMap.mem_ker.mpr (e.injective ((LinearMap.mem_ker.mp hlu).trans e.map_zero.symm))
        obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hU
        by_cases ha0 : a = 0; · simpa [ha0] using ha.symm
        · exact (hv ⟨Y, mem_filter.mpr ⟨mem_powerset.mpr hYX, hY⟩⟩ (((W ⟨Y, _⟩).smul_mem_iff ha0).mp (ha ▸ hu))).elim
    have hL : Set.InjOn L (X : Set (ℝ^(k + 1))) := fun a ha b hb hab => by
      let Y : Finset (ℝ^(k + 1)) := {a, b}
      have hYX : Y ⊆ X := fun x hx => by simp only [Y, mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
      exact sub_eq_zero.mp <| Submodule.disjoint_def.mp (hker Y hYX (card_le_two.trans (by omega))) _
        (vsub_mem_vectorSpan ℝ (by simp [Y]) (by simp [Y])) (LinearMap.mem_ker.mpr (by rw [map_sub, hab, sub_self]))
    have hgp : Erdos651.IsInGeneralPosition (X.image L) := fun Z hZ hc => by
      obtain ⟨Y, hYX, hYZ, hcY⟩ := hpb L X Z hZ hL
      let p : ↥(Y : Set (ℝ^(k + 1))) → ℝ^(k + 1) := Subtype.val
      have hr : Set.range (L ∘ p) = (Z : Set (ℝ^k)) := by rw [Set.range_comp, Subtype.range_coe, ← coe_image, hYZ]
      suffices h : AffineIndependent ℝ (L ∘ p) by rw [← hr]; exact h.range
      rcases isEmpty_or_nonempty ↥(Y : Set (ℝ^(k + 1))) with hE | hne
      · let _ := hE; exact affineIndependent_of_subsingleton _ (L ∘ p)
      · obtain ⟨y⟩ := hne
        have hd := (affineIndependent_iff_linearIndependent_vsub ℝ p y).mp (hX Y hYX (by omega))
        apply (affineIndependent_iff_linearIndependent_vsub ℝ (L ∘ p) y).mpr
        have hs : Submodule.span ℝ (Set.range fun i : {i // i ≠ y} => p i -ᵥ p y) ≤ vectorSpan ℝ (Y : Set (ℝ^(k + 1))) :=
          Submodule.span_le.mpr fun _ ⟨i, e⟩ => e ▸ vsub_mem_vectorSpan ℝ i.1.2 y.2
        have hm := hd.map ((hker Y hYX (hcY.trans_le hc)).mono_left hs)
        change LinearIndependent ℝ (fun i : {i // i ≠ y} => L (p i - p y)) at hm
        simpa only [Function.comp_apply, vsub_eq_sub, map_sub] using hm
    obtain ⟨Z, hZ, hZn, hconv⟩ := hN _ hgp (by rwa [card_image_of_injOn hL])
    obtain ⟨Y, hYX, hYZ, hcY⟩ := hpb L X Z hZ hL
    refine ⟨Y, hYX, hcY.trans hZn, ?_⟩
    rw [convexIndependent_set_iff_notMem_convexHull_sdiff] at hconv ⊢
    intro y hy h
    have hLy : L y ∈ (Z : Set (ℝ^k)) := hYZ ▸ mem_image.mpr ⟨y, hy, rfl⟩
    have hmem : L y ∈ convexHull ℝ (L '' ((Y : Set (ℝ^(k + 1))) \ {y})) := by
      rw [← L.image_convexHull]; exact ⟨y, h, rfl⟩
    refine hconv (L y) hLy <| convexHull_mono ?_ hmem
    rintro _ ⟨a, ha, rfl⟩; exact ⟨hYZ ▸ mem_image.mpr ⟨a, ha.1, rfl⟩, fun he => ha.2 (hL (hYX ha.1) (hYX hy) he)⟩
  have hram (r n : ℕ) : ∃ N : ℕ, ∀ (X : Finset (ℝ^2)), N ≤ X.card → ∀ c : Finset (ℝ^2) → Bool,
      ∃ Y ⊆ X, Y.card = n ∧ ∃ b : Bool, ∀ A ⊆ Y, A.card = r → c A = b := by
    induction r generalizing n with
    | zero =>
      refine ⟨n, fun X hX c => ?_⟩
      obtain ⟨Y, hYX, hc⟩ := exists_subset_card_eq hX
      exact ⟨Y, hYX, hc, c ∅, fun A _ hA => by rw [card_eq_zero.mp hA]⟩
    | succ r ih =>
      have stage (t : ℕ) : ∃ N : ℕ, ∀ (X : Finset (ℝ^2)), N ≤ X.card → ∀ c : Finset (ℝ^2) → Bool,
          ∃ Y ⊆ X, Y.card = t ∧ ∃ lab : (ℝ^2) → Bool, ∀ A ⊆ Y, A.card = r + 1 → ∃ a ∈ A, c A = lab a := by
        induction t with
        | zero => exact ⟨0, fun _ _ _ => ⟨∅, empty_subset _, rfl, fun _ => false, fun A hA hc => by rw [subset_empty.mp hA] at hc; simp at hc⟩⟩
        | succ t it =>
          obtain ⟨M, hM⟩ := it; obtain ⟨N, hN⟩ := ih M
          refine ⟨N + 1, fun X hX c => ?_⟩
          obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < X.card)
          obtain ⟨R, hR, hcR, b, hb⟩ := hN (X.erase x) (by rw [card_erase_of_mem hx]; omega) fun A => c (insert x A)
          obtain ⟨Y, hY, hcY, lab, hlab⟩ := hM R hcR.ge c
          have hxY : x ∉ Y := fun h => (mem_erase.mp (hR (hY h))).1 rfl
          refine ⟨insert x Y, insert_subset hx (hY.trans (hR.trans (erase_subset x X))), by simp [hxY, hcY], Function.update lab x b, fun A hA hcA => ?_⟩
          by_cases hxA : x ∈ A
          · have hAY : A.erase x ⊆ Y := fun a ha => let ⟨hne, haA⟩ := mem_erase.mp ha; (mem_insert.mp (hA haA)).resolve_left hne
            exact ⟨x, hxA, by simpa [insert_erase hxA] using hb _ (hAY.trans hY) (by rw [card_erase_of_mem hxA, hcA]; simp)⟩
          · obtain ⟨a, ha, hc⟩ := hlab A (fun a ha => (mem_insert.mp (hA ha)).resolve_left fun he => hxA (he ▸ ha)) hcA
            exact ⟨a, ha, by rwa [Function.update_of_ne (fun (h : a = x) => hxA (h ▸ ha))]⟩
      obtain ⟨N, hN⟩ := stage (2 * n)
      refine ⟨N, fun X hX c => ?_⟩
      obtain ⟨Y, hYX, hcY, lab, hlab⟩ := hN X hX c
      let U := Y.filter fun a => lab a = true; let V := Y.filter fun a => lab a ≠ true
      have hsum : U.card + V.card = 2 * n := (card_filter_add_card_filter_not (s := Y) _).trans hcY
      by_cases hU : n ≤ U.card
      · obtain ⟨Z, hZ, hcZ⟩ := exists_subset_card_eq hU; have hZY := hZ.trans (filter_subset _ _)
        exact ⟨Z, hZY.trans hYX, hcZ, true, fun A hA hcA => let ⟨a, ha, e⟩ := hlab A (hA.trans hZY) hcA; e.trans (mem_filter.mp (hZ (hA ha))).2⟩
      · obtain ⟨Z, hZ, hcZ⟩ := exists_subset_card_eq (by omega : n ≤ V.card); have hZY := hZ.trans (filter_subset _ _)
        exact ⟨Z, hZY.trans hYX, hcZ, false, fun A hA hcA => let ⟨a, ha, e⟩ := hlab A (hA.trans hZY) hcA
          e.trans (by have := (mem_filter.mp (hZ (hA ha))).2; cases h : lab a <;> simp_all)⟩
  have h2ne (n : ℕ) : (Erdos651.cardSet 2 n).Nonempty := by
    obtain ⟨N, hN⟩ := hram 3 n
    refine ⟨N, fun X hX hNX => ?_⟩
    obtain ⟨t, ht⟩ := ((X ×ˢ X).image fun uv : (ℝ^2) × (ℝ^2) => (uv.2 0 - uv.1 0) / (uv.1 1 - uv.2 1)).exists_notMem
    let x : (ℝ^2) →ₗ[ℝ] ℝ := EuclideanSpace.projₗ 0 + t • EuclideanSpace.projₗ 1
    let y : (ℝ^2) →ₗ[ℝ] ℝ := EuclideanSpace.projₗ 1
    have hjoin (p q : ℝ^2) (hx : x p = x q) (hy : y p = y q) : p = q := by
      change p 0 + t * p 1 = q 0 + t * q 1 at hx; change p 1 = q 1 at hy
      refine PiLp.ext fun i => ?_; fin_cases i
      · change p 0 = q 0; rw [hy] at hx; exact add_right_cancel hx
      · exact hy
    have hxin : Set.InjOn x (X : Set (ℝ^2)) := fun p hp q hq hx => by
      by_cases hy : y p = y q; · exact hjoin p q hx hy
      refine (ht (mem_image.mpr ⟨(p, q), mem_product.mpr ⟨hp, hq⟩, ?_⟩)).elim
      change p 0 + t * p 1 = q 0 + t * q 1 at hx; change p 1 ≠ q 1 at hy
      exact (div_eq_iff (sub_ne_zero.mpr hy)).mpr (by nlinarith only [hx])
    let sl (y' : (ℝ^2) → ℝ) (p q : ℝ^2) := (y' q - y' p) / (x q - x p)
    let color (A : Finset (ℝ^2)) : Bool := decide (∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, x a < x b ∧ x b < x c ∧ sl y a b < sl y b c)
    obtain ⟨Y, hYX, hcY, col, hcol⟩ := hN X hNX color
    refine ⟨Y, hYX, hcY, ?_⟩
    have hY (a) (ha : a ∈ Y) (b) (hb : b ∈ Y) (c) (hc : c ∈ Y) (hab : x a < x b) (hbc : x b < x c) :
        (sl y a b < sl y b c) ↔ col = true := by
      let A : Finset (ℝ^2) := {a, b, c}
      have hAY : A ⊆ Y := fun p hp => by simp only [A, mem_insert, mem_singleton] at hp; rcases hp with rfl | rfl | rfl <;> assumption
      have hAc : A.card = 3 := card_triple_eq_three_iff.mpr ⟨fun h => hab.ne (congrArg x h), fun h => (hab.trans hbc).ne (congrArg x h), fun h => hbc.ne (congrArg x h)⟩
      rw [← hcol A hAY hAc]; change _ ↔ decide _ = true; rw [decide_eq_true_eq]
      refine ⟨fun hs => ⟨a, by simp [A], b, by simp [A], c, by simp [A], hab, hbc, hs⟩, fun ⟨a', ha', b', hb', c', hc', hab', hbc', hs'⟩ => ?_⟩
      simp only [A, mem_insert, mem_singleton] at ha' hb' hc'
      have heq : a' = a ∧ b' = b ∧ c' = c := by
        rcases ha' with rfl | rfl | rfl <;> rcases hb' with rfl | rfl | rfl <;> rcases hc' with rfl | rfl | rfl <;>
          first | exact ⟨rfl, rfl, rfl⟩ | linarith
      rcases heq with ⟨rfl, rfl, rfl⟩; exact hs'
    have hinc (y' : (ℝ^2) →ₗ[ℝ] ℝ) (hsp : ∀ a ∈ Y, ∀ b ∈ Y, ∀ c ∈ Y, x a < x b → x b < x c → sl y' a b < sl y' b c) :
        ConvexIndependent ℝ (Subtype.val : ↥(Y : Set (ℝ^2)) → ℝ^2) := by
      rw [convexIndependent_set_iff_notMem_convexHull_sdiff]; intro p hp h
      obtain ⟨L, hL⟩ : ∃ L : (ℝ^2) →ₗ[ℝ] ℝ, ∀ q ∈ Y, q ≠ p → L p < L q := by
        let A := Y.filter fun q => x q < x p; let B := Y.filter fun q => x p < x q
        by_cases hA : A.Nonempty
        · by_cases hB : B.Nonempty
          · obtain ⟨a, ha, hmax⟩ := exists_max_image A (fun a => sl y' a p) hA
            obtain ⟨b, hb, hmin⟩ := exists_min_image B (sl y' p) hB
            obtain ⟨haY, hap⟩ := mem_filter.mp ha; obtain ⟨hbY, hpb⟩ := mem_filter.mp hb
            obtain ⟨s, h1, h2⟩ := exists_between (hsp a haY p hp b hbY hap hpb)
            refine ⟨y' - s • x, fun q hq hqp => ?_⟩; change y' p - s * x p < y' q - s * x q
            rcases lt_or_gt_of_ne (fun e => hqp (hxin (hYX hq) (hYX hp) e)) with hlt | hgt
            · have := (div_lt_iff₀ (sub_pos.mpr hlt)).mp ((hmax q (mem_filter.mpr ⟨hq, hlt⟩)).trans_lt h1); linarith
            · have := (lt_div_iff₀ (sub_pos.mpr hgt)).mp (h2.trans_le (hmin q (mem_filter.mpr ⟨hq, hgt⟩))); linarith
          · exact ⟨-x, fun q hq hqp => (lt_or_gt_of_ne (fun e => hqp (hxin (hYX hq) (hYX hp) e))).elim neg_lt_neg fun hgt => (hB ⟨q, mem_filter.mpr ⟨hq, hgt⟩⟩).elim⟩
        · exact ⟨x, fun q hq hqp => (lt_or_gt_of_ne (fun e => hqp (hxin (hYX hq) (hYX hp) e))).elim (fun hlt => (hA ⟨q, mem_filter.mpr ⟨hq, hlt⟩⟩).elim) id⟩
      exact lt_irrefl (L p) ((convexHull_min (fun q hq => hL q hq.1 hq.2) (convex_halfSpace_gt L.isLinear (L p))) h)
    cases h : col with
    | true => exact hinc y fun a ha b hb c hc hab hbc => (hY a ha b hb c hc hab hbc).mpr h
    | false =>
      refine hinc (-y) fun a ha b hb c hc hab hbc => ?_
      have hnot : ¬sl y a b < sl y b c := by rw [hY a ha b hb c hc hab hbc, h]; decide
      have hne : sl y a b ≠ sl y b c := fun he => by
        let r := (x b - x a) / (x c - x b)
        have hxb : x b - x a = r * (x c - x b) := by dsimp only [r]; rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hbc.ne')]
        have hyb : y b - y a = r * (y c - y b) := by
          have hex := (div_eq_div_iff (sub_ne_zero.mpr hab.ne') (sub_ne_zero.mpr hbc.ne')).mp he
          dsimp only [r]; rw [div_mul_eq_mul_div, eq_div_iff (sub_ne_zero.mpr hbc.ne')]; exact hex.trans (mul_comm _ _)
        have hdiff : b - a = r • (c - b) := hjoin _ _ (by simpa only [map_sub, map_smul, smul_eq_mul] using hxb)
          (by simpa only [map_sub, map_smul, smul_eq_mul] using hyb)
        have hcol : Collinear ℝ ({a, b, c} : Set (ℝ^2)) := (collinear_iff_of_mem (by simp : b ∈ ({a, b, c} : Set _))).mpr
          ⟨c - b, fun p hp => by
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
            rcases hp with rfl | rfl | rfl
            · exact ⟨-r, by change _ = (-r) • (c - b) + b; rw [neg_smul, ← hdiff]; abel⟩
            · exact ⟨0, by simp⟩
            · exact ⟨1, by simp⟩⟩
        let S : Finset (ℝ^2) := {a, b, c}
        have hSX : S ⊆ X := fun p hp => by simp only [S, mem_insert, mem_singleton] at hp; rcases hp with rfl | rfl | rfl <;> exact hYX (by assumption)
        have hnab : a ≠ b := fun e => hab.ne (congrArg x e)
        have hnac : a ≠ c := fun e => (hab.trans hbc).ne (congrArg x e)
        have hnbc : b ≠ c := fun e => hbc.ne (congrArg x e)
        let w : Fin 3 → (S : Set (ℝ^2)) := ![⟨a, by simp [S]⟩, ⟨b, by simp [S]⟩, ⟨c, by simp [S]⟩]
        have hw : Function.Injective w := fun i j hij => by
          have := congrArg Subtype.val hij; fin_cases i <;> fin_cases j <;> simp [w, hnab, hnac, hnbc, hnab.symm, hnac.symm, hnbc.symm] at this ⊢
        have hind : AffineIndependent ℝ ![a, b, c] := by
          convert (hX S hSX card_le_three).comp_embedding (⟨w, hw⟩ : Fin 3 ↪ S) using 1; ext i; fin_cases i <;> rfl
        exact affineIndependent_iff_not_collinear_set.mp hind hcol
      have hflip (u v : ℝ^2) : sl (⇑(-y)) u v = -sl y u v := by
        change (-y v - -y u) / (x v - x u) = -((y v - y u) / (x v - x u)); rw [show -y v - -y u = -(y v - y u) by ring, neg_div]
      rw [hflip, hflip]; exact neg_lt_neg (lt_of_le_of_ne (le_of_not_gt hnot) hne.symm)
  intro k hk n
  have hne : (Erdos651.cardSet k n).Nonempty := by
    induction k, hk using Nat.le_induction with
    | base => exact h2ne n
    | succ k hk ih => obtain ⟨N, hN⟩ := ih; exact ⟨N, hproj (by omega) hN⟩
  exact Erdos651.f_le (hproj (by omega) (Nat.sInf_mem hne))
