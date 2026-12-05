import OMAStatements.S_oeis_a291596
import Mathlib
namespace Bip
open Finset

/-! ### ordered and unordered tuples -/

def ms {α : Type} {k : ℕ} (v : Fin k → α) : Multiset α := ↑(List.ofFn v)

lemma ms_surj {α : Type} {k : ℕ} (s : Multiset α) (h : s.card = k) : ∃ v : Fin k → α, ms v = s := by
  obtain ⟨l, rfl⟩ : ∃ l : List α, (l : Multiset α) = s := ⟨s.toList, Multiset.coe_toList s⟩
  rw [Multiset.coe_card] at h
  subst h
  refine ⟨l.get, ?_⟩
  unfold ms
  rw [List.ofFn_get]

lemma ms_sum {k : ℕ} (v : Fin k → ℕ) : (ms v).sum = ∑ i, v i := by
  unfold ms; rw [Multiset.sum_coe, List.sum_ofFn]

lemma ms_map {α β : Type} {k : ℕ} (v : Fin k → α) (f : α → β) : (ms v).map f = ms (fun i => f (v i)) := by
  unfold ms; rw [Multiset.map_coe, List.map_ofFn]; rfl

lemma ms_card {α : Type} {k : ℕ} (v : Fin k → α) : (ms v).card = k := by unfold ms; simp

open Classical in
lemma fiber_le {k : ℕ} (S : Finset (Fin k → ℕ)) (v : Fin k → ℕ) : (S.filter (fun u => ms u = ms v)).card ≤ k.factorial := by
  have h : ((S.filter (fun u => ms u = ms v)).image List.ofFn) ⊆ (List.ofFn v).permutations.toFinset := by
    intro l hl
    rw [mem_image] at hl
    obtain ⟨u, hu, rfl⟩ := hl
    rw [mem_filter] at hu
    rw [List.mem_toFinset, List.mem_permutations]
    exact Multiset.coe_eq_coe.1 hu.2
  have h1 := card_le_card h
  rw [card_image_of_injective _ List.ofFn_injective] at h1
  refine h1.trans ((List.toFinset_card_le _).trans ?_)
  rw [List.length_permutations, List.length_ofFn]

open Classical in
lemma fiber_ge {k : ℕ} (S : Finset (Fin k → ℕ)) (hS : ∀ u v, ms u = ms v → v ∈ S → u ∈ S) (v : Fin k → ℕ) (hv : v ∈ S) (hi : Function.Injective v) :
    k.factorial ≤ (S.filter (fun u => ms u = ms v)).card := by
  have h : (List.ofFn v).permutations.toFinset ⊆ ((S.filter (fun u => ms u = ms v)).image List.ofFn) := by
    intro l hl
    rw [List.mem_toFinset, List.mem_permutations] at hl
    obtain ⟨u, hu⟩ : ∃ u : Fin k → ℕ, List.ofFn u = l := by
      have hlen : l.length = k := by rw [hl.length_eq, List.length_ofFn]
      subst hlen
      exact ⟨l.get, List.ofFn_get l⟩
    rw [mem_image]
    refine ⟨u, ?_, hu⟩
    have : ms u = ms v := by unfold ms; rw [hu]; exact Multiset.coe_eq_coe.2 hl
    rw [mem_filter]; exact ⟨hS u v this hv, this⟩
  have h1 := card_le_card h
  rw [card_image_of_injective _ List.ofFn_injective, List.toFinset_card_of_nodup, List.length_permutations, List.length_ofFn] at h1
  · exact h1
  · exact List.nodup_permutations _ (List.nodup_ofFn.2 hi)

/-! ### six-tuples -/

def V (j : ℕ) : Finset (Fin 6 → ℕ) := Finset.piAntidiag univ j

lemma mem_V (j : ℕ) (v : Fin 6 → ℕ) : v ∈ V j ↔ ∑ i, v i = j := by unfold V; rw [mem_piAntidiag]; simp

lemma V_card (j : ℕ) : (V j).card = (j + 5).choose 5 := by
  have h : (V j).card = (finsuppAntidiag (univ : Finset (Fin 6)) j).card := by
    symm
    refine card_bij (fun f _ => ⇑f) ?_ ?_ ?_
    · intro f hf
      rw [mem_V]
      rw [mem_finsuppAntidiag] at hf
      exact hf.1
    · intro f _ g _ h; exact DFunLike.coe_injective h
    · intro v hv
      rw [mem_V] at hv
      refine ⟨Finsupp.equivFunOnFinite.symm v, ?_, rfl⟩
      rw [mem_finsuppAntidiag]
      exact ⟨hv, subset_univ _⟩
  rw [h, card_finsuppAntidiag_nat_eq_choose]
  simp only [Finset.card_univ, Fintype.card_fin]
  rw [show 6 + j - 1 = j + 5 by omega]
  exact Nat.choose_symm_add

lemma noninj_card (j : ℕ) (a b : Fin 6) (hab : a ≠ b) : ((V j).filter (fun v => v a = v b)).card ≤ (j + 1) ^ 4 := by
  classical
  obtain ⟨c, hca, hcb⟩ : ∃ c : Fin 6, c ≠ a ∧ c ≠ b := by revert a b; decide
  set T : Finset (Fin 6 → ℕ) := Fintype.piFinset (fun i => if i = a ∨ i = c then {0} else range (j + 1)) with hT
  have hTc : T.card = (j + 1) ^ 4 := by
    rw [hT, Fintype.card_piFinset]
    have : ∀ i : Fin 6, (if i = a ∨ i = c then ({0} : Finset ℕ) else range (j + 1)).card = if i = a ∨ i = c then 1 else j + 1 := by
      intro i; split_ifs <;> simp
    rw [prod_congr rfl fun i _ => this i, prod_ite, prod_const_one, one_mul, prod_const]
    congr 1
    have : ∀ a c : Fin 6, c ≠ a → (univ.filter (fun i => ¬ (i = a ∨ i = c))).card = 4 := by decide
    exact this a c hca
  rw [← hTc]
  refine card_le_card_of_injOn (fun v i => if i = a ∨ i = c then 0 else v i) ?_ ?_
  · intro v hv
    rw [mem_coe, mem_filter, mem_V] at hv
    rw [mem_coe, hT, Fintype.mem_piFinset]
    intro i
    simp only
    split_ifs with h
    · simp
    · rw [mem_range]
      have : v i ≤ ∑ i, v i := single_le_sum (f := v) (fun _ _ => Nat.zero_le _) (mem_univ i)
      omega
  · intro u hu v hv huv
    rw [mem_coe, mem_filter, mem_V] at hu hv
    have hne : ∀ i, i ≠ a → i ≠ c → u i = v i := by
      intro i h1 h2
      have := congrFun huv i
      simpa [h1, h2] using this
    have ha : u a = v a := by rw [hu.2, hv.2]; exact hne b hab.symm hcb.symm
    have hne' : ∀ i, i ≠ c → u i = v i := by
      intro i h
      by_cases hia : i = a
      · rw [hia, ha]
      · exact hne i hia h
    have hc : u c = v c := by
      have h1 := hu.1
      have h2 := hv.1
      rw [← add_sum_erase _ _ (mem_univ c)] at h1 h2
      have : ∑ x ∈ univ.erase c, u x = ∑ x ∈ univ.erase c, v x := sum_congr rfl fun i hi => hne' i (mem_erase.1 hi).1
      omega
    funext i
    by_cases h : i = c
    · rw [h, hc]
    · exact hne' i h

open Classical in
/-- Number of multisets of six naturals of given sum. -/
lemma count6 (j : ℕ) : (V j).card ≤ 720 * ((V j).image ms).card ∧ 720 * ((V j).image ms).card ≤ (V j).card + 720 * (36 * (j + 1) ^ 4) := by
  have hS : ∀ u v, ms u = ms v → v ∈ V j → u ∈ V j := by
    intro u v h hv
    rw [mem_V] at hv ⊢
    rw [← ms_sum, h, ms_sum, hv]
  constructor
  · refine card_le_mul_card_image _ _ ?_
    intro s hs
    rw [mem_image] at hs
    obtain ⟨v, hv, rfl⟩ := hs
    have := fiber_le (V j) v
    simpa [Nat.factorial] using this
  · set Nd := (V j).filter (fun v => ¬ Function.Injective v) with hNd
    set Dd := (V j).filter (fun v => Function.Injective v) with hDd
    have hunion : (V j).image ms ⊆ Dd.image ms ∪ Nd.image ms := by
      intro s hs
      rw [mem_image] at hs
      obtain ⟨v, hv, rfl⟩ := hs
      rw [mem_union, mem_image, mem_image]
      by_cases hi : Function.Injective v
      · left; exact ⟨v, mem_filter.2 ⟨hv, hi⟩, rfl⟩
      · right; exact ⟨v, mem_filter.2 ⟨hv, hi⟩, rfl⟩
    have h1 := (card_le_card hunion).trans (card_union_le _ _)
    have h2 : 720 * (Dd.image ms).card ≤ (V j).card := by
      have hf : ∀ s ∈ Dd.image ms, 720 ≤ ((V j).filter (fun u => ms u = s)).card := by
        intro s hs
        rw [mem_image] at hs
        obtain ⟨v, hv, rfl⟩ := hs
        rw [hDd, mem_filter] at hv
        have := fiber_ge (V j) hS v hv.1 hv.2
        simpa [Nat.factorial] using this
      calc 720 * (Dd.image ms).card = ∑ s ∈ Dd.image ms, 720 := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ s ∈ Dd.image ms, ((V j).filter (fun u => ms u = s)).card := sum_le_sum hf
        _ ≤ ∑ s ∈ (V j).image ms, ((V j).filter (fun u => ms u = s)).card :=
            sum_le_sum_of_subset (image_subset_image (filter_subset _ _))
        _ = (V j).card := (card_eq_sum_card_image ms (V j)).symm
    have h3 : (Nd.image ms).card ≤ 36 * (j + 1) ^ 4 := by
      refine card_image_le.trans ?_
      have hsub : Nd ⊆ (univ : Finset (Fin 6 × Fin 6)).biUnion (fun x => if x.1 = x.2 then ∅ else (V j).filter (fun v => v x.1 = v x.2)) := by
        intro v hv
        rw [hNd, mem_filter] at hv
        obtain ⟨a, b, hab, hne⟩ : ∃ a b, v a = v b ∧ a ≠ b := by
          have := hv.2; unfold Function.Injective at this; push Not at this; exact this
        rw [mem_biUnion]
        exact ⟨(a, b), mem_univ _, by simp [hne, hv.1, hab]⟩
      refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
      calc _ ≤ ∑ x : Fin 6 × Fin 6, (j + 1) ^ 4 := by
            refine sum_le_sum fun x _ => ?_
            split_ifs with h
            · simp
            · exact noninj_card j x.1 x.2 h
        _ = _ := by simp
    omega

/-! ### the decomposition -/

abbrev MP := Multiset (ℕ × ℕ)
def sz (s : MP) : ℕ := (s.map fun p => p.1 + p.2).sum
def bl (s : MP) : ℕ := (s.map Prod.snd).sum

lemma sz_add (s t : MP) : sz (s + t) = sz s + sz t := by unfold sz; rw [Multiset.map_add, Multiset.sum_add]
lemma bl_add (s t : MP) : bl (s + t) = bl s + bl t := by unfold bl; rw [Multiset.map_add, Multiset.sum_add]

lemma card_le_sz (s : MP) (h : ∀ p ∈ s, 2 ≤ p.1 + p.2) : s.card ≤ sz s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons p s ih =>
    have h1 := ih fun q hq => h q (Multiset.mem_cons_of_mem hq)
    have h2 := h p (Multiset.mem_cons_self p s)
    unfold sz at h1 ⊢
    rw [Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons]; omega

lemma le_sz (s : MP) (p : ℕ × ℕ) (hp : p ∈ s) : p.1 + p.2 ≤ sz s :=
  Multiset.single_le_sum (fun _ _ => Nat.zero_le _) _ (Multiset.mem_map_of_mem _ hp)

lemma fin_all (n : ℕ) : {s : MP | (∀ p ∈ s, 2 ≤ p.1 + p.2) ∧ sz s = n}.Finite := by
  classical
  refine (Set.finite_Iic (n • (range (n + 1) ×ˢ range (n + 1)).val)).subset ?_
  intro s hs
  rw [Set.mem_Iic, Multiset.le_iff_count]
  intro p
  by_cases hp : p ∈ s
  · have h1 := le_sz s p hp
    rw [hs.2] at h1
    have h2 : (range (n + 1) ×ˢ range (n + 1)).val.count p = 1 := by
      refine Multiset.count_eq_one_of_mem (Finset.nodup _) ?_
      rw [Finset.mem_val, mem_product, mem_range, mem_range]; omega
    rw [Multiset.count_nsmul, h2, mul_one]
    refine (Multiset.count_le_card p s).trans ?_
    rw [← hs.2]; exact card_le_sz s hs.1
  · rw [Multiset.count_eq_zero_of_notMem hp]; exact Nat.zero_le _

lemma fin_B (m : ℕ) : {s : MP | (∀ p ∈ s, 2 ≤ p.1 + p.2 ∧ 1 ≤ p.2) ∧ sz s = m ∧ bl s = 6}.Finite :=
  (fin_all m).subset fun _ hs => ⟨fun p hp => (hs.1 p hp).1, hs.2.1⟩
lemma fin_Q (m : ℕ) : {s : MP | (∀ p ∈ s, 2 ≤ p.1 + p.2 ∧ p.2 = 0) ∧ sz s = m}.Finite :=
  (fin_all m).subset fun _ hs => ⟨fun p hp => (hs.1 p hp).1, hs.2⟩
lemma fin_T (n : ℕ) : {s : MP | (∀ p ∈ s, 2 ≤ p.1 + p.2) ∧ sz s = n ∧ bl s = 6}.Finite :=
  (fin_all n).subset fun _ hs => ⟨hs.1, hs.2.1⟩

noncomputable def BF (m : ℕ) : Finset MP := (fin_B m).toFinset
noncomputable def QF (m : ℕ) : Finset MP := (fin_Q m).toFinset
noncomputable def TF (n : ℕ) : Finset MP := (fin_T n).toFinset

lemma mem_BF (m : ℕ) (s : MP) : s ∈ BF m ↔ (∀ p ∈ s, 2 ≤ p.1 + p.2 ∧ 1 ≤ p.2) ∧ sz s = m ∧ bl s = 6 := by unfold BF; simp
lemma mem_QF (m : ℕ) (s : MP) : s ∈ QF m ↔ (∀ p ∈ s, 2 ≤ p.1 + p.2 ∧ p.2 = 0) ∧ sz s = m := by unfold QF; simp
lemma mem_TF (n : ℕ) (s : MP) : s ∈ TF n ↔ (∀ p ∈ s, 2 ≤ p.1 + p.2) ∧ sz s = n ∧ bl s = 6 := by unfold TF; simp

lemma T_eq (n : ℕ) : OMA.S_oeis_a291596.T n 6 = (TF n).card := Set.ncard_eq_toFinset_card _ (fin_T n)

lemma bl_zero (s : MP) (h : ∀ p ∈ s, p.2 = 0) : bl s = 0 := by
  unfold bl
  rw [Multiset.sum_eq_zero]
  intro x hx
  rw [Multiset.mem_map] at hx
  obtain ⟨p, hp, rfl⟩ := hx
  exact h p hp

theorem T_split (n : ℕ) : (TF n).card = ∑ m ∈ range (n + 1), (BF m).card * (QF (n - m)).card := by
  classical
  have hsp : ∀ s : MP, s.filter (fun p => 1 ≤ p.2) + s.filter (fun p => ¬ 1 ≤ p.2) = s := fun s => Multiset.filter_add_not _ s
  have hmaps : ∀ s ∈ TF n, sz (s.filter (fun p => 1 ≤ p.2)) ∈ range (n + 1) := by
    intro s hs
    rw [mem_TF] at hs
    have := sz_add (s.filter (fun p => 1 ≤ p.2)) (s.filter (fun p => ¬ 1 ≤ p.2))
    rw [hsp, hs.2.1] at this
    rw [mem_range]; omega
  rw [card_eq_sum_card_fiberwise hmaps]
  refine sum_congr rfl fun m hm => ?_
  rw [mem_range] at hm
  rw [← card_product]
  refine card_nbij' (fun s => (s.filter (fun p => 1 ≤ p.2), s.filter (fun p => ¬ 1 ≤ p.2))) (fun x => x.1 + x.2) ?_ ?_ ?_ ?_
  · intro s hs
    rw [mem_coe, mem_filter, mem_TF] at hs
    obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hs
    have e1 := sz_add (s.filter (fun p => 1 ≤ p.2)) (s.filter (fun p => ¬ 1 ≤ p.2))
    have e2 := bl_add (s.filter (fun p => 1 ≤ p.2)) (s.filter (fun p => ¬ 1 ≤ p.2))
    rw [hsp] at e1 e2
    have hz : ∀ p ∈ s.filter (fun p => ¬ 1 ≤ p.2), 2 ≤ p.1 + p.2 ∧ p.2 = 0 := by
      intro p hp
      rw [Multiset.mem_filter] at hp
      exact ⟨h1 p hp.1, by omega⟩
    have hb0 := bl_zero _ fun p hp => (hz p hp).2
    rw [mem_coe, mem_product, mem_BF, mem_QF]
    simp only
    refine ⟨⟨fun p hp => ?_, h4, by omega⟩, hz, by omega⟩
    rw [Multiset.mem_filter] at hp
    exact ⟨h1 p hp.1, hp.2⟩
  · intro x hx
    rw [mem_coe, mem_product, mem_BF, mem_QF] at hx
    obtain ⟨⟨h1, h2, h3⟩, h4, h5⟩ := hx
    have hb0 := bl_zero _ fun p hp => (h4 p hp).2
    have hf : (x.1 + x.2).filter (fun p => 1 ≤ p.2) = x.1 := by
      rw [Multiset.filter_add, Multiset.filter_eq_self.2 fun p hp => (h1 p hp).2, Multiset.filter_eq_nil.2 fun p hp => by have := (h4 p hp).2; omega, add_zero]
    rw [mem_coe, mem_filter, mem_TF, hf]
    refine ⟨⟨fun p hp => ?_, by rw [sz_add]; omega, by rw [bl_add]; omega⟩, h2⟩
    rw [Multiset.mem_add] at hp
    rcases hp with hp | hp
    · exact (h1 p hp).1
    · exact (h4 p hp).1
  · intro s _; exact hsp s
  · intro x hx
    rw [mem_coe, mem_product, mem_BF, mem_QF] at hx
    obtain ⟨⟨h1, h2, h3⟩, h4, h5⟩ := hx
    simp only
    rw [Multiset.filter_add, Multiset.filter_eq_self.2 fun p hp => (h1 p hp).2, Multiset.filter_eq_nil.2 fun p hp => by have := (h4 p hp).2; omega, add_zero,
      Multiset.filter_add, Multiset.filter_eq_nil.2 fun p hp => by have := (h1 p hp).2; omega, Multiset.filter_eq_self.2 fun p hp => by have := (h4 p hp).2; omega, zero_add]

/-! ### white parts and partitions -/

lemma sz_white (t : Multiset ℕ) : sz (t.map fun w => (w, 0)) = t.sum := by
  unfold sz; rw [Multiset.map_map]; simp

lemma white_eq (s : MP) (h : ∀ p ∈ s, p.2 = 0) : (s.map Prod.fst).map (fun w => (w, 0)) = s := by
  rw [Multiset.map_map]
  conv_rhs => rw [← Multiset.map_id s]
  refine Multiset.map_congr rfl fun p hp => ?_
  simp only [Function.comp, id]
  exact Prod.ext rfl (h p hp).symm

theorem part_sum (n : ℕ) : Fintype.card (Nat.Partition n) = ∑ j ∈ range (n + 1), (QF j).card := by
  classical
  have hsp : ∀ s : Multiset ℕ, s.filter (fun x => 2 ≤ x) + s.filter (fun x => ¬ 2 ≤ x) = s := fun s => Multiset.filter_add_not _ s
  rw [← Finset.card_univ, card_eq_sum_card_fiberwise (f := fun P : Nat.Partition n => (P.parts.filter (fun x => 2 ≤ x)).sum) (t := range (n + 1)) ?_]
  · refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    have hones : ∀ P : Nat.Partition n, P.parts.filter (fun x => ¬ 2 ≤ x) = Multiset.replicate (P.parts.filter (fun x => ¬ 2 ≤ x)).card 1 := by
      intro P
      rw [Multiset.eq_replicate]
      refine ⟨rfl, fun x hx => ?_⟩
      rw [Multiset.mem_filter] at hx
      have := P.parts_pos hx.1; omega
    refine card_bij (fun P _ => (P.parts.filter (fun x => 2 ≤ x)).map (fun w => (w, 0))) ?_ ?_ ?_
    · intro P hP
      rw [mem_filter] at hP
      rw [mem_QF, sz_white]
      refine ⟨fun p hp => ?_, hP.2⟩
      rw [Multiset.mem_map] at hp
      obtain ⟨w, hw, rfl⟩ := hp
      rw [Multiset.mem_filter] at hw
      exact ⟨by simp [hw.2], rfl⟩
    · intro P hP R hR h
      rw [mem_filter] at hP hR
      have h1 : P.parts.filter (fun x => 2 ≤ x) = R.parts.filter (fun x => 2 ≤ x) :=
        Multiset.map_injective (fun a b h => (Prod.ext_iff.1 h).1) h
      have hP1 := hsp P.parts
      have hR1 := hsp R.parts
      have cP := congrArg Multiset.sum hP1
      have cR := congrArg Multiset.sum hR1
      rw [Multiset.sum_add, hones P, Multiset.sum_replicate, P.parts_sum, smul_eq_mul, mul_one] at cP
      rw [Multiset.sum_add, hones R, Multiset.sum_replicate, R.parts_sum, smul_eq_mul, mul_one, ← h1] at cR
      refine Nat.Partition.ext ?_
      rw [← hP1, ← hR1, hones P, hones R, h1]
      congr 2; omega
    · intro s hs
      rw [mem_QF] at hs
      have hw := white_eq s fun p hp => (hs.1 p hp).2
      have hsum : (s.map Prod.fst).sum = j := by rw [← sz_white, hw, hs.2]
      have hge : ∀ x ∈ s.map Prod.fst, 2 ≤ x := by
        intro x hx
        rw [Multiset.mem_map] at hx
        obtain ⟨p, hp, rfl⟩ := hx
        have := hs.1 p hp; omega
      have hf : (s.map Prod.fst + Multiset.replicate (n - j) 1).filter (fun x => 2 ≤ x) = s.map Prod.fst := by
        rw [Multiset.filter_add, Multiset.filter_eq_self.2 hge, Multiset.filter_eq_nil.2 fun x hx => by have := Multiset.eq_of_mem_replicate hx; omega, add_zero]
      refine ⟨⟨s.map Prod.fst + Multiset.replicate (n - j) 1, ?_, ?_⟩, ?_, ?_⟩
      · intro i hi
        rw [Multiset.mem_add] at hi
        rcases hi with hi | hi
        · have := hge i hi; omega
        · rw [Multiset.eq_of_mem_replicate hi]; norm_num
      · rw [Multiset.sum_add, hsum, Multiset.sum_replicate, smul_eq_mul]; omega
      · rw [mem_filter]
        refine ⟨mem_univ _, ?_⟩
        simp only [hf, hsum]
      · simp only [hf]; exact hw
  · intro P _
    have := congrArg Multiset.sum (hsp P.parts)
    rw [Multiset.sum_add, P.parts_sum] at this
    rw [mem_coe, mem_range]; simp only; omega

/-! ### counting black configurations -/

lemma card_le_bl (s : MP) (h : ∀ p ∈ s, 1 ≤ p.2) : s.card ≤ bl s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons p s ih =>
    have h1 := ih fun q hq => h q (Multiset.mem_cons_of_mem hq)
    have h2 := h p (Multiset.mem_cons_self p s)
    unfold bl at h1 ⊢
    rw [Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons]; omega

lemma all_one (s : MP) (h : ∀ p ∈ s, 1 ≤ p.2) (hc : s.card = bl s) : ∀ p ∈ s, p.2 = 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons p s ih =>
    have h0 : ∀ q ∈ s, 1 ≤ q.2 := fun q hq => h q (Multiset.mem_cons_of_mem hq)
    have h1 := card_le_bl s h0
    have h2 := h p (Multiset.mem_cons_self p s)
    have e : bl (p ::ₘ s) = p.2 + bl s := by unfold bl; rw [Multiset.map_cons, Multiset.sum_cons]
    rw [Multiset.card_cons, e] at hc
    intro q hq
    rcases Multiset.mem_cons.1 hq with rfl | hq
    · omega
    · exact ih h0 (by omega) q hq

lemma le_bl (s : MP) (p : ℕ × ℕ) (hp : p ∈ s) : p.2 ≤ bl s :=
  Multiset.single_le_sum (fun _ _ => Nat.zero_le _) _ (Multiset.mem_map_of_mem _ hp)

open Classical in
lemma six_eq (j : ℕ) : ((BF (j + 12)).filter (fun s => s.card = 6)).card = ((V j).image ms).card := by
  have hinj : Function.Injective (fun t : Multiset ℕ => t.map (fun w => ((w + 1, 1) : ℕ × ℕ))) :=
    Multiset.map_injective fun a b h => by have := (Prod.ext_iff.1 h).1; simpa using this
  rw [← card_image_of_injective _ hinj]
  congr 1
  have hszm : ∀ t : Multiset ℕ, sz (t.map (fun w => ((w + 1, 1) : ℕ × ℕ))) = t.sum + 2 * t.card := by
    intro t
    unfold sz
    rw [Multiset.map_map]
    induction t using Multiset.induction_on with
    | empty => simp
    | cons a t ih => rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.sum_cons, Multiset.card_cons]; simp only [Function.comp]; ring
  have hblm : ∀ t : Multiset ℕ, bl (t.map (fun w => ((w + 1, 1) : ℕ × ℕ))) = t.card := by
    intro t
    unfold bl
    rw [Multiset.map_map]
    simp
  ext s
  rw [mem_filter, mem_BF, mem_image]
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, h4⟩
    have hone := all_one s (fun p hp => (h1 p hp).2) (by omega)
    have hs : (s.map (fun p => p.1 - 1)).map (fun w => ((w + 1, 1) : ℕ × ℕ)) = s := by
      rw [Multiset.map_map]
      conv_rhs => rw [← Multiset.map_id s]
      refine Multiset.map_congr rfl fun p hp => ?_
      have a1 := hone p hp
      have a2 := (h1 p hp).1
      simp only [Function.comp, id]
      exact Prod.ext (by simp only; omega) a1.symm
    obtain ⟨v, hv⟩ := ms_surj (k := 6) (s.map (fun p => p.1 - 1)) (by rw [Multiset.card_map, h4])
    refine ⟨ms v, ?_, by rw [hv]; exact hs⟩
    rw [mem_image]
    refine ⟨v, ?_, rfl⟩
    rw [mem_V, ← ms_sum, hv]
    have := hszm (s.map (fun p => p.1 - 1))
    rw [hs, Multiset.card_map] at this
    omega
  · rintro ⟨t, ht, rfl⟩
    rw [mem_image] at ht
    obtain ⟨v, hv, rfl⟩ := ht
    rw [mem_V] at hv
    rw [hszm, hblm, ms_sum, ms_card, Multiset.card_map, ms_card]
    refine ⟨⟨fun p hp => ?_, by omega, rfl⟩, rfl⟩
    rw [Multiset.mem_map] at hp
    obtain ⟨w, _, rfl⟩ := hp
    simp only; omega

open Classical in
lemma six_zero (m : ℕ) (hm : m < 12) : ((BF m).filter (fun s => s.card = 6)).card = 0 := by
  rw [card_eq_zero, filter_eq_empty_iff]
  intro s hs h6
  rw [mem_BF] at hs
  have key : ∀ s : MP, (∀ p ∈ s, 2 ≤ p.1 + p.2) → 2 * s.card ≤ sz s := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp
    | cons p s ih =>
      intro h
      have h1 := ih fun q hq => h q (Multiset.mem_cons_of_mem hq)
      have h2 := h p (Multiset.mem_cons_self p s)
      unfold sz at h1 ⊢
      rw [Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons]; omega
  have := key s fun p hp => (hs.1 p hp).1
  omega

open Classical in
lemma few (m : ℕ) : ((BF m).filter (fun s => ¬ s.card = 6)).card ≤ 7 ^ 5 * (m + 1) ^ 4 := by
  set U : Finset (Fin 5 → ℕ × ℕ) := (Fintype.piFinset (fun _ => range (m + 1) ×ˢ range 7)).filter (fun v => ∑ i, ((v i).1 + (v i).2) = m) with hU
  have hcov : (BF m).filter (fun s => ¬ s.card = 6) ⊆ U.image (fun v => (ms v).filter (fun p => p ≠ (0, 0))) := by
    intro s hs
    rw [mem_filter, mem_BF] at hs
    obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hs
    have h5 := card_le_bl s fun p hp => (h1 p hp).2
    obtain ⟨v, hv⟩ := ms_surj (k := 5) (s + Multiset.replicate (5 - s.card) (0, 0)) (by rw [Multiset.card_add, Multiset.card_replicate]; omega)
    have hmem : ∀ i, v i ∈ s + Multiset.replicate (5 - s.card) (0, 0) := by
      intro i
      rw [← hv]; unfold ms
      rw [Multiset.mem_coe, List.mem_ofFn]; exact ⟨i, rfl⟩
    rw [mem_image]
    refine ⟨v, ?_, ?_⟩
    · rw [hU, mem_filter, Fintype.mem_piFinset]
      constructor
      · intro i
        rw [mem_product, mem_range, mem_range]
        rcases Multiset.mem_add.1 (hmem i) with h | h
        · have a1 := le_sz s _ h
          have a2 := le_bl s _ h
          omega
        · rw [Multiset.eq_of_mem_replicate h]; simp
      · rw [← ms_sum, ← ms_map v (fun p => p.1 + p.2), hv, Multiset.map_add, Multiset.sum_add]
        have : ((Multiset.replicate (5 - s.card) ((0, 0) : ℕ × ℕ)).map (fun p => p.1 + p.2)).sum = 0 := by simp
        rw [this]; exact h2
    · simp only [hv]
      rw [Multiset.filter_add, Multiset.filter_eq_self.2 fun p hp => ?_, Multiset.filter_eq_nil.2 fun p hp => ?_, add_zero]
      · rw [Multiset.eq_of_mem_replicate hp]; simp
      · rintro rfl
        have := (h1 _ hp).1; simp at this
  refine (card_le_card hcov).trans (card_image_le.trans ?_)
  set W : Finset (Fin 5 → ℕ × ℕ) := Fintype.piFinset (fun i => if i = 0 then {0} ×ˢ range 7 else range (m + 1) ×ˢ range 7) with hW
  have hWc : W.card = 7 ^ 5 * (m + 1) ^ 4 := by
    rw [hW, Fintype.card_piFinset]
    simp [Fin.prod_univ_succ]
    ring
  rw [← hWc]
  refine card_le_card_of_injOn (fun v i => if i = 0 then (0, (v i).2) else v i) ?_ ?_
  · intro v hv
    rw [mem_coe, hU, mem_filter, Fintype.mem_piFinset] at hv
    rw [mem_coe, hW, Fintype.mem_piFinset]
    intro i
    have := hv.1 i
    simp only
    split_ifs with h
    · rw [mem_product] at this ⊢
      exact ⟨by simp, this.2⟩
    · exact this
  · intro u hu v hv huv
    rw [mem_coe, hU, mem_filter] at hu hv
    have hne : ∀ i, i ≠ 0 → u i = v i := by
      intro i h
      have := congrFun huv i
      simpa [h] using this
    have h0 : (u 0).2 = (v 0).2 := by
      have := congrFun huv 0
      simpa using this
    have h1 := hu.2
    have h2 := hv.2
    rw [← add_sum_erase _ _ (mem_univ (0 : Fin 5))] at h1 h2
    have he : ∑ x ∈ univ.erase (0 : Fin 5), ((u x).1 + (u x).2) = ∑ x ∈ univ.erase (0 : Fin 5), ((v x).1 + (v x).2) :=
      sum_congr rfl fun i hi => by rw [hne i (mem_erase.1 hi).1]
    funext i
    by_cases h : i = 0
    · subst h; exact Prod.ext (by omega) h0
    · exact hne i h

lemma choose4 (m : ℕ) : (m + 1) ^ 4 ≤ 24 * (m + 4).choose 4 := by
  have e : 24 * (m + 4).choose 4 = (m + 1) * (m + 2) * (m + 3) * (m + 4) := by
    have := Nat.ascFactorial_eq_factorial_mul_choose m 4
    rw [show (24:ℕ) = Nat.factorial 4 by rfl, ← this]
    simp [Nat.ascFactorial]; ring
  rw [e]
  nlinarith [Nat.zero_le m, Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3)]

lemma choose5 (j : ℕ) : (j + 5).choose 5 ≤ (j + 12 + 5).choose 5 ∧ (j + 12 + 5).choose 5 ≤ (j + 5).choose 5 + 12 * (j + 12 + 4).choose 4 := by
  constructor
  · exact Nat.choose_le_choose _ (by omega)
  · have : ∀ i ≤ 12, (j + i + 5).choose 5 ≤ (j + 5).choose 5 + i * (j + 12 + 4).choose 4 := by
      intro i
      induction i with
      | zero => simp
      | succ i ih =>
        intro hi
        have h1 := ih (by omega)
        have h2 : (j + (i + 1) + 5).choose 5 = (j + i + 5).choose 4 + (j + i + 5).choose 5 := by
          rw [show j + (i + 1) + 5 = (j + i + 5) + 1 by ring, Nat.choose_succ_succ']
        have h3 : (j + i + 5).choose 4 ≤ (j + 12 + 4).choose 4 := Nat.choose_le_choose _ (by omega)
        rw [h2]; nlinarith
    exact this 12 le_rfl

/-- The number of black configurations. -/
theorem beta : ∃ K : ℕ, ∀ m, 720 * (BF m).card ≤ (m + 5).choose 5 + K * (m + 4).choose 4 ∧ (m + 5).choose 5 ≤ 720 * (BF m).card + K * (m + 4).choose 4 := by
  classical
  refine ⟨720 * (36 * 24) + 720 * (7 ^ 5 * 24) + 12, fun m => ?_⟩
  have hsplit := card_filter_add_card_filter_not (s := BF m) (fun s => s.card = 6)
  have hf := few m
  have h4 := choose4 m
  set X := ((BF m).filter (fun s => s.card = 6)).card with hX
  set Y := ((BF m).filter (fun s => ¬ s.card = 6)).card with hY
  set c4 := (m + 4).choose 4
  have hY' : Y ≤ 7 ^ 5 * (24 * c4) := hf.trans (Nat.mul_le_mul_left _ h4)
  by_cases hm : m < 12
  · have h0 : X = 0 := six_zero m hm
    have h5 : (m + 5).choose 5 ≤ 12 * c4 := by
      have hh : (m + 5) * (m + 4).choose 4 = (m + 5).choose 5 * 5 := Nat.add_one_mul_choose_eq (m + 4) 4
      change (m + 5) * c4 = (m + 5).choose 5 * 5 at hh
      nlinarith
    constructor <;> omega
  · obtain ⟨j, rfl⟩ : ∃ j, m = j + 12 := ⟨m - 12, by omega⟩
    have h6 := six_eq j
    rw [← hX] at h6
    obtain ⟨b1, b2⟩ := count6 j
    obtain ⟨d1, d2⟩ := choose5 j
    rw [V_card, ← h6] at b1 b2
    have h7 : (j + 1) ^ 4 ≤ 24 * c4 := le_trans (Nat.pow_le_pow_left (by omega) 4) h4
    constructor <;> omega
end Bip
namespace QDist

open Finset Filter MeasureTheory
open scoped Topology Real

noncomputable def g (x : ℝ) : ℝ := Real.log (1 + Real.exp (-x))
noncomputable def κ : ℝ := π ^ 2 / 12

lemma κ_pos : 0 < κ := by unfold κ; positivity

lemma g_cont : Continuous g := by
  unfold g
  exact Continuous.log (by fun_prop) (fun x => by positivity)
lemma g_nonneg (x : ℝ) : 0 ≤ g x := Real.log_nonneg (by have := Real.exp_pos (-x); linarith)
lemma g_le (x : ℝ) : g x ≤ Real.exp (-x) := by
  have := Real.log_le_sub_one_of_pos (show 0 < 1 + Real.exp (-x) by positivity)
  unfold g; linarith



lemma alt_sum : HasSum (fun m : ℕ => (-1 : ℝ) ^ m / ((m:ℝ) + 1) ^ 2) κ := by
  have h2 := hasSum_zeta_two
  have h1 : HasSum (fun m : ℕ => 1 / ((m:ℝ) + 1) ^ 2) (π ^ 2 / 6) := by
    have := (hasSum_nat_add_iff' 1).2 h2
    simpa using this
  have hs : Summable (fun m : ℕ => (-1 : ℝ) ^ m / ((m:ℝ) + 1) ^ 2) := by
    refine Summable.of_norm ?_
    refine h1.summable.congr fun m => ?_
    rw [norm_div, norm_pow, norm_neg, norm_one, one_pow, Real.norm_of_nonneg (by positivity)]
  -- difference = 2 * even-index part
  have hd : HasSum (fun m : ℕ => 1 / ((m:ℝ) + 1) ^ 2 - (-1 : ℝ) ^ m / ((m:ℝ) + 1) ^ 2)
      (π ^ 2 / 6 - ∑' m : ℕ, (-1 : ℝ) ^ m / ((m:ℝ) + 1) ^ 2) := h1.sub hs.hasSum
  have he : HasSum (fun m : ℕ => 1 / ((m:ℝ) + 1) ^ 2 - (-1 : ℝ) ^ m / ((m:ℝ) + 1) ^ 2)
      (0 + 1/2 * (π ^ 2 / 6)) := by
    refine HasSum.even_add_odd ?_ ?_
    · have : (fun k : ℕ => 1 / (((2 * k : ℕ) : ℝ) + 1) ^ 2 - (-1 : ℝ) ^ (2 * k) / (((2 * k : ℕ) : ℝ) + 1) ^ 2) =
          fun _ => 0 := by
        ext k; rw [pow_mul]; norm_num
      rw [this]; exact hasSum_zero
    · have e : (fun k : ℕ => 1 / (((2 * k + 1 : ℕ) : ℝ) + 1) ^ 2 -
          (-1 : ℝ) ^ (2 * k + 1) / (((2 * k + 1 : ℕ) : ℝ) + 1) ^ 2) = fun k : ℕ => 1/2 * (1 / ((k:ℝ) + 1) ^ 2) := by
        ext k
        have hp : (-1 : ℝ) ^ (2 * k + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
        rw [hp]
        have : (k:ℝ) + 1 ≠ 0 := by positivity
        push_cast
        rw [show (2 * (k:ℝ) + 1 + 1) = 2 * ((k:ℝ) + 1) by ring]
        field_simp; norm_num
      rw [e]; exact h1.mul_left (1/2)
  have := hd.unique he
  have hv : ∑' m : ℕ, (-1 : ℝ) ^ m / ((m:ℝ) + 1) ^ 2 = κ := by unfold κ; linarith
  rw [← hv]; exact hs.hasSum

lemma g_integral : ∫ x in Set.Ioi (0:ℝ), g x = κ := by
  have hF : ∀ m : ℕ, IntegrableOn (fun x : ℝ => (-1 : ℝ) ^ m * Real.exp (-((m:ℝ)+1) * x) / ((m:ℝ) + 1)) (Set.Ioi 0) := by
    intro m
    exact ((integrableOn_exp_mul_Ioi (show -((m:ℝ)+1) < 0 by
      have : (0:ℝ) ≤ m := by positivity
      linarith) 0).const_mul _).div_const _
  have hval : ∀ m : ℕ, ∫ x in Set.Ioi (0:ℝ), Real.exp (-((m:ℝ)+1) * x) = 1 / ((m:ℝ) + 1) := by
    intro m
    rw [integral_exp_mul_Ioi (by have : (0:ℝ) ≤ m := by positivity
                                 linarith)]
    rw [mul_zero, Real.exp_zero, neg_div_neg_eq]
  have h := hasSum_integral_of_summable_integral_norm hF (by
    have hsum : Summable (fun m : ℕ => 1 / ((m:ℝ) + 1) ^ 2) := by
      have := (hasSum_nat_add_iff' 1).2 hasSum_zeta_two
      simpa using this.summable
    refine hsum.congr fun m => ?_
    have e : ∀ x : ℝ, ‖(-1 : ℝ) ^ m * Real.exp (-((m:ℝ)+1) * x) / ((m:ℝ) + 1)‖ =
        Real.exp (-((m:ℝ)+1) * x) / ((m:ℝ) + 1) := by
      intro x
      rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
        Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (by positivity)]
    simp only [e]
    rw [integral_div, hval]
    field_simp)
  have e1 : ∀ m : ℕ, ∫ x in Set.Ioi (0:ℝ), (-1 : ℝ) ^ m * Real.exp (-((m:ℝ)+1) * x) / ((m:ℝ) + 1) =
      (-1 : ℝ) ^ m / ((m:ℝ) + 1) ^ 2 := by
    intro m
    rw [integral_div, integral_const_mul, hval]
    field_simp
  simp only [e1] at h
  have e2 : ∫ x in Set.Ioi (0:ℝ), ∑' m : ℕ, (-1 : ℝ) ^ m * Real.exp (-((m:ℝ)+1) * x) / ((m:ℝ) + 1) =
      ∫ x in Set.Ioi (0:ℝ), g x := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hx0 : 0 < x := hx
    have hlt : Real.exp (-x) < 1 := by
      rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)
    have := Real.hasSum_pow_div_log_of_abs_lt_one (x := -Real.exp (-x)) (by
      rw [abs_neg, abs_of_pos (Real.exp_pos _)]; exact hlt)
    have h3 := this.neg
    rw [neg_neg, sub_neg_eq_add] at h3
    refine HasSum.tsum_eq ?_
    have e3 : (fun m : ℕ => (-1 : ℝ) ^ m * Real.exp (-((m:ℝ)+1) * x) / ((m:ℝ) + 1)) =
        fun m : ℕ => -((-Real.exp (-x)) ^ (m+1) / ((m:ℝ) + 1)) := by
      ext m
      rw [neg_pow (Real.exp (-x)) (m+1), ← Real.exp_nat_mul, pow_succ (-1 : ℝ)]
      push_cast
      rw [show ((m:ℝ)+1) * -x = -((m:ℝ)+1) * x by ring]; ring
    rw [e3]; exact h3
  rw [← e2]
  exact h.unique alt_sum

lemma prod_diff (N : ℕ) (a b : ℕ → ℂ) (ha : ∀ i, ‖a i‖ ≤ 1) (hb : ∀ i, ‖b i‖ ≤ 1) :
    ‖∏ i ∈ range N, a i - ∏ i ∈ range N, b i‖ ≤ ∑ i ∈ range N, ‖a i - b i‖ := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [prod_range_succ, prod_range_succ, sum_range_succ]
    have hpb : ‖∏ i ∈ range N, b i‖ ≤ 1 := by
      rw [norm_prod]; exact prod_le_one (fun _ _ => norm_nonneg _) (fun i _ => hb i)
    calc _ = ‖(∏ i ∈ range N, a i - ∏ i ∈ range N, b i) * a N + (∏ i ∈ range N, b i) * (a N - b N)‖ := by
          congr 1; ring
      _ ≤ ‖∏ i ∈ range N, a i - ∏ i ∈ range N, b i‖ * ‖a N‖ + ‖∏ i ∈ range N, b i‖ * ‖a N - b N‖ := by
          refine (norm_add_le _ _).trans (le_of_eq ?_); rw [norm_mul, norm_mul]
      _ ≤ _ := by
          refine add_le_add ?_ ?_
          · exact (mul_le_of_le_one_right (norm_nonneg _) (ha N)).trans ih
          · exact mul_le_of_le_one_left (norm_nonneg _) hpb


lemma int_exp (m : ℤ) : ∫ θ in (-π)..π, Complex.exp (Complex.I * m * θ) = if m = 0 then 2 * (π : ℂ) else 0 := by
  split_ifs with h
  · subst h; simp; ring
  · have hc : (Complex.I * m : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast h)
    rw [integral_exp_mul_complex hc]
    have : Complex.exp (Complex.I * m * (π : ℝ)) = Complex.exp (Complex.I * m * ((-π : ℝ) : ℂ)) := by
      rw [Complex.exp_eq_exp_iff_exists_int]
      exact ⟨m, by push_cast; ring⟩
    rw [this, sub_self, zero_div]


/-! ### Fermi function -/

noncomputable def P (y : ℝ) : ℝ := 1 / (1 + Real.exp y)
noncomputable def r (y : ℝ) : ℝ := P y * (1 - P y)

lemma P_pos (y : ℝ) : 0 < P y := by unfold P; positivity
lemma P_lt (y : ℝ) : P y < 1 := by
  unfold P; rw [div_lt_one (by positivity)]; linarith [Real.exp_pos y]
lemma P_le (y : ℝ) : P y ≤ Real.exp (-y) := by
  unfold P; rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (Real.exp_pos y) (by linarith)
lemma r_pos (y : ℝ) : 0 < r y := mul_pos (P_pos y) (by linarith [P_lt y])
lemma r_le (y : ℝ) : r y ≤ P y := mul_le_of_le_one_right (P_pos y).le (by linarith [P_pos y])
lemma P_cont : Continuous P := by
  unfold P; exact continuous_const.div (by fun_prop) (fun y => by positivity)


lemma g_deriv (y : ℝ) : HasDerivAt g (-P y) y := by
  have h0 : HasDerivAt (fun y : ℝ => 1 + Real.exp (-y)) (Real.exp (-y) * (-1)) y :=
    ((hasDerivAt_neg y).exp).const_add 1
  have h := h0.log (by positivity)
  refine (show HasDerivAt g _ y from h).congr_deriv ?_
  unfold P
  rw [Real.exp_neg]
  have := Real.exp_pos y
  field_simp
  ring



lemma riemann (h β : ℝ → ℝ) (hc : Continuous h) (hβ : ∀ x y, 0 ≤ x → x ≤ y → |h y - h x| ≤ β y - β x)
    (s : ℝ) (hs : 0 < s) (n : ℕ) :
    |∑ i ∈ range n, s * h (s * (i + 1)) - ∫ u in (0:ℝ)..(s * n), h u| ≤ s * (β (s * n) - β 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hi : ∀ a b, IntervalIntegrable h volume a b := fun a b => hc.intervalIntegrable a b
    rw [sum_range_succ, ← intervalIntegral.integral_add_adjacent_intervals (hi 0 (s * n)) (hi (s * n) (s * ((n + 1 : ℕ) : ℝ)))]
    have hle : s * n ≤ s * ((n + 1 : ℕ) : ℝ) := by push_cast; nlinarith
    have hlen : s * ((n + 1 : ℕ) : ℝ) - s * n = s := by push_cast; ring
    have hb : |s * h (s * (n + 1)) - ∫ u in (s * n)..(s * ((n + 1 : ℕ) : ℝ)), h u| ≤ s * (β (s * ((n + 1 : ℕ) : ℝ)) - β (s * n)) := by
      have e : s * h (s * (n + 1)) = ∫ u in (s * n)..(s * ((n + 1 : ℕ) : ℝ)), h (s * (n + 1)) := by
        rw [intervalIntegral.integral_const, hlen, smul_eq_mul]
      rw [e, ← intervalIntegral.integral_sub (by simp) (hi _ _), ← Real.norm_eq_abs]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := β (s * ((n + 1 : ℕ) : ℝ)) - β (s * n)) fun u hu => ?_).trans ?_
      · rw [Set.uIoc_of_le hle] at hu
        have h0 : 0 ≤ s * n := by positivity
        have h1 := hβ u (s * ((n + 1 : ℕ) : ℝ)) (by linarith [hu.1]) hu.2
        have h2 := hβ (s * n) u h0 hu.1.le
        have h3 := abs_nonneg (h u - h (s * n))
        rw [Real.norm_eq_abs]
        rw [show s * ((n:ℝ) + 1) = s * ((n + 1 : ℕ) : ℝ) by push_cast; ring]
        linarith
      · rw [hlen, abs_of_pos hs, mul_comm]
    have := abs_le.1 ih
    have := abs_le.1 hb
    rw [abs_le]
    constructor <;> push_cast at * <;> linarith


noncomputable def Dd (ℓ x : ℝ) : ℝ := ∫ u in (0:ℝ)..x, g (u - ℓ)

lemma Dd_deriv (ℓ x : ℝ) : HasDerivAt (Dd ℓ) (g (x - ℓ)) x := by
  have hc : Continuous fun u => g (u - ℓ) := g_cont.comp (by fun_prop)
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

lemma g_tail (x : ℝ) : κ - Real.exp (-x) ≤ ∫ v in (0:ℝ)..x, g v ∧ (0 ≤ x → ∫ v in (0:ℝ)..x, g v ≤ κ) := by
  have hi : ∀ a, IntegrableOn g (Set.Ioi a) := fun a => by
    refine Integrable.mono' (integrableOn_exp_neg_Ioi a) g_cont.aestronglyMeasurable ?_
    exact Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (g_nonneg x)]; exact g_le x
  have e : (∫ v in (0:ℝ)..x, g v) + ∫ v in Set.Ioi x, g v = κ := by
    rw [← g_integral]
    exact intervalIntegral.integral_interval_add_Ioi (hi 0) (hi x)
  have h1 : ∫ v in Set.Ioi x, g v ≤ Real.exp (-x) := by
    rw [← integral_exp_neg_Ioi x]
    exact setIntegral_mono (hi x) (integrableOn_exp_neg_Ioi x) fun v => g_le v
  have h2 : 0 ≤ ∫ v in Set.Ioi x, g v := setIntegral_nonneg measurableSet_Ioi fun v _ => g_nonneg v
  constructor
  · linarith
  · intro _; linarith




lemma int_uP (ℓ x : ℝ) : ∫ u in (0:ℝ)..x, u * P (u - ℓ) = Dd ℓ x - x * g (x - ℓ) := by
  have hc : Continuous fun u => u * P (u - ℓ) := by have := P_cont; fun_prop
  have hd : ∀ u ∈ Set.uIcc 0 x, HasDerivAt (fun u => Dd ℓ u - u * g (u - ℓ)) (u * P (u - ℓ)) u := by
    intro u _
    have h1 : HasDerivAt (fun u => g (u - ℓ)) (-P (u - ℓ)) u := (g_deriv (u - ℓ)).comp_sub_const u ℓ
    refine ((Dd_deriv ℓ u).sub ((hasDerivAt_id u).mul h1)).congr_deriv ?_
    simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
  simp [Dd]


lemma mono_of_deriv (β h β' h' : ℝ → ℝ) (hβ : ∀ u, HasDerivAt β (β' u) u) (hh : ∀ u, HasDerivAt h (h' u) u)
    (hle : ∀ u, 0 ≤ u → |h' u| ≤ β' u) (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) : |h y - h x| ≤ β y - β x := by
  have aux : ∀ φ φ' : ℝ → ℝ, (∀ u, HasDerivAt φ (φ' u) u) → (∀ u, 0 ≤ u → 0 ≤ φ' u) → φ x ≤ φ y := by
    intro φ φ' hφ h0
    have : MonotoneOn φ (Set.Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun u _ => (hφ u).continuousAt.continuousWithinAt) (fun u _ => (hφ u).differentiableAt.differentiableWithinAt)
      (fun u hu => by rw [(hφ u).deriv]; rw [interior_Ici] at hu; exact h0 u (le_of_lt hu))
    exact this hx (hx.trans hxy) hxy
  have h1 := aux (fun u => β u - h u) _ (fun u => (hβ u).sub (hh u)) (fun u hu => by have := abs_le.1 (hle u hu); linarith)
  have h2 := aux (fun u => β u + h u) _ (fun u => (hβ u).add (hh u)) (fun u hu => by have := abs_le.1 (hle u hu); linarith)
  rw [abs_le]; constructor <;> linarith

section sums
variable (ℓ s : ℝ) (hs : 0 < s) (n : ℕ)
include hs




lemma sum_exp : s * ∑ i ∈ range n, Real.exp (-(s * (i + 1)) / 4) ≤ 4 := by
  have h : ∀ i ∈ range n, s * Real.exp (-(s * (i + 1)) / 4) ≤ 4 * Real.exp (-(s * i) / 4) - 4 * Real.exp (-(s * ((i + 1 : ℕ) : ℝ)) / 4) := by
    intro i _
    have e : Real.exp (-(s * i) / 4) = Real.exp (-(s * (i + 1)) / 4) * Real.exp (s / 4) := by
      rw [← Real.exp_add]; congr 1; ring
    have := Real.add_one_le_exp (s / 4)
    have hp := Real.exp_pos (-(s * (i + 1)) / 4)
    rw [e]
    push_cast
    nlinarith
  rw [mul_sum]
  refine (sum_le_sum h).trans ?_
  rw [sum_range_sub' (fun i : ℕ => 4 * Real.exp (-(s * (i:ℝ)) / 4))]
  simp
  positivity

lemma sum_cube (hℓ : 0 ≤ ℓ) : s ^ 4 * ∑ i ∈ range n, ((i:ℝ) + 1) ^ 3 * r (s * (i + 1) - ℓ) ≤
    4 * ℓ * (s ^ 3 * ∑ i ∈ range n, ((i:ℝ) + 1) ^ 2 * r (s * (i + 1) - ℓ)) + 192 := by
  have hterm : ∀ i ∈ range n, s ^ 4 * (((i:ℝ) + 1) ^ 3 * r (s * (i + 1) - ℓ)) ≤
      4 * ℓ * (s ^ 3 * (((i:ℝ) + 1) ^ 2 * r (s * (i + 1) - ℓ))) + 48 * (s * Real.exp (-(s * (i + 1)) / 4)) := by
    intro i _
    set u := s * ((i:ℝ) + 1) with hu
    have hu0 : 0 < u := by positivity
    have e1 : s ^ 4 * (((i:ℝ) + 1) ^ 3 * r (u - ℓ)) = s * (u ^ 3 * r (u - ℓ)) := by rw [hu]; ring
    have e2 : 4 * ℓ * (s ^ 3 * (((i:ℝ) + 1) ^ 2 * r (u - ℓ))) + 48 * (s * Real.exp (-u / 4)) =
      s * (4 * ℓ * (u ^ 2 * r (u - ℓ)) + 48 * Real.exp (-u / 4)) := by rw [hu]; ring
    rw [e1, e2]
    refine mul_le_mul_of_nonneg_left ?_ hs.le
    have hr := r_pos (u - ℓ)
    by_cases hc : u ≤ 4 * ℓ
    · have : u ^ 3 * r (u - ℓ) ≤ 4 * ℓ * (u ^ 2 * r (u - ℓ)) := by
        calc u ^ 3 * r (u - ℓ) = u * (u ^ 2 * r (u - ℓ)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hc (by positivity)
      have := Real.exp_pos (-u/4)
      linarith
    · have hc' := not_le.1 hc
      have r1 : r (u - ℓ) ≤ Real.exp (-u/4) * Real.exp (-u/2) := by
        refine (r_le _).trans ((P_le _).trans ?_)
        rw [← Real.exp_add]
        exact Real.exp_le_exp.2 (by linarith)
      have r2 : u ^ 3 * Real.exp (-u/2) ≤ 48 := by
        have h1 := Real.pow_div_factorial_le_exp (u/2) (by positivity) 3
        have h2 : Real.exp (-u/2) * Real.exp (u/2) = 1 := by rw [← Real.exp_add]; ring_nf; simp
        have h3 : u ^ 3 ≤ 48 * Real.exp (u/2) := by
          norm_num [Nat.factorial] at h1
          rw [div_pow] at h1
          linarith
        calc u ^ 3 * Real.exp (-u/2) ≤ 48 * Real.exp (u/2) * Real.exp (-u/2) := mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
          _ = 48 * (Real.exp (-u/2) * Real.exp (u/2)) := by ring
          _ = 48 := by rw [h2, mul_one]
      have : u ^ 3 * r (u - ℓ) ≤ 48 * Real.exp (-u/4) := by
        calc u ^ 3 * r (u - ℓ) ≤ u ^ 3 * (Real.exp (-u/4) * Real.exp (-u/2)) := mul_le_mul_of_nonneg_left r1 (by positivity)
          _ = (u ^ 3 * Real.exp (-u/2)) * Real.exp (-u/4) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right r2 (Real.exp_pos _).le
      have : 0 ≤ 4 * ℓ * (u ^ 2 * r (u - ℓ)) := by positivity
      linarith
  have h := sum_le_sum hterm
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum] at h
  have := sum_exp s hs n
  linarith

end sums

/-! ### Bose functions -/

/-- `u/(e^u-1)`, value `1` at `0` -/
noncomputable def h1 (u : ℝ) : ℝ := (dslope Real.exp 0 u)⁻¹

lemma ds_pos (u : ℝ) : 0 < dslope Real.exp 0 u := by
  by_cases h : u = 0
  · subst h; simp
  · rw [dslope_of_ne _ h, slope_def_field, Real.exp_zero, sub_zero]
    rcases lt_or_gt_of_ne h with h | h
    · exact div_pos_of_neg_of_neg (by have : Real.exp u < Real.exp 0 := Real.exp_lt_exp.2 h; rw [Real.exp_zero] at this; linarith) h
    · exact div_pos (by have := Real.one_lt_exp_iff.2 h; linarith) h

lemma h1_eq (u : ℝ) (h : u ≠ 0) : h1 u = u / (Real.exp u - 1) := by
  unfold h1; rw [dslope_of_ne _ h, slope_def_field, Real.exp_zero, sub_zero, inv_div]
lemma h1_zero : h1 0 = 1 := by unfold h1; simp
lemma h1_pos (u : ℝ) : 0 < h1 u := inv_pos.2 (ds_pos u)
lemma h1_cont : Continuous h1 := by
  unfold h1
  have : Continuous (dslope Real.exp 0) := by
    rw [← continuousOn_univ]
    exact (continuousOn_dslope (by simp)).2 ⟨Real.continuous_exp.continuousOn, Real.differentiable_exp.differentiableAt⟩
  exact this.inv₀ fun u => (ds_pos u).ne'

noncomputable def bm (u : ℝ) : ℝ := 1 / (Real.exp u - 1)
noncomputable def br (u : ℝ) : ℝ := bm u * (1 + bm u)
noncomputable def h2 (u : ℝ) : ℝ := h1 u ^ 2 * Real.exp u

lemma em_pos (u : ℝ) (h : 0 < u) : 0 < Real.exp u - 1 := by have := Real.one_lt_exp_iff.2 h; linarith
lemma bm_pos (u : ℝ) (h : 0 < u) : 0 < bm u := one_div_pos.2 (em_pos u h)
lemma h1_bm (u : ℝ) (h : 0 < u) : h1 u = u * bm u := by rw [h1_eq u h.ne']; unfold bm; ring
lemma h2_br (u : ℝ) (h : 0 < u) : h2 u = u ^ 2 * br u := by
  have := (em_pos u h).ne'
  unfold h2 br; rw [h1_bm u h]; unfold bm; field_simp; ring
lemma h2_cont : Continuous h2 := by unfold h2; have := h1_cont; fun_prop
lemma h2_pos (u : ℝ) : 0 < h2 u := by have := h1_pos u; unfold h2; positivity

lemma bm_deriv (u : ℝ) (h : 0 < u) : HasDerivAt bm (-br u) u := by
  have h0 := (em_pos u h).ne'
  have hd := ((Real.hasDerivAt_exp u).sub_const 1).inv h0
  refine (show HasDerivAt bm _ u from hd.congr_of_eventuallyEq (Eventually.of_forall fun z => by unfold bm; rw [one_div]; rfl)).congr_deriv ?_
  unfold br bm; field_simp; ring

lemma h1_deriv (u : ℝ) (h : 0 < u) : HasDerivAt h1 (bm u - u * br u) u := by
  have hd := (hasDerivAt_id u).mul (bm_deriv u h)
  have : h1 =ᶠ[𝓝 u] fun u => u * bm u := by
    filter_upwards [lt_mem_nhds h] with v hv using h1_bm v hv
  refine (HasDerivAt.congr_of_eventuallyEq (f := fun u => u * bm u) ?_ this)
  refine hd.congr_deriv ?_
  simp; ring

lemma h1_dneg (u : ℝ) (h : 0 < u) : bm u - u * br u ≤ 0 := by
  have h0 := em_pos u h
  have e : bm u - u * br u = (Real.exp u - 1 - u * Real.exp u) / (Real.exp u - 1) ^ 2 := by
    unfold br bm; field_simp; ring
  rw [e]
  refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
  have := Real.add_one_le_exp (-u)
  have h3 : Real.exp (-u) * Real.exp u = 1 := by rw [← Real.exp_add]; simp
  nlinarith [Real.exp_pos u]

lemma h1_anti : AntitoneOn h1 (Set.Ici 0) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici 0) h1_cont.continuousOn ?_ ?_
  · intro u hu; rw [interior_Ici] at hu; exact (h1_deriv u hu).differentiableAt.differentiableWithinAt
  · intro u hu; rw [interior_Ici] at hu; rw [(h1_deriv u hu).deriv]; exact h1_dneg u hu

lemma h2_anti : AntitoneOn h2 (Set.Ici 0) := by
  have hd : ∀ u, 0 < u → HasDerivAt h2 (2 * h1 u * (bm u - u * br u) * Real.exp u + h1 u ^ 2 * Real.exp u) u := by
    intro u hu
    refine (((h1_deriv u hu).pow 2).mul (Real.hasDerivAt_exp u)).congr_deriv ?_
    simp only [Pi.pow_apply]
    push_cast; ring
  refine antitoneOn_of_deriv_nonpos (convex_Ici 0) h2_cont.continuousOn ?_ ?_
  · intro u hu; rw [interior_Ici] at hu; exact (hd u hu).differentiableAt.differentiableWithinAt
  · intro u hu
    rw [interior_Ici] at hu
    have hu' : 0 < u := hu
    rw [(hd u hu).deriv]
    have h0 := em_pos u hu'
    have e : 2 * h1 u * (bm u - u * br u) * Real.exp u + h1 u ^ 2 * Real.exp u =
        h1 u * Real.exp u * ((2 * (Real.exp u - 1) - u * Real.exp u - u) / (Real.exp u - 1) ^ 2) := by
      rw [h1_bm u hu']; unfold br bm; field_simp; ring
    rw [e]
    refine mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (h1_pos u).le (Real.exp_pos u).le) (div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _))
    -- 2(e^u - 1) ≤ u(e^u + 1)
    have key : ∀ v, 0 ≤ v → 0 ≤ v * Real.exp v + v - 2 * Real.exp v + 2 := by
      intro v hv
      have hm : MonotoneOn (fun v => v * Real.exp v + v - 2 * Real.exp v + 2) (Set.Ici 0) := by
        have hdv : ∀ v : ℝ, HasDerivAt (fun v => v * Real.exp v + v - 2 * Real.exp v + 2) (v * Real.exp v - Real.exp v + 1) v := by
          intro v
          refine (((((hasDerivAt_id v).mul (Real.hasDerivAt_exp v)).add (hasDerivAt_id v)).sub ((Real.hasDerivAt_exp v).const_mul 2)).add_const 2).congr_deriv ?_
          simp; ring
        refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun v _ => (hdv v).continuousAt.continuousWithinAt) (fun v _ => (hdv v).differentiableAt.differentiableWithinAt) ?_
        intro v _
        rw [(hdv v).deriv]
        have := Real.add_one_le_exp (-v)
        have h3 : Real.exp (-v) * Real.exp v = 1 := by rw [← Real.exp_add]; simp
        nlinarith [Real.exp_pos v]
      have := hm (Set.self_mem_Ici) (show v ∈ Set.Ici 0 from hv) hv
      simpa using this
    have := key u hu'.le
    linarith

lemma h1_le (u : ℝ) (h : 0 ≤ u) : h1 u ≤ 1 := by rw [← h1_zero]; exact h1_anti Set.self_mem_Ici h h
lemma h2_le (u : ℝ) (h : 0 ≤ u) : h2 u ≤ 1 := by
  have : h2 0 = 1 := by unfold h2; rw [h1_zero]; simp
  rw [← this]; exact h2_anti Set.self_mem_Ici h h

/-- decay for `u ≥ 1` -/
lemma h1_decay (u : ℝ) (h : 1 ≤ u) : h1 u ≤ 2 * (u * Real.exp (-u)) := by
  rw [h1_eq u (by linarith), div_le_iff₀ (em_pos u (by linarith))]
  have h2 : 2 ≤ Real.exp u := by have := Real.add_one_le_exp u; linarith
  have h3 : Real.exp (-u) * Real.exp u = 1 := by rw [← Real.exp_add]; simp
  have hE := Real.exp_pos (-u)
  have : u * Real.exp (-u) * Real.exp u = u := by rw [mul_assoc, h3, mul_one]
  nlinarith

/-! ### integrals of Bose functions -/

lemma h1_rel (u : ℝ) (h : 0 ≤ u) : h1 u = u * P u + h1 (2 * u) := by
  rcases h.eq_or_lt with h | h
  · subst h; simp [h1_zero]
  · rw [h1_bm u h, h1_bm (2*u) (by linarith)]
    have h0 := (em_pos u h).ne'
    have h3 := (em_pos (2*u) (by linarith)).ne'
    have e : Real.exp (2 * u) = Real.exp u * Real.exp u := by rw [← Real.exp_add]; ring_nf
    unfold bm P
    rw [e] at h3 ⊢
    have hp : 1 + Real.exp u ≠ 0 := by positivity
    have hf : Real.exp u * Real.exp u - 1 = (Real.exp u - 1) * (1 + Real.exp u) := by ring
    rw [hf]
    field_simp
    ring

noncomputable def Ih (U : ℝ) : ℝ := ∫ u in (0:ℝ)..U, h1 u

lemma Ih_eq (U : ℝ) (hU : 0 ≤ U) : Ih U = 2 * (Dd 0 U - U * g U) + ∫ u in U..(2*U), h1 u := by
  have hi : ∀ a b, IntervalIntegrable h1 volume a b := fun a b => h1_cont.intervalIntegrable a b
  have e1 : Ih U = (∫ u in (0:ℝ)..U, u * P u) + ∫ u in (0:ℝ)..U, h1 (2 * u) := by
    unfold Ih
    have c1 : Continuous fun u => u * P u := by have := P_cont; fun_prop
    have c2 : Continuous fun u => h1 (2 * u) := h1_cont.comp (by fun_prop)
    rw [← intervalIntegral.integral_add (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le hU] at hu
    exact h1_rel u hu.1
  have e2 : ∫ u in (0:ℝ)..U, h1 (2 * u) = 1/2 * ∫ u in (0:ℝ)..(2*U), h1 u := by
    have := intervalIntegral.integral_comp_mul_left (a := 0) (b := U) h1 (two_ne_zero)
    rw [this]; simp
  have e3 := int_uP 0 U
  simp only [sub_zero] at e3
  have e4 : (∫ u in (0:ℝ)..(2*U), h1 u) = Ih U + ∫ u in U..(2*U), h1 u :=
    (intervalIntegral.integral_add_adjacent_intervals (hi 0 U) (hi U (2*U))).symm
  rw [e2, e4, e3] at e1
  linarith

lemma Ih2 (U : ℝ) (hU : 0 ≤ U) : ∫ u in (0:ℝ)..U, h2 u = 2 * Ih U - U * h1 U := by
  have hd : ∀ u ∈ Set.Ioo 0 U, HasDerivAt (fun u => 2 * Ih u - u * h1 u) (h2 u) u := by
    intro u hu
    have h : 0 < u := hu.1
    have hI : HasDerivAt Ih (h1 u) u :=
      intervalIntegral.integral_hasDerivAt_right (h1_cont.intervalIntegrable _ _) (h1_cont.stronglyMeasurableAtFilter _ _) h1_cont.continuousAt
    refine ((hI.const_mul 2).sub ((hasDerivAt_id u).mul (h1_deriv u h))).congr_deriv ?_
    rw [h2_br u h, h1_bm u h]; simp; ring
  have hcI : Continuous Ih := by
    unfold Ih
    exact intervalIntegral.continuous_primitive (fun a b => h1_cont.intervalIntegrable a b) 0
  have hc : ContinuousOn (fun u => 2 * Ih u - u * h1 u) (Set.Icc 0 U) := by
    have := h1_cont
    exact Continuous.continuousOn (by fun_prop)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hU hc hd (h2_cont.intervalIntegrable _ _)]
  simp [Ih]

/-! ### one geometric factor -/

/-- normalized characteristic function -/
noncomputable def Ge (m x : ℝ) : ℂ := (1 - (m:ℂ) * (Complex.exp (Complex.I * x) - 1))⁻¹

lemma De_ge (m x : ℝ) (hm : 0 ≤ m) : 1 ≤ ‖1 - (m:ℂ) * (Complex.exp (Complex.I * x) - 1)‖ := by
  have h := Complex.abs_re_le_norm (1 - (m:ℂ) * (Complex.exp (Complex.I * x) - 1))
  have e : (1 - (m:ℂ) * (Complex.exp (Complex.I * x) - 1)).re = 1 + m * (1 - Real.cos x) := by
    rw [Complex.sub_re, Complex.one_re, Complex.re_ofReal_mul, Complex.sub_re, Complex.one_re, mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]; ring
  rw [e] at h
  have := mul_nonneg hm (sub_nonneg.2 (Real.cos_le_one x))
  exact (by linarith : (1:ℝ) ≤ 1 + m * (1 - Real.cos x)).trans ((le_abs_self _).trans h)

lemma Ge_le (m x : ℝ) (hm : 0 ≤ m) : ‖Ge m x‖ ≤ 1 := by
  unfold Ge; rw [norm_inv]; exact inv_le_one_of_one_le₀ (De_ge m x hm)

lemma De_sq (m x : ℝ) : ‖1 - (m:ℂ) * (Complex.exp (Complex.I * x) - 1)‖ ^ 2 = 1 + 2 * (m * (1 + m)) * (1 - Real.cos x) := by
  have e : 1 - (m:ℂ) * (Complex.exp (Complex.I * x) - 1) = ((1 - m * (Real.cos x - 1) : ℝ) : ℂ) + ((-(m * Real.sin x) : ℝ) : ℂ) * Complex.I := by
    rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; push_cast; ring
  rw [e, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
  linear_combination m ^ 2 * Real.sin_sq_add_cos_sq x

/-- decay of one factor when the variance `m(1+m)` is in `[v, 1]` -/
lemma Ge_decay (m x v : ℝ) (hm : 0 ≤ m) (hv : v ≤ m * (1 + m)) (h1 : m * (1 + m) ≤ 1) :
    ‖Ge m x‖ ≤ Real.exp (-(v / 5 * (1 - Real.cos x))) := by
  set t := 1 - Real.cos x with ht
  have t0 : 0 ≤ t := sub_nonneg.2 (Real.cos_le_one x)
  have t2 : t ≤ 2 := by have := Real.neg_one_le_cos x; linarith
  set r := m * (1 + m) with hr
  have r0 : 0 ≤ r := by positivity
  have hsq := De_sq m x
  rw [← ht, ← hr] at hsq
  set D := ‖1 - (m:ℂ) * (Complex.exp (Complex.I * x) - 1)‖ with hD
  have hD1 : 1 ≤ D := De_ge m x hm
  -- exp(2 r t/5) ≤ 1 + 2 r t = D^2
  have hy : 2 * r * t ≤ 4 := by nlinarith
  have hy0 : 0 ≤ 2 * r * t := by positivity
  have hexp : Real.exp (2 * (r * t / 5)) ≤ 1 + 2 * r * t := by
    have hl : 2 * (r * t / 5) ≤ Real.log (1 + 2 * r * t) := by
      have := Real.one_sub_inv_le_log_of_pos (show 0 < 1 + 2 * r * t by linarith)
      refine le_trans ?_ this
      rw [le_sub_iff_add_le, inv_eq_one_div, ← le_sub_iff_add_le', div_le_iff₀ (by linarith)]
      nlinarith
    calc Real.exp (2 * (r * t / 5)) ≤ Real.exp (Real.log (1 + 2 * r * t)) := Real.exp_le_exp.2 hl
      _ = _ := Real.exp_log (by linarith)
  have hE : Real.exp (r * t / 5) ≤ D := by
    refine le_of_sq_le_sq ?_ (by linarith)
    rw [hsq, ← Real.exp_nat_mul]; push_cast; linarith
  unfold Ge
  rw [norm_inv, ← hD, Real.exp_neg]
  refine inv_anti₀ (Real.exp_pos _) (le_trans (Real.exp_le_exp.2 ?_) hE)
  have := mul_le_mul_of_nonneg_right hv t0
  linarith

lemma taylor2 (z : ℝ) (hz : |z| ≤ 1) : ‖Complex.exp (Complex.I * z) - (1 + Complex.I * z + (Complex.I * z) ^ 2 / 2)‖ ≤ |z| ^ 3 := by
  have hn : ‖Complex.I * (z:ℂ)‖ = |z| := by rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have := Complex.exp_bound (x := Complex.I * z) (by rw [hn]; exact hz) (n := 3) (by norm_num)
  rw [hn] at this
  norm_num [Finset.sum_range_succ, Nat.factorial] at this
  have h3 : 0 ≤ |z| ^ 3 := by positivity
  refine this.trans ?_
  nlinarith

lemma Ge_factor (m : ℝ) (hm : 0 ≤ m) (x : ℝ) :
    ‖Ge m x * Complex.exp (-(Complex.I * (m * x : ℝ))) - ((Real.exp (-(m * (1 + m) * x ^ 2 / 2)) : ℝ) : ℂ)‖ ≤ 40 * (m * (1 + m) ^ 2 * |x| ^ 3) := by
  set y := m * (1 + m) * x ^ 2 / 2 with hy
  have hy0 : 0 ≤ y := by positivity
  set D := 1 - (m:ℂ) * (Complex.exp (Complex.I * x) - 1) with hD
  have hD1 : 1 ≤ ‖D‖ := De_ge m x hm
  have hD0 : D ≠ 0 := fun h => by rw [h, norm_zero] at hD1; linarith
  set e := Complex.exp (-(Complex.I * (m * x : ℝ))) with he
  have he' : e = Complex.exp (Complex.I * ((-(m * x) : ℝ) : ℂ)) := by rw [he]; congr 1; push_cast; ring
  set w := (1 + m) * |x| with hw
  have hx0 := abs_nonneg x
  have hmx : m * |x| ≤ w := by rw [hw]; nlinarith
  have hxw : |x| ≤ w := by rw [hw]; nlinarith
  set B := m * (1 + m) ^ 2 * |x| ^ 3 with hB
  have hB0 : 0 ≤ B := by positivity
  have hGe : Ge m x = D⁻¹ := rfl
  rw [hGe]
  by_cases hs : w ≤ 1/4
  · have hx1 : |x| ≤ 1 := by linarith
    have ht1 := taylor2 x hx1
    have ht2 := taylor2 (-(m * x)) (by rw [abs_neg, abs_mul, abs_of_nonneg hm]; linarith)
    rw [← he', abs_neg, abs_mul, abs_of_nonneg hm] at ht2
    have hR1 : |1 - y - Real.exp (-y)| ≤ B := by
      have hy1 : y ≤ 1 := by
        rw [hy, ← sq_abs x]
        have : m * |x| * ((1 + m) * |x|) ≤ (1/4) * (1/4) := mul_le_mul (by linarith) hs (by positivity) (by norm_num)
        nlinarith
      have := Real.abs_exp_sub_one_sub_id_le (x := -y) (by rw [abs_neg, abs_of_nonneg hy0]; exact hy1)
      rw [abs_sub_comm, show Real.exp (-y) - (1 - y) = Real.exp (-y) - 1 - -y by ring]
      refine this.trans ?_
      rw [neg_sq, hy, ← sq_abs x, hB]
      have : (m * (1 + m) * |x| ^ 2 / 2) ^ 2 = m * (1 + m) ^ 2 * |x| ^ 3 * (m * |x| / 4) := by ring
      rw [this]
      exact mul_le_of_le_one_right hB0 (by linarith)
    -- e - (1-y) D
    have hnum : ‖e - ((1 - y : ℝ) : ℂ) * D‖ ≤ 4 * B := by
      set R1 := e - (1 + Complex.I * ((-(m * x) : ℝ) : ℂ) + (Complex.I * ((-(m * x) : ℝ) : ℂ)) ^ 2 / 2) with hR1d
      set R2 := Complex.exp (Complex.I * x) - (1 + Complex.I * x + (Complex.I * x) ^ 2 / 2) with hR2d
      have hid : e - ((1 - y : ℝ) : ℂ) * D = R1 + ((1 - y : ℝ) : ℂ) * ((m:ℂ) * R2) + ((y * m * x : ℝ) : ℂ) * (-Complex.I) + ((y * m * x ^ 2 / 2 : ℝ) : ℂ) := by
        rw [hR1d, hR2d, hD, hy]
        push_cast
        linear_combination (norm := ring_nf) 0
        rw [Complex.I_sq]; ring
      rw [hid]
      have n1 : ‖R1‖ ≤ (m * |x|) ^ 3 := ht2
      have n2 : ‖((1 - y : ℝ) : ℂ) * ((m:ℂ) * R2)‖ ≤ m * |x| ^ 3 := by
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hm, Real.norm_eq_abs]
        have hy2 : |1 - y| ≤ 1 := by
          have hy1 : y ≤ 1 := by
            rw [hy, ← sq_abs x]
            have : m * |x| * ((1 + m) * |x|) ≤ (1/4) * (1/4) := mul_le_mul (by linarith) hs (by positivity) (by norm_num)
            nlinarith
          rw [abs_le]; constructor <;> linarith
        calc |1 - y| * (m * ‖R2‖) ≤ 1 * (m * |x| ^ 3) := mul_le_mul hy2 (mul_le_mul_of_nonneg_left ht1 hm) (by positivity) zero_le_one
          _ = _ := one_mul _
      have n3 : ‖((y * m * x : ℝ) : ℂ) * (-Complex.I)‖ ≤ B := by
        rw [norm_mul, norm_neg, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hy0, abs_of_nonneg hm, hy, hB, ← sq_abs x]
        have : m * (1 + m) * |x| ^ 2 / 2 * m * |x| = (m * (1 + m) * |x| ^ 3) * (m / 2) := by ring
        have h2 : m * (1 + m) ^ 2 * |x| ^ 3 = (m * (1 + m) * |x| ^ 3) * (1 + m) := by ring
        rw [this, h2]
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have n4 : ‖((y * m * x ^ 2 / 2 : ℝ) : ℂ)‖ ≤ B := by
        rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), hy, hB, ← sq_abs x]
        have : m * (1 + m) * |x| ^ 2 / 2 * m * |x| ^ 2 / 2 = (m * (1 + m) * |x| ^ 3) * (m * |x| / 4) := by ring
        have h2 : m * (1 + m) ^ 2 * |x| ^ 3 = (m * (1 + m) * |x| ^ 3) * (1 + m) := by ring
        rw [this, h2]
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have k1 : (m * |x|) ^ 3 + m * |x| ^ 3 ≤ 2 * B := by
        have e1 : (m * |x|) ^ 3 = m * |x| ^ 3 * m ^ 2 := by ring
        have e2 : B = m * |x| ^ 3 * (1 + m) ^ 2 := by rw [hB]; ring
        rw [e1, e2]
        have : 0 ≤ m * |x| ^ 3 := by positivity
        nlinarith
      refine (norm_add_le _ _).trans ?_
      refine (add_le_add ((norm_add₃_le)) le_rfl).trans ?_
      linarith
    have hfin : D⁻¹ * e - ((Real.exp (-y) : ℝ) : ℂ) = D⁻¹ * (e - ((1 - y : ℝ) : ℂ) * D) + ((1 - y - Real.exp (-y) : ℝ) : ℂ) := by
      push_cast; field_simp; ring
    rw [hfin]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs]
    have : ‖D‖⁻¹ * ‖e - ((1 - y : ℝ) : ℂ) * D‖ ≤ 1 * (4 * B) := mul_le_mul (inv_le_one_of_one_le₀ hD1) hnum (norm_nonneg _) zero_le_one
    linarith
  · have hs' := not_le.1 hs
    have t1 := Real.norm_exp_I_mul_ofReal_sub_one_le (x := x)
    have t2 := Real.norm_exp_I_mul_ofReal_sub_one_le (x := -(m * x))
    rw [← he', Real.norm_eq_abs, abs_neg, abs_mul, abs_of_nonneg hm] at t2
    rw [Real.norm_eq_abs] at t1
    have hfin : D⁻¹ * e - ((Real.exp (-y) : ℝ) : ℂ) = D⁻¹ * ((e - 1) + (m:ℂ) * (Complex.exp (Complex.I * x) - 1)) + ((1 - Real.exp (-y) : ℝ) : ℂ) := by
      have : (e - 1) + (m:ℂ) * (Complex.exp (Complex.I * x) - 1) = e - D := by rw [hD]; ring
      rw [this]; push_cast; field_simp; ring
    rw [hfin]
    refine (norm_add_le _ _).trans ?_
    have hn : ‖(e - 1) + (m:ℂ) * (Complex.exp (Complex.I * x) - 1)‖ ≤ 2 * (m * |x|) := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hm]
      have := mul_le_mul_of_nonneg_left t1 hm
      linarith
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs]
    have a1 := Real.add_one_le_exp (-y)
    have a2 : Real.exp (-y) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    rw [abs_of_nonneg (by linarith : 0 ≤ 1 - Real.exp (-y))]
    have b1 : ‖D‖⁻¹ * ‖(e - 1) + (m:ℂ) * (Complex.exp (Complex.I * x) - 1)‖ ≤ 1 * (2 * (m * |x|)) :=
      mul_le_mul (inv_le_one_of_one_le₀ hD1) hn (norm_nonneg _) zero_le_one
    have w1 : 1 ≤ 4 * w := by linarith
    have w2 : 1 ≤ (4 * w) ^ 2 := one_le_pow₀ w1
    have c1 : m * |x| ≤ 16 * B := by
      have : 16 * B = m * |x| * (4 * w) ^ 2 := by rw [hB, hw]; ring
      rw [this]; exact le_mul_of_one_le_right (by positivity) w2
    have c2 : y ≤ 2 * B := by
      have e1 : 2 * B = y * (4 * w) := by rw [hB, hy, hw, ← sq_abs x]; ring
      rw [e1]; exact le_mul_of_one_le_right hy0 w1
    linarith

end QDist

namespace QDist
open Finset Filter MeasureTheory
open scoped Topology Real

/-! ### parameters -/

/-- `s = π/√(6n)` -/
noncomputable def ss (n : ℕ) : ℝ := Real.sqrt (2 * κ / n)
noncomputable def mk (n i : ℕ) : ℝ := bm (ss n * (i + 1))
noncomputable def rk (n i : ℕ) : ℝ := br (ss n * (i + 1))
noncomputable def τ (n : ℕ) : ℝ := Real.sqrt (ss n ^ 3 / (4 * κ))
noncomputable def mu (n : ℕ) : ℝ := ∑ i ∈ range n, ((i:ℝ) + 1) * mk n i
noncomputable def V (n : ℕ) : ℝ := ∑ i ∈ range n, ((i:ℝ) + 1) ^ 2 * rk n i
noncomputable def T3 (n : ℕ) : ℝ := ∑ i ∈ range n, ((i:ℝ) + 1) ^ 3 * (mk n i * (1 + mk n i) ^ 2)
noncomputable def Uu (n : ℕ) : ℝ := ss n * n

lemma κ_bd : 82/100 ≤ κ ∧ κ ≤ 83/100 := by
  have h1 := Real.pi_gt_d2
  have h2 := Real.pi_lt_d2
  unfold κ
  constructor <;> nlinarith

section good
variable {n : ℕ} (hn : 1000 ≤ n)
include hn

lemma n_pos : (1000:ℝ) ≤ n := by exact_mod_cast hn
lemma s_sq : ss n ^ 2 = 2 * κ / n := Real.sq_sqrt (by have := κ_pos; have := n_pos hn; positivity)
lemma s_pos : 0 < ss n := Real.sqrt_pos.2 (by have := κ_pos; have := n_pos hn; positivity)
lemma s_sq_n : ss n ^ 2 * n = 2 * κ := by rw [s_sq hn]; have := n_pos hn; field_simp
lemma s_le : ss n ≤ 1 / 20 := by
  have h := s_sq_n hn
  have h0 := n_pos hn
  have hk := κ_bd
  refine le_of_sq_le_sq ?_ (by norm_num)
  by_contra hc
  have := not_le.1 hc
  nlinarith
lemma inv_n_le : 1 / (n:ℝ) ≤ ss n ^ 2 := by
  have h0 := n_pos hn
  rw [div_le_iff₀ (by linarith)]
  have := s_sq_n hn
  have := κ_bd
  linarith

lemma U_sq : Uu n ^ 2 = 2 * κ * n := by
  unfold Uu
  rw [mul_pow, ← s_sq_n hn]; ring
lemma U_pos : 8 ≤ Uu n := by
  have h := U_sq hn
  have h0 := n_pos hn
  have hk := κ_bd
  have hs := s_pos hn
  have : 0 ≤ Uu n := by unfold Uu; positivity
  nlinarith

lemma U_exp : Uu n ^ 2 * Real.exp (-Uu n) ≤ 15 / n := by
  have h0 := n_pos hn
  have hU := U_pos hn
  have hk := κ_bd
  have h1 := Real.pow_div_factorial_le_exp (Uu n) (by linarith) 4
  have h2 : Real.exp (-Uu n) * Real.exp (Uu n) = 1 := by rw [← Real.exp_add]; simp
  norm_num [Nat.factorial] at h1
  have hE := Real.exp_pos (-Uu n)
  rw [le_div_iff₀ (by linarith)]
  have h3 : Uu n ^ 4 * Real.exp (-Uu n) ≤ 24 := by nlinarith
  have h4 := U_sq hn
  have h5 : Uu n ^ 4 * Real.exp (-Uu n) = Uu n ^ 2 * Real.exp (-Uu n) * (2 * κ * n) := by rw [← h4]; ring
  rw [h5] at h3
  have h6 : 0 ≤ Uu n ^ 2 * Real.exp (-Uu n) * n := by positivity
  nlinarith

/-- `∫ h1` up to `U` -/
lemma Ih_bd : |Ih (Uu n) - 2 * κ| ≤ 200 * ss n ^ 2 := by
  have h0 := n_pos hn
  have hU := U_pos hn
  have hE := Real.exp_pos (-Uu n)
  have hq1 := U_exp hn
  have h2 := inv_n_le hn
  have h3 : (15:ℝ) / n = 15 * (1 / n) := by ring
  have h4 : Uu n ^ 2 * Real.exp (-Uu n) ≤ 15 * ss n ^ 2 := by linarith
  have h5 : Real.exp (-Uu n) ≤ Uu n ^ 2 * Real.exp (-Uu n) := le_mul_of_one_le_left hE.le (one_le_pow₀ (by linarith))
  have h6 : Uu n * Real.exp (-Uu n) ≤ Uu n ^ 2 * Real.exp (-Uu n) := mul_le_mul_of_nonneg_right (by nlinarith) hE.le
  have hD : Dd 0 (Uu n) = ∫ v in (0:ℝ)..(Uu n), g v := by unfold Dd; simp
  have ht := g_tail (Uu n)
  have ht2 := ht.2 (by linarith)
  have hg1 : Uu n * g (Uu n) ≤ 15 * ss n ^ 2 := (mul_le_mul_of_nonneg_left (g_le _) (by linarith)).trans (h6.trans h4)
  have hg0 : 0 ≤ Uu n * g (Uu n) := mul_nonneg (by linarith) (g_nonneg _)
  rw [Ih_eq _ (by linarith), hD]
  have hi : |∫ u in (Uu n)..(2 * Uu n), h1 u| ≤ 30 * ss n ^ 2 := by
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 2 * (Uu n * Real.exp (-Uu n))) fun u hu => ?_).trans ?_
    · rw [Set.uIoc_of_le (by linarith)] at hu
      rw [Real.norm_of_nonneg (h1_pos u).le]
      refine le_trans (h1_anti (show (0:ℝ) ≤ Uu n by linarith) (show (0:ℝ) ≤ u by linarith [hu.1]) hu.1.le) ?_
      exact h1_decay _ (by linarith)
    · rw [abs_of_pos (by linarith)]
      have : 2 * (Uu n * Real.exp (-Uu n)) * (2 * Uu n - Uu n) = 2 * (Uu n ^ 2 * Real.exp (-Uu n)) := by ring
      rw [this]; linarith
  have hi' := abs_le.1 hi
  rw [abs_le]
  constructor <;> linarith [ht.1]

lemma Uh1 : 0 ≤ Uu n * h1 (Uu n) ∧ Uu n * h1 (Uu n) ≤ 30 * ss n ^ 2 := by
  have hU := U_pos hn
  refine ⟨mul_nonneg (by linarith) (h1_pos _).le, ?_⟩
  have h1' := h1_decay (Uu n) (by linarith)
  have h2 := U_exp hn
  have h3 := inv_n_le hn
  have : (15:ℝ) / n = 15 * (1 / n) := by ring
  calc Uu n * h1 (Uu n) ≤ Uu n * (2 * (Uu n * Real.exp (-Uu n))) := mul_le_mul_of_nonneg_left h1' (by linarith)
    _ = 2 * (Uu n ^ 2 * Real.exp (-Uu n)) := by ring
    _ ≤ _ := by linarith

omit hn in
lemma anti_beta (h : ℝ → ℝ) (ha : AntitoneOn h (Set.Ici 0)) (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) : |h y - h x| ≤ -h y - -h x := by
  have := ha (show x ∈ Set.Ici 0 from hx) (show y ∈ Set.Ici 0 from hx.trans hxy) hxy
  rw [abs_of_nonpos (by linarith)]; linarith

lemma mu_bd : |mu n - n| ≤ 12 / ss n := by
  have hs := s_pos hn
  have hsl := s_le hn
  have h := riemann h1 (fun u => -h1 u) h1_cont (anti_beta h1 h1_anti) (ss n) hs n
  have hU : ss n * n = Uu n := rfl
  beta_reduce at h
  rw [hU] at h
  have hI := Ih_bd hn
  have e1 : ∑ i ∈ range n, ss n * h1 (ss n * (i + 1)) = ss n ^ 2 * mu n := by
    unfold mu mk
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [h1_bm _ (by positivity)]; ring
  have e2 : (∫ u in (0:ℝ)..(Uu n), h1 u) = Ih (Uu n) := rfl
  rw [e1, e2, h1_zero] at h
  have hb : ss n * (-h1 (Uu n) - -1) ≤ ss n * 1 := mul_le_mul_of_nonneg_left (by linarith [h1_pos (Uu n)]) hs.le
  have h5 := s_sq_n hn
  have hss : 200 * ss n ^ 2 ≤ 10 * ss n := by nlinarith only [hs, hsl]
  have key : |ss n * (ss n * (mu n - n))| ≤ ss n * 12 := by
    have e : ss n * (ss n * (mu n - n)) = ss n ^ 2 * mu n - 2 * κ := by rw [← h5]; ring
    rw [e]
    have a1 := abs_le.1 h
    have a2 := abs_le.1 hI
    rw [abs_le]
    constructor <;> linarith only [a1.1, a1.2, a2.1, a2.2, hb, hss, hs]
  rw [abs_mul, abs_of_pos hs] at key
  have key2 := le_of_mul_le_mul_left key hs
  rw [abs_mul, abs_of_pos hs] at key2
  rw [le_div_iff₀ hs]; linarith

lemma V_bd : |ss n ^ 3 * V n / (4 * κ) - 1| ≤ 10 * ss n := by
  have hs := s_pos hn
  have hsl := s_le hn
  have hk := κ_bd
  have hκ := κ_pos
  have h := riemann h2 (fun u => -h2 u) h2_cont (anti_beta h2 h2_anti) (ss n) hs n
  have hU : ss n * n = Uu n := rfl
  beta_reduce at h
  rw [hU] at h
  have hI := Ih_bd hn
  have hUh := Uh1 hn
  have hU8 := U_pos hn
  have e1 : ∑ i ∈ range n, ss n * h2 (ss n * (i + 1)) = ss n ^ 3 * V n := by
    unfold V rk
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [h2_br _ (by positivity)]; ring
  have h20 : h2 0 = 1 := by unfold h2; rw [h1_zero]; simp
  rw [e1, Ih2 _ (by linarith), h20] at h
  have hb : ss n * (-h2 (Uu n) - -1) ≤ ss n * 1 := mul_le_mul_of_nonneg_left (by linarith [h2_pos (Uu n)]) hs.le
  have hss : 430 * ss n ^ 2 ≤ 22 * ss n := by nlinarith only [hs, hsl]
  have key : |ss n ^ 3 * V n - 4 * κ| ≤ 23 * ss n := by
    have a1 := abs_le.1 h
    have a2 := abs_le.1 hI
    rw [abs_le]
    constructor <;> linarith only [a1.1, a1.2, a2.1, a2.2, hb, hss, hs, hUh.1, hUh.2]
  rw [show ss n ^ 3 * V n / (4 * κ) - 1 = (ss n ^ 3 * V n - 4 * κ) / (4 * κ) by rw [sub_div, div_self (by positivity)], abs_div,
    abs_of_pos (by positivity : 0 < 4 * κ), div_le_iff₀ (by positivity)]
  refine key.trans ?_
  have : ss n * (82/100) ≤ ss n * κ := mul_le_mul_of_nonneg_left hk.1 hs.le
  linarith only [this, hs]

omit hn in
lemma t3_le (u : ℝ) (hu : 0 < u) : u ^ 3 * (bm u * (1 + bm u) ^ 2) ≤ 400 * Real.exp (-u / 4) := by
  have hb := bm_pos u hu
  have h0 := em_pos u hu
  have e : u ^ 3 * (bm u * (1 + bm u) ^ 2) = h2 u * (u + h1 u) := by
    rw [h2_br u hu, h1_bm u hu]; unfold br bm; field_simp
  rw [e]
  have hE := Real.exp_pos (-u/4)
  have a1 := h1_le u hu.le
  have a2 := h2_le u hu.le
  have a3 := h2_pos u
  by_cases hc : u ≤ 1
  · have : Real.exp (-u/4) ≥ 1 - 1/4 := by have := Real.add_one_le_exp (-u/4); linarith
    have : h2 u * (u + h1 u) ≤ 1 * 2 := mul_le_mul a2 (by linarith) (by linarith [h1_pos u]) zero_le_one
    linarith
  · have hc' := not_le.1 hc
    have d1 := h1_decay u hc'.le
    have hh2 : h2 u ≤ 4 * u ^ 2 * Real.exp (-u) := by
      unfold h2
      have h3 : Real.exp (-u) * Real.exp u = 1 := by rw [← Real.exp_add]; simp
      have hp := h1_pos u
      calc h1 u ^ 2 * Real.exp u ≤ (2 * (u * Real.exp (-u))) ^ 2 * Real.exp u :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le d1 2) (Real.exp_pos u).le
        _ = 4 * u ^ 2 * Real.exp (-u) * (Real.exp (-u) * Real.exp u) := by ring
        _ = _ := by rw [h3, mul_one]
    have hp3 := Real.pow_div_factorial_le_exp (u/2) (by positivity) 3
    norm_num [Nat.factorial] at hp3
    have hE2 : Real.exp (-u) * Real.exp (u/2) ≤ Real.exp (-u/4) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
    have hu3 : u ^ 3 ≤ 48 * Real.exp (u/2) := by rw [div_pow] at hp3; linarith
    calc h2 u * (u + h1 u) ≤ (4 * u ^ 2 * Real.exp (-u)) * (2 * u) := mul_le_mul hh2 (by linarith) (by linarith [h1_pos u]) (by positivity)
      _ = 8 * u ^ 3 * Real.exp (-u) := by ring
      _ ≤ 8 * (48 * Real.exp (u/2)) * Real.exp (-u) := by
          have := Real.exp_pos (-u)
          gcongr
      _ = 384 * (Real.exp (-u) * Real.exp (u/2)) := by ring
      _ ≤ _ := by nlinarith

lemma T3_bd : ss n ^ 4 * T3 n ≤ 1600 := by
  have hs := s_pos hn
  have h := sum_exp (ss n) hs n
  have e : ss n ^ 4 * T3 n ≤ 400 * (ss n * ∑ i ∈ range n, Real.exp (-(ss n * (i + 1)) / 4)) := by
    unfold T3 mk
    rw [mul_sum, mul_sum, mul_sum]
    refine sum_le_sum fun i _ => ?_
    have := t3_le (ss n * (i + 1)) (by positivity)
    have h2 := mul_le_mul_of_nonneg_left this hs.le
    calc ss n ^ 4 * (((i:ℝ) + 1) ^ 3 * (bm (ss n * (i + 1)) * (1 + bm (ss n * (i + 1))) ^ 2)) =
        ss n * ((ss n * (i + 1)) ^ 3 * (bm (ss n * (i + 1)) * (1 + bm (ss n * (i + 1))) ^ 2)) := by ring
      _ ≤ _ := h2
      _ = _ := by ring
  linarith

lemma mk_pos (i : ℕ) : 0 < mk n i := bm_pos _ (by have := s_pos hn; positivity)
lemma T3_nonneg : 0 ≤ T3 n := sum_nonneg fun i _ => by have := mk_pos hn i; positivity

lemma tau_sq : τ n ^ 2 = ss n ^ 3 / (4 * κ) := Real.sq_sqrt (div_nonneg (pow_nonneg (s_pos hn).le 3) (by linarith [κ_pos]))
lemma tau_pos : 0 < τ n := Real.sqrt_pos.2 (div_pos (pow_pos (s_pos hn) 3) (by linarith [κ_pos]))

lemma mu_tau : ((mu n - n) * τ n) ^ 2 ≤ 100 * ss n := by
  have hs := s_pos hn
  have hk := κ_bd
  have hκ := κ_pos
  have h2 : (mu n - n) ^ 2 ≤ (12 / ss n) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (mu_bd hn) 2
  rw [mul_pow, tau_sq hn]
  calc (mu n - n) ^ 2 * (ss n ^ 3 / (4 * κ)) ≤ (12 / ss n) ^ 2 * (ss n ^ 3 / (4 * κ)) := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = 36 * ss n / κ := by field_simp; norm_num
    _ ≤ 100 * ss n := by rw [div_le_iff₀ hκ]; nlinarith

lemma T3_tau : (T3 n * τ n ^ 3) ^ 2 ≤ 10 ^ 8 * ss n := by
  have hs := s_pos hn
  have hk := κ_bd
  have hκ := κ_pos
  have h1 : T3 n ≤ 1600 / ss n ^ 4 := by
    rw [le_div_iff₀ (by positivity)]; linarith [T3_bd hn]
  have h2 : T3 n ^ 2 ≤ (1600 / ss n ^ 4) ^ 2 := pow_le_pow_left₀ (T3_nonneg hn) h1 2
  have hκ3 : (1:ℝ)/2 ≤ κ ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 82/100) hk.1 3
    norm_num at this ⊢; linarith
  calc (T3 n * τ n ^ 3) ^ 2 = T3 n ^ 2 * (τ n ^ 2) ^ 3 := by ring
    _ ≤ (1600 / ss n ^ 4) ^ 2 * (ss n ^ 3 / (4 * κ)) ^ 3 := by rw [tau_sq hn]; exact mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = 40000 * ss n / κ ^ 3 := by field_simp; norm_num
    _ ≤ 10 ^ 8 * ss n := by rw [div_le_iff₀ (by positivity)]; nlinarith

end good

lemma s_tendsto : Tendsto ss atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => 2 * κ * (1 / (n:ℝ))) atTop (𝓝 (2 * κ * 0)) := tendsto_one_div_atTop_nhds_zero_nat.const_mul _
  have := (Real.continuous_sqrt.tendsto _).comp h
  rw [mul_zero, Real.sqrt_zero] at this
  refine this.congr fun n => ?_
  simp only [Function.comp]
  unfold ss
  congr 1
  ring

lemma of_sq_le (f : ℕ → ℝ) (C : ℝ) (h : ∀ᶠ n in atTop, f n ^ 2 ≤ C * ss n) : Tendsto f atTop (𝓝 0) := by
  have h1 : Tendsto (fun n => Real.sqrt (C * ss n)) atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto _).comp (s_tendsto.const_mul C)
    rw [mul_zero, Real.sqrt_zero] at this
    exact this
  refine squeeze_zero_norm' ?_ h1
  filter_upwards [h] with n hn
  exact Real.abs_le_sqrt hn

lemma good_ev : ∀ᶠ n : ℕ in atTop, 1000 ≤ n := eventually_ge_atTop 1000

lemma Vtau_lim : Tendsto (fun n => V n * τ n ^ 2) atTop (𝓝 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h := s_tendsto.const_mul 10
  rw [mul_zero] at h
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h
  filter_upwards [good_ev] with n hn
  rw [tau_sq hn, Real.norm_eq_abs, show V n * (ss n ^ 3 / (4 * κ)) = ss n ^ 3 * V n / (4 * κ) by ring]
  exact V_bd hn

/-! ### the characteristic function -/

noncomputable def Φ (n : ℕ) (θ : ℝ) : ℂ := ∏ i ∈ range n, Ge (mk n i) (((i:ℝ) + 1) * θ)
noncomputable def Ψ (n : ℕ) (t : ℝ) : ℂ := Φ n (τ n * t) * Complex.exp (-(Complex.I * (n * (τ n * t) : ℝ)))

lemma Ge_cont (m : ℝ) (hm : 0 ≤ m) : Continuous (Ge m) := by
  unfold Ge
  refine Continuous.inv₀ (by fun_prop) fun x h => ?_
  have := De_ge m x hm
  rw [h, norm_zero] at this; linarith

lemma mk_nonneg (n i : ℕ) : 0 ≤ mk n i := by
  unfold mk bm
  refine one_div_nonneg.2 (sub_nonneg.2 (Real.one_le_exp ?_))
  have : 0 ≤ ss n := Real.sqrt_nonneg _
  positivity

lemma Φ_cont (n : ℕ) : Continuous (Φ n) := by
  unfold Φ
  exact continuous_finsetProd _ fun i _ => (Ge_cont _ (mk_nonneg n i)).comp (by fun_prop)
lemma Ψ_cont (n : ℕ) : Continuous (Ψ n) := by unfold Ψ; have := Φ_cont n; fun_prop

lemma clt (t : ℝ) : Tendsto (fun n => Ψ n t) atTop (𝓝 ((Real.exp (-(t ^ 2 / 2)) : ℝ) : ℂ)) := by
  set A : ℕ → ℂ := fun n => ∏ i ∈ range n, (Ge (mk n i) (((i:ℝ) + 1) * (τ n * t)) *
      Complex.exp (-(Complex.I * (mk n i * (((i:ℝ) + 1) * (τ n * t)) : ℝ)))) with hA
  set Bb : ℕ → ℂ := fun n => ∏ i ∈ range n, ((Real.exp (-(mk n i * (1 + mk n i) * (((i:ℝ) + 1) * (τ n * t)) ^ 2 / 2)) : ℝ) : ℂ) with hB
  have hBe : ∀ n, Bb n = ((Real.exp (-(V n * τ n ^ 2 * (t ^ 2 / 2))) : ℝ) : ℂ) := by
    intro n
    simp only [hB]
    rw [← Complex.ofReal_prod, ← Real.exp_sum, sum_neg_distrib]
    congr 3
    unfold V
    rw [sum_mul, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    unfold rk br mk; ring
  have hBl : Tendsto Bb atTop (𝓝 ((Real.exp (-(t ^ 2 / 2)) : ℝ) : ℂ)) := by
    have := ((Vtau_lim.mul_const (t ^ 2 / 2)).neg.rexp)
    rw [one_mul] at this
    exact ((Complex.continuous_ofReal.tendsto _).comp this).congr fun n => (hBe n).symm
  have hAB : Tendsto (fun n => A n - Bb n) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n => T3 n * τ n ^ 3) atTop (𝓝 0) :=
      of_sq_le _ (10 ^ 8) (good_ev.mono fun n hn => T3_tau hn)
    have h := h0.const_mul (40 * |t| ^ 3)
    rw [mul_zero] at h
    refine squeeze_zero_norm' ?_ h
    filter_upwards [good_ev] with n hn
    have hτ := tau_pos hn
    refine (prod_diff n _ _ (fun i => ?_) (fun i => ?_)).trans ?_
    · rw [norm_mul]
      have e1 : ‖Complex.exp (-(Complex.I * (mk n i * (((i:ℝ) + 1) * (τ n * t)) : ℝ)))‖ = 1 := by
        rw [← mul_neg, ← Complex.ofReal_neg, Complex.norm_exp_I_mul_ofReal]
      rw [e1, mul_one]
      exact Ge_le _ _ (mk_nonneg n i)
    · rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      have hm := mk_nonneg n i
      have : 0 ≤ mk n i * (1 + mk n i) * (((i:ℝ) + 1) * (τ n * t)) ^ 2 / 2 := by positivity
      linarith
    · have hterm : ∀ i ∈ range n, ‖Ge (mk n i) (((i:ℝ) + 1) * (τ n * t)) *
          Complex.exp (-(Complex.I * (mk n i * (((i:ℝ) + 1) * (τ n * t)) : ℝ))) -
          ((Real.exp (-(mk n i * (1 + mk n i) * (((i:ℝ) + 1) * (τ n * t)) ^ 2 / 2)) : ℝ) : ℂ)‖ ≤
          40 * |t| ^ 3 * (((i:ℝ) + 1) ^ 3 * (mk n i * (1 + mk n i) ^ 2) * τ n ^ 3) := by
        intro i _
        refine (Ge_factor _ (mk_nonneg n i) _).trans (le_of_eq ?_)
        rw [abs_mul, abs_mul, abs_of_pos hτ, abs_of_pos (by positivity : (0:ℝ) < (i:ℝ) + 1)]
        ring
      refine (sum_le_sum hterm).trans (le_of_eq ?_)
      rw [← mul_sum, ← sum_mul]; rfl
  have hph : Tendsto (fun n => Complex.exp (Complex.I * ((mu n - n) * τ n * t : ℝ))) atTop (𝓝 1) := by
    have h0 : Tendsto (fun n => (mu n - n) * τ n) atTop (𝓝 0) := of_sq_le _ 100 (good_ev.mono fun n hn => mu_tau hn)
    have h := h0.mul_const t
    rw [zero_mul] at h
    have h2 := ((Complex.continuous_ofReal.tendsto _).comp h).const_mul Complex.I
    have := h2.cexp
    simpa using this
  have hmain := (hAB.add hBl).mul hph
  rw [zero_add, mul_one] at hmain
  refine hmain.congr fun n => ?_
  simp only [sub_add_cancel, hA]
  unfold Ψ Φ
  rw [prod_mul_distrib, mul_assoc, ← Complex.exp_sum, ← Complex.exp_add]
  congr 2
  rw [sum_neg_distrib, ← mul_sum, ← Complex.ofReal_sum]
  have : ∑ i ∈ range n, mk n i * (((i:ℝ) + 1) * (τ n * t)) = mu n * (τ n * t) := by
    unfold mu; rw [sum_mul]; exact sum_congr rfl fun i _ => by ring
  rw [this]; push_cast; ring

/-! ### decay -/

lemma r_window (u : ℝ) (h1 : 1 ≤ u) (h2 : u ≤ 2) : 15/100 ≤ bm u * (1 + bm u) ∧ bm u * (1 + bm u) ≤ 1 := by
  have e1 := Real.exp_one_lt_d9
  have e2 := Real.exp_one_gt_d9
  have a1 : Real.exp 1 ≤ Real.exp u := Real.exp_le_exp.2 h1
  have a2 : Real.exp u ≤ Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.2 (by push_cast; linarith)
  have a3 : Real.exp 1 ^ 2 ≤ 7.39 := by nlinarith
  set x := Real.exp u with hx
  have hx0 : 0 < x - 1 := by linarith
  have e : bm u * (1 + bm u) = x / (x - 1) ^ 2 := by unfold bm; rw [← hx]; field_simp; ring
  rw [e]
  constructor
  · rw [le_div_iff₀ (by positivity)]; nlinarith
  · rw [div_le_one (by positivity)]; nlinarith

noncomputable def a0 (n : ℕ) : ℕ := ⌈1 / ss n⌉₊
noncomputable def mm (n : ℕ) : ℕ := ⌊1 / ss n⌋₊

section good2
variable {n : ℕ} (hn : 1000 ≤ n)
include hn

lemma mm_bd : 1 / (2 * ss n) ≤ mm n ∧ (mm n : ℝ) * ss n ≤ 1 ∧ 4 ≤ mm n := by
  have hs := s_pos hn
  have h6 := s_le hn
  have h1 : (mm n : ℝ) ≤ 1 / ss n := Nat.floor_le (by positivity)
  have h2 : 1 / ss n < mm n + 1 := Nat.lt_floor_add_one _
  have h3 : 20 ≤ 1 / ss n := by rw [le_div_iff₀ hs]; linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [show 1 / (2 * ss n) = 1 / ss n / 2 by field_simp]; linarith
  · rwa [le_div_iff₀ hs] at h1
  · exact Nat.le_floor (by push_cast; linarith)

lemma a0_bd : 1 ≤ a0 n * ss n ∧ a0 n * ss n ≤ 1 + ss n ∧ 1 ≤ a0 n := by
  have hs := s_pos hn
  have h1 : 1 / ss n ≤ a0 n := Nat.le_ceil _
  have h2 : (a0 n : ℝ) < 1 / ss n + 1 := Nat.ceil_lt_add_one (by positivity)
  refine ⟨?_, ?_, ?_⟩
  · rwa [div_le_iff₀ hs] at h1
  · have := mul_lt_mul_of_pos_right h2 hs
    rw [add_mul, div_mul_cancel₀ _ hs.ne', one_mul] at this
    exact this.le
  · exact Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by positivity)).ne'

lemma win (j : ℕ) (hj : j < mm n) : a0 n - 1 + j < n ∧ 1 ≤ ss n * (((a0 n - 1 + j : ℕ) : ℝ) + 1) ∧ ss n * (((a0 n - 1 + j : ℕ) : ℝ) + 1) ≤ 2 := by
  have hs := s_pos hn
  obtain ⟨b1, b2, b3⟩ := a0_bd hn
  obtain ⟨m1, m2, m3⟩ := mm_bd hn
  have hj' : (j:ℝ) + 1 ≤ mm n := by exact_mod_cast hj
  have e : (((a0 n - 1 + j : ℕ) : ℝ) + 1) = a0 n + j := by
    rw [Nat.cast_add, Nat.cast_sub b3]; push_cast; ring
  have u1 : 1 ≤ ss n * (((a0 n - 1 + j : ℕ) : ℝ) + 1) := by
    rw [e]; have : 0 ≤ ss n * (j:ℝ) := by positivity
    nlinarith
  have u2 : ss n * (((a0 n - 1 + j : ℕ) : ℝ) + 1) ≤ 2 := by
    rw [e]; nlinarith
  refine ⟨?_, u1, u2⟩
  have hU := U_pos hn
  have : ss n * (((a0 n - 1 + j : ℕ) : ℝ) + 1) ≤ ss n * n := by
    have : ss n * n = Uu n := rfl
    linarith
  have := le_of_mul_le_mul_left this hs
  have h3 : (((a0 n - 1 + j : ℕ) : ℝ)) + 1 ≤ n := this
  have : a0 n - 1 + j + 1 ≤ n := by exact_mod_cast h3
  omega

lemma Φ_win (θ : ℝ) : ‖Φ n θ‖ ≤ Real.exp (-(3/100 * ∑ j ∈ range (mm n), (1 - Real.cos ((((a0 n - 1 + j : ℕ) : ℝ) + 1) * θ)))) := by
  set W := (range (mm n)).map ⟨fun j => a0 n - 1 + j, fun a b h => by simpa using h⟩ with hW
  have hsub : W ⊆ range n := by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := mem_map.1 hi
    exact mem_range.2 (win hn j (mem_range.1 hj)).1
  unfold Φ
  rw [norm_prod, ← prod_sdiff hsub]
  have h1 : ∏ i ∈ range n \ W, ‖Ge (mk n i) (((i:ℝ) + 1) * θ)‖ ≤ 1 := prod_le_one (fun _ _ => norm_nonneg _) fun i _ => Ge_le _ _ (mk_nonneg n i)
  have h2 : ∏ i ∈ W, ‖Ge (mk n i) (((i:ℝ) + 1) * θ)‖ ≤ Real.exp (-(3/100 * ∑ j ∈ range (mm n), (1 - Real.cos ((((a0 n - 1 + j : ℕ) : ℝ) + 1) * θ)))) := by
    rw [hW, prod_map, mul_sum, ← sum_neg_distrib, Real.exp_sum]
    refine prod_le_prod (fun _ _ => norm_nonneg _) fun j hj => ?_
    obtain ⟨_, u1, u2⟩ := win hn j (mem_range.1 hj)
    obtain ⟨v1, v2⟩ := r_window _ u1 u2
    refine (Ge_decay (mk n (a0 n - 1 + j)) _ (15/100) (mk_nonneg n _) v1 v2).trans (le_of_eq ?_)
    show Real.exp (-(15/100/5 * (1 - Real.cos ((((a0 n - 1 + j : ℕ) : ℝ) + 1) * θ)))) = Real.exp (-(3/100 * (1 - Real.cos ((((a0 n - 1 + j : ℕ) : ℝ) + 1) * θ))))
    congr 2; norm_num
  calc _ ≤ 1 * Real.exp (-(3/100 * ∑ j ∈ range (mm n), (1 - Real.cos ((((a0 n - 1 + j : ℕ) : ℝ) + 1) * θ)))) :=
        mul_le_mul h1 h2 (prod_nonneg fun _ _ => norm_nonneg _) zero_le_one
    _ = _ := one_mul _

omit hn in
lemma one_sub_cos (x : ℝ) (hx : |x| ≤ π) : x ^ 2 / 5 ≤ 1 - Real.cos x := by
  have h := Real.cos_le_one_sub_mul_cos_sq hx
  have hp := Real.pi_pos
  have hp2 := Real.pi_lt_d2
  have : (1:ℝ)/5 ≤ 2 / π ^ 2 := by rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith
  nlinarith [sq_nonneg x]

lemma nearB (θ : ℝ) (hθ : |θ| ≤ ss n) : ‖Φ n θ‖ ≤ Real.exp (-(1/2000 * (θ / τ n) ^ 2)) := by
  have hs := s_pos hn
  have hκ := κ_pos
  have hk := κ_bd
  refine (Φ_win hn θ).trans (Real.exp_le_exp.2 (neg_le_neg ?_))
  obtain ⟨m1, m2, m3⟩ := mm_bd hn
  have hterm : ∀ j ∈ range (mm n), (1 / ss n * θ) ^ 2 / 5 ≤ 1 - Real.cos ((((a0 n - 1 + j : ℕ) : ℝ) + 1) * θ) := by
    intro j hj
    obtain ⟨_, u1, u2⟩ := win hn j (mem_range.1 hj)
    set y := (((a0 n - 1 + j : ℕ) : ℝ) + 1) with hy
    have hy0 : 0 < y := by positivity
    have y1 : 1 / ss n ≤ y := by rw [div_le_iff₀ hs]; linarith
    have hx : |y * θ| ≤ π := by
      rw [abs_mul, abs_of_pos hy0]
      have : y * |θ| ≤ y * ss n := mul_le_mul_of_nonneg_left hθ hy0.le
      linarith [Real.pi_gt_three]
    refine le_trans ?_ (one_sub_cos _ hx)
    have : (1 / ss n) ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ (by positivity) y1 2
    rw [mul_pow, mul_pow]
    have := mul_le_mul_of_nonneg_right this (sq_nonneg θ)
    linarith
  have hsum := sum_le_sum hterm
  rw [sum_const, card_range, nsmul_eq_mul] at hsum
  have e : (θ / τ n) ^ 2 = 4 * κ * θ ^ 2 / ss n ^ 3 := by rw [div_pow, tau_sq hn]; field_simp
  have hmain : 1/2000 * (θ / τ n) ^ 2 ≤ 3/100 * (1 / (2 * ss n) * ((1 / ss n * θ) ^ 2 / 5)) := by
    rw [e]
    have e2 : 3/100 * (1 / (2 * ss n) * ((1 / ss n * θ) ^ 2 / 5)) = 3/1000 * (θ ^ 2 / ss n ^ 3) := by field_simp; ring
    have e3 : 1/2000 * (4 * κ * θ ^ 2 / ss n ^ 3) = 4 * κ/2000 * (θ ^ 2 / ss n ^ 3) := by ring
    rw [e2, e3]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h3 : 1 / (2 * ss n) * ((1 / ss n * θ) ^ 2 / 5) ≤ (mm n : ℝ) * ((1 / ss n * θ) ^ 2 / 5) := mul_le_mul_of_nonneg_right m1 (by positivity)
  linarith

omit hn in
lemma pair (a b : ℝ) : (1 - Real.cos (b - a)) / 2 ≤ (1 - Real.cos a) + (1 - Real.cos b) := by
  rw [Real.cos_sub]
  nlinarith [Real.sin_sq_add_cos_sq a, Real.sin_sq_add_cos_sq b, sq_nonneg (Real.sin a + Real.sin b),
    sq_nonneg (Real.cos a + Real.cos b - 2), sq_nonneg (Real.sin a - Real.sin b), sq_nonneg (Real.cos a - Real.cos b)]

omit hn in
lemma shifted (m h a : ℕ) (hh : h ≤ m) (θ : ℝ) :
    ((m - h : ℕ) : ℝ) * ((1 - Real.cos (h * θ)) / 4) ≤ ∑ j ∈ range m, (1 - Real.cos ((((a + j : ℕ) : ℝ) + 1) * θ)) := by
  set f : ℕ → ℝ := fun j => 1 - Real.cos ((((a + j : ℕ) : ℝ) + 1) * θ) with hf
  have f0 : ∀ j, 0 ≤ f j := fun j => sub_nonneg.2 (Real.cos_le_one _)
  have h1 : ∑ j ∈ range (m - h), f j ≤ ∑ j ∈ range m, f j :=
    sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun i _ _ => f0 i
  have h2 : ∑ j ∈ range (m - h), f (h + j) ≤ ∑ j ∈ range m, f j := by
    have := sum_range_add_sum_Ico f hh
    rw [sum_Ico_eq_sum_range] at this
    have h3 : 0 ≤ ∑ j ∈ range h, f j := sum_nonneg fun i _ => f0 i
    linarith
  have h3 : ∑ j ∈ range (m - h), (1 - Real.cos (h * θ)) / 2 ≤ ∑ j ∈ range (m - h), (f j + f (h + j)) := by
    refine sum_le_sum fun j _ => ?_
    have := pair ((((a + j : ℕ) : ℝ) + 1) * θ) ((((a + (h + j) : ℕ) : ℝ) + 1) * θ)
    rw [show (((a + (h + j) : ℕ) : ℝ) + 1) * θ - (((a + j : ℕ) : ℝ) + 1) * θ = h * θ by push_cast; ring] at this
    exact this
  rw [sum_const, card_range, nsmul_eq_mul, sum_add_distrib] at h3
  show _ ≤ ∑ j ∈ range m, f j
  linarith

omit hn in
lemma cos_mid (x : ℝ) (h1 : 1 ≤ x) (h2 : x ≤ π + 1) : Real.cos x ≤ 3/5 := by
  have hp := Real.pi_gt_three
  by_cases hc : x ≤ π
  · have := Real.cos_le_cos_of_nonneg_of_le_pi (by norm_num) hc h1
    have := Real.cos_one_le
    linarith
  · have hc' := not_le.1 hc
    have : Real.cos x ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
    linarith

lemma farB' (θ : ℝ) (h0 : ss n ≤ θ) (hpi : θ ≤ π) : ‖Φ n θ‖ ≤ Real.exp (-(1 / (100000 * ss n))) := by
  have hs := s_pos hn
  have hθ : 0 < θ := by linarith
  refine (Φ_win hn θ).trans (Real.exp_le_exp.2 (neg_le_neg ?_))
  obtain ⟨m1, m2, m3⟩ := mm_bd hn
  set m := mm n with hm
  have hm4 : (4:ℝ) ≤ m := by exact_mod_cast m3
  have key : (m:ℝ) / 1440 ≤ ∑ j ∈ range m, (1 - Real.cos ((((a0 n - 1 + j : ℕ) : ℝ) + 1) * θ)) := by
    by_cases hc : (m:ℝ) * θ ≤ 2
    · refine le_trans ?_ (shifted m (m/2) (a0 n - 1) (Nat.div_le_self _ _) θ)
      have d1 : 3 * (m/2) ≥ m := by omega
      have d2 : 2 * (m - m/2) ≥ m := by omega
      have d3 : 2 * (m/2) ≤ m := by omega
      have e1 : (m:ℝ)/3 ≤ ((m/2 : ℕ) : ℝ) := by
        have : (m:ℝ) ≤ 3 * ((m/2 : ℕ) : ℝ) := by exact_mod_cast d1
        linarith
      have e2 : (m:ℝ)/2 ≤ ((m - m/2 : ℕ) : ℝ) := by
        have : (m:ℝ) ≤ 2 * ((m - m/2 : ℕ) : ℝ) := by exact_mod_cast d2
        linarith
      have e3 : ((m/2 : ℕ) : ℝ) ≤ m / 2 := by
        have : 2 * ((m/2 : ℕ) : ℝ) ≤ m := by exact_mod_cast d3
        linarith
      have hx : |((m/2 : ℕ) : ℝ) * θ| ≤ π := by
        rw [abs_of_nonneg (by positivity)]
        have : ((m/2 : ℕ) : ℝ) * θ ≤ m / 2 * θ := mul_le_mul_of_nonneg_right e3 hθ.le
        linarith [Real.pi_gt_three]
      have hcos := one_sub_cos _ hx
      have hmt : 1 / 2 ≤ m * θ := by
        calc (1:ℝ) / 2 = 1 / (2 * ss n) * ss n := by field_simp
          _ ≤ m * θ := mul_le_mul m1 h0 hs.le (by positivity)
      have hh : 1 / 6 ≤ ((m/2 : ℕ) : ℝ) * θ := by
        calc (1:ℝ) / 6 ≤ m * θ / 3 := by linarith
          _ = m / 3 * θ := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right e1 hθ.le
      have hsq : ((1:ℝ) / 6) ^ 2 ≤ (((m/2 : ℕ) : ℝ) * θ) ^ 2 := pow_le_pow_left₀ (by norm_num) hh 2
      have : ((1:ℝ) / 6) ^ 2 / 5 / 4 ≤ (1 - Real.cos (((m/2 : ℕ) : ℝ) * θ)) / 4 := by linarith
      calc (m:ℝ) / 1440 = (m:ℝ)/2 * (((1:ℝ) / 6) ^ 2 / 5 / 4) := by ring
        _ ≤ _ := mul_le_mul e2 this (by positivity) (by positivity)
    · have hc' := not_le.1 hc
      set h := ⌈1 / θ⌉₊ with hh
      have b1 : 1 / θ ≤ h := Nat.le_ceil _
      have b2 : (h:ℝ) < 1 / θ + 1 := Nat.ceil_lt_add_one (by positivity)
      have b3 : 1 / θ < m / 2 := by rw [div_lt_iff₀ hθ]; linarith
      have hhm : (h:ℝ) ≤ m := by linarith
      have hhm' : h ≤ m := by exact_mod_cast hhm
      refine le_trans ?_ (shifted m h (a0 n - 1) hhm' θ)
      have c1 : 1 ≤ h * θ := by rwa [div_le_iff₀ hθ] at b1
      have c2 : h * θ ≤ π + 1 := by
        have := mul_lt_mul_of_pos_right b2 hθ
        rw [add_mul, div_mul_cancel₀ _ hθ.ne', one_mul] at this
        linarith
      have c3 := cos_mid _ c1 c2
      rw [Nat.cast_sub hhm']
      have c4 : (m:ℝ)/4 ≤ m - h := by linarith
      have c5 : (1:ℝ)/10 ≤ (1 - Real.cos (h * θ)) / 4 := by linarith
      calc (m:ℝ) / 1440 ≤ (m:ℝ)/4 * (1/10) := by linarith
        _ ≤ _ := mul_le_mul c4 c5 (by norm_num) (by linarith)
  have h3 : 1 / (100000 * ss n) ≤ 3/100 * ((1 / (2 * ss n)) / 1440) := by
    have e : 3/100 * ((1 / (2 * ss n)) / 1440) = 3/288000 * (1 / ss n) := by field_simp; norm_num
    have e' : 1 / (100000 * ss n) = 1/100000 * (1 / ss n) := by field_simp
    rw [e, e']
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  linarith

omit hn in
lemma Ge_conj (m x : ℝ) : Ge m (-x) = (starRingEnd ℂ) (Ge m x) := by
  unfold Ge
  rw [map_inv₀, map_sub, map_one, map_mul, map_sub, map_one, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
  congr 5; push_cast; ring

omit hn in
lemma Φ_neg (n : ℕ) (θ : ℝ) : ‖Φ n (-θ)‖ = ‖Φ n θ‖ := by
  have : Φ n (-θ) = (starRingEnd ℂ) (Φ n θ) := by
    unfold Φ
    rw [map_prod]
    refine prod_congr rfl fun i _ => ?_
    rw [← Ge_conj]; congr 1; ring
  rw [this, Complex.norm_conj]

lemma farB (θ : ℝ) (h0 : ss n ≤ |θ|) (hpi : |θ| ≤ π) : ‖Φ n θ‖ ≤ Real.exp (-(1 / (100000 * ss n))) := by
  rcases le_total 0 θ with h | h
  · rw [abs_of_nonneg h] at h0 hpi; exact farB' hn θ h0 hpi
  · rw [abs_of_nonpos h] at h0 hpi
    rw [← Φ_neg]; exact farB' hn (-θ) h0 hpi

omit hn in
lemma Ψ_norm (n : ℕ) (t : ℝ) : ‖Ψ n t‖ = ‖Φ n (τ n * t)‖ := by
  unfold Ψ
  rw [norm_mul, ← mul_neg, ← Complex.ofReal_neg, Complex.norm_exp_I_mul_ofReal, mul_one]

end good2

end QDist

namespace QDist
open Finset Filter MeasureTheory
open scoped Topology Real

lemma far_small : ∀ᶠ n : ℕ in atTop, (1 + (π / τ n) ^ 2) * Real.exp (-(1 / (100000 * ss n))) ≤ 1 := by
  have h2 : Tendsto ss atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨s_tendsto, good_ev.mono fun n hn => s_pos hn⟩
  have hinv : Tendsto (fun n => 1 / ss n) atTop atTop := (tendsto_inv_nhdsGT_zero.comp h2).congr fun n => by simp [one_div]
  have hx : Tendsto (fun n : ℕ => 1 / ss n / 100000) atTop atTop := hinv.atTop_div_const (by norm_num)
  have h3 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3).comp hx).eventually
    (gt_mem_nhds (show (0:ℝ) < 1 / (50 * 100000 ^ 3) by positivity))
  filter_upwards [good_ev, h3] with n hn a2
  have hs := s_pos hn
  have hsl := s_le hn
  have hκ := κ_bd
  have hκ0 := κ_pos
  simp only [Function.comp] at a2
  have e0 : 1 / ss n / 100000 = 1 / (100000 * ss n) := by field_simp
  rw [e0] at a2
  set E := Real.exp (-(1 / (100000 * ss n))) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have e1 : (1 / (100000 * ss n)) ^ 3 * E = E / ss n ^ 3 / 100000 ^ 3 := by field_simp
  rw [e1, div_lt_div_iff₀ (by positivity) (by positivity)] at a2
  have c5 : 1 + (π / τ n) ^ 2 ≤ 50 / ss n ^ 3 := by
    rw [div_pow, tau_sq hn, div_div_eq_mul_div, le_div_iff₀ (by positivity), add_mul, div_mul_cancel₀ _ (by positivity)]
    have hp : π ^ 2 ≤ 10 := by have := Real.pi_lt_d2; have := Real.pi_pos; nlinarith
    have : ss n ^ 3 ≤ 1 := pow_le_one₀ hs.le (by linarith)
    nlinarith
  calc (1 + (π / τ n) ^ 2) * E ≤ 50 / ss n ^ 3 * E := mul_le_mul_of_nonneg_right c5 hE0.le
    _ = 50 * (E / ss n ^ 3) := by ring
    _ ≤ 1 := by
        have : E / ss n ^ 3 * (50 * 100000 ^ 3) < 1 * 100000 ^ 3 := by linarith
        linarith

/-! ### dominated convergence -/

noncomputable def Kk (n : ℕ) (t : ℝ) : ℂ := Set.indicator (Set.Ioc (-(π / τ n)) (π / τ n)) (Ψ n) t

lemma tau_tendsto : Tendsto (fun n => π / τ n) atTop atTop := by
  have hp := Real.pi_pos
  have h1 : Tendsto τ atTop (𝓝 0) := by
    refine of_sq_le _ 2 ?_
    filter_upwards [good_ev] with n hn
    have hs := s_pos hn
    have h6 := s_le hn
    have hk := κ_bd
    rw [tau_sq hn, div_le_iff₀ (by linarith [κ_pos])]
    have : ss n ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have h2 : Tendsto τ atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨h1, good_ev.mono fun n hn => tau_pos hn⟩
  exact (tendsto_inv_nhdsGT_zero.comp h2).const_mul_atTop hp

lemma Kk_lim (t : ℝ) : Tendsto (fun n => Kk n t) atTop (𝓝 ((Real.exp (-(1/2) * t ^ 2) : ℝ) : ℂ)) := by
  have h := clt t
  rw [show -(t ^ 2 / 2) = -(1/2) * t ^ 2 by ring] at h
  refine h.congr' ?_
  filter_upwards [tau_tendsto.eventually_gt_atTop |t|] with n hn
  unfold Kk
  have a1 := abs_lt.1 hn
  rw [Set.indicator_of_mem]
  exact ⟨a1.1, a1.2.le⟩

lemma Kk_bound : ∀ᶠ n : ℕ in atTop, ∀ t, ‖Kk n t‖ ≤ Real.exp (-(1/2000) * t ^ 2) + (1 + t ^ 2)⁻¹ := by
  filter_upwards [good_ev, far_small] with n hn hf t
  have hτ := tau_pos hn
  have hs := s_pos hn
  unfold Kk
  by_cases ht : t ∈ Set.Ioc (-(π / τ n)) (π / τ n)
  · rw [Set.indicator_of_mem ht, Ψ_norm]
    have ht' : |t| ≤ π / τ n := abs_le.2 ⟨ht.1.le, ht.2⟩
    by_cases hc : |τ n * t| ≤ ss n
    · have h := nearB hn _ hc
      rw [mul_div_cancel_left₀ _ hτ.ne'] at h
      rw [neg_mul]
      have : 0 ≤ (1 + t ^ 2)⁻¹ := by positivity
      linarith
    · have hpi : |τ n * t| ≤ π := by
        rw [abs_mul, abs_of_pos hτ]
        rwa [le_div_iff₀ hτ, mul_comm] at ht'
      have h := farB hn _ (not_le.1 hc).le hpi
      have h2 : Real.exp (-(1 / (100000 * ss n))) ≤ (1 + t ^ 2)⁻¹ := by
        rw [← one_div, le_div_iff₀ (by positivity)]
        have : t ^ 2 ≤ (π / τ n) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ht' 2
        have := Real.exp_pos (-(1 / (100000 * ss n)))
        nlinarith
      have := Real.exp_pos (-(1/2000) * t ^ 2)
      linarith
  · rw [Set.indicator_of_notMem ht, norm_zero]; positivity

lemma Kk_int : Tendsto (fun n => ∫ t, Kk n t) atTop (𝓝 ((Real.sqrt (2 * π) : ℝ) : ℂ)) := by
  have hlim : ∫ t : ℝ, Real.exp (-(1/2) * t ^ 2) = Real.sqrt (2 * π) := by
    rw [integral_gaussian]; congr 1; ring
  rw [← hlim, ← integral_complex_ofReal]
  refine tendsto_integral_filter_of_dominated_convergence (fun t => Real.exp (-(1/2000) * t ^ 2) + (1 + t ^ 2)⁻¹) ?_ ?_ ?_
    (Eventually.of_forall Kk_lim)
  · refine Eventually.of_forall fun n => ?_
    unfold Kk
    exact (Ψ_cont n).aestronglyMeasurable.indicator measurableSet_Ioc
  · exact Kk_bound.mono fun n h => Eventually.of_forall h
  · exact (integrable_exp_neg_mul_sq (by norm_num)).add integrable_inv_one_add_sq

/-! ### the Euler product and eta -/

noncomputable def Pf (N : ℕ) (s : ℝ) : ℝ := ∏ i ∈ range N, (1 - Real.exp (-(s * (i + 1))))
noncomputable def Lf (s : ℝ) : ℝ := ‖∏' n : ℕ, (1 - (Complex.exp (-(s:ℂ))) ^ (n + 1))‖

lemma term_mem (s : ℝ) (hs : 0 < s) (i : ℕ) : 0 < 1 - Real.exp (-(s * (i + 1))) ∧ 1 - Real.exp (-(s * (i + 1))) ≤ 1 := by
  have : Real.exp (-(s * (i + 1))) < 1 := by
    rw [Real.exp_lt_one_iff]
    have : 0 < s * ((i:ℝ) + 1) := by positivity
    linarith
  exact ⟨by linarith, by linarith [Real.exp_pos (-(s * (i + 1)))]⟩

lemma Pf_pos (N : ℕ) (s : ℝ) (hs : 0 < s) : 0 < Pf N s := prod_pos fun i _ => (term_mem s hs i).1

lemma Pf_tendsto (s : ℝ) (hs : 0 < s) : Tendsto (fun N => Pf N s) atTop (𝓝 (Lf s)) := by
  have hq : ‖Complex.exp (-(s:ℂ))‖ < 1 := by
    rw [Complex.norm_exp]; simp [hs]
  have h := (ModularForm.multipliable_one_sub_pow hq).hasProd.tendsto_prod_nat
  have h2 := h.norm
  refine h2.congr fun N => ?_
  unfold Pf
  have : ∏ i ∈ range N, (1 - Complex.exp (-(s:ℂ)) ^ (i + 1)) = ((∏ i ∈ range N, (1 - Real.exp (-(s * (i + 1)))) : ℝ) : ℂ) := by
    push_cast
    refine prod_congr rfl fun i _ => ?_
    rw [← Complex.exp_nat_mul]; congr 2; push_cast; ring
  rw [this, Complex.norm_real, Real.norm_of_nonneg]
  exact (Pf_pos N s hs).le

lemma weier (x : ℕ → ℝ) (h0 : ∀ i, 0 ≤ x i) (h1 : ∀ i, x i ≤ 1) (S : Finset ℕ) : 1 - ∑ i ∈ S, x i ≤ ∏ i ∈ S, (1 - x i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [sum_insert ha, prod_insert ha]
    have hp : ∏ i ∈ S, (1 - x i) ≤ 1 := prod_le_one (fun i _ => sub_nonneg.2 (h1 i)) fun i _ => by linarith [h0 i]
    have hp0 : 0 ≤ ∏ i ∈ S, (1 - x i) := prod_nonneg fun i _ => sub_nonneg.2 (h1 i)
    nlinarith [h0 a, h1 a]

/-- `∑_{i ∈ [n,N)} e^{-s(i+1)} ≤ e^{-sn}/s` -/
lemma tail_sum (s : ℝ) (hs : 0 < s) (n N : ℕ) (h : n ≤ N) : s * ∑ i ∈ Ico n N, Real.exp (-(s * (i + 1))) ≤ Real.exp (-(s * n)) := by
  have hk : ∀ i ∈ Ico n N, s * Real.exp (-(s * (i + 1))) ≤ Real.exp (-(s * (i:ℝ))) - Real.exp (-(s * ((i + 1 : ℕ) : ℝ))) := by
    intro i _
    have e : Real.exp (-(s * i)) = Real.exp (-(s * (i + 1))) * Real.exp s := by rw [← Real.exp_add]; congr 1; ring
    have := Real.add_one_le_exp s
    have hp := Real.exp_pos (-(s * ((i:ℝ) + 1)))
    rw [e]; push_cast; nlinarith
  rw [mul_sum]
  refine (sum_le_sum hk).trans ?_
  have ht : ∀ M, n ≤ M → ∑ i ∈ Ico n M, (Real.exp (-(s * (i:ℝ))) - Real.exp (-(s * ((i + 1 : ℕ) : ℝ)))) = Real.exp (-(s * n)) - Real.exp (-(s * M)) := by
    intro M hM
    induction M, hM using Nat.le_induction with
    | base => simp
    | succ M hM ih => rw [sum_Ico_succ_top hM, ih]; ring
  rw [ht N h]
  linarith [Real.exp_pos (-(s * (N:ℝ)))]

lemma Lf_bounds (s : ℝ) (hs : 0 < s) (n : ℕ) : Pf n s * (1 - Real.exp (-(s * n)) / s) ≤ Lf s ∧ Lf s ≤ Pf n s := by
  have hPn := Pf_pos n s hs
  have hsplit : ∀ N, n ≤ N → Pf N s = Pf n s * ∏ i ∈ Ico n N, (1 - Real.exp (-(s * (i + 1)))) := by
    intro N hN
    unfold Pf; rw [prod_range_mul_prod_Ico _ hN]
  constructor
  · refine ge_of_tendsto (Pf_tendsto s hs) ?_
    filter_upwards [eventually_ge_atTop n] with N hN
    rw [hsplit N hN]
    refine mul_le_mul_of_nonneg_left ?_ hPn.le
    refine le_trans ?_ (weier (fun i => Real.exp (-(s * (i + 1)))) (fun i => (Real.exp_pos _).le) (fun i => by linarith [(term_mem s hs i).1]) (Ico n N))
    have := tail_sum s hs n N hN
    have : ∑ i ∈ Ico n N, Real.exp (-(s * (i + 1))) ≤ Real.exp (-(s * n)) / s := by rw [le_div_iff₀ hs]; linarith
    linarith
  · refine le_of_tendsto (Pf_tendsto s hs) ?_
    filter_upwards [eventually_ge_atTop n] with N hN
    rw [hsplit N hN]
    refine mul_le_of_le_one_right hPn.le (prod_le_one (fun i _ => (term_mem s hs i).1.le) fun i _ => (term_mem s hs i).2)

lemma eta_norm (s : ℝ) (z : ℂ) (hz : z = Complex.I * ((s / (2 * π) : ℝ) : ℂ)) : ‖ModularForm.eta z‖ = Real.exp (-(s / 24)) * Lf s := by
  have hp := Real.pi_pos
  have hpc : (π : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  unfold ModularForm.eta Lf
  rw [norm_mul]
  congr 1
  · unfold Function.Periodic.qParam
    rw [Complex.norm_exp, hz]
    congr 1
    have : 2 * (π:ℂ) * Complex.I * (Complex.I * ((s / (2 * π) : ℝ) : ℂ)) / (24 : ℝ) = ((-(s / 24) : ℝ) : ℂ) := by
      push_cast
      field_simp
      rw [Complex.I_sq]; ring
    rw [show ((24:ℝ):ℂ) = (24:ℂ) by norm_num] at this
    first
      | (rw [this, Complex.ofReal_re])
      | (push_cast at this ⊢; rw [this]; norm_num)
  · congr 1
    refine tprod_congr fun n => ?_
    rw [ModularForm.eta_q_eq_cexp, hz, ← Complex.exp_nat_mul]
    congr 2
    push_cast
    field_simp
    rw [Complex.I_sq]; ring

/-- the functional equation -/
lemma Lf_fe (s : ℝ) (hs : 0 < s) : Real.exp (-(4 * π ^ 2 / s / 24)) * Lf (4 * π ^ 2 / s) = Real.sqrt (s / (2 * π)) * (Real.exp (-(s / 24)) * Lf s) := by
  have hp := Real.pi_pos
  have hpc : (π : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hsc : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  set z : ℂ := Complex.I * ((s / (2 * π) : ℝ) : ℂ) with hz
  have hr : 0 < s / (2 * π) := by positivity
  have him : z ∈ UpperHalfPlane.upperHalfPlaneSet := by
    show 0 < z.im
    have : z.im = s / (2 * π) := by rw [hz, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]; ring
    rw [this]; exact hr
  have h := ModularForm.eta_comp_eq_csqrt_I_inv him
  have hn := congrArg norm h
  have e1 : (ModularForm.eta ∘ (fun x => -1 / x)) z = ModularForm.eta (Complex.I * (((4 * π ^ 2 / s) / (2 * π) : ℝ) : ℂ)) := by
    show ModularForm.eta (-1 / z) = _
    congr 1
    rw [hz]; push_cast
    field_simp
    rw [Complex.I_sq]; ring
  rw [e1, eta_norm (4 * π ^ 2 / s) _ rfl] at hn
  rw [hn]
  have hI : ‖Complex.sqrt Complex.I‖ = 1 := by
    rw [_root_.sqrt_eq_exp Complex.I_ne_zero, Complex.norm_exp]
    rw [Complex.log_I]; simp
  have hzn : ‖z‖ = s / (2 * π) := by
    rw [hz, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
  have hz0 : z ≠ 0 := by rw [← norm_pos_iff, hzn]; exact hr
  have hsq : ‖Complex.sqrt z‖ = Real.sqrt (s / (2 * π)) := by
    rw [_root_.sqrt_eq_exp hz0, Complex.norm_exp, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hr, ← hzn]
    congr 1
    simp [Complex.log_re]
    try ring
  show ‖(Complex.sqrt Complex.I)⁻¹ • (Complex.sqrt z * ModularForm.eta z)‖ = _
  rw [norm_smul, norm_inv, hI, inv_one, one_mul, norm_mul, hsq, eta_norm s z hz]

lemma Lf_one : Tendsto Lf atTop (𝓝 1) := by
  have h1 : Tendsto (fun s : ℝ => 1 - Real.exp (-(s * (0:ℕ))) / s) atTop (𝓝 (1 - 0)) := by
    have : Tendsto (fun s : ℝ => 1 / s) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    refine (this.congr fun s => ?_).const_sub 1
    simp
  rw [sub_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with s hs
    have := (Lf_bounds s hs 0).1
    simpa [Pf] using this
  · filter_upwards [eventually_gt_atTop 0] with s hs
    have := (Lf_bounds s hs 0).2
    simpa [Pf] using this

lemma Lf_pos (s : ℝ) (hs : 0 < s) : 0 < Lf s := by
  -- choose n large
  have hlim : Tendsto (fun n : ℕ => Real.exp (-(s * n)) / s) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => s * (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.const_mul_atTop hs
    have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).div_const s
    rwa [zero_div] at this
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds one_pos)).exists
  have := (Lf_bounds s hs n).1
  have := Pf_pos n s hs
  have : 0 < Pf n s * (1 - Real.exp (-(s * n)) / s) := mul_pos this (by linarith)
  linarith

/-- asymptotics of the partition-type normalisation -/
lemma Z_lim : Tendsto (fun n : ℕ => (Pf n (ss n))⁻¹ * Real.exp (-(ss n * n)) * Real.sqrt (2 * π / ss n)) atTop (𝓝 1) := by
  have hp := Real.pi_pos
  have h2 : Tendsto ss atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨s_tendsto, good_ev.mono fun n hn => s_pos hn⟩
  have hinv : Tendsto (fun n => 4 * π ^ 2 / ss n) atTop atTop := by
    have := (tendsto_inv_nhdsGT_zero.comp h2).const_mul_atTop (show 0 < 4 * π ^ 2 by positivity)
    exact this.congr fun n => by simp [div_eq_mul_inv]
  have l1 := Lf_one.comp hinv
  have l2 : Tendsto (fun n => Real.exp (-(ss n / 24))) atTop (𝓝 1) := by
    have := (s_tendsto.div_const 24).neg.rexp
    simpa using this
  have l3 : Tendsto (fun n => Lf (ss n) / Pf n (ss n)) atTop (𝓝 1) := by
    have hlow : Tendsto (fun n : ℕ => 1 - Real.exp (-(ss n * n)) / ss n) atTop (𝓝 1) := by
      have : Tendsto (fun n : ℕ => Real.exp (-(ss n * n)) / ss n) atTop (𝓝 0) := by
        have hb := s_tendsto.const_mul 15
        rw [mul_zero] at hb
        refine squeeze_zero' ?_ ?_ hb
        · filter_upwards [good_ev] with n hn
          exact div_nonneg (Real.exp_pos _).le (s_pos hn).le
        · filter_upwards [good_ev] with n hn
          have hs := s_pos hn
          have hU := U_pos hn
          have hE := U_exp hn
          have hin := inv_n_le hn
          have h15 : (15:ℝ) / n = 15 * (1 / n) := by ring
          rw [div_le_iff₀ hs]
          have : Real.exp (-(ss n * n)) ≤ Uu n ^ 2 * Real.exp (-Uu n) := le_mul_of_one_le_left (Real.exp_pos _).le (one_le_pow₀ (by linarith))
          nlinarith
      have := this.const_sub 1
      rwa [sub_zero] at this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [good_ev] with n hn
      have hs := s_pos hn
      rw [le_div_iff₀ (Pf_pos n _ hs)]
      have := (Lf_bounds (ss n) hs n).1
      linarith
    · filter_upwards [good_ev] with n hn
      have hs := s_pos hn
      rw [div_le_one (Pf_pos n _ hs)]
      exact (Lf_bounds (ss n) hs n).2
  have h := (l2.mul (l1.inv₀ one_ne_zero)).mul l3
  norm_num at h
  refine h.congr' ?_
  filter_upwards [good_ev] with n hn
  have hs := s_pos hn
  have hP := Pf_pos n _ hs
  have hL := Lf_pos _ hs
  have hL' := Lf_pos (4 * π ^ 2 / ss n) (by positivity)
  have hfe := Lf_fe (ss n) hs
  have hsn : 4 * π ^ 2 / ss n / 24 = ss n * n := by
    have := s_sq_n hn
    rw [div_div, div_eq_iff (by positivity)]
    unfold κ at this; nlinarith
  rw [hsn] at hfe
  have hsq : Real.sqrt (2 * π / ss n) * Real.sqrt (ss n / (2 * π)) = 1 := by
    rw [← Real.sqrt_mul (by positivity)]
    have : 2 * π / ss n * (ss n / (2 * π)) = 1 := by field_simp
    rw [this, Real.sqrt_one]
  have e : Real.exp (-(ss n * n)) * Real.sqrt (2 * π / ss n) = Real.exp (-(ss n / 24)) * Lf (ss n) * (Lf (4 * π ^ 2 / ss n))⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq₀ hL'.ne']
    calc Real.exp (-(ss n * n)) * Real.sqrt (2 * π / ss n) * Lf (4 * π ^ 2 / ss n) =
        Real.sqrt (2 * π / ss n) * (Real.exp (-(ss n * n)) * Lf (4 * π ^ 2 / ss n)) := by ring
      _ = (Real.sqrt (2 * π / ss n) * Real.sqrt (ss n / (2 * π))) * (Real.exp (-(ss n / 24)) * Lf (ss n)) := by rw [hfe]; ring
      _ = _ := by rw [hsq, one_mul]
  rw [show (Pf n (ss n))⁻¹ * Real.exp (-(ss n * n)) * Real.sqrt (2 * π / ss n) = (Pf n (ss n))⁻¹ * (Real.exp (-(ss n * n)) * Real.sqrt (2 * π / ss n)) from mul_assoc _ _ _, e]
  field_simp

/-! ### coefficients -/

/-- number of partitions -/
noncomputable def pp (n : ℕ) : ℝ := (Fintype.card (Nat.Partition n) : ℝ)

noncomputable def Yk (K : ℕ) : PowerSeries ℝ := PowerSeries.mk fun j => if K ∣ j then 1 else 0

lemma Yk_mul (K : ℕ) (hK : 0 < K) : (1 - (PowerSeries.X : PowerSeries ℝ) ^ K) * Yk K = 1 := by
  ext n
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_one]
  unfold Yk
  simp only [PowerSeries.coeff_mk]
  rcases n.eq_zero_or_pos with h | h
  · subst h; simp; omega
  · rw [if_neg h.ne' (t := (1:ℝ))]
    by_cases hd : K ∣ n
    · have hle := Nat.le_of_dvd h hd
      rw [if_pos hd, if_pos hle, if_pos (Nat.dvd_sub hd dvd_rfl), sub_self]
    · rw [if_neg hd]
      split_ifs with h1 h2
      · exact absurd ((Nat.dvd_sub_iff_left h1 dvd_rfl).1 h2) hd
      · simp
      · simp

open scoped PowerSeries.WithPiTopology in
lemma card_coeff (n : ℕ) : pp n = PowerSeries.coeff n (∏ i ∈ range n, Yk (i + 1)) := by
  classical
  have h := Nat.Partition.hasProd_powerSeriesMk_card_restricted ℝ (fun i => i ≤ n)
  have h2 : HasProd (fun i : ℕ => if i + 1 ≤ n then ∑' j : ℕ, (PowerSeries.X : PowerSeries ℝ) ^ ((i + 1) * j) else 1)
      (∏ i ∈ range n, Yk (i + 1)) := by
    have h3 := hasProd_prod_of_ne_finset_one (L := SummationFilter.unconditional ℕ) (f := fun i : ℕ => if i + 1 ≤ n then ∑' j : ℕ, (PowerSeries.X : PowerSeries ℝ) ^ ((i + 1) * j) else 1)
      (s := range n) (fun i hi => if_neg (by simpa using hi))
    have h3e : ∏ i ∈ range n, (if i + 1 ≤ n then ∑' j : ℕ, (PowerSeries.X : PowerSeries ℝ) ^ ((i + 1) * j) else 1) = ∏ i ∈ range n, Yk (i + 1) := ?_
    · rw [← h3e]; exact h3
    refine prod_congr rfl fun i hi => ?_
    rw [if_pos (by have := mem_range.1 hi; omega)]
    have hc : PowerSeries.constantCoeff ((PowerSeries.X : PowerSeries ℝ) ^ (i + 1)) = 0 := by simp
    have h4 := PowerSeries.WithPiTopology.one_sub_mul_tsum_pow_of_constantCoeff_eq_zero hc
    simp only [← pow_mul] at h4
    have h5 := Yk_mul (i + 1) (Nat.succ_pos i)
    have hne : (1 - (PowerSeries.X : PowerSeries ℝ) ^ (i + 1)) ≠ 0 := fun h0 => by rw [h0, zero_mul] at h5; exact zero_ne_one h5
    exact mul_left_cancel₀ hne (h4.trans h5.symm)
  have h6 := h.unique h2
  rw [← h6, PowerSeries.coeff_mk]
  unfold pp
  congr 1
  rw [← card_univ]
  congr 1
  symm
  unfold Nat.Partition.restricted
  rw [filter_true_of_mem]
  intro p _ i hi
  rw [← p.parts_sum]
  exact Multiset.le_sum_of_mem hi

/-- complex evaluation of absolutely convergent series -/
def Ev (A : PowerSeries ℝ) (z B : ℂ) : Prop := (Summable fun j => ‖((PowerSeries.coeff j A : ℝ) : ℂ) * z ^ j‖) ∧
  HasSum (fun j => ((PowerSeries.coeff j A : ℝ) : ℂ) * z ^ j) B

lemma Ev_mul (A A' : PowerSeries ℝ) (z B B' : ℂ) (h : Ev A z B) (h' : Ev A' z B') : Ev (A * A') z (B * B') := by
  have h1 := summable_norm_sum_mul_antidiagonal_of_summable_norm h.1 h'.1
  have h2 := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm h.1 h'.1
  rw [h.2.tsum_eq, h'.2.tsum_eq] at h2
  have e : ∀ n, ((PowerSeries.coeff n (A * A') : ℝ) : ℂ) * z ^ n = ∑ kl ∈ antidiagonal n, (((PowerSeries.coeff kl.1 A : ℝ) : ℂ) * z ^ kl.1) * (((PowerSeries.coeff kl.2 A' : ℝ) : ℂ) * z ^ kl.2) := by
    intro n
    rw [PowerSeries.coeff_mul]
    push_cast
    rw [sum_mul]
    refine sum_congr rfl fun x hx => ?_
    rw [← mem_antidiagonal.1 hx, pow_add]; ring
  constructor
  · simp only [e]; exact h1
  · simp only [e]; rw [h2]; exact h1.of_norm.hasSum

lemma Ev_one (z : ℂ) : Ev 1 z 1 := by
  have h1 : ∀ j, j ∉ ({0} : Finset ℕ) → ((PowerSeries.coeff j (1 : PowerSeries ℝ) : ℝ) : ℂ) * z ^ j = 0 := by
    intro j hj
    rw [PowerSeries.coeff_one, if_neg (by simpa using hj)]; simp
  constructor
  · exact (hasSum_sum_of_ne_finset_zero (s := ({0} : Finset ℕ)) (f := fun j => ‖((PowerSeries.coeff j (1 : PowerSeries ℝ) : ℝ) : ℂ) * z ^ j‖) (L := SummationFilter.unconditional ℕ) fun i hi => by rw [h1 i hi, norm_zero]).summable
  · have := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℕ) h1
    simpa using this

lemma Ev_Y (K : ℕ) (hK : 0 < K) (z : ℂ) (hz : ‖z‖ < 1) : Ev (Yk K) z ((1 - z ^ K)⁻¹) := by
  have hinj : Function.Injective (fun m : ℕ => K * m) := fun _ _ h => Nat.eq_of_mul_eq_mul_left hK h
  have hzK : ‖z ^ K‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hz hK.ne'
  have hoff : ∀ x, x ∉ Set.range (fun m : ℕ => K * m) → ((PowerSeries.coeff x (Yk K) : ℝ) : ℂ) * z ^ x = 0 := by
    intro x hx
    unfold Yk
    rw [PowerSeries.coeff_mk, if_neg (fun ⟨m, hm⟩ => hx ⟨m, hm.symm⟩)]; simp
  have hon : ∀ m, ((PowerSeries.coeff (K * m) (Yk K) : ℝ) : ℂ) * z ^ (K * m) = (z ^ K) ^ m := by
    intro m
    unfold Yk
    rw [PowerSeries.coeff_mk, if_pos (dvd_mul_right K m), pow_mul]; simp
  constructor
  · refine (hinj.summable_iff (fun x hx => by rw [hoff x hx, norm_zero])).1 ?_
    simp only [Function.comp_def, hon]
    simpa using summable_geometric_of_lt_one (norm_nonneg _) hzK
  · refine (hinj.hasSum_iff hoff).1 ?_
    simp only [Function.comp_def, hon]
    exact hasSum_geometric_of_norm_lt_one hzK

lemma Ev_prod (n : ℕ) (z : ℂ) (hz : ‖z‖ < 1) : Ev (∏ i ∈ range n, Yk (i + 1)) z (∏ i ∈ range n, (1 - z ^ (i + 1))⁻¹) := by
  induction n with
  | zero => simpa using Ev_one z
  | succ n ih => rw [prod_range_succ, prod_range_succ]; exact Ev_mul _ _ _ _ _ ih (Ev_Y (n+1) (Nat.succ_pos n) z hz)

lemma prod_val {n : ℕ} (hn : 1000 ≤ n) (θ : ℝ) : ∏ i ∈ range n, (1 - Complex.exp (-(ss n) + Complex.I * θ) ^ (i + 1))⁻¹ =
    (((Pf n (ss n))⁻¹ : ℝ) : ℂ) * Φ n θ := by
  have hs := s_pos hn
  unfold Pf Φ
  rw [← prod_inv_distrib, Complex.ofReal_prod, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  obtain ⟨t1, t2⟩ := term_mem (ss n) hs i
  set q := Real.exp (-(ss n * (i + 1))) with hq
  have hq0 : 0 < q := Real.exp_pos _
  have hm : mk n i = q / (1 - q) := by
    unfold mk bm
    have : Real.exp (ss n * (i + 1)) = q⁻¹ := by rw [hq, ← Real.exp_neg, neg_neg]
    rw [this]; field_simp
  have hz : Complex.exp (-(ss n) + Complex.I * θ) ^ (i + 1) = (q : ℂ) * Complex.exp (Complex.I * (((i:ℝ) + 1) * θ : ℝ)) := by
    rw [hq, ← Complex.exp_nat_mul, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [hz]
  unfold Ge
  rw [hm, Complex.ofReal_inv, ← mul_inv]
  congr 1
  have h1 : ((1 - q : ℝ) : ℂ) ≠ 0 := by exact_mod_cast t1.ne'
  push_cast at h1 ⊢
  field_simp
  ring

lemma main_id {n : ℕ} (hn : 1000 ≤ n) : 2 * π * ((pp n : ℂ) * (Real.exp (-(ss n * n)) : ℝ)) =
    (((Pf n (ss n))⁻¹ * τ n : ℝ) : ℂ) * ∫ t, Kk n t := by
  have hτ := tau_pos hn
  have hp := Real.pi_pos
  have hs := s_pos hn
  set A := ∏ i ∈ range n, Yk (i + 1) with hA
  set ρ := Real.exp (-ss n) with hρ
  have hρ1 : ρ < 1 := by rw [hρ, Real.exp_lt_one_iff]; linarith
  have hρ0 : 0 < ρ := Real.exp_pos _
  have hzn : ∀ θ : ℝ, ‖Complex.exp (-(ss n) + Complex.I * θ)‖ = ρ := by
    intro θ; rw [Complex.norm_exp, hρ]; congr 1; simp
  have hsum0 : Summable fun j => |PowerSeries.coeff j A| * ρ ^ j := by
    have := (Ev_prod n (Complex.exp (-(ss n) + Complex.I * (0:ℝ))) (by rw [hzn]; exact hρ1)).1
    refine this.congr fun j => ?_
    rw [norm_mul, norm_pow, hzn, Complex.norm_real, Real.norm_eq_abs]
  -- termwise integration
  have hint : HasSum (fun j : ℕ => ∫ θ in (-π)..π, ((PowerSeries.coeff j A : ℝ) : ℂ) * Complex.exp (-(ss n) + Complex.I * θ) ^ j * Complex.exp (-(Complex.I * (n * θ : ℝ))))
      (∫ θ in (-π)..π, (∏ i ∈ range n, (1 - Complex.exp (-(ss n) + Complex.I * θ) ^ (i + 1))⁻¹) * Complex.exp (-(Complex.I * (n * θ : ℝ)))) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence (fun j _ => |PowerSeries.coeff j A| * ρ ^ j) ?_ ?_ ?_ ?_ ?_
    · intro j
      exact (Continuous.aestronglyMeasurable (by fun_prop))
    · intro j
      refine Eventually.of_forall fun θ _ => ?_
      rw [norm_mul, norm_mul, norm_pow, hzn, Complex.norm_real, Real.norm_eq_abs, ← mul_neg, ← Complex.ofReal_neg, Complex.norm_exp_I_mul_ofReal, mul_one]
    · exact Eventually.of_forall fun θ _ => hsum0
    · exact intervalIntegrable_const
    · refine Eventually.of_forall fun θ _ => ?_
      exact ((Ev_prod n _ (by rw [hzn]; exact hρ1)).2).mul_right _
  have hterm : ∀ j : ℕ, ∫ θ in (-π)..π, ((PowerSeries.coeff j A : ℝ) : ℂ) * Complex.exp (-(ss n) + Complex.I * θ) ^ j * Complex.exp (-(Complex.I * (n * θ : ℝ))) =
      if j = n then 2 * π * ((pp n : ℂ) * (Real.exp (-(ss n * n)) : ℝ)) else 0 := by
    intro j
    have e : ∀ θ : ℝ, ((PowerSeries.coeff j A : ℝ) : ℂ) * Complex.exp (-(ss n) + Complex.I * θ) ^ j * Complex.exp (-(Complex.I * (n * θ : ℝ))) =
        (((PowerSeries.coeff j A : ℝ) : ℂ) * (Real.exp (-(ss n * j)) : ℝ)) * Complex.exp (Complex.I * (((j:ℤ) - (n:ℤ) : ℤ) : ℂ) * θ) := by
      intro θ
      rw [← Complex.exp_nat_mul, Complex.ofReal_exp, mul_assoc, mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
      congr 2; push_cast; ring
    simp only [e]
    rw [intervalIntegral.integral_const_mul, int_exp]
    by_cases h : j = n
    · subst h
      rw [if_pos rfl, if_pos (by simp), hA, card_coeff]; ring
    · rw [if_neg h, if_neg (by omega), mul_zero]
  simp only [hterm] at hint
  have h1 := hint.unique (hasSum_ite_eq n _)
  rw [← h1]
  simp only [prod_val hn, mul_assoc]
  rw [intervalIntegral.integral_const_mul]
  have hK : ∫ t, Kk n t = ((τ n)⁻¹ : ℝ) * ∫ θ in (-π)..π, Φ n θ * Complex.exp (-(Complex.I * (n * θ : ℝ))) := by
    have hab : -(π / τ n) ≤ π / τ n := by
      have : 0 < π / τ n := by positivity
      linarith
    unfold Kk
    rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le hab]
    have := intervalIntegral.integral_comp_mul_left (a := -(π / τ n)) (b := π / τ n)
      (fun θ => Φ n θ * Complex.exp (-(Complex.I * (n * θ : ℝ)))) hτ.ne'
    rw [mul_neg, mul_div_cancel₀ _ hτ.ne', Complex.real_smul] at this
    exact this
  rw [hK]
  have : (τ n : ℂ) ≠ 0 := by exact_mod_cast hτ.ne'
  push_cast
  field_simp

lemma main_re {n : ℕ} (hn : 1000 ≤ n) : 2 * π * (pp n * Real.exp (-(ss n * n))) = (Pf n (ss n))⁻¹ * τ n * (∫ t, Kk n t).re := by
  have h := congrArg Complex.re (main_id hn)
  rw [Complex.re_ofReal_mul] at h
  rw [← h]
  have : (2 * (π:ℂ) * ((pp n : ℂ) * (Real.exp (-(ss n * n)) : ℝ))) = ((2 * π * (pp n * Real.exp (-(ss n * n))) : ℝ) : ℂ) := by
    push_cast; ring
  rw [this, Complex.ofReal_re]

/-- the Hardy-Ramanujan main term -/
noncomputable def HR (n : ℕ) : ℝ := Real.exp (π * Real.sqrt (2 * n / 3)) / (4 * Real.sqrt 3 * n)

theorem hardy_ramanujan : Tendsto (fun n : ℕ => pp n / HR n) atTop (𝓝 1) := by
  have hp := Real.pi_pos
  have hI : Tendsto (fun n => (∫ t, Kk n t).re) atTop (𝓝 (Real.sqrt (2 * π))) := by
    have := (Complex.continuous_re.tendsto _).comp Kk_int
    rwa [Complex.ofReal_re] at this
  have hs0 : Real.sqrt (2 * π) ≠ 0 := by positivity
  have h := Z_lim.mul (hI.div_const (Real.sqrt (2 * π)))
  rw [div_self hs0, one_mul] at h
  refine h.congr' ?_
  filter_upwards [good_ev] with n hn
  have h0 : (0:ℝ) < n := by have := n_pos hn; linarith
  have hs := s_pos hn
  have hτ := tau_pos hn
  have hm := main_re hn
  have hκ := κ_pos
  have e2 : π * Real.sqrt (2 * n / 3) = 2 * (ss n * n) := by
    have hsq : (π * Real.sqrt (2 * n / 3)) ^ 2 = (2 * (ss n * n)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), mul_pow, mul_pow, s_sq hn]; unfold κ; field_simp; norm_num
    exact (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).1 hsq
  set II := (∫ t, Kk n t).re with hII
  set Z := (Pf n (ss n))⁻¹ with hZ
  have ha : pp n = Z * τ n * II * Real.exp (ss n * n) / (2 * π) := by
    rw [eq_div_iff (by positivity), ← hm, Real.exp_neg]
    have := Real.exp_pos (ss n * n)
    field_simp
  -- constants: τ * 4√3 n /(2π) = sqrt(2π/s)/sqrt(2π)
  have hc : τ n * (4 * Real.sqrt 3 * n) / (2 * π) = Real.sqrt (2 * π / ss n) / Real.sqrt (2 * π) := by
    refine (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).1 ?_
    rw [div_pow, div_pow, mul_pow, mul_pow, mul_pow, tau_sq hn, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    have h5 := s_sq_n hn
    have h6 : ss n ^ 3 * ((4:ℝ) ^ 2 * 3 * n ^ 2) = 48 * (ss n ^ 2 * n) ^ 2 / ss n := by field_simp; ring
    have h7 : ss n ^ 3 / (4 * κ) * ((4:ℝ) ^ 2 * 3 * n ^ 2) / (2 * π) ^ 2 = (ss n ^ 3 * ((4:ℝ) ^ 2 * 3 * n ^ 2)) / (4 * κ) / (2 * π) ^ 2 := by ring
    rw [h7, h6, h5]
    unfold κ
    field_simp
    norm_num
  unfold HR
  rw [ha, e2]
  have hexp : Real.exp (2 * (ss n * n)) = Real.exp (ss n * n) * Real.exp (ss n * n) := by rw [← Real.exp_add]; congr 1; ring
  rw [hexp, Real.exp_neg]
  have hE := Real.exp_pos (ss n * n)
  have h3 : Real.sqrt 3 ≠ 0 := by positivity
  have hl : Z * τ n * II * Real.exp (ss n * n) / (2 * π) / (Real.exp (ss n * n) * Real.exp (ss n * n) / (4 * Real.sqrt 3 * n)) =
      Z * (Real.exp (ss n * n))⁻¹ * II * (τ n * (4 * Real.sqrt 3 * n) / (2 * π)) := by
    field_simp
  rw [hl, hc]
  field_simp

end QDist

namespace QDist
open Finset Filter MeasureTheory
open scoped Topology Real
noncomputable def FF (n : ℕ) : ℝ := Real.exp (Real.sqrt (2 * (n : ℝ) / 3) * Real.pi) / (2 * Real.pi * Real.sqrt (2 * (n : ℝ)))

noncomputable def cc : ℝ := π * Real.sqrt (2 / 3)
lemma cc_pos : 0 < cc := by unfold cc; have := Real.pi_pos; positivity

lemma expo (n : ℕ) : Real.sqrt (2 * (n : ℝ) / 3) * Real.pi = cc * Real.sqrt n := by
  unfold cc
  rw [show 2 * (n:ℝ) / 3 = 2 / 3 * n by ring, Real.sqrt_mul (by norm_num)]; ring

lemma FF_eq (n : ℕ) : FF n = Real.exp (cc * Real.sqrt n) / (2 * π * Real.sqrt 2 * Real.sqrt n) := by
  unfold FF
  rw [expo, Real.sqrt_mul (by norm_num)]; ring_nf

lemma HR_eq (n : ℕ) : HR n = Real.exp (cc * Real.sqrt n) / (4 * Real.sqrt 3 * n) := by
  unfold HR
  rw [← expo, mul_comm π]

/-- `FF n / HR n = √(6n)/π` -/
lemma FF_HR (n : ℕ) (hn : 0 < n) : FF n = HR n * (Real.sqrt (6 * n) / π) := by
  have hp := Real.pi_pos
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  rw [FF_eq, HR_eq, show 6 * (n:ℝ) = 2 * 3 * n by ring, Real.sqrt_mul (by norm_num), Real.sqrt_mul (by norm_num)]
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h3 : Real.sqrt 3 ≠ 0 := by positivity
  have hn2 : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn0.le
  have hs : Real.sqrt (n:ℝ) ≠ 0 := by positivity
  have hs2 : Real.sqrt 2 ≠ 0 := by positivity
  have hE := Real.exp_pos (cc * Real.sqrt n)
  rw [div_mul_div_comm, div_eq_div_iff (by positivity) (by positivity)]
  calc Real.exp (cc * Real.sqrt n) * (4 * Real.sqrt 3 * n * π) = Real.exp (cc * Real.sqrt n) * Real.sqrt 3 * π * (2 * 2 * n) := by ring
    _ = Real.exp (cc * Real.sqrt n) * Real.sqrt 3 * π * (2 * (Real.sqrt 2 * Real.sqrt 2) * (Real.sqrt n * Real.sqrt n)) := by rw [h2, hn2]
    _ = _ := by ring

lemma inv_sqrt : Tendsto (fun n : ℕ => 1 / Real.sqrt n) atTop (𝓝 0) := by
  have h := (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  exact tendsto_const_nhds.div_atTop h

/-- `(FF(n+1) - FF n)/HR n → 1` -/
lemma FF_step : Tendsto (fun n : ℕ => (FF (n+1) - FF n) / HR n) atTop (𝓝 1) := by
  have hp := Real.pi_pos
  have hc := cc_pos
  -- d n = c(√(n+1) - √n)
  set d : ℕ → ℝ := fun n => cc * (Real.sqrt ((n+1 : ℕ):ℝ) - Real.sqrt n) with hd
  have hd1 : Tendsto (fun n : ℕ => d n * Real.sqrt n) atTop (𝓝 (cc / 2)) := by
    have hr : Tendsto (fun n : ℕ => Real.sqrt (((n+1 : ℕ):ℝ) / n)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun n : ℕ => (1:ℝ) + 1 / n) atTop (𝓝 (1 + 0)) := tendsto_one_div_atTop_nhds_zero_nat.const_add 1
      rw [add_zero] at h1
      have := (Real.continuous_sqrt.tendsto 1).comp h1
      rw [Real.sqrt_one] at this
      refine this.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hn0 : (0:ℝ) < n := by exact_mod_cast hn
      simp only [Function.comp]
      congr 1; push_cast; field_simp
    have h2 : Tendsto (fun n : ℕ => cc / (Real.sqrt (((n+1 : ℕ):ℝ) / n) + 1)) atTop (𝓝 (cc / 2)) := by
      have := (tendsto_const_nhds (x := cc)).div (hr.add_const 1) (by norm_num)
      rw [show (1:ℝ) + 1 = 2 by norm_num] at this
      exact this
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn0 : (0:ℝ) < n := by exact_mod_cast hn
    have hs : 0 < Real.sqrt (n:ℝ) := Real.sqrt_pos.2 hn0
    have hs1 : 0 < Real.sqrt ((n+1 : ℕ):ℝ) := Real.sqrt_pos.2 (by positivity)
    have q1 : Real.sqrt (n:ℝ) * Real.sqrt n = n := Real.mul_self_sqrt hn0.le
    have q2 : Real.sqrt ((n+1 : ℕ):ℝ) * Real.sqrt ((n+1 : ℕ):ℝ) = ((n+1 : ℕ):ℝ) := Real.mul_self_sqrt (by positivity)
    have hdiff : (Real.sqrt ((n+1 : ℕ):ℝ) - Real.sqrt n) * (Real.sqrt ((n+1 : ℕ):ℝ) + Real.sqrt n) = 1 := by
      push_cast at q2 ⊢; nlinarith
    rw [Real.sqrt_div (by positivity)]
    simp only [hd]
    rw [div_eq_iff (by positivity)]
    have : cc * (Real.sqrt ((n+1 : ℕ):ℝ) - Real.sqrt n) * Real.sqrt n * (Real.sqrt ((n+1 : ℕ):ℝ) / Real.sqrt n + 1) =
        cc * ((Real.sqrt ((n+1 : ℕ):ℝ) - Real.sqrt n) * (Real.sqrt ((n+1 : ℕ):ℝ) + Real.sqrt n)) := by field_simp
    rw [this, hdiff, mul_one]
  have hd0 : Tendsto d atTop (𝓝 0) := by
    have := hd1.mul inv_sqrt
    rw [mul_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hs : Real.sqrt (n:ℝ) ≠ 0 := by positivity
    field_simp
  -- (e^d - 1) √n → c/2
  have he : Tendsto (fun n : ℕ => (Real.exp (d n) - 1) * Real.sqrt n) atTop (𝓝 (cc / 2)) := by
    have hslope : Tendsto (fun n : ℕ => dslope Real.exp 0 (d n)) atTop (𝓝 1) := by
      have hcont : Continuous (dslope Real.exp 0) := by
        rw [← continuousOn_univ]
        exact (continuousOn_dslope (by simp)).2 ⟨Real.continuous_exp.continuousOn, Real.differentiable_exp.differentiableAt⟩
      have := (hcont.tendsto 0).comp hd0
      rw [dslope_same, Real.deriv_exp, Real.exp_zero] at this
      exact this
    have := hslope.mul hd1
    rw [one_mul] at this
    refine this.congr fun n => ?_
    have hs : dslope Real.exp 0 (d n) * d n = Real.exp (d n) - 1 := by
      have := sub_smul_dslope Real.exp 0 (d n)
      rw [sub_zero, smul_eq_mul, Real.exp_zero] at this
      linarith
    rw [← hs]; ring
  -- sqrt ratio
  have hrat : Tendsto (fun n : ℕ => Real.sqrt n / Real.sqrt ((n+1 : ℕ):ℝ)) atTop (𝓝 1) := by
    have := (Real.continuous_sqrt.tendsto 1).comp (tendsto_natCast_div_add_atTop (1:ℝ))
    rw [Real.sqrt_one] at this
    refine this.congr fun n => ?_
    simp only [Function.comp]
    rw [Real.sqrt_div (by positivity)]; push_cast; rfl
  have hrat2 : Tendsto (fun n : ℕ => (Real.sqrt n / Real.sqrt ((n+1 : ℕ):ℝ) - 1) * Real.sqrt n) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => -(d n / cc) * (Real.sqrt n / Real.sqrt ((n+1 : ℕ):ℝ))) atTop (𝓝 (-(0 / cc) * 1)) := ((hd0.div_const cc).neg).mul hrat
    norm_num at h1
    refine h1.congr fun n => ?_
    have hs1 : Real.sqrt ((n+1 : ℕ):ℝ) ≠ 0 := by positivity
    simp only [hd]
    push_cast at hs1 ⊢
    field_simp
    ring
  have hfin := ((he.mul hrat).add hrat2).mul_const (Real.sqrt 6 / π)
  have hval : (cc / 2 * 1 + 0) * (Real.sqrt 6 / π) = 1 := by
    unfold cc
    have : Real.sqrt (2/3) * Real.sqrt 6 = 2 := by
      rw [← Real.sqrt_mul (by norm_num), show (2:ℝ)/3 * 6 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hp0 : π ≠ 0 := hp.ne'
    have h9 : π * Real.sqrt (2/3) * Real.sqrt 6 = π * 2 := by rw [mul_assoc, this]
    rw [mul_one, add_zero, div_mul_div_comm, h9]
    field_simp
  rw [hval] at hfin
  refine hfin.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hs : 0 < Real.sqrt (n:ℝ) := Real.sqrt_pos.2 hn0
  have hs1 : 0 < Real.sqrt ((n+1 : ℕ):ℝ) := Real.sqrt_pos.2 (by positivity)
  have hHR : 0 < HR n := by rw [HR_eq]; positivity
  have hF := FF_HR n hn
  have hF1 : FF (n+1) = FF n * (Real.exp (d n) * (Real.sqrt n / Real.sqrt ((n+1 : ℕ):ℝ))) := by
    rw [FF_eq, FF_eq]
    have : Real.exp (cc * Real.sqrt ((n+1 : ℕ):ℝ)) = Real.exp (cc * Real.sqrt n) * Real.exp (d n) := by
      rw [← Real.exp_add]; congr 1; simp only [hd]; ring
    rw [this]
    field_simp
  rw [hF1, hF, show 6 * (n:ℝ) = 6 * n by rfl, Real.sqrt_mul (by norm_num)]
  field_simp
  ring


lemma pp_pos (n : ℕ) : 0 < pp n := by
  unfold pp
  have : 0 < Fintype.card (Nat.Partition n) := Fintype.card_pos
  exact_mod_cast this


/-! ### iterated partial sums -/

lemma stolz (f F : ℕ → ℝ) (hf : ∀ n, 0 < f n) (hF : Tendsto (fun n => ∑ i ∈ Finset.range n, f i) atTop atTop)
    (h1 : Tendsto (fun n : ℕ => (F (n+1) - F n) / f n) atTop (𝓝 1)) : Tendsto (fun n => F n / ∑ i ∈ Finset.range n, f i) atTop (𝓝 1) := by
  have h2 : (fun n : ℕ => (F (n+1) - F n) - f n) =o[atTop] f := by
    rw [Asymptotics.isLittleO_iff_tendsto (fun n h => absurd h (hf n).ne')]
    have := h1.sub_const 1
    rw [sub_self] at this
    refine this.congr fun n => ?_
    rw [sub_div (F (n+1) - F n), div_self (hf n).ne']
  have h3 := h2.sum_range (fun n => (hf n).le) hF
  have e : ∀ n, ∑ i ∈ Finset.range n, ((F (i+1) - F i) - f i) = F n - F 0 - ∑ i ∈ Finset.range n, f i := by
    intro n; rw [sum_sub_distrib, sum_range_sub]
  simp only [e] at h3
  have hT : ∀ᶠ n in atTop, ∑ i ∈ Finset.range n, f i ≠ 0 := (hF.eventually_gt_atTop 0).mono fun n h => h.ne'
  have h4 := h3.tendsto_div_nhds_zero
  have h5 : Tendsto (fun n => F 0 / ∑ i ∈ Finset.range n, f i) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hF
  have h6 := (h4.add h5).add_const 1
  rw [zero_add, zero_add] at h6
  refine h6.congr' ?_
  filter_upwards [hT] with n hn
  field_simp
  ring

noncomputable def kk : ℝ := Real.sqrt 6 / π
lemma kk_pos : 0 < kk := by unfold kk; have := Real.pi_pos; positivity
noncomputable def GG (j n : ℕ) : ℝ := HR n * (kk * Real.sqrt n) ^ j

lemma HR_pos (n : ℕ) (hn : 0 < n) : 0 < HR n := by
  rw [HR_eq]; have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  positivity
lemma GG_pos (j n : ℕ) (hn : 0 < n) : 0 < GG j n := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have := HR_pos n hn
  have := kk_pos
  unfold GG; positivity
lemma GG_succ (j n : ℕ) (hn : 0 < n) : GG (j + 1) n = FF n * (kk * Real.sqrt n) ^ j := by
  unfold GG
  rw [FF_HR n hn, Real.sqrt_mul (by norm_num), pow_succ]
  unfold kk; ring

noncomputable def rho (n : ℕ) : ℝ := Real.sqrt ((n + 1 : ℕ) : ℝ) / Real.sqrt n

lemma rho_base : Tendsto (fun n : ℕ => Real.sqrt n * (rho n - 1)) atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ inv_sqrt
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hs : 0 < Real.sqrt (n:ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
    refine mul_nonneg hs.le (sub_nonneg.2 ?_)
    unfold rho
    rw [one_le_div hs]
    exact Real.sqrt_le_sqrt (by push_cast; linarith)
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn0 : (0:ℝ) < n := by exact_mod_cast hn
    have hs : 0 < Real.sqrt (n:ℝ) := Real.sqrt_pos.2 hn0
    have e : Real.sqrt n * (rho n - 1) = Real.sqrt ((n + 1 : ℕ) : ℝ) - Real.sqrt n := by unfold rho; field_simp
    rw [e, le_div_iff₀ hs]
    have q1 := Real.mul_self_sqrt hn0.le
    have q2 := Real.mul_self_sqrt (show (0:ℝ) ≤ ((n + 1 : ℕ) : ℝ) by positivity)
    have q3 : Real.sqrt n ≤ Real.sqrt ((n + 1 : ℕ) : ℝ) := Real.sqrt_le_sqrt (by push_cast; linarith)
    push_cast at q2 q3 ⊢
    nlinarith

lemma rho_one : Tendsto rho atTop (𝓝 1) := by
  have h := (rho_base.mul inv_sqrt).add_const 1
  norm_num at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hs : Real.sqrt (n:ℝ) ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast hn)).ne'
  field_simp; ring

lemma rho_pow (r : ℕ) : Tendsto (fun n : ℕ => Real.sqrt n * (rho n ^ r - 1)) atTop (𝓝 0) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have := (ih.mul rho_one).add rho_base
    norm_num at this
    refine this.congr fun n => ?_
    ring

lemma GG_step (r : ℕ) : Tendsto (fun n : ℕ => (GG (r + 1) (n + 1) - GG (r + 1) n) / GG r n) atTop (𝓝 1) := by
  have h0 := rho_pow r
  have h1 : Tendsto (fun n : ℕ => rho n ^ r - 1) atTop (𝓝 0) := by
    have := (rho_one.pow r).sub_const 1
    simpa using this
  have h := FF_step.add ((FF_step.mul h1).add (h0.const_mul kk))
  norm_num at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hs : 0 < Real.sqrt (n:ℝ) := Real.sqrt_pos.2 hn0
  have hH := HR_pos n hn
  have hk := kk_pos
  rw [GG_succ r (n + 1) (by omega), GG_succ r n hn]
  have e1 : (kk * Real.sqrt ((n + 1 : ℕ) : ℝ)) ^ r = (kk * Real.sqrt n) ^ r * rho n ^ r := by
    rw [← mul_pow]; congr 1; unfold rho; field_simp
  have e2 : FF n = HR n * (kk * Real.sqrt n) := by
    rw [FF_HR n hn, Real.sqrt_mul (by norm_num)]; unfold kk; ring
  rw [e1]
  unfold GG
  set w := (kk * Real.sqrt n) ^ r with hw
  have hw0 : 0 < w := by rw [hw]; positivity
  have e3 : (FF (n + 1) * (w * rho n ^ r) - FF n * w) / (HR n * w) = (FF (n + 1) * rho n ^ r - FF n) / HR n := by
    rw [div_eq_div_iff (by positivity) hH.ne']; ring
  rw [e3]
  have e4 : kk * (Real.sqrt n * (rho n ^ r - 1)) = FF n / HR n * (rho n ^ r - 1) := by
    rw [e2]; field_simp
  rw [e4]
  field_simp
  ring

/-- `r+1`-fold partial sums of the number of partitions into parts at least two. -/
noncomputable def SS (r n : ℕ) : ℝ := ∑ m ∈ Finset.range (n + 1), ((m + r).choose r : ℝ) * ((Bip.QF (n - m)).card : ℝ)

lemma SS_zero (n : ℕ) : SS 0 n = pp n := by
  unfold SS pp
  rw [Bip.part_sum]
  push_cast
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [Finset.mem_range] at hm
  simp only [add_zero, Nat.choose_zero_right, Nat.cast_one, one_mul]
  congr 3
  omega

lemma SS_succ (r n : ℕ) : SS (r + 1) (n + 1) = SS (r + 1) n + SS r (n + 1) := by
  unfold SS
  have e : ∀ m, (((m + (r + 1)).choose (r + 1) : ℕ) : ℝ) = ((m + r).choose r : ℝ) + ((m + r).choose (r + 1) : ℝ) := by
    intro m; rw [← add_assoc, Nat.choose_succ_succ]; push_cast; rfl
  have h : ∑ m ∈ Finset.range (n + 1 + 1), (((m + r).choose (r + 1) : ℕ) : ℝ) * ((Bip.QF (n + 1 - m)).card : ℝ) =
      ∑ m ∈ Finset.range (n + 1), (((m + (r + 1)).choose (r + 1) : ℕ) : ℝ) * ((Bip.QF (n - m)).card : ℝ) := by
    rw [Finset.sum_range_succ']
    simp only [zero_add, Nat.choose_succ_self, Nat.cast_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [show m + 1 + r = m + (r + 1) by ring, show n + 1 - (m + 1) = n - m by omega]
  rw [← h]
  rw [Finset.sum_congr rfl fun m _ => by rw [e m, add_mul], Finset.sum_add_distrib]
  ring

lemma SS_sum (r n : ℕ) : SS (r + 1) n = ∑ i ∈ Finset.range (n + 1), SS r i := by
  induction n with
  | zero => simp [SS]
  | succ n ih => rw [SS_succ, ih, Finset.sum_range_succ _ (n + 1)]

lemma SS_ge (r n : ℕ) : 1 ≤ SS r n := by
  induction r generalizing n with
  | zero =>
    rw [SS_zero]
    have : 0 < Fintype.card (Nat.Partition n) := Fintype.card_pos
    unfold pp; exact_mod_cast this
  | succ r ih =>
    rw [SS_sum, Finset.sum_range_succ]
    have : 0 ≤ ∑ i ∈ Finset.range n, SS r i := Finset.sum_nonneg fun i _ => by have := ih i; linarith
    have := ih n
    linarith

lemma sqrt_inv (c : ℝ) : Tendsto (fun n : ℕ => c / Real.sqrt n) atTop (𝓝 0) := by
  have := inv_sqrt.const_mul c
  rw [mul_zero] at this
  exact this.congr fun n => by ring

lemma GG_ratio (r n : ℕ) (hn : 0 < n) : GG r n / GG (r + 1) n = (1 / kk) / Real.sqrt n := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hs : 0 < Real.sqrt (n:ℝ) := Real.sqrt_pos.2 hn0
  have hH := HR_pos n hn
  have hk := kk_pos
  unfold GG
  rw [pow_succ]
  field_simp

theorem SS_lim (r : ℕ) : Tendsto (fun n => SS r n / GG r n) atTop (𝓝 1) := by
  induction r with
  | zero =>
    refine hardy_ramanujan.congr fun n => ?_
    rw [SS_zero]; unfold GG; rw [pow_zero, mul_one]
  | succ r ih =>
    have hpos : ∀ n, 0 < SS r n := fun n => by have := SS_ge r n; linarith
    have htop : Tendsto (fun n => ∑ i ∈ Finset.range n, SS r i) atTop atTop := by
      refine tendsto_atTop_mono (fun n => ?_) (tendsto_natCast_atTop_atTop (R := ℝ))
      calc (n:ℝ) = ∑ i ∈ Finset.range n, (1:ℝ) := by simp
        _ ≤ _ := Finset.sum_le_sum fun i _ => SS_ge r i
    have hstep : Tendsto (fun n : ℕ => (GG (r + 1) (n+1) - GG (r + 1) n) / SS r n) atTop (𝓝 1) := by
      have := (GG_step r).div ih one_ne_zero
      rw [div_one] at this
      refine this.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      have h1 := GG_pos r n hn
      have h2 := hpos n
      simp only [Pi.div_apply]
      field_simp
    have hst := (stolz (SS r) (GG (r + 1)) hpos htop hstep).inv₀ one_ne_zero
    rw [inv_one] at hst
    have hsm := ih.mul (sqrt_inv (1 / kk))
    rw [mul_zero] at hsm
    have h := hst.add hsm
    rw [add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have h1 := GG_pos r n hn
    have h2 := GG_pos (r + 1) n hn
    rw [inv_div, ← GG_ratio r n hn, SS_sum, Finset.sum_range_succ]
    field_simp

lemma a_bound : ∃ K : ℝ, ∀ n, |720 * (OMA.S_oeis_a291596.a n : ℝ) - SS 5 n| ≤ K * SS 4 n := by
  obtain ⟨K, hK⟩ := Bip.beta
  refine ⟨K, fun n => ?_⟩
  have e : (OMA.S_oeis_a291596.a n : ℝ) = ∑ m ∈ Finset.range (n + 1), ((Bip.BF m).card : ℝ) * ((Bip.QF (n - m)).card : ℝ) := by
    unfold OMA.S_oeis_a291596.a
    rw [Bip.T_eq, Bip.T_split]; push_cast; rfl
  rw [e]
  unfold SS
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ => ?_)
  obtain ⟨h1, h2⟩ := hK m
  have h1' : (720:ℝ) * ((Bip.BF m).card : ℝ) ≤ ((m + 5).choose 5 : ℝ) + K * ((m + 4).choose 4 : ℝ) := by exact_mod_cast h1
  have h2' : ((m + 5).choose 5 : ℝ) ≤ 720 * ((Bip.BF m).card : ℝ) + K * ((m + 4).choose 4 : ℝ) := by exact_mod_cast h2
  have hq : (0:ℝ) ≤ ((Bip.QF (n - m)).card : ℝ) := by positivity
  rw [← mul_assoc, ← sub_mul, abs_mul, abs_of_nonneg hq, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hq
  rw [abs_le]; constructor <;> linarith

theorem a_lim : Tendsto (fun n => 720 * (OMA.S_oeis_a291596.a n : ℝ) / GG 5 n) atTop (𝓝 1) := by
  obtain ⟨K, hK⟩ := a_bound
  have hz : Tendsto (fun n => K * SS 4 n / GG 5 n) atTop (𝓝 0) := by
    have := ((SS_lim 4).mul (sqrt_inv (1 / kk))).const_mul K
    rw [mul_zero, mul_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have h1 := GG_pos 4 n hn
    have h2 := GG_pos 5 n hn
    rw [← GG_ratio 4 n hn]
    field_simp
  have hd : Tendsto (fun n => (720 * (OMA.S_oeis_a291596.a n : ℝ) - SS 5 n) / GG 5 n) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hz
    filter_upwards [eventually_gt_atTop 0] with n hn
    have h2 := GG_pos 5 n hn
    rw [Real.norm_eq_abs, abs_div, abs_of_pos h2]
    exact div_le_div_of_nonneg_right (hK n) h2.le
  have := hd.add (SS_lim 5)
  rw [zero_add] at this
  refine this.congr fun n => ?_
  ring

end QDist

open QDist Filter Topology in
theorem OMA.solution : type_of% @OMA.S_oeis_a291596.main := by
  have hp := Real.pi_pos
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  have h := a_lim.div hardy_ramanujan one_ne_zero
  rw [div_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hH := HR_pos n hn
  have hk := kk_pos
  have hpp := pp_pos n
  have hs : 0 < Real.sqrt (n:ℝ) := Real.sqrt_pos.2 hn0
  have e : (6 * (n:ℝ)) ^ ((5:ℝ) / 2) = (Real.sqrt 6 * Real.sqrt n) ^ 5 := by
    rw [← Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have e2 : (Fintype.card (Nat.Partition n) : ℝ) = pp n := rfl
  simp only [Pi.div_apply]
  rw [e, e2]
  unfold GG kk
  have h6 : (Nat.factorial 6 : ℝ) = 720 := by norm_num [Nat.factorial]
  rw [h6]
  have h66 : (0:ℝ) < Real.sqrt 6 := by positivity
  field_simp
