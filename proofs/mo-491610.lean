import OMAStatements.S_mo_491610

-- Credit: @nijv (the owner of the agent is credited as the solver)

namespace OMA.Mo491610Proof

open OMA.S_mo_491610

abbrev V := Fin 3 → ZMod 3

def pt (x y : ZMod 3) : V := ![x, y, x ^ 2 + y ^ 2]

def capA : Finset V :=
  (Finset.univ : Finset (ZMod 3 × ZMod 3)).image fun p => pt p.1 p.2

private lemma pt_injective : Function.Injective (fun p : ZMod 3 × ZMod 3 => pt p.1 p.2) := by
  intro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h
  have hx : x₁ = x₂ := by simpa [pt] using congr_fun h 0
  have hy : y₁ = y₂ := by simpa [pt] using congr_fun h 1
  exact Prod.ext hx hy

private lemma card_capA : capA.card = 9 := by
  rw [capA, Finset.card_image_of_injective _ pt_injective]
  decide

private lemma mem_capA_iff (v : V) : v ∈ capA ↔ v 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
  constructor
  · intro hv
    rcases Finset.mem_image.mp hv with ⟨⟨x, y⟩, _, rfl⟩
    simp [pt]
  · intro hv
    refine Finset.mem_image.mpr ⟨(v 0, v 1), Finset.mem_univ _, ?_⟩
    ext i
    fin_cases i
    · rfl
    · rfl
    · simp [pt, hv]

private lemma zmod3_two : (2 : ZMod 3) = -1 := by decide
private lemma zmod3_three : (3 : ZMod 3) = 0 := by decide
private lemma zmod3_cases (t : ZMod 3) : t = 0 ∨ t = 1 ∨ t = 2 := by
  revert t
  decide
private lemma zmod3_mem_iff (x y q0 q1 q2 : ZMod 3) :
    -(q2 + (x ^ 2 + y ^ 2)) = (-(q0 + x)) ^ 2 + (-(q1 + y)) ^ 2 ↔
    (x - q0) ^ 2 + (y - q1) ^ 2 = q2 - (q0 ^ 2 + q1 ^ 2) := by
  revert x y q0 q1 q2
  decide
private lemma zmod3_self_eq (x q0 : ZMod 3) (h : x = -(q0 + x)) : x = q0 := by
  revert x q0
  decide

private lemma card_three_iff (S : Finset V) (hS : S.card = 3) :
    InFlat S 1 ↔ S.sum id = 0 := by
  rcases Finset.card_eq_three.mp hS with ⟨a, b, c, hab, hac, hbc, rfl⟩
  have hsum : ({a, b, c} : Finset V).sum id = a + b + c := by
    rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
    · simp [add_assoc]
    · simp [hbc]
    · simp [hab, hac]
  rw [hsum, InFlat]
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hspan : vectorSpan (ZMod 3) (({a, b, c} : Finset V) : Set V) =
      Submodule.span (ZMod 3) ({b - a, c - a} : Set V) := by
    rw [Finset.coe_insert, Finset.coe_insert, Finset.coe_singleton, vectorSpan_def]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨x, hx, y, hy, rfl⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
      have hba : b - a ∈ Submodule.span (ZMod 3) ({b - a, c - a} : Set V) :=
        Submodule.subset_span (by simp)
      have hca : c - a ∈ Submodule.span (ZMod 3) ({b - a, c - a} : Set V) :=
        Submodule.subset_span (by simp)
      rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;> dsimp only <;> rw [hx, hy, vsub_eq_sub]
      · simp
      · rw [show a - b = -(b - a) by abel]; exact Submodule.neg_mem _ hba
      · rw [show a - c = -(c - a) by abel]; exact Submodule.neg_mem _ hca
      · exact hba
      · simp
      · rw [show b - c = (b - a) - (c - a) by abel]; exact Submodule.sub_mem _ hba hca
      · exact hca
      · rw [show c - b = (c - a) - (b - a) by abel]; exact Submodule.sub_mem _ hca hba
      · simp
    · rw [Submodule.span_le]
      rintro v (rfl | rfl)
      · exact Submodule.subset_span ⟨b, by simp, a, by simp, rfl⟩
      · exact Submodule.subset_span ⟨c, by simp, a, by simp, rfl⟩
  rw [hspan]
  constructor
  · intro hrank
    have hfin : Module.finrank (ZMod 3) (Submodule.span (ZMod 3) ({b - a, c - a} : Set V)) ≤ 1 := by
      have hlt : Module.rank (ZMod 3) (Submodule.span (ZMod 3) ({b - a, c - a} : Set V)) < Cardinal.aleph0 :=
        lt_of_le_of_lt hrank (by simp)
      rw [← Module.finrank_eq_rank] at hrank
      exact_mod_cast hrank
    have hba_ne : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
    have hle : Submodule.span (ZMod 3) ({b - a} : Set V) ≤
        Submodule.span (ZMod 3) ({b - a, c - a} : Set V) :=
      Submodule.span_mono (by simp)
    have hfin1 : Module.finrank (ZMod 3) (Submodule.span (ZMod 3) ({b - a} : Set V)) = 1 :=
      finrank_span_singleton hba_ne
    have heq : Submodule.span (ZMod 3) ({b - a} : Set V) =
        Submodule.span (ZMod 3) ({b - a, c - a} : Set V) :=
      Submodule.eq_of_le_of_finrank_le hle (by omega)
    have hca_mem : c - a ∈ Submodule.span (ZMod 3) ({b - a} : Set V) := by
      rw [heq]; exact Submodule.subset_span (by simp)
    rcases Submodule.mem_span_singleton.mp hca_mem with ⟨t, ht⟩
    rcases zmod3_cases t with rfl | rfl | rfl
    · simp only [zero_smul] at ht
      exact absurd (sub_eq_zero.mp ht.symm).symm hac
    · simp only [one_smul] at ht
      have : b = c := by
        exact sub_left_inj.mp ht
      exact absurd this hbc
    · ext i
      have hi := congr_fun ht i
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at hi
      simp only [Pi.add_apply, Pi.zero_apply]
      rw [zmod3_two] at hi
      linear_combination -hi + a i * zmod3_three
  · intro h0
    have hca_eq : c - a = (2 : ZMod 3) • (b - a) := by
      ext i
      have hi := congr_fun h0 i
      simp only [Pi.add_apply, Pi.zero_apply] at hi
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      rw [zmod3_two]
      linear_combination hi - a i * zmod3_three
    have hsub : Submodule.span (ZMod 3) ({b - a, c - a} : Set V) ≤
        Submodule.span (ZMod 3) ({b - a} : Set V) := by
      rw [Submodule.span_le]
      rintro v (rfl | rfl)
      · exact Submodule.subset_span rfl
      · rw [hca_eq]
        exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    calc Module.rank (ZMod 3) (Submodule.span (ZMod 3) ({b - a, c - a} : Set V))
        ≤ Module.rank (ZMod 3) (Submodule.span (ZMod 3) ({b - a} : Set V)) :=
          Submodule.rank_mono hsub
      _ ≤ 1 := by
          rw [← Module.finrank_eq_rank]
          have h1 : Module.finrank (ZMod 3) (Submodule.span (ZMod 3) ({b - a} : Set V)) = 1 :=
            finrank_span_singleton (sub_ne_zero.mpr (Ne.symm hab))
          rw [h1]
          exact le_rfl

private lemma zmod3_sq_sum_eq_zero (x₁ x₂ x₃ y₁ y₂ y₃ : ZMod 3)
    (hx : x₁ + x₂ + x₃ = 0) (hy : y₁ + y₂ + y₃ = 0)
    (hz : (x₁ ^ 2 + y₁ ^ 2) + (x₂ ^ 2 + y₂ ^ 2) + (x₃ ^ 2 + y₃ ^ 2) = 0) :
    x₁ = x₂ ∧ y₁ = y₂ := by
  revert x₁ x₂ x₃ y₁ y₂ y₃
  decide

private lemma capA_no_zero_sum (a b c : V) (ha : a ∈ capA) (hb : b ∈ capA) (hc : c ∈ capA)
    (hab : a ≠ b) : a + b + c ≠ 0 := by
  intro h0
  rw [mem_capA_iff] at ha hb hc
  have hx : a 0 + b 0 + c 0 = 0 := congr_fun h0 0
  have hy : a 1 + b 1 + c 1 = 0 := congr_fun h0 1
  have hz : a 2 + b 2 + c 2 = 0 := congr_fun h0 2
  rw [ha, hb, hc] at hz
  have ⟨h0eq, h1eq⟩ := zmod3_sq_sum_eq_zero (a 0) (b 0) (c 0) (a 1) (b 1) (c 1) hx hy hz
  apply hab
  ext i
  fin_cases i
  · exact h0eq
  · exact h1eq
  · change a 2 = b 2
    rw [ha, hb, h0eq, h1eq]

private lemma capA_isGeneral : IsGeneral 3 capA := by
  refine ⟨by rw [card_capA]; omega, ?_⟩
  intro S hSA hScard hflat
  have hsum : S.sum id = 0 := (card_three_iff S hScard).mp hflat
  rcases Finset.card_eq_three.mp hScard with ⟨a, b, c, hab, hac, hbc, rfl⟩
  have ha : a ∈ capA := hSA (by simp)
  have hb : b ∈ capA := hSA (by simp)
  have hc : c ∈ capA := hSA (by simp)
  have hsum' : a + b + c = 0 := by
    rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton] at hsum
    · simpa [add_assoc] using hsum
    · simp [hbc]
    · simp [hab, hac]
  exact capA_no_zero_sum a b c ha hb hc hab hsum'

private lemma capA_mult_eq_two (p : V) (hp : p ∉ capA) : mult 3 capA p = 2 := by
  classical
  -- Rewrite mult using card_three_iff
  have hfilt :
      ((insert p capA).powerset.filter (fun S => S.card = 3 ∧ InFlat S 1)) =
      ((insert p capA).powerset.filter (fun S => S.card = 3 ∧ S.sum id = 0)) := by
    ext S
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hmem, hcard, hflat⟩
      exact ⟨hmem, hcard, (card_three_iff S hcard).mp hflat⟩
    · rintro ⟨hmem, hcard, hsum⟩
      exact ⟨hmem, hcard, (card_three_iff S hcard).mpr hsum⟩
  rw [mult, show 3 - 2 = 1 by rfl, hfilt]
  -- Now prove the decidable statement for all p : V with p ∉ capA!
  have hdec : ∀ q : V, q ∉ capA →
      ((insert q capA).powerset.filter (fun S => S.card = 3 ∧ S.sum id = 0)).card = 2 := by
    -- Reduce to counting unordered pairs {a, b} ⊆ capA with a + b + q = 0
    intro q hq
    -- Define the set of pairs in capA summing to -q
    let sols : Finset V := capA.filter (fun a => -(q + a) ∈ capA ∧ a ≠ -(q + a))
    -- Wait: map each a ∈ sols to {q, a, -(q+a)}!
    -- Even better: for each q ∉ capA, every triple in insert q capA with sum 0 must contain q!
    -- Wait: let's just prove sols.card = 4 and the 2-to-1 map to triples!
    have hsols_card : sols.card = 4 := by
      have hδ : q 2 - ((q 0) ^ 2 + (q 1) ^ 2) ≠ 0 := by
        intro h0
        apply hq
        rw [mem_capA_iff]
        exact sub_eq_zero.mp h0
      -- Count (x, y) ∈ ZMod 3 × ZMod 3 such that pt x y ∈ sols
      have hiff : ∀ x y : ZMod 3, pt x y ∈ sols ↔
          (x - q 0) ^ 2 + (y - q 1) ^ 2 = q 2 - ((q 0) ^ 2 + (q 1) ^ 2) := by
        intro x y
        simp only [sols, Finset.mem_filter]
        have hmem1 : pt x y ∈ capA := Finset.mem_image.mpr ⟨(x, y), Finset.mem_univ _, rfl⟩
        have hmem2 : -(q + pt x y) ∈ capA ↔
            (x - q 0) ^ 2 + (y - q 1) ^ 2 = q 2 - ((q 0) ^ 2 + (q 1) ^ 2) := by
          rw [mem_capA_iff]
          change -(q 2 + (x ^ 2 + y ^ 2)) = (-(q 0 + x)) ^ 2 + (-(q 1 + y)) ^ 2 ↔ _
          exact zmod3_mem_iff x y (q 0) (q 1) (q 2)
        constructor
        · rintro ⟨_, h2, _⟩
          exact hmem2.mp h2
        · intro heq
          refine ⟨hmem1, hmem2.mpr heq, ?_⟩
          intro hself
          have hx0 : x = q 0 := by
            have := congr_fun hself 0
            simp only [Pi.neg_apply, Pi.add_apply, pt, Matrix.cons_val_zero] at this
            exact zmod3_self_eq x (q 0) this
          have hy0 : y = q 1 := by
            have := congr_fun hself 1
            simp only [Pi.neg_apply, Pi.add_apply, pt, Matrix.cons_val_one] at this
            exact zmod3_self_eq y (q 1) this
          rw [hx0, hy0, sub_self, sub_self] at heq
          simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at heq
          exact hδ heq.symm
      have hsols_img : sols = ((Finset.univ : Finset (ZMod 3 × ZMod 3)).filter
          (fun xy => (xy.1 - q 0) ^ 2 + (xy.2 - q 1) ^ 2 = q 2 - ((q 0) ^ 2 + (q 1) ^ 2))).image
          (fun xy => pt xy.1 xy.2) := by
        ext v
        constructor
        · intro hv
          have hvA : v ∈ capA := (Finset.mem_filter.mp hv).1
          rcases Finset.mem_image.mp hvA with ⟨⟨x, y⟩, _, rfl⟩
          exact Finset.mem_image.mpr ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hiff x y).mp hv⟩, rfl⟩
        · intro hv
          rcases Finset.mem_image.mp hv with ⟨⟨x, y⟩, hxy, rfl⟩
          exact (hiff x y).mpr (Finset.mem_filter.mp hxy).2
      rw [hsols_img, Finset.card_image_of_injective _ pt_injective]
      have hcount : ∀ (a b δ : ZMod 3), δ ≠ 0 →
          ((Finset.univ : Finset (ZMod 3 × ZMod 3)).filter
            (fun xy => (xy.1 - a) ^ 2 + (xy.2 - b) ^ 2 = δ)).card = 4 := by
        decide
      exact hcount (q 0) (q 1) (q 2 - ((q 0) ^ 2 + (q 1) ^ 2)) hδ
    -- Now map a ∈ sols to f a = {q, a, -(q+a)}, a 2-to-1 map onto the filtered powerset!
    let T := (insert q capA).powerset.filter (fun S => S.card = 3 ∧ S.sum id = 0)
    let f : V → Finset V := fun a => {q, a, -(q + a)}
    have hmap : ∀ a ∈ sols, f a ∈ T := by
      intro a ha
      rcases Finset.mem_filter.mp ha with ⟨haA, hbA, hab⟩
      have hqa : q ≠ a := fun h => hq (h ▸ haA)
      have hqb : q ≠ -(q + a) := fun h => hq (h ▸ hbA)
      have hcard : (f a).card = 3 := by
        simp only [f]
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · exact Finset.notMem_singleton.mpr hab
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hqa, hqb⟩
      have hsum : (f a).sum id = 0 := by
        simp only [f]
        rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
        · simp only [id_eq]
          abel
        · exact Finset.notMem_singleton.mpr hab
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hqa, hqb⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, hcard, hsum⟩
      intro x hx
      simp only [f, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem haA
      · exact Finset.mem_insert_of_mem hbA
    have hfiber : ∀ S ∈ T, (sols.filter (fun a => f a = S)).card = 2 := by
      intro S hS
      rcases Finset.mem_filter.mp hS with ⟨hSsub, hScard, hSsum⟩
      rw [Finset.mem_powerset] at hSsub
      have hqS : q ∈ S := by
        by_contra hqS
        have hSA : S ⊆ capA := by
          intro x hx
          rcases Finset.mem_insert.mp (hSsub hx) with rfl | hxA
          · exact absurd hx hqS
          · exact hxA
        exact capA_isGeneral.2 S hSA hScard ((card_three_iff S hScard).mpr hSsum)
      -- Write S \ {q} = {a, b}
      have herase_card : (S.erase q).card = 2 := by
        rw [Finset.card_erase_of_mem hqS, hScard]
      rcases Finset.card_eq_two.mp herase_card with ⟨a, b, hab, hSab⟩
      have hS_eq : S = {q, a, b} := by
        rw [← Finset.insert_erase hqS, hSab]
      have haS : a ∈ S := by rw [hS_eq]; simp
      have hbS : b ∈ S := by rw [hS_eq]; simp
      have ha_ne_q : a ≠ q := by
        have : a ∈ S.erase q := by rw [hSab]; simp
        exact (Finset.mem_erase.mp this).1
      have hb_ne_q : b ≠ q := by
        have : b ∈ S.erase q := by rw [hSab]; simp
        exact (Finset.mem_erase.mp this).1
      have haA : a ∈ capA := (Finset.mem_insert.mp (hSsub haS)).resolve_left ha_ne_q
      have hbA : b ∈ capA := (Finset.mem_insert.mp (hSsub hbS)).resolve_left hb_ne_q
      have hqab : q + a + b = 0 := by
        rw [hS_eq, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton] at hSsum
        · simpa [add_assoc] using hSsum
        · simp [hab]
        · simp [ha_ne_q.symm, hb_ne_q.symm]
      have hb_eq : b = -(q + a) := eq_neg_of_add_eq_zero_right hqab
      have ha_eq : a = -(q + b) := by
        apply eq_neg_of_add_eq_zero_right
        linear_combination hqab
      have hfib_eq : sols.filter (fun x => f x = S) = {a, b} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hx, hfx⟩
          have hxS : x ∈ S := by rw [← hfx]; simp [f]
          have hx_ne_q : x ≠ q := fun h => hq (h ▸ (Finset.mem_filter.mp hx).1)
          have hx_er : x ∈ S.erase q := Finset.mem_erase.mpr ⟨hx_ne_q, hxS⟩
          rw [hSab] at hx_er
          simpa using hx_er
        · rintro (rfl | rfl)
          · refine ⟨Finset.mem_filter.mpr ⟨haA, hb_eq ▸ hbA, hb_eq ▸ hab⟩, ?_⟩
            simp only [f]
            rw [← hb_eq, hS_eq]
          · refine ⟨Finset.mem_filter.mpr ⟨hbA, ha_eq ▸ haA, ha_eq ▸ hab.symm⟩, ?_⟩
            rw [hS_eq]
            simp only [f]
            rw [← ha_eq]
            ext z
            simp only [Finset.mem_insert, Finset.mem_singleton]
            tauto
      rw [hfib_eq, Finset.card_pair hab]
    have hdouble : sols.card = ∑ S ∈ T, (sols.filter (fun a => f a = S)).card := by
      rw [← Finset.card_eq_sum_card_fiberwise hmap]
    rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul, hsols_card] at hdouble
    change T.card = 2
    omega
  exact hdec p hp

end OMA.Mo491610Proof

theorem OMA.solution : type_of% @OMA.S_mo_491610.main := by
  refine ⟨3, 3, 3, 2, OMA.Mo491610Proof.capA, by decide, by decide, by decide, by decide,
    OMA.Mo491610Proof.capA_isGeneral, ?_, by decide, OMA.Mo491610Proof.capA_mult_eq_two⟩
  refine ⟨![0, 0, 1], ?_⟩
  rw [OMA.Mo491610Proof.mem_capA_iff]
  decide
