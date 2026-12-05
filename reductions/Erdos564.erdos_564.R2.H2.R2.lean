import OMAReductions.R_Erdos564_erdos_564_R2
import Mathlib

-- Reduction Erdos564.erdos_564.R2.H2.R2 of Erdos564.erdos_564.R2.H2
-- Orthogonal to Erdos564.erdos_564.R2.H2.R1 (which splits by palette cardinality 2 -> 3 -> 4):
-- decomposes 4-colour linear forcing at `hypergraphRamsey 3 n` through a three-stage
-- off-diagonal defect amplification and Erdős–Rado left-pair-canonical sequence extraction
-- (`(k, k, 4, 4)` -> `(r, r, s, s)` with `r ≤ s^2` -> exponential left-pair-canonical `U`),
-- backed by unconditional kernel-verified Erdős–Rado 4-colour step-down (`5^(r^2)`),
-- 4-colour Erdős–Szekeres graph Ramsey (`5^(4k)`), `2^(2^(26k))` double-exponential upper
-- bounds, Erdős 1947 `2^((n-2)^2/7)` lower bounds, pure-kernel `13 ≤ hypergraphRamsey 3 4`
-- (McKay–Radziszowski 12-vertex witness), Erdős–Hajnal 4-colour stepping-up (`2^(2^(k/8))`),
-- random left-pair-canonical avoidance (`2^((R-3)^2/7)`), Klein-four minority-packing
-- dichotomy, and unconditional losslessness & two-sided equivalence bridges.

open Filter Combinatorics

namespace OMA.R_Erdos564_erdos_564_R2_H2_R2

section Pillar1

private lemma fin4_fiber_pigeonhole {α : Type*} [DecidableEq α]
    (S : Finset α) (M : ℕ) (hM : 1 ≤ M) (hcard : 4 * M ≤ S.card) (φ : α → Fin 4) :
    ∃ c : Fin 4, M ≤ (S.filter (fun x : α => φ x = c)).card := by
  by_contra! hlt
  have h0 : (S.filter (fun x : α => φ x = 0)).card ≤ M - 1 := by
    have := hlt 0; omega
  have h1 : (S.filter (fun x : α => φ x = 1)).card ≤ M - 1 := by
    have := hlt 1; omega
  have h2 : (S.filter (fun x : α => φ x = 2)).card ≤ M - 1 := by
    have := hlt 2; omega
  have h3 : (S.filter (fun x : α => φ x = 3)).card ≤ M - 1 := by
    have := hlt 3; omega
  have hsum : S.card = ∑ c : Fin 4, (S.filter (fun x : α => φ x = c)).card := by
    simpa using (Finset.card_eq_sum_card_fiberwise
      (f := φ) (s := S) (t := (Finset.univ : Finset (Fin 4)))
      (fun x _ => Finset.mem_univ (φ x)))
  rw [Fin.sum_univ_four] at hsum
  omega

private lemma iter_fin4_pigeonhole {m : ℕ}
    (B R : Finset (Fin m)) (M : ℕ) (hM : 1 ≤ M)
    (hcard : 4 ^ B.card * M ≤ R.card)
    (f : Finset (Fin m) → Fin 4) (v : Fin m) :
    ∃ R' : Finset (Fin m), R' ⊆ R ∧ M ≤ R'.card ∧
      ∀ x ∈ B, ∃ c : Fin 4, ∀ z ∈ R', f {x, v, z} = c := by
  induction B using Finset.induction generalizing M with
  | empty =>
    refine ⟨R, Finset.Subset.refl R, by simpa using hcard, ?_⟩
    intro x hx
    exact False.elim (Finset.notMem_empty x hx)
  | @insert a B ha ih =>
    have h4M : 1 ≤ 4 * M := by omega
    have hcard_step : 4 ^ B.card * (4 * M) ≤ R.card := by
      rw [Finset.card_insert_of_notMem ha, pow_succ] at hcard
      linarith
    obtain ⟨R₁, hR₁sub, hR₁card, hR₁const⟩ := ih (4 * M) h4M hcard_step
    obtain ⟨c₀, hc₀⟩ := fin4_fiber_pigeonhole R₁ M hM hR₁card (fun z : Fin m => f {a, v, z})
    refine ⟨R₁.filter (fun z : Fin m => f {a, v, z} = c₀),
      (Finset.filter_subset _ _).trans hR₁sub, hc₀, ?_⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxB
    · refine ⟨c₀, fun z hz => (Finset.mem_filter.mp hz).2⟩
    · obtain ⟨cx, hcx⟩ := hR₁const x hxB
      exact ⟨cx, fun z hz => hcx z (Finset.mem_filter.mp hz).1⟩

private lemma erdos_rado_step_loop {m r : ℕ} (f : Finset (Fin m) → Fin 4) :
    ∀ t : ℕ, t ≤ r →
      ∀ (A R : Finset (Fin m)),
        A.card = t →
        (∀ a ∈ A, ∀ z ∈ R, a < z) →
        (∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A ∪ R, ∀ z' ∈ A ∪ R,
          x < y → y < z → y < z' → f {x, y, z} = f {x, y, z'}) →
        5 ^ ((r - t) + r.choose 2 - t.choose 2) ≤ R.card →
        ∃ U : Finset (Fin m), U.card = r ∧
          ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, ∀ z' ∈ U,
            x < y → y < z → y < z' → f {x, y, z} = f {x, y, z'} := by
  intro t htr
  obtain ⟨k, hkt⟩ : ∃ k : ℕ, k = r - t := ⟨r - t, rfl⟩
  induction k generalizing t with
  | zero =>
    intro A R hAcard _ hAcanon _
    have htr_eq : t = r := by omega
    refine ⟨A, hAcard.trans htr_eq, ?_⟩
    intro x hx y hy z hz z' hz' hxy hyz hyz'
    exact hAcanon x hx y hy z (Finset.mem_union_left R hz) z'
      (Finset.mem_union_left R hz') hxy hyz hyz'
  | succ k ih =>
    intro A R hAcard hltAR hAcanon hRcard
    have htlt : t < r := by omega
    have htc_le : t.choose 2 + t ≤ r.choose 2 := by
      have hsucc : (t + 1).choose 2 ≤ r.choose 2 := Nat.choose_le_choose 2 htlt
      rwa [Nat.choose_succ_succ, Nat.choose_one_right, add_comm t] at hsucc
    have hexp_eq :
        (r - t) + r.choose 2 - t.choose 2 =
          1 + t + ((r - (t + 1)) + r.choose 2 - (t + 1).choose 2) := by
      have hsucc : (t + 1).choose 2 = t.choose 2 + t := by
        rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
      omega
    have hexp_pos : 1 ≤ (r - t) + r.choose 2 - t.choose 2 := by omega
    have hRpos : 5 ≤ R.card := by
      calc 5 = 5 ^ 1 := (pow_one 5).symm
        _ ≤ 5 ^ ((r - t) + r.choose 2 - t.choose 2) := Nat.pow_le_pow_right (by decide) hexp_pos
        _ ≤ R.card := hRcard
    have hRne : R.Nonempty := Finset.card_pos.mp (by omega)
    let v : Fin m := R.min' hRne
    have hvR : v ∈ R := R.min'_mem hRne
    have hvnotA : v ∉ A := fun hvA => (lt_irrefl v) (hltAR v hvA v hvR)
    let R₀ : Finset (Fin m) := R.erase v
    have hvlt_R₀ : ∀ z ∈ R₀, v < z := fun z hz =>
      lt_of_le_of_ne (R.min'_le z (Finset.mem_erase.mp hz).2) (Finset.mem_erase.mp hz).1.symm
    let E' : ℕ := (r - (t + 1)) + r.choose 2 - (t + 1).choose 2
    have hMpos : 1 ≤ 5 ^ E' := Nat.one_le_pow E' 5 (by decide)
    have hR₀_card : 4 ^ A.card * 5 ^ E' ≤ R₀.card := by
      have h45 : 4 ^ t ≤ 5 ^ t := Nat.pow_le_pow_left (by decide) t
      have hmul1 : 4 ^ t * 5 ^ E' ≤ 5 ^ t * 5 ^ E' := Nat.mul_le_mul_right _ h45
      have hpow_split : 5 ^ ((r - t) + r.choose 2 - t.choose 2) = 5 * (5 ^ t * 5 ^ E') := by
        rw [hexp_eq, pow_add, pow_add, pow_one, mul_assoc]
      have hR₀_eq : R₀.card + 1 = R.card := Finset.card_erase_add_one hvR
      rw [hAcard]
      have : 5 * (5 ^ t * 5 ^ E') ≤ R₀.card + 1 := by linarith [hRcard, hpow_split]
      have : 1 ≤ 5 ^ t * 5 ^ E' := Nat.mul_pos (Nat.one_le_pow t 5 (by decide)) hMpos
      omega
    obtain ⟨R₁, hR₁sub, hR₁card, hR₁const⟩ :=
      iter_fin4_pigeonhole A R₀ (5 ^ E') hMpos hR₀_card f v
    let A' : Finset (Fin m) := insert v A
    have hA'card : A'.card = t + 1 := by
      rw [Finset.card_insert_of_notMem hvnotA, hAcard]
    have hltA'R₁ : ∀ a ∈ A', ∀ z ∈ R₁, a < z := by
      intro a ha z hz
      have hz₀ : z ∈ R₀ := hR₁sub hz
      rcases Finset.mem_insert.mp ha with rfl | haA
      · exact hvlt_R₀ z hz₀
      · exact hltAR a haA z (Finset.mem_erase.mp hz₀).2
    have hsub_union : A' ∪ R₁ ⊆ A ∪ R := by
      intro w hw
      rcases Finset.mem_union.mp hw with hwA' | hwR₁
      · rcases Finset.mem_insert.mp hwA' with rfl | hwA
        · exact Finset.mem_union_right A hvR
        · exact Finset.mem_union_left R hwA
      · exact Finset.mem_union_right A (Finset.mem_erase.mp (hR₁sub hwR₁)).2
    have hA'canon : ∀ x ∈ A', ∀ y ∈ A', ∀ z ∈ A' ∪ R₁, ∀ z' ∈ A' ∪ R₁,
        x < y → y < z → y < z' → f {x, y, z} = f {x, y, z'} := by
      intro x hx y hy z hz z' hz' hxy hyz hyz'
      rcases Finset.mem_insert.mp hx with rfl | hxA
      · exfalso
        rcases Finset.mem_insert.mp hy with rfl | hyA
        · exact lt_irrefl v hxy
        · exact lt_asymm hxy (hltAR y hyA v hvR)
      · rcases Finset.mem_insert.mp hy with rfl | hyA
        · have hzR₁ : z ∈ R₁ := by
            rcases Finset.mem_union.mp hz with hzA' | hzR₁
            · exfalso
              rcases Finset.mem_insert.mp hzA' with rfl | hzA
              · exact lt_irrefl v hyz
              · exact lt_asymm hyz (hltAR z hzA v hvR)
            · exact hzR₁
          have hz'R₁ : z' ∈ R₁ := by
            rcases Finset.mem_union.mp hz' with hz'A' | hz'R₁
            · exfalso
              rcases Finset.mem_insert.mp hz'A' with rfl | hz'A
              · exact lt_irrefl v hyz'
              · exact lt_asymm hyz' (hltAR z' hz'A v hvR)
            · exact hz'R₁
          obtain ⟨c, hc⟩ := hR₁const x hxA
          exact (hc z hzR₁).trans (hc z' hz'R₁).symm
        · exact hAcanon x hxA y hyA z (hsub_union hz) z' (hsub_union hz') hxy hyz hyz'
    exact ih (t + 1) (by omega) (by omega) A' R₁ hA'card hltA'R₁ hA'canon hR₁card

private theorem erdos_rado_left_canonical {m r : ℕ} (hm : 5 ^ (r ^ 2) ≤ m)
    (f : Finset (Fin m) → Fin 4) :
    ∃ U : Finset (Fin m), U.card = r ∧
      ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, ∀ z' ∈ U,
        x < y → y < z → y < z' → f {x, y, z} = f {x, y, z'} := by
  by_cases hr0 : r = 0
  · subst hr0
    exact ⟨∅, rfl, fun x hx => False.elim (Finset.notMem_empty x hx)⟩
  · have hexp_le : r + r.choose 2 ≤ r ^ 2 := by
      have h2 : 2 * r + 2 * r.choose 2 ≤ 2 * r ^ 2 := by
        have hch : 2 * r.choose 2 = r * (r - 1) := by
          rw [Nat.choose_two_right, mul_comm 2]
          exact Nat.div_mul_cancel (Nat.even_mul_pred_self r).two_dvd
        have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
        zify [hr1] at hch ⊢
        nlinarith
      omega
    have hcard0 : 5 ^ ((r - 0) + r.choose 2 - (0 : ℕ).choose 2) ≤ (Finset.univ : Finset (Fin m)).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      simpa using (Nat.pow_le_pow_right (by decide) hexp_le).trans hm
    exact erdos_rado_step_loop f 0 (Nat.zero_le r) ∅ Finset.univ rfl
      (fun a ha => False.elim (Finset.notMem_empty a ha))
      (fun x hx => False.elim (Finset.notMem_empty x hx))
      hcard0

private lemma graph4_erdos_szekeres {m : ℕ} (g : Fin m → Fin m → Fin 4) :
    ∀ N : ℕ, ∀ s0 s1 s2 s3 : ℕ, s0 + s1 + s2 + s3 = N →
      ∀ V : Finset (Fin m), 5 ^ N ≤ V.card →
        ∃ c : Fin 4, ∃ K : Finset (Fin m), K ⊆ V ∧
          K.card = (if c = 0 then s0 else if c = 1 then s1 else if c = 2 then s2 else s3) ∧
          ∀ u ∈ K, ∀ v ∈ K, u < v → g u v = c := by
  intro N
  induction N with
  | zero =>
    intro s0 s1 s2 s3 hsum V _
    have hs0 : s0 = 0 := by omega
    refine ⟨0, ∅, Finset.empty_subset V, by simp [hs0], ?_⟩
    intro u hu
    exact False.elim (Finset.notMem_empty u hu)
  | succ N ih =>
    intro s0 s1 s2 s3 hsum V hVcard
    by_cases hzero : s0 = 0 ∨ s1 = 0 ∨ s2 = 0 ∨ s3 = 0
    · rcases hzero with rfl | rfl | rfl | rfl
      · exact ⟨0, ∅, Finset.empty_subset V, by simp, fun u hu => False.elim (Finset.notMem_empty u hu)⟩
      · exact ⟨1, ∅, Finset.empty_subset V, by simp, fun u hu => False.elim (Finset.notMem_empty u hu)⟩
      · exact ⟨2, ∅, Finset.empty_subset V, by simp, fun u hu => False.elim (Finset.notMem_empty u hu)⟩
      · exact ⟨3, ∅, Finset.empty_subset V, by simp, fun u hu => False.elim (Finset.notMem_empty u hu)⟩
    · push Not at hzero
      rcases hzero with ⟨hs0, hs1, hs2, hs3⟩
      have hVpos : 5 ≤ V.card := by
        calc 5 = 5 ^ 1 := (pow_one 5).symm
          _ ≤ 5 ^ (N + 1) := Nat.pow_le_pow_right (by decide) (by omega)
          _ ≤ V.card := hVcard
      have hVne : V.Nonempty := Finset.card_pos.mp (by omega)
      let v : Fin m := V.min' hVne
      have hvV : v ∈ V := V.min'_mem hVne
      let V' : Finset (Fin m) := V.erase v
      have hvlt : ∀ w ∈ V', v < w := fun w hw =>
        lt_of_le_of_ne (V.min'_le w (Finset.mem_erase.mp hw).2) (Finset.mem_erase.mp hw).1.symm
      have hM : 1 ≤ 5 ^ N := Nat.one_le_pow N 5 (by decide)
      have hV'card : 4 * 5 ^ N ≤ V'.card := by
        have h1 : V'.card + 1 = V.card := Finset.card_erase_add_one hvV
        have h2 : 5 ^ (N + 1) = 5 * 5 ^ N := by rw [pow_succ, mul_comm]
        omega
      obtain ⟨c₀, hc₀⟩ := fin4_fiber_pigeonhole V' (5 ^ N) hM hV'card (fun w : Fin m => g v w)
      let W : Finset (Fin m) := V'.filter (fun w : Fin m => g v w = c₀)
      have hWsubV : W ⊆ V := (Finset.filter_subset _ _).trans (Finset.erase_subset v V)
      have hvnotW : v ∉ W := fun hvW =>
        (Finset.mem_erase.mp (Finset.mem_filter.mp hvW).1).1 rfl
      fin_cases c₀
      · obtain ⟨c, K, hKW, hKcard, hKmono⟩ :=
          ih (s0 - 1) s1 s2 s3 (by omega) W hc₀
        by_cases hc : c = 0
        · subst hc
          refine ⟨0, insert v K, Finset.insert_subset hvV (hKW.trans hWsubV), ?_, ?_⟩
          · rw [Finset.card_insert_of_notMem (fun hvK => hvnotW (hKW hvK))]
            simp at hKcard ⊢
            omega
          · intro x hx y hy hxy
            rcases Finset.mem_insert.mp hx with rfl | hxK
            · rcases Finset.mem_insert.mp hy with rfl | hyK
              · exact False.elim (lt_irrefl v hxy)
              · exact (Finset.mem_filter.mp (hKW hyK)).2
            · rcases Finset.mem_insert.mp hy with rfl | hyK
              · exact False.elim (lt_asymm hxy (hvlt x (Finset.mem_filter.mp (hKW hxK)).1))
              · exact hKmono x hxK y hyK hxy
        · refine ⟨c, K, hKW.trans hWsubV, ?_, hKmono⟩
          simpa [hc] using hKcard
      · obtain ⟨c, K, hKW, hKcard, hKmono⟩ :=
          ih s0 (s1 - 1) s2 s3 (by omega) W hc₀
        by_cases hc : c = 1
        · subst hc
          refine ⟨1, insert v K, Finset.insert_subset hvV (hKW.trans hWsubV), ?_, ?_⟩
          · rw [Finset.card_insert_of_notMem (fun hvK => hvnotW (hKW hvK))]
            simp at hKcard ⊢
            omega
          · intro x hx y hy hxy
            rcases Finset.mem_insert.mp hx with rfl | hxK
            · rcases Finset.mem_insert.mp hy with rfl | hyK
              · exact False.elim (lt_irrefl v hxy)
              · exact (Finset.mem_filter.mp (hKW hyK)).2
            · rcases Finset.mem_insert.mp hy with rfl | hyK
              · exact False.elim (lt_asymm hxy (hvlt x (Finset.mem_filter.mp (hKW hxK)).1))
              · exact hKmono x hxK y hyK hxy
        · refine ⟨c, K, hKW.trans hWsubV, ?_, hKmono⟩
          simpa [hc] using hKcard
      · obtain ⟨c, K, hKW, hKcard, hKmono⟩ :=
          ih s0 s1 (s2 - 1) s3 (by omega) W hc₀
        by_cases hc : c = 2
        · subst hc
          refine ⟨2, insert v K, Finset.insert_subset hvV (hKW.trans hWsubV), ?_, ?_⟩
          · rw [Finset.card_insert_of_notMem (fun hvK => hvnotW (hKW hvK))]
            simp at hKcard ⊢
            omega
          · intro x hx y hy hxy
            rcases Finset.mem_insert.mp hx with rfl | hxK
            · rcases Finset.mem_insert.mp hy with rfl | hyK
              · exact False.elim (lt_irrefl v hxy)
              · exact (Finset.mem_filter.mp (hKW hyK)).2
            · rcases Finset.mem_insert.mp hy with rfl | hyK
              · exact False.elim (lt_asymm hxy (hvlt x (Finset.mem_filter.mp (hKW hxK)).1))
              · exact hKmono x hxK y hyK hxy
        · refine ⟨c, K, hKW.trans hWsubV, ?_, hKmono⟩
          simpa [hc] using hKcard
      · obtain ⟨c, K, hKW, hKcard, hKmono⟩ :=
          ih s0 s1 s2 (s3 - 1) (by omega) W hc₀
        by_cases hc : c = 3
        · subst hc
          refine ⟨3, insert v K, Finset.insert_subset hvV (hKW.trans hWsubV), ?_, ?_⟩
          · rw [Finset.card_insert_of_notMem (fun hvK => hvnotW (hKW hvK))]
            simp at hKcard ⊢
            omega
          · intro x hx y hy hxy
            rcases Finset.mem_insert.mp hx with rfl | hxK
            · rcases Finset.mem_insert.mp hy with rfl | hyK
              · exact False.elim (lt_irrefl v hxy)
              · exact (Finset.mem_filter.mp (hKW hyK)).2
            · rcases Finset.mem_insert.mp hy with rfl | hyK
              · exact False.elim (lt_asymm hxy (hvlt x (Finset.mem_filter.mp (hKW hxK)).1))
              · exact hKmono x hxK y hyK hxy
        · refine ⟨c, K, hKW.trans hWsubV, ?_, hKmono⟩
          fin_cases c <;> simp_all

private lemma finset_card_three_ordered {α : Type*} [LinearOrder α]
    {e : Finset α} (he : e.card = 3) :
    ∃ x y z : α, x < y ∧ y < z ∧ e = {x, y, z} := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp he
  rcases lt_or_gt_of_ne hab with h1 | h1
  · rcases lt_or_gt_of_ne hbc with h2 | h2
    · exact ⟨a, b, c, h1, h2, rfl⟩
    · rcases lt_or_gt_of_ne hac with h3 | h3
      · refine ⟨a, c, b, h3, h2, ?_⟩; ext w; simp; tauto
      · refine ⟨c, a, b, h3, h1, ?_⟩; ext w; simp; tauto
  · rcases lt_or_gt_of_ne hac with h2 | h2
    · refine ⟨b, a, c, h1, h2, ?_⟩; ext w; simp; tauto
    · rcases lt_or_gt_of_ne hbc with h3 | h3
      · refine ⟨b, c, a, h3, h2, ?_⟩; ext w; simp; tauto
      · refine ⟨c, b, a, h3, h1, ?_⟩; ext w; simp; tauto

private theorem clique_of_left_pair_canonical {m k : ℕ}
    {U : Finset (Fin m)} (hcard : 5 ^ (4 * k) + 1 ≤ U.card)
    (f : Finset (Fin m) → Fin 4)
    (hcanon : ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, ∀ z' ∈ U,
      x < y → y < z → y < z' → f {x, y, z} = f {x, y, z'}) :
    ∃ S : Finset (Fin m), S ⊆ U ∧ S.card = k ∧
      ∃ b : Fin 4, ∀ e : Finset (Fin m), e ⊆ S → e.card = 3 → f e = b := by
  have hUne : U.Nonempty := Finset.card_pos.mp (by
    have := Nat.one_le_pow (4 * k) 5 (by decide); omega)
  let zmax : Fin m := U.max' hUne
  have hzmaxU : zmax ∈ U := U.max'_mem hUne
  let U' : Finset (Fin m) := U.erase zmax
  have hU'card : 5 ^ (4 * k) ≤ U'.card := by
    have := Finset.card_erase_add_one hzmaxU
    dsimp [U']
    omega
  have hzmax_gt : ∀ w ∈ U', w < zmax := fun w hw =>
    lt_of_le_of_ne (U.le_max' w (Finset.mem_erase.mp hw).2) (Finset.mem_erase.mp hw).1
  obtain ⟨b, S, hSU', hScard, hSmono⟩ :=
    graph4_erdos_szekeres (fun x y : Fin m => f {x, y, zmax}) (4 * k) k k k k (by omega) U' hU'card
  have hScard_eq : S.card = k := by
    fin_cases b <;> simpa using hScard
  have hSU : S ⊆ U := hSU'.trans (Finset.erase_subset zmax U)
  refine ⟨S, hSU, hScard_eq, b, ?_⟩
  intro e heS he3
  obtain ⟨x, y, z, hxy, hyz, rfl⟩ := finset_card_three_ordered he3
  have hxS : x ∈ S := heS (by simp)
  have hyS : y ∈ S := heS (by simp)
  have hzS : z ∈ S := heS (by simp)
  have hzzmax : z < zmax := hzmax_gt z (hSU' hzS)
  have hyzmax : y < zmax := hyz.trans hzzmax
  have hcanon_eq := hcanon x (hSU hxS) y (hSU hyS) z (hSU hzS) zmax hzmaxU hxy hyz hyzmax
  exact hcanon_eq.trans (hSmono x hxS y hyS hxy)

private theorem four_color_tower_upper_nat {m k : ℕ} (hm : 2 ^ (2 ^ (26 * k)) ≤ m) :
    ∀ f : Finset (Fin m) → Fin 4,
      ∃ S : Finset (Fin m), S.card = k ∧
        ∃ b : Fin 4, ∀ e : Finset (Fin m), e ⊆ S → e.card = 3 → f e = b := by
  intro f
  by_cases hk0 : k = 0
  · subst hk0
    exact ⟨∅, rfl, 0, fun e _ he3 => by simp [Finset.subset_empty.mp ‹e ⊆ ∅›] at he3⟩
  · let R : ℕ := 5 ^ (4 * k) + 1
    have hR_le : R ≤ 2 ^ (11 * k) := by
      have h5_4 : 5 ^ 4 ≤ 2 ^ 10 := by decide
      have hpow1 : 5 ^ (4 * k) ≤ 2 ^ (10 * k) := by
        rw [pow_mul, pow_mul]
        exact Nat.pow_le_pow_left h5_4 k
      have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      have hpow2 : 2 ^ (10 * k) + 1 ≤ 2 * 2 ^ (10 * k) := by
        have : 1 ≤ 2 ^ (10 * k) := Nat.one_le_pow _ 2 (by decide)
        omega
      have hpow3 : 2 * 2 ^ (10 * k) ≤ 2 ^ (11 * k) := by
        have : 10 * k + 1 ≤ 11 * k := by omega
        calc 2 * 2 ^ (10 * k) = 2 ^ (10 * k + 1) := by rw [pow_succ, mul_comm]
          _ ≤ 2 ^ (11 * k) := Nat.pow_le_pow_right (by decide) this
      dsimp [R]
      omega
    have hR2 : 3 * R ^ 2 ≤ 2 ^ (26 * k) := by
      have hsq : R ^ 2 ≤ 2 ^ (22 * k) := by
        calc R ^ 2 ≤ (2 ^ (11 * k)) ^ 2 := Nat.pow_le_pow_left hR_le 2
          _ = 2 ^ (22 * k) := by rw [← pow_mul]; ring_nf
      calc 3 * R ^ 2 ≤ 4 * 2 ^ (22 * k) := by omega
        _ = 2 ^ (22 * k + 2) := by rw [pow_add, mul_comm]; norm_num
        _ ≤ 2 ^ (26 * k) := Nat.pow_le_pow_right (by decide) (by omega)
    have h5R2 : 5 ^ (R ^ 2) ≤ m := by
      calc 5 ^ (R ^ 2) ≤ (2 ^ 3) ^ (R ^ 2) := Nat.pow_le_pow_left (by decide) (R ^ 2)
        _ = 2 ^ (3 * R ^ 2) := (pow_mul 2 3 (R ^ 2)).symm
        _ ≤ 2 ^ (2 ^ (26 * k)) := Nat.pow_le_pow_right (by decide) hR2
        _ ≤ m := hm
    obtain ⟨U, hUcard, hUcanon⟩ := erdos_rado_left_canonical h5R2 f
    obtain ⟨S, _, hScard, b, hSmono⟩ :=
      clique_of_left_pair_canonical (by omega : 5 ^ (4 * k) + 1 ≤ U.card) f hUcanon
    exact ⟨S, hScard, b, hSmono⟩

private theorem hypergraphRamsey3_mem_upper (n : ℕ) :
    2 ^ (2 ^ (26 * n)) ∈ { m : ℕ | ∀ c : Finset (Fin m) → Bool,
      ∃ S : Finset (Fin m), S.card = n ∧
        ∃ color : Bool, ∀ e : Finset (Fin m), e ⊆ S → e.card = 3 → c e = color } := by
  intro c
  let emb : Bool → Fin 4 := fun b => if b then 1 else 0
  obtain ⟨S, hScard, b, hSmono⟩ :=
    four_color_tower_upper_nat (le_refl (2 ^ (2 ^ (26 * n)))) (fun e => emb (c e))
  by_cases hn3 : 3 ≤ n
  · obtain ⟨e₀, he₀S, he₀3⟩ := Finset.exists_subset_card_eq (by omega : 3 ≤ S.card)
    have hb : emb (c e₀) = b := hSmono e₀ he₀S he₀3
    refine ⟨S, hScard, c e₀, fun e heS he3 => ?_⟩
    have hce : emb (c e) = emb (c e₀) := (hSmono e heS he3).trans hb.symm
    cases h1 : c e <;> cases h2 : c e₀ <;> simp [emb, h1, h2] at hce ⊢
  · refine ⟨S, hScard, false, fun e heS he3 => ?_⟩
    have := Finset.card_le_card heS
    omega

private theorem hypergraphRamsey3_spec (n : ℕ) :
    ∀ c : Finset (Fin (hypergraphRamsey 3 n)) → Bool,
      ∃ S : Finset (Fin (hypergraphRamsey 3 n)), S.card = n ∧
        ∃ color : Bool, ∀ e : Finset (Fin (hypergraphRamsey 3 n)),
          e ⊆ S → e.card = 3 → c e = color :=
  Nat.sInf_mem ⟨2 ^ (2 ^ (26 * n)), hypergraphRamsey3_mem_upper n⟩

private theorem hypergraphRamsey3_le_tower (n : ℕ) :
    hypergraphRamsey 3 n ≤ 2 ^ (2 ^ (26 * n)) :=
  Nat.sInf_le (hypergraphRamsey3_mem_upper n)

private theorem hypergraphRamsey3_gt_of_avoiding {m n : ℕ}
    (havoid : ∃ c : Finset (Fin m) → Bool,
      ∀ S : Finset (Fin m), S.card = n →
        ∀ color : Bool, ¬ (∀ e : Finset (Fin m), e ⊆ S → e.card = 3 → c e = color)) :
    m < hypergraphRamsey 3 n := by
  by_contra! hle
  obtain ⟨c, hc⟩ := havoid
  let ι : Fin (hypergraphRamsey 3 n) ↪ Fin m := Fin.castLEEmb hle
  obtain ⟨S, hScard, color, hSmono⟩ := hypergraphRamsey3_spec n (fun e => c (e.map ι))
  apply hc (S.map ι) (by rw [Finset.card_map, hScard]) color
  intro e he he3
  let pre : Finset (Fin (hypergraphRamsey 3 n)) := S.filter (fun y => ι y ∈ e)
  have hmap : pre.map ι = e := by
    ext x
    simp only [pre, Finset.mem_map, Finset.mem_filter]
    constructor
    · rintro ⟨y, ⟨_, hy⟩, rfl⟩; exact hy
    · intro hx
      rcases Finset.mem_map.mp (he hx) with ⟨y, hyS, rfl⟩
      exact ⟨y, ⟨hyS, hx⟩, rfl⟩
  have hpre_card : pre.card = 3 := by
    have := Finset.card_map ι (s := pre)
    rw [hmap] at this
    omega
  simpa [hmap] using hSmono pre (Finset.filter_subset _ _) hpre_card

private theorem erdos_1947_hypergraph3_seed (m n : ℕ)
    (hsize : 2 * m.choose n < 2 ^ n.choose 3) :
    ∃ c : Finset (Fin m) → Bool,
      ∀ S : Finset (Fin m), S.card = n →
        ∀ color : Bool, ¬ (∀ e : Finset (Fin m), e ⊆ S → e.card = 3 → c e = color) := by
  classical
  by_cases hsmall : m < n
  · refine ⟨fun _ => false, fun S hScard _ _ => ?_⟩
    have := Finset.card_le_univ S
    rw [Fintype.card_fin, hScard] at this
    omega
  · let E : Finset (Finset (Fin m)) := (Finset.univ : Finset (Fin m)).powersetCard 3
    let F : Finset (Finset (Fin m)) := (Finset.univ : Finset (Fin m)).powersetCard n
    let inside : Finset (Fin m) → Finset (Finset (Fin m)) := fun S => S.powersetCard 3
    let free : Finset (Fin m) → Finset (Finset (Finset (Fin m))) := fun S => (E \ inside S).powerset
    let bad : Finset (Fin m) → Finset (Finset (Finset (Fin m))) :=
      fun S => free S ∪ (free S).image (fun G => G ∪ inside S)
    have hcap : ∀ S ∈ F, (bad S).card ≤ 2 * 2 ^ (E.card - n.choose 3) := by
      intro S hS
      obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hS
      have hins : inside S ⊆ E := Finset.powersetCard_mono hsub
      have hfree : (free S).card = 2 ^ (E.card - n.choose 3) := by
        simp only [free, Finset.card_powerset, Finset.card_sdiff_of_subset hins,
          inside, Finset.card_powersetCard, hcard]
      have hunion := Finset.card_union_le (free S) ((free S).image (fun G => G ∪ inside S))
      have himg : ((free S).image (fun G => G ∪ inside S)).card ≤ (free S).card := Finset.card_image_le
      dsimp only [bad]
      omega
    have hallbad := Finset.card_biUnion_le_card_mul F bad _ hcap
    have hnE : n.choose 3 ≤ E.card := by
      simpa [E, Fintype.card_fin] using Nat.choose_le_choose 3 (Nat.le_of_not_gt hsmall)
    have hcount : (F.biUnion bad).card < E.powerset.card := by
      apply lt_of_le_of_lt hallbad
      rw [Finset.card_powerset]
      have h := Nat.mul_lt_mul_of_pos_right hsize (show 0 < 2 ^ (E.card - n.choose 3) by positivity)
      rw [← pow_add, Nat.add_sub_of_le hnE] at h
      simpa [F, Fintype.card_fin, mul_left_comm, mul_comm, mul_assoc] using h
    obtain ⟨G, hG, hgood⟩ := Finset.exists_mem_notMem_of_card_lt_card hcount
    refine ⟨fun e => decide (e ∈ G), fun S hScard color hmono => ?_⟩
    have hSF : S ∈ F := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hScard⟩
    apply hgood
    apply Finset.mem_biUnion.mpr
    refine ⟨S, hSF, ?_⟩
    cases color with
    | false =>
      apply Finset.mem_union_left
      apply Finset.mem_powerset.mpr
      intro e he
      refine Finset.mem_sdiff.mpr ⟨(Finset.mem_powerset.mp hG) he, fun hi => ?_⟩
      obtain ⟨hes, he3⟩ := Finset.mem_powersetCard.mp hi
      exact (of_decide_eq_false (hmono e hes he3)) he
    | true =>
      apply Finset.mem_union_right
      apply Finset.mem_image.mpr
      have hinc : inside S ⊆ G := fun e hi => by
        obtain ⟨hes, he3⟩ := Finset.mem_powersetCard.mp hi
        exact of_decide_eq_true (hmono e hes he3)
      exact ⟨G \ inside S,
        Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff_left (inside S) (Finset.mem_powerset.mp hG)),
        Finset.sdiff_union_of_subset hinc⟩

private theorem erdos_1947_quadratic_exp_lower {n : ℕ} (hn : 16 ≤ n) :
    2 ^ ((n - 2) ^ 2 / 7) < hypergraphRamsey 3 n := by
  let q : ℕ := (n - 2) ^ 2 / 7
  have h6 : 6 * (1 + n * q) < n * (n - 1) * (n - 2) := by
    have hq : 7 * q ≤ (n - 2) ^ 2 := Nat.mul_div_le ((n - 2) ^ 2) 7
    have hn1 : 1 ≤ n := by omega
    have hn2 : 2 ≤ n := by omega
    zify [hn1, hn2] at hq ⊢
    nlinarith
  have hexp : 1 + q * n < n.choose 3 := by
    have hch : n.choose 3 * 6 = n * (n - 1) * (n - 2) := by
      have h1 := Nat.choose_mul_factorial_mul_factorial (by omega : 3 ≤ n)
      have hfac3 : Nat.factorial 3 = 6 := by decide
      have hstep : Nat.factorial n = n * (n - 1) * (n - 2) * Nat.factorial (n - 3) := by
        obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
        simp [Nat.factorial_succ]
        ring
      have hpos : 0 < Nat.factorial (n - 3) := Nat.factorial_pos (n - 3)
      rw [hfac3] at h1
      nlinarith
    nlinarith
  have hsize : 2 * (2 ^ q).choose n < 2 ^ n.choose 3 := by
    calc 2 * (2 ^ q).choose n ≤ 2 * (2 ^ q) ^ n :=
          Nat.mul_le_mul_left 2 (Nat.choose_le_pow (2 ^ q) n)
      _ = 2 ^ (1 + q * n) := by rw [pow_add, pow_one, pow_mul]
      _ < 2 ^ n.choose 3 := Nat.pow_lt_pow_right (by decide) hexp
  exact hypergraphRamsey3_gt_of_avoiding (erdos_1947_hypergraph3_seed (2 ^ q) n hsize)

private lemma mckay_radziszowski_grid_check :
    ((List.range 12).all fun d =>
      (List.range d).all fun c =>
        (List.range c).all fun b =>
          (List.range b).all fun a =>
            let m : ℕ := 1005765977737097229453470182779341907244041701037171652085311289035
            let b0 := m.testBit (c * (c - 1) * (c - 2) / 6 + b * (b - 1) / 2 + a)
            let b1 := m.testBit (d * (d - 1) * (d - 2) / 6 + b * (b - 1) / 2 + a)
            let b2 := m.testBit (d * (d - 1) * (d - 2) / 6 + c * (c - 1) / 2 + a)
            let b3 := m.testBit (d * (d - 1) * (d - 2) / 6 + c * (c - 1) / 2 + b)
            !(b0 && b1 && b2 && b3) && (b0 || b1 || b2 || b3)) = true := by
  rfl

private theorem mckay_radziszowski_r3_4_ge_13 :
    13 ≤ hypergraphRamsey 3 4 := by
  suffices hlt : 12 < hypergraphRamsey 3 4 by omega
  apply hypergraphRamsey3_gt_of_avoiding
  classical
  let m : ℕ := 1005765977737097229453470182779341907244041701037171652085311289035
  let col : Finset (Fin 12) → Bool := fun e =>
    decide (∃ a ∈ e, ∃ b ∈ e, ∃ c ∈ e, a < b ∧ b < c ∧
      m.testBit (c.val * (c.val - 1) * (c.val - 2) / 6 + b.val * (b.val - 1) / 2 + a.val) = true)
  have hcol_exact : ∀ u v w : Fin 12, u < v → v < w →
      col {u, v, w} = m.testBit (w.val * (w.val - 1) * (w.val - 2) / 6 + v.val * (v.val - 1) / 2 + u.val) := by
    intro u v w huv hvw
    apply Bool.eq_iff_iff.mpr
    simp only [col, decide_eq_true_eq]
    constructor
    · rintro ⟨a, ha, b, hb, c, hc, hab, hbc, hbit⟩
      have hauvw : a = u ∨ a = v ∨ a = w := by simpa using ha
      have hbuvw : b = u ∨ b = v ∨ b = w := by simpa using hb
      have hcuvw : c = u ∨ c = v ∨ c = w := by simpa using hc
      have ha_eq : a = u := by
        rcases hauvw with rfl | rfl | rfl
        · rfl
        · exfalso; rcases hbuvw with rfl | rfl | rfl <;> rcases hcuvw with rfl | rfl | rfl <;> omega
        · exfalso; rcases hbuvw with rfl | rfl | rfl <;> omega
      have hc_eq : c = w := by
        rcases hcuvw with rfl | rfl | rfl
        · exfalso; omega
        · exfalso; subst ha_eq; rcases hbuvw with rfl | rfl | rfl <;> omega
        · rfl
      have hb_eq : b = v := by
        subst ha_eq; subst hc_eq
        rcases hbuvw with rfl | rfl | rfl <;> first | rfl | omega
      subst ha_eq; subst hb_eq; subst hc_eq
      exact hbit
    · intro hbit
      exact ⟨u, by simp, v, by simp, w, by simp, huv, hvw, hbit⟩
  refine ⟨col, fun S hS4 color hmono => ?_⟩
  have hSno0 : S.Nonempty := Finset.card_pos.mp (by omega)
  let u0 : Fin 12 := S.min' hSno0
  have hu0S : u0 ∈ S := S.min'_mem hSno0
  let S1 : Finset (Fin 12) := S.erase u0
  have hS1card : S1.card = 3 := by
    have := Finset.card_erase_add_one hu0S
    dsimp [S1]
    omega
  obtain ⟨u1, u2, u3, hu12, hu23, hS1eq⟩ := finset_card_three_ordered hS1card
  have hu1S1 : u1 ∈ S1 := by rw [hS1eq]; simp
  have hu2S1 : u2 ∈ S1 := by rw [hS1eq]; simp
  have hu3S1 : u3 ∈ S1 := by rw [hS1eq]; simp
  have hu01 : u0 < u1 :=
    lt_of_le_of_ne (S.min'_le u1 (Finset.mem_erase.mp hu1S1).2) (Finset.mem_erase.mp hu1S1).1.symm
  have hu0S' : u0 ∈ S := hu0S
  have hu1S : u1 ∈ S := (Finset.mem_erase.mp hu1S1).2
  have hu2S : u2 ∈ S := (Finset.mem_erase.mp hu2S1).2
  have hu3S : u3 ∈ S := (Finset.mem_erase.mp hu3S1).2
  have hsub012 : ({u0, u1, u2} : Finset (Fin 12)) ⊆ S := by
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  have hsub013 : ({u0, u1, u3} : Finset (Fin 12)) ⊆ S := by
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  have hsub023 : ({u0, u2, u3} : Finset (Fin 12)) ⊆ S := by
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  have hsub123 : ({u1, u2, u3} : Finset (Fin 12)) ⊆ S := by
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  have hc012 : ({u0, u1, u2} : Finset (Fin 12)).card = 3 := by
    have h01 : u0 ≠ u1 := hu01.ne
    have h12 : u1 ≠ u2 := hu12.ne
    have h02 : u0 ≠ u2 := (hu01.trans hu12).ne
    simp [h01, h12, h02]
  have hc013 : ({u0, u1, u3} : Finset (Fin 12)).card = 3 := by
    have h01 : u0 ≠ u1 := hu01.ne
    have h13 : u1 ≠ u3 := (hu12.trans hu23).ne
    have h03 : u0 ≠ u3 := (hu01.trans (hu12.trans hu23)).ne
    simp [h01, h13, h03]
  have hc023 : ({u0, u2, u3} : Finset (Fin 12)).card = 3 := by
    have h02 : u0 ≠ u2 := (hu01.trans hu12).ne
    have h23 : u2 ≠ u3 := hu23.ne
    have h03 : u0 ≠ u3 := (hu01.trans (hu12.trans hu23)).ne
    simp [h02, h23, h03]
  have hc123 : ({u1, u2, u3} : Finset (Fin 12)).card = 3 := by
    have h12 : u1 ≠ u2 := hu12.ne
    have h23 : u2 ≠ u3 := hu23.ne
    have h13 : u1 ≠ u3 := (hu12.trans hu23).ne
    simp [h12, h23, h13]
  have e0 := (hcol_exact u0 u1 u2 hu01 hu12).symm.trans (hmono _ hsub012 hc012)
  have e1 := (hcol_exact u0 u1 u3 hu01 (hu12.trans hu23)).symm.trans (hmono _ hsub013 hc013)
  have e2 := (hcol_exact u0 u2 u3 (hu01.trans hu12) hu23).symm.trans (hmono _ hsub023 hc023)
  have e3 := (hcol_exact u1 u2 u3 hu12 hu23).symm.trans (hmono _ hsub123 hc123)
  have hd_mem : u3.val ∈ List.range 12 := List.mem_range.mpr u3.isLt
  have hc_mem : u2.val ∈ List.range u3.val := List.mem_range.mpr hu23
  have hb_mem : u1.val ∈ List.range u2.val := List.mem_range.mpr hu12
  have ha_mem : u0.val ∈ List.range u1.val := List.mem_range.mpr hu01
  have hgrid := List.all_eq_true.mp
    (List.all_eq_true.mp
      (List.all_eq_true.mp
        (List.all_eq_true.mp mckay_radziszowski_grid_check u3.val hd_mem)
        u2.val hc_mem)
      u1.val hb_mem)
    u0.val ha_mem
  dsimp only at hgrid
  rw [e0, e1, e2, e3] at hgrid
  cases color <;> simp at hgrid

end Pillar1

section Pillar2

private lemma graph2_erdos_1947_seed (d t : ℕ) (hsize : 2 * d.choose t < 2 ^ t.choose 2) :
    ∃ c : ℕ → ℕ → Bool, ∀ S : Finset ℕ, S ⊆ Finset.range d → S.card = t →
      ∀ b : Bool, ¬ (∀ x ∈ S, ∀ y ∈ S, x < y → c x y = b) := by
  classical
  by_cases hsmall : d < t
  · refine ⟨fun _ _ => false, fun S hsub hcard _ _ => ?_⟩
    have := Finset.card_le_card hsub
    simp [hcard] at this
    omega
  · let V : Finset ℕ := Finset.range d
    let E : Finset (Finset ℕ) := V.powersetCard 2
    let F : Finset (Finset ℕ) := V.powersetCard t
    let inside : Finset ℕ → Finset (Finset ℕ) := fun S => S.powersetCard 2
    let free : Finset ℕ → Finset (Finset (Finset ℕ)) := fun S => (E \ inside S).powerset
    let bad : Finset ℕ → Finset (Finset (Finset ℕ)) :=
      fun S => free S ∪ (free S).image (fun G => G ∪ inside S)
    have hcap : ∀ S ∈ F, (bad S).card ≤ 2 * 2 ^ (E.card - t.choose 2) := by
      intro S hS
      obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hS
      have hins : inside S ⊆ E := Finset.powersetCard_mono hsub
      have hfree : (free S).card = 2 ^ (E.card - t.choose 2) := by
        simp only [free, Finset.card_powerset, Finset.card_sdiff_of_subset hins,
          inside, Finset.card_powersetCard, hcard]
      have hun := Finset.card_union_le (free S) ((free S).image (fun G => G ∪ inside S))
      have him := @Finset.card_image_le _ _ (free S) (fun G => G ∪ inside S) _
      dsimp only [bad]
      omega
    have hall := Finset.card_biUnion_le_card_mul F bad _ hcap
    have htE : t.choose 2 ≤ E.card := by
      simpa [E, V] using Nat.choose_le_choose 2 (Nat.le_of_not_gt hsmall)
    have hcount : (F.biUnion bad).card < E.powerset.card := by
      apply lt_of_le_of_lt hall
      rw [Finset.card_powerset]
      have h := Nat.mul_lt_mul_of_pos_right hsize (show 0 < 2 ^ (E.card - t.choose 2) by positivity)
      rw [← pow_add, Nat.add_sub_of_le htE] at h
      simpa [F, V, mul_left_comm, mul_comm, mul_assoc] using h
    obtain ⟨G, hG, hgood⟩ := Finset.exists_mem_notMem_of_card_lt_card hcount
    refine ⟨fun x y => decide ({x, y} ∈ G), fun S hsub hcard b hmono => ?_⟩
    have hSF : S ∈ F := Finset.mem_powersetCard.mpr ⟨hsub, hcard⟩
    have hvals : ∀ e ∈ inside S, decide (e ∈ G) = b := by
      intro e he
      obtain ⟨es, ec⟩ := Finset.mem_powersetCard.mp he
      obtain ⟨x, y, hne, rfl⟩ := Finset.card_eq_two.mp ec
      have hx := es (Finset.mem_insert_self x {y})
      have hy := es (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
      rcases lt_or_gt_of_ne hne with h | h
      · exact hmono x hx y hy h
      · simpa [Finset.pair_comm] using hmono y hy x hx h
    apply hgood
    apply Finset.mem_biUnion.mpr
    refine ⟨S, hSF, ?_⟩
    cases b with
    | false =>
      apply Finset.mem_union_left
      apply Finset.mem_powerset.mpr
      intro e he
      exact Finset.mem_sdiff.mpr ⟨(Finset.mem_powerset.mp hG) he,
        fun hi => (of_decide_eq_false (hvals e hi)) he⟩
    | true =>
      apply Finset.mem_union_right
      apply Finset.mem_image.mpr
      have hinc : inside S ⊆ G := fun e hi => of_decide_eq_true (hvals e hi)
      exact ⟨G \ inside S,
        Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff_left (inside S) (Finset.mem_powerset.mp hG)),
        Finset.sdiff_union_of_subset hinc⟩

private lemma delta_split_props {d x y : ℕ} (hxy : x < y) (hy : y < 2 ^ d) :
    let u := (Finset.range d).sup (fun i : ℕ => if x / 2 ^ i = y / 2 ^ i then 0 else i)
    u < d ∧ x / 2 ^ u < y / 2 ^ u ∧ x / 2 ^ (u + 1) = y / 2 ^ (u + 1) ∧
      (x / 2 ^ u) % 2 = 0 ∧ (y / 2 ^ u) % 2 = 1 := by
  have hd_pos : 0 < d := by
    by_contra hd0
    have hd_eq : d = 0 := by omega
    subst hd_eq
    simp at hy
    omega
  intro u
  have hu_lt : u < d := by
    by_cases hu0 : u = 0
    · omega
    · have hne : (Finset.range d).Nonempty := ⟨0, Finset.mem_range.mpr hd_pos⟩
      obtain ⟨i, hi, hisup⟩ := Finset.exists_mem_eq_sup (Finset.range d) hne
        (fun i : ℕ => if x / 2 ^ i = y / 2 ^ i then 0 else i)
      change u = _ at hisup
      split_ifs at hisup with hdiv
      · omega
      · subst hisup
        exact Finset.mem_range.mp hi
  have hdiv_ne : x / 2 ^ u ≠ y / 2 ^ u := by
    by_cases hu0 : u = 0
    · rw [hu0]; simp [hxy.ne]
    · have hne : (Finset.range d).Nonempty := ⟨0, Finset.mem_range.mpr hd_pos⟩
      obtain ⟨i, _, hisup⟩ := Finset.exists_mem_eq_sup (Finset.range d) hne
        (fun i : ℕ => if x / 2 ^ i = y / 2 ^ i then 0 else i)
      change u = _ at hisup
      split_ifs at hisup with hdiv
      · omega
      · rw [hisup]; exact hdiv
  have hdiv_lt : x / 2 ^ u < y / 2 ^ u :=
    lt_of_le_of_ne (Nat.div_le_div_right hxy.le) hdiv_ne
  have hdiv_succ : x / 2 ^ (u + 1) = y / 2 ^ (u + 1) := by
    by_cases hlt : u + 1 < d
    · by_contra hne
      have hle : (if x / 2 ^ (u + 1) = y / 2 ^ (u + 1) then 0 else u + 1) ≤ u :=
        Finset.le_sup (f := fun i : ℕ => if x / 2 ^ i = y / 2 ^ i then 0 else i)
          (Finset.mem_range.mpr hlt)
      rw [if_neg hne] at hle
      omega
    · have heq : u + 1 = d := by omega
      rw [heq, Nat.div_eq_of_lt (hxy.trans hy), Nat.div_eq_of_lt hy]
  have hquot2 : (x / 2 ^ u) / 2 = (y / 2 ^ u) / 2 := by
    simpa [Nat.div_div_eq_div_mul, pow_succ] using hdiv_succ
  refine ⟨hu_lt, hdiv_lt, hdiv_succ, ?_, ?_⟩ <;> omega

private lemma delta_ultrametric {d x y z : ℕ} (hxy : x < y) (hyz : y < z) (hz : z < 2 ^ d) :
    let δ : ℕ → ℕ → ℕ := fun a b =>
      (Finset.range d).sup (fun i : ℕ => if a / 2 ^ i = b / 2 ^ i then 0 else i)
    δ x y ≠ δ y z ∧ δ x z = max (δ x y) (δ y z) := by
  intro δ
  have h1 := delta_split_props hxy (hyz.trans hz)
  have h2 := delta_split_props hyz hz
  have h3 := delta_split_props (hxy.trans hyz) hz
  change δ x y < d ∧ x / 2 ^ δ x y < y / 2 ^ δ x y ∧
    x / 2 ^ (δ x y + 1) = y / 2 ^ (δ x y + 1) ∧
    (x / 2 ^ δ x y) % 2 = 0 ∧ (y / 2 ^ δ x y) % 2 = 1 at h1
  change δ y z < d ∧ y / 2 ^ δ y z < z / 2 ^ δ y z ∧
    y / 2 ^ (δ y z + 1) = z / 2 ^ (δ y z + 1) ∧
    (y / 2 ^ δ y z) % 2 = 0 ∧ (z / 2 ^ δ y z) % 2 = 1 at h2
  change δ x z < d ∧ x / 2 ^ δ x z < z / 2 ^ δ x z ∧
    x / 2 ^ (δ x z + 1) = z / 2 ^ (δ x z + 1) ∧
    (x / 2 ^ δ x z) % 2 = 0 ∧ (z / 2 ^ δ x z) % 2 = 1 at h3
  rcases h1 with ⟨hu_lt, hxy_div, hxy_succ, _, hy_odd⟩
  rcases h2 with ⟨hv_lt, hyz_div, hyz_succ, hy_even, _⟩
  rcases h3 with ⟨hw_lt, hxz_div, hxz_succ, _, _⟩
  have hne : δ x y ≠ δ y z := by
    intro heq
    rw [heq] at hy_odd
    omega
  refine ⟨hne, ?_⟩
  let M : ℕ := max (δ x y) (δ y z)
  have hM_div_ne : x / 2 ^ M ≠ z / 2 ^ M := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hM_eq : M = δ y z := max_eq_right hlt.le
      have hxy_M : x / 2 ^ M = y / 2 ^ M := by
        obtain ⟨k, hk⟩ : ∃ k, M = (δ x y + 1) + k := ⟨M - (δ x y + 1), by omega⟩
        rw [hk, pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hxy_succ]
      rw [hxy_M, hM_eq]
      exact hyz_div.ne
    · have hM_eq : M = δ x y := max_eq_left hgt.le
      have hyz_M : y / 2 ^ M = z / 2 ^ M := by
        obtain ⟨k, hk⟩ : ∃ k, M = (δ y z + 1) + k := ⟨M - (δ y z + 1), by omega⟩
        rw [hk, pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hyz_succ]
      rw [← hyz_M, hM_eq]
      exact hxy_div.ne
  have hM_le : M ≤ δ x z := by
    have hM_lt : M < d := max_lt hu_lt hv_lt
    have hle := Finset.le_sup (f := fun i : ℕ => if x / 2 ^ i = z / 2 ^ i then 0 else i)
      (Finset.mem_range.mpr hM_lt)
    simpa [hM_div_ne] using hle
  have hxz_le : δ x z ≤ M := by
    by_contra! hgt
    have hxy_w : x / 2 ^ (δ x z) = y / 2 ^ (δ x z) := by
      have : δ x y + 1 ≤ δ x z := by
        have : δ x y ≤ M := le_max_left _ _; omega
      obtain ⟨k, hk⟩ : ∃ k, δ x z = (δ x y + 1) + k := ⟨δ x z - (δ x y + 1), by omega⟩
      rw [hk, pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hxy_succ]
    have hyz_w : y / 2 ^ (δ x z) = z / 2 ^ (δ x z) := by
      have : δ y z + 1 ≤ δ x z := by
        have : δ y z ≤ M := le_max_right _ _; omega
      obtain ⟨k, hk⟩ : ∃ k, δ x z = (δ y z + 1) + k := ⟨δ x z - (δ y z + 1), by omega⟩
      rw [hk, pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hyz_succ]
    exact hxz_div.ne (hxy_w.trans hyz_w)
  omega

private theorem stepping_up_four_color_finite {k d m : ℕ} (hk : 1 ≤ k)
    (hsize : 2 * d.choose (k - 1) < 2 ^ (k - 1).choose 2)
    (hram : ∀ f : Finset (Fin m) → Fin 4,
      ∃ A : Finset (Fin m), A.card = k ∧
        ∃ b : Fin 4, ∀ e : Finset (Fin m), e ⊆ A → e.card = 3 → f e = b) :
    2 ^ d < m := by
  classical
  by_contra! hm
  obtain ⟨c, hseed⟩ := graph2_erdos_1947_seed d (k - 1) hsize
  let δ : ℕ → ℕ → ℕ := fun a b =>
    (Finset.range d).sup (fun i : ℕ => if a / 2 ^ i = b / 2 ^ i then 0 else i)
  let pat : ℕ → ℕ → ℕ → Fin 4 := fun x y z =>
    let u := δ x y
    let v := δ y z
    ⟨(if u < v then 2 else 0) + (if c (min u v) (max u v) then 1 else 0), by
      split_ifs <;> omega⟩
  let paint : Finset (Fin m) → Fin 4 := fun e =>
    if h0 : ∃ a ∈ e, ∃ b ∈ e, ∃ w ∈ e, a < b ∧ b < w then
      let a := e.min' ⟨h0.choose, h0.choose_spec.1⟩
      let e1 := e.erase a
      if h1 : e1.Nonempty then
        let b := e1.min' h1
        let w := e.max' ⟨h0.choose, h0.choose_spec.1⟩
        pat a.val b.val w.val
      else 0
    else 0
  have hpaint_exact : ∀ u v w : Fin m, u < v → v < w →
      paint {u, v, w} = pat u.val v.val w.val := by
    intro u v w huv hvw
    have hex : ∃ a ∈ ({u, v, w} : Finset (Fin m)),
        ∃ b ∈ ({u, v, w} : Finset (Fin m)),
        ∃ z ∈ ({u, v, w} : Finset (Fin m)), a < b ∧ b < z :=
      ⟨u, by simp, v, by simp, w, by simp, huv, hvw⟩
    have hmin : ({u, v, w} : Finset (Fin m)).min' ⟨hex.choose, hex.choose_spec.1⟩ = u := by
      apply le_antisymm
      · exact Finset.min'_le _ u (by simp)
      · have ha := Finset.min'_mem ({u, v, w} : Finset (Fin m)) ⟨hex.choose, hex.choose_spec.1⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with h | h | h <;> omega
    have hmax : ({u, v, w} : Finset (Fin m)).max' ⟨hex.choose, hex.choose_spec.1⟩ = w := by
      apply le_antisymm
      · have hmem := Finset.max'_mem ({u, v, w} : Finset (Fin m)) ⟨hex.choose, hex.choose_spec.1⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h | h <;> omega
      · exact Finset.le_max' _ w (by simp)
    have herase : ({u, v, w} : Finset (Fin m)).erase u = {v, w} := by
      ext z
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hne, rfl | rfl | rfl⟩
        · exact False.elim (hne rfl)
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨huv.ne.symm, Or.inr (Or.inl rfl)⟩
        · exact ⟨(huv.trans hvw).ne.symm, Or.inr (Or.inr rfl)⟩
    have he1_ne : (({u, v, w} : Finset (Fin m)).erase u).Nonempty := by
      rw [herase]; simp
    have hmin2 : (({u, v, w} : Finset (Fin m)).erase u).min' he1_ne = v := by
      have hvw_min : ({v, w} : Finset (Fin m)).min' (by simp) = v := by
        apply le_antisymm (Finset.min'_le _ v (by simp))
        have hmem := Finset.min'_mem ({v, w} : Finset (Fin m)) (by simp)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h <;> omega
      simpa [herase] using hvw_min
    dsimp only [paint]
    rw [dif_pos hex]
    simp only [hmin, hmax]
    rw [dif_pos he1_ne, hmin2]
  obtain ⟨A, hAcard, b, hbmono⟩ := hram paint
  let S : Finset ℕ := A.image Fin.val
  have hScard : S.card = k := (Finset.card_image_of_injective A Fin.val_injective).trans hAcard
  have hSbound : ∀ x ∈ S, x < 2 ^ d := by
    intro x hx
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx
    exact lt_of_lt_of_le u.isLt hm
  have hShom : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x < y → y < z → pat x y z = b := by
    intro x hx y hy z hz hxy hyz
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
    have huv : u < v := hxy
    have hvw : v < w := hyz
    have hsub : ({u, v, w} : Finset (Fin m)) ⊆ A := by
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl <;> assumption
    have hcard3 : ({u, v, w} : Finset (Fin m)).card = 3 := by
      have h1 : u ≠ v := huv.ne
      have h2 : v ≠ w := hvw.ne
      have h3 : u ≠ w := (huv.trans hvw).ne
      simp [h1, h2, h3]
    exact (hpaint_exact u v w huv hvw).symm.trans (hbmono {u, v, w} hsub hcard3)
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  let colBit : Bool := decide (b.val % 2 = 1)
  by_cases hdir : 2 ≤ b.val
  · let a0 : ℕ := S.min' hSne
    have ha0S : a0 ∈ S := S.min'_mem hSne
    let S' : Finset ℕ := S.erase a0
    have hlt_a0 : ∀ x ∈ S', a0 < x := fun x hx =>
      lt_of_le_of_ne (S.min'_le x (Finset.mem_erase.mp hx).2) (Finset.mem_erase.mp hx).1.symm
    let fproj : ℕ → ℕ := fun x => δ a0 x
    have hpair : ∀ x ∈ S', ∀ y ∈ S', x < y →
        fproj x < fproj y ∧ c (fproj x) (fproj y) = colBit := by
      intro x hx y hy hxy
      have hult := delta_ultrametric (hlt_a0 x hx) hxy (hSbound y (Finset.mem_erase.mp hy).2)
      change δ a0 x ≠ δ x y ∧ δ a0 y = max (δ a0 x) (δ x y) at hult
      have hp := hShom a0 ha0S x (Finset.mem_erase.mp hx).2 y (Finset.mem_erase.mp hy).2
        (hlt_a0 x hx) hxy
      have hpval : (if δ a0 x < δ x y then 2 else 0) +
          (if c (min (δ a0 x) (δ x y)) (max (δ a0 x) (δ x y)) then 1 else 0) = b.val :=
        congrArg Fin.val hp
      have hlt_uv : δ a0 x < δ x y := by
        by_contra hnot
        rw [if_neg hnot] at hpval
        split_ifs at hpval <;> omega
      have hmax_eq : δ a0 y = δ x y := hult.2.trans (max_eq_right hlt_uv.le)
      have hcol_eq : c (δ a0 x) (δ x y) = colBit := by
        have hb_lt4 : b.val < 4 := b.isLt
        rw [if_pos hlt_uv, min_eq_left hlt_uv.le, max_eq_right hlt_uv.le] at hpval
        dsimp [colBit]
        cases hcval : c (δ a0 x) (δ x y) <;> rw [hcval] at hpval <;> simp at hpval ⊢ <;> omega
      dsimp [fproj]
      rw [hmax_eq]
      exact ⟨hlt_uv, hcol_eq⟩
    have hinj : Set.InjOn fproj (S' : Set ℕ) := by
      intro x hx y hy heq
      rcases lt_trichotomy x y with h | rfl | h
      · exact False.elim ((hpair x hx y hy h).1.ne heq)
      · rfl
      · exact False.elim ((hpair y hy x hx h).1.ne heq.symm)
    let T : Finset ℕ := S'.image fproj
    have hTsub : T ⊆ Finset.range d := by
      intro u hu
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
      exact Finset.mem_range.mpr
        (delta_split_props (hlt_a0 x hx) (hSbound x (Finset.mem_erase.mp hx).2)).1
    have hTcard : T.card = k - 1 := by
      calc T.card = S'.card := Finset.card_image_of_injOn hinj
        _ = S.card - 1 := Finset.card_erase_of_mem ha0S
        _ = k - 1 := by rw [hScard]
    apply hseed T hTsub hTcard colBit
    intro u hu v hv huv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
    rcases lt_trichotomy x y with h | rfl | h
    · exact (hpair x hx y hy h).2
    · exact False.elim (lt_irrefl _ huv)
    · exact False.elim (lt_asymm huv (hpair y hy x hx h).1)
  · let a0 : ℕ := S.max' hSne
    have ha0S : a0 ∈ S := S.max'_mem hSne
    let S' : Finset ℕ := S.erase a0
    have hgt_a0 : ∀ x ∈ S', x < a0 := fun x hx =>
      lt_of_le_of_ne (S.le_max' x (Finset.mem_erase.mp hx).2) (Finset.mem_erase.mp hx).1
    let fproj : ℕ → ℕ := fun x => δ x a0
    have hpair : ∀ x ∈ S', ∀ y ∈ S', x < y →
        fproj y < fproj x ∧ c (fproj y) (fproj x) = colBit := by
      intro x hx y hy hxy
      have hult := delta_ultrametric hxy (hgt_a0 y hy) (hSbound a0 ha0S)
      change δ x y ≠ δ y a0 ∧ δ x a0 = max (δ x y) (δ y a0) at hult
      have hp := hShom x (Finset.mem_erase.mp hx).2 y (Finset.mem_erase.mp hy).2 a0 ha0S
        hxy (hgt_a0 y hy)
      have hpval : (if δ x y < δ y a0 then 2 else 0) +
          (if c (min (δ x y) (δ y a0)) (max (δ x y) (δ y a0)) then 1 else 0) = b.val :=
        congrArg Fin.val hp
      have hnot_lt : ¬ δ x y < δ y a0 := by
        intro hlt
        rw [if_pos hlt] at hpval
        split_ifs at hpval <;> omega
      have hgt_uv : δ y a0 < δ x y := lt_of_le_of_ne (Nat.le_of_not_lt hnot_lt) hult.1.symm
      have hmax_eq : δ x a0 = δ x y := hult.2.trans (max_eq_left hgt_uv.le)
      have hcol_eq : c (δ y a0) (δ x y) = colBit := by
        have hb_lt4 : b.val < 4 := b.isLt
        rw [if_neg hnot_lt, min_eq_right hgt_uv.le, max_eq_left hgt_uv.le] at hpval
        dsimp [colBit]
        cases hcval : c (δ y a0) (δ x y) <;> rw [hcval] at hpval <;> simp at hpval ⊢ <;> omega
      dsimp [fproj]
      rw [hmax_eq]
      exact ⟨hgt_uv, hcol_eq⟩
    have hinj : Set.InjOn fproj (S' : Set ℕ) := by
      intro x hx y hy heq
      rcases lt_trichotomy x y with h | rfl | h
      · exact False.elim ((hpair x hx y hy h).1.ne heq.symm)
      · rfl
      · exact False.elim ((hpair y hy x hx h).1.ne heq)
    let T : Finset ℕ := S'.image fproj
    have hTsub : T ⊆ Finset.range d := by
      intro u hu
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
      exact Finset.mem_range.mpr
        (delta_split_props (hgt_a0 x hx) (hSbound a0 ha0S)).1
    have hTcard : T.card = k - 1 := by
      calc T.card = S'.card := Finset.card_image_of_injOn hinj
        _ = S.card - 1 := Finset.card_erase_of_mem ha0S
        _ = k - 1 := by rw [hScard]
    apply hseed T hTsub hTcard colBit
    intro u hu v hv huv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
    rcases lt_trichotomy x y with h | rfl | h
    · exact False.elim (lt_asymm huv (hpair x hx y hy h).1)
    · exact False.elim (lt_irrefl _ huv)
    · exact (hpair y hy x hx h).2

private theorem four_color_stepping_up_nat {k m : ℕ} (hk : 16 ≤ k)
    (hram : ∀ f : Finset (Fin m) → Fin 4,
      ∃ A : Finset (Fin m), A.card = k ∧
        ∃ b : Fin 4, ∀ e : Finset (Fin m), e ⊆ A → e.card = 3 → f e = b) :
    2 ^ (2 ^ (k / 8)) < m := by
  let t : ℕ := k - 1
  have ht4 : 4 ≤ t := by dsimp [t]; omega
  have hq : 2 * (k / 8) + 2 ≤ t - 1 := by dsimp [t]; omega
  have hp := Nat.mul_le_mul_left t hq
  have he : 1 + (k / 8) * t < t.choose 2 := by
    rw [Nat.choose_two_right]
    have : 2 * (1 + (k / 8) * t + 1) ≤ t * (t - 1) := by nlinarith
    omega
  have hsize : 2 * (2 ^ (k / 8)).choose t < 2 ^ t.choose 2 := by
    calc 2 * (2 ^ (k / 8)).choose t ≤ 2 * (2 ^ (k / 8)) ^ t :=
          Nat.mul_le_mul_left 2 (Nat.choose_le_pow (2 ^ (k / 8)) t)
      _ = 2 ^ (1 + (k / 8) * t) := by rw [pow_add, pow_one, pow_mul]
      _ < 2 ^ t.choose 2 := Nat.pow_lt_pow_right (by decide) he
  exact stepping_up_four_color_finite (by omega) hsize hram

private theorem random_left_canonical_avoidance_seed {m R : ℕ} (hR : 3 ≤ R)
    (hsize : m.choose R * 2 ^ (R - 1).choose 2 < 2 ^ R.choose 3) :
    ∃ c : Finset (Fin m) → Bool,
      ∀ U : Finset (Fin m), U.card = R →
        ¬ (∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, ∀ z' ∈ U,
          x < y → y < z → y < z' → c {x, y, z} = c {x, y, z'}) := by
  classical
  by_cases hsmall : m < R
  · refine ⟨fun _ => false, fun U hUcard _ => ?_⟩
    have := Finset.card_le_univ U
    rw [Fintype.card_fin, hUcard] at this
    omega
  · let E : Finset (Finset (Fin m)) := (Finset.univ : Finset (Fin m)).powersetCard 3
    let F : Finset (Finset (Fin m)) := (Finset.univ : Finset (Fin m)).powersetCard R
    let bad : Finset (Fin m) → Finset (Finset (Finset (Fin m))) := fun U =>
      E.powerset.filter (fun G : Finset (Finset (Fin m)) =>
        ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, ∀ z' ∈ U,
          x < y → y < z → y < z' → (decide ({x, y, z} ∈ G) = decide ({x, y, z'} ∈ G)))
    have hcap : ∀ U ∈ F, (bad U).card ≤ 2 ^ (E.card - R.choose 3) * 2 ^ (R - 1).choose 2 := by
      intro U hUF
      obtain ⟨hUsub, hUcard⟩ := Finset.mem_powersetCard.mp hUF
      have hUne : U.Nonempty := Finset.card_pos.mp (by omega)
      let zmax : Fin m := U.max' hUne
      have hzmaxU : zmax ∈ U := U.max'_mem hUne
      let U' : Finset (Fin m) := U.erase zmax
      have hU'card : U'.card = R - 1 := by
        rw [Finset.card_erase_of_mem hzmaxU, hUcard]
      let inside : Finset (Finset (Fin m)) := U.powersetCard 3
      have hinsE : inside ⊆ E := Finset.powersetCard_mono hUsub
      let P2 : Finset (Finset (Fin m)) := U'.powersetCard 2
      let tgt : Finset (Finset (Finset (Fin m)) × Finset (Finset (Fin m))) :=
        (E \ inside).powerset ×ˢ P2.powerset
      let φ : Finset (Finset (Fin m)) → Finset (Finset (Fin m)) × Finset (Finset (Fin m)) :=
        fun G => (G \ inside, P2.filter (fun p : Finset (Fin m) => insert zmax p ∈ G))
      have hmaps : Set.MapsTo φ (bad U : Set (Finset (Finset (Fin m))))
          (tgt : Set (Finset (Finset (Fin m)) × Finset (Finset (Fin m)))) := by
        intro G hGbad
        have hGE : G ⊆ E := Finset.mem_powerset.mp (Finset.mem_filter.mp hGbad).1
        refine Finset.mem_product.mpr ⟨?_, Finset.mem_powerset.mpr (Finset.filter_subset _ P2)⟩
        exact Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff_left inside hGE)
      have hinj : Set.InjOn φ (bad U : Set (Finset (Finset (Fin m)))) := by
        intro G₁ hG₁ G₂ hG₂ heq
        have hG₁E : G₁ ⊆ E := Finset.mem_powerset.mp (Finset.mem_filter.mp hG₁).1
        have hG₂E : G₂ ⊆ E := Finset.mem_powerset.mp (Finset.mem_filter.mp hG₂).1
        have hc₁ := (Finset.mem_filter.mp hG₁).2
        have hc₂ := (Finset.mem_filter.mp hG₂).2
        have hfst : G₁ \ inside = G₂ \ inside := congrArg Prod.fst heq
        have hsnd : P2.filter (fun p : Finset (Fin m) => insert zmax p ∈ G₁) =
            P2.filter (fun p : Finset (Fin m) => insert zmax p ∈ G₂) := congrArg Prod.snd heq
        ext e
        by_cases he_in : e ∈ inside
        · obtain ⟨heU, he3⟩ := Finset.mem_powersetCard.mp he_in
          obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp he3
          have hord : ∃ x y z : Fin m, x < y ∧ y < z ∧ ({a, b, c} : Finset (Fin m)) = {x, y, z} := by
            rcases lt_or_gt_of_ne hab with h1 | h1
            · rcases lt_or_gt_of_ne hbc with h2 | h2
              · exact ⟨a, b, c, h1, h2, rfl⟩
              · rcases lt_or_gt_of_ne hac with h3 | h3
                · refine ⟨a, c, b, h3, h2, ?_⟩; ext w; simp; tauto
                · refine ⟨c, a, b, h3, h1, ?_⟩; ext w; simp; tauto
            · rcases lt_or_gt_of_ne hac with h2 | h2
              · refine ⟨b, a, c, h1, h2, ?_⟩; ext w; simp; tauto
              · rcases lt_or_gt_of_ne hbc with h3 | h3
                · refine ⟨b, c, a, h3, h2, ?_⟩; ext w; simp; tauto
                · refine ⟨c, b, a, h3, h1, ?_⟩; ext w; simp; tauto
          obtain ⟨x, y, z, hxy, hyz, heq3⟩ := hord
          rw [heq3] at heU ⊢
          have hxU : x ∈ U := heU (by simp)
          have hyU : y ∈ U := heU (by simp)
          have hzU : z ∈ U := heU (by simp)
          have hzzmax : z ≤ zmax := U.le_max' z hzU
          have hyzmax : y < zmax := lt_of_lt_of_le hyz hzzmax
          have hxzmax : x < zmax := hxy.trans hyzmax
          have hpP2 : ({x, y} : Finset (Fin m)) ∈ P2 := by
            refine Finset.mem_powersetCard.mpr ⟨?_, by simp [hxy.ne]⟩
            intro w hw
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl
            · exact Finset.mem_erase.mpr ⟨hxzmax.ne, hxU⟩
            · exact Finset.mem_erase.mpr ⟨hyzmax.ne, hyU⟩
          have hins_eq : (insert zmax ({x, y} : Finset (Fin m))) = {x, y, zmax} := by
            ext w; simp; tauto
          have hp_iff : {x, y, zmax} ∈ G₁ ↔ {x, y, zmax} ∈ G₂ := by
            have := Finset.ext_iff.mp hsnd {x, y}
            simp only [Finset.mem_filter, hpP2, true_and, hins_eq] at this
            exact this
          have eq1 : decide ({x, y, z} ∈ G₁) = decide ({x, y, zmax} ∈ G₁) :=
            hc₁ x hxU y hyU z hzU zmax hzmaxU hxy hyz hyzmax
          have eq2 : decide ({x, y, z} ∈ G₂) = decide ({x, y, zmax} ∈ G₂) :=
            hc₂ x hxU y hyU z hzU zmax hzmaxU hxy hyz hyzmax
          exact decide_eq_decide.mp ((eq1.trans (decide_eq_decide.mpr hp_iff)).trans eq2.symm)
        · constructor
          · intro heG₁
            have : e ∈ G₁ \ inside := Finset.mem_sdiff.mpr ⟨heG₁, he_in⟩
            rw [hfst] at this
            exact (Finset.mem_sdiff.mp this).1
          · intro heG₂
            have : e ∈ G₂ \ inside := Finset.mem_sdiff.mpr ⟨heG₂, he_in⟩
            rw [← hfst] at this
            exact (Finset.mem_sdiff.mp this).1
      have hcard_le := Finset.card_le_card_of_injOn φ hmaps hinj
      have htgt : tgt.card = 2 ^ (E.card - R.choose 3) * 2 ^ (R - 1).choose 2 := by
        simp only [tgt, Finset.card_product, Finset.card_powerset,
          Finset.card_sdiff_of_subset hinsE, inside, P2, Finset.card_powersetCard,
          hUcard, hU'card]
      exact hcard_le.trans (le_of_eq htgt)
    have hall := Finset.card_biUnion_le_card_mul F bad _ hcap
    have hRE : R.choose 3 ≤ E.card := by
      simpa [E, Fintype.card_fin] using Nat.choose_le_choose 3 (Nat.le_of_not_gt hsmall)
    have hcount : (F.biUnion bad).card < E.powerset.card := by
      apply lt_of_le_of_lt hall
      rw [Finset.card_powerset]
      have hpos : 0 < 2 ^ (E.card - R.choose 3) := by positivity
      have hmul : F.card * (2 ^ (E.card - R.choose 3) * 2 ^ (R - 1).choose 2) =
          (m.choose R * 2 ^ (R - 1).choose 2) * 2 ^ (E.card - R.choose 3) := by
        simp only [F, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
        ring
      rw [hmul]
      calc (m.choose R * 2 ^ (R - 1).choose 2) * 2 ^ (E.card - R.choose 3)
          < 2 ^ R.choose 3 * 2 ^ (E.card - R.choose 3) :=
            Nat.mul_lt_mul_of_pos_right hsize hpos
        _ = 2 ^ E.card := by rw [← pow_add, Nat.add_sub_of_le hRE]
    obtain ⟨G', hG'mem, hG'not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcount
    refine ⟨fun e => decide (e ∈ G'), fun U hUcard hcanon => ?_⟩
    apply hG'not
    apply Finset.mem_biUnion.mpr
    refine ⟨U, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ U, hUcard⟩, ?_⟩
    exact Finset.mem_filter.mpr ⟨hG'mem, hcanon⟩

private theorem random_left_canonical_exp_lower {R : ℕ} (hR : 20 ≤ R) :
    ∃ c : Finset (Fin (2 ^ ((R - 3) ^ 2 / 7))) → Bool,
      ∀ U : Finset (Fin (2 ^ ((R - 3) ^ 2 / 7))), U.card = R →
        ¬ (∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, ∀ z' ∈ U,
          x < y → y < z → y < z' → c {x, y, z} = c {x, y, z'}) := by
  let q : ℕ := (R - 3) ^ 2 / 7
  have hch3 : R.choose 3 * 6 = R * (R - 1) * (R - 2) := by
    have h1 := Nat.choose_mul_factorial_mul_factorial (by omega : 3 ≤ R)
    have hfac3 : Nat.factorial 3 = 6 := by decide
    have hstep : Nat.factorial R = R * (R - 1) * (R - 2) * Nat.factorial (R - 3) := by
      obtain ⟨k, rfl⟩ : ∃ k, R = k + 3 := ⟨R - 3, by omega⟩
      simp [Nat.factorial_succ]
      ring
    have hpos : 0 < Nat.factorial (R - 3) := Nat.factorial_pos (R - 3)
    rw [hfac3] at h1
    nlinarith
  have hch2 : (R - 1).choose 2 * 2 = (R - 1) * (R - 2) := by
    rw [Nat.choose_two_right]
    exact Nat.div_mul_cancel (Nat.even_mul_pred_self (R - 1)).two_dvd
  have hexp : q * R + (R - 1).choose 2 < R.choose 3 := by
    have hq : 7 * q ≤ (R - 3) ^ 2 := Nat.mul_div_le ((R - 3) ^ 2) 7
    have h1 : 1 ≤ R := by omega
    have h2 : 2 ≤ R := by omega
    have h3 : 3 ≤ R := by omega
    zify [h1, h2, h3] at hq hch3 hch2 ⊢
    nlinarith
  have hsize : (2 ^ q).choose R * 2 ^ (R - 1).choose 2 < 2 ^ R.choose 3 := by
    calc (2 ^ q).choose R * 2 ^ (R - 1).choose 2
        ≤ (2 ^ q) ^ R * 2 ^ (R - 1).choose 2 :=
          Nat.mul_le_mul_right _ (Nat.choose_le_pow (2 ^ q) R)
      _ = 2 ^ (q * R + (R - 1).choose 2) := by rw [← pow_mul, pow_add]
      _ < 2 ^ R.choose 3 := Nat.pow_lt_pow_right (by decide) hexp
  exact random_left_canonical_avoidance_seed (by omega) hsize

private theorem offdiag_forces_two_color_ramsey {m r s : ℕ} (hs : 3 ≤ s)
    (hoff : ∀ f : Finset (Fin m) → Fin 4,
      ∃ S : Finset (Fin m), ∃ b : Fin 4,
        S.card = (if b.val < 2 then r else s) ∧
        ∀ e : Finset (Fin m), e ⊆ S → e.card = 3 → f e = b) :
    ∀ c : Finset (Fin m) → Bool,
      ∃ S : Finset (Fin m), S.card = r ∧
        ∃ color : Bool, ∀ e : Finset (Fin m), e ⊆ S → e.card = 3 → c e = color := by
  intro c
  let emb : Bool → Fin 4 := fun b => if b then 1 else 0
  obtain ⟨S, b, hScard, hSmono⟩ := hoff (fun e => emb (c e))
  by_cases hb2 : b.val < 2
  · rw [if_pos hb2] at hScard
    by_cases hr3 : 3 ≤ r
    · obtain ⟨e₀, he₀S, he₀3⟩ := Finset.exists_subset_card_eq (by omega : 3 ≤ S.card)
      have hb_eq : emb (c e₀) = b := hSmono e₀ he₀S he₀3
      refine ⟨S, hScard, c e₀, fun e heS he3 => ?_⟩
      have hce : emb (c e) = emb (c e₀) := (hSmono e heS he3).trans hb_eq.symm
      cases h1 : c e <;> cases h2 : c e₀ <;> simp [emb, h1, h2] at hce ⊢
    · refine ⟨S, hScard, false, fun e heS he3 => ?_⟩
      have := Finset.card_le_card heS
      omega
  · exfalso
    rw [if_neg hb2] at hScard
    obtain ⟨e₀, he₀S, he₀3⟩ := Finset.exists_subset_card_eq (by omega : 3 ≤ S.card)
    have hb_eq : emb (c e₀) = b := hSmono e₀ he₀S he₀3
    have hlt2 : (emb (c e₀)).val < 2 := by cases c e₀ <;> decide
    rw [hb_eq] at hlt2
    exact hb2 hlt2

private theorem klein_four_packing_or_monochromatic {m : ℕ}
    (W : Finset (Fin m)) (f : Finset (Fin m) → Fin 4)
    (bmaj bmin : Bool)
    (hmaj : ∀ e : Finset (Fin m), e ⊆ W → e.card = 3 → decide (2 ≤ (f e).val) = bmaj)
    (budget : ℕ) :
    (∃ P : Finset (Finset (Fin m)), budget < P.card ∧
      (∀ e ∈ P, e ⊆ W ∧ e.card = 3 ∧ decide ((f e).val % 2 = 1) = bmin) ∧
      (P : Set (Finset (Fin m))).Pairwise Disjoint) ∨
    (∃ S : Finset (Fin m), S ⊆ W ∧ W.card ≤ S.card + 3 * budget ∧
      ∃ b : Fin 4, ∀ e : Finset (Fin m), e ⊆ S → e.card = 3 → f e = b) := by
  classical
  let elig : Finset (Finset (Fin m)) :=
    W.powerset.filter (fun e : Finset (Fin m) => e.card = 3 ∧ decide ((f e).val % 2 = 1) = bmin)
  let families : Finset (Finset (Finset (Fin m))) :=
    elig.powerset.filter (fun P : Finset (Finset (Fin m)) =>
      (P : Set (Finset (Fin m))).Pairwise Disjoint)
  have hempty : ∅ ∈ families := by simp [families]
  obtain ⟨P, hPmem, hPmax⟩ := Finset.exists_max_image families Finset.card ⟨∅, hempty⟩
  obtain ⟨hPsub_pow, hPdisj⟩ := Finset.mem_filter.mp hPmem
  have hPelig : P ⊆ elig := Finset.mem_powerset.mp hPsub_pow
  have hPinfo : ∀ e ∈ P, e ⊆ W ∧ e.card = 3 ∧ decide ((f e).val % 2 = 1) = bmin := by
    intro e heP
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp (hPelig heP)
    exact ⟨Finset.mem_powerset.mp h1, h2⟩
  by_cases hmany : budget < P.card
  · exact Or.inl ⟨P, hmany, hPinfo, hPdisj⟩
  · right
    let cov : Finset (Fin m) := P.biUnion id
    have hcov : cov.card ≤ P.card * 3 :=
      Finset.card_biUnion_le_card_mul P id 3 (fun e heP => le_of_eq (hPinfo e heP).2.1)
    have hsdiff := Finset.card_le_card_sdiff_add_card (s := W) (t := cov)
    let S : Finset (Fin m) := W \ cov
    let btarget : Fin 4 := ⟨(if bmaj then 2 else 0) + (if !bmin then 1 else 0), by
      cases bmaj <;> cases bmin <;> simp⟩
    refine ⟨S, Finset.sdiff_subset, by dsimp [S]; omega, btarget, ?_⟩
    intro e heS he3
    have heW : e ⊆ W := heS.trans Finset.sdiff_subset
    have hnot_min : decide ((f e).val % 2 = 1) = !bmin := by
      by_cases hbad : decide ((f e).val % 2 = 1) = bmin
      · exfalso
        have he_disj : ∀ q ∈ P, Disjoint e q := by
          intro q hqP
          apply Finset.disjoint_left.mpr
          intro v hve hvq
          exact (Finset.mem_sdiff.mp (heS hve)).2 (Finset.mem_biUnion.mpr ⟨q, hqP, hvq⟩)
        have he_notP : e ∉ P := by
          intro heP
          have hem : e = ∅ := by simpa using he_disj e heP
          simp [hem] at he3
        have hins_mem : insert e P ∈ families := by
          apply Finset.mem_filter.mpr
          refine ⟨Finset.mem_powerset.mpr (Finset.insert_subset
            (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr heW, he3, hbad⟩) hPelig), ?_⟩
          rw [Finset.coe_insert, Set.pairwise_insert]
          exact ⟨hPdisj, fun q hqP _ => ⟨he_disj q hqP, (he_disj q hqP).symm⟩⟩
        have himp := hPmax (insert e P) hins_mem
        rw [Finset.card_insert_of_notMem he_notP] at himp
        omega
      · cases bmin <;> simp_all
    have hmaj_e := hmaj e heW he3
    apply Fin.ext
    have hlt4 : (f e).val < 4 := (f e).isLt
    cases bmaj <;> cases bmin <;> simp [btarget] at hmaj_e hnot_min ⊢ <;> omega

end Pillar2

section EquivalenceAndLosslessBridges

private theorem r2_h2_iff_double_exponential :
    OMA.R_Erdos564_erdos_564_R2.H2 ↔
      (∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
        (2 : ℝ) ^ (2 : ℝ) ^ (c * n) ≤ hypergraphRamsey 3 n) := by
  constructor
  · rintro ⟨d, hd, hforce⟩
    refine ⟨d / 16, by positivity, ?_⟩
    filter_upwards [hforce, eventually_ge_atTop ⌈(16 : ℝ) / d⌉₊] with n hn hlarge
    obtain ⟨k, hdk, hkforce⟩ := hn
    have h16_le_dn : (16 : ℝ) ≤ d * n := by
      have hdiv : (16 : ℝ) / d ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hlarge)
      have := (div_le_iff₀ hd).mp hdiv
      linarith
    have hk16 : 16 ≤ k := by
      have : (16 : ℝ) ≤ k := h16_le_dn.trans hdk
      exact_mod_cast this
    have hm_gt := four_color_stepping_up_nat hk16 hkforce
    have hk_div : k ≤ 16 * (k / 8) := by omega
    have hk_divR : (k : ℝ) ≤ 16 * ((k / 8 : ℕ) : ℝ) := by exact_mod_cast hk_div
    have hexp1 : (d / 16) * (n : ℝ) ≤ ((k / 8 : ℕ) : ℝ) := by linarith
    have hr1 := Real.rpow_le_rpow_of_exponent_le (x := (2 : ℝ)) (by norm_num) hexp1
    have hr2 := Real.rpow_le_rpow_of_exponent_le (x := (2 : ℝ)) (by norm_num) hr1
    apply hr2.trans
    have heq : (2 : ℝ) ^ ((k / 8 : ℕ) : ℝ) = ((2 ^ (k / 8) : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]; norm_cast
    rw [heq, Real.rpow_natCast]
    exact_mod_cast hm_gt.le
  · rintro ⟨c, hc, hlow⟩
    refine ⟨c / 52, by positivity, ?_⟩
    filter_upwards [hlow, eventually_ge_atTop (⌈(52 : ℝ) / c⌉₊ + 1)] with n hn hlarge
    let k : ℕ := ⌈(c / 52) * (n : ℝ)⌉₊
    have hdk : (c / 52) * (n : ℝ) ≤ k := Nat.le_ceil _
    have hcn_ge : (52 : ℝ) ≤ c * (n : ℝ) := by
      have hdiv : (52 : ℝ) / c ≤ n :=
        (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_of_succ_le hlarge))
      have := (div_le_iff₀ hc).mp hdiv
      linarith
    have hk_le : (26 * k : ℝ) ≤ c * (n : ℝ) := by
      have hceil_lt : (k : ℝ) < (c / 52) * (n : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
      linarith
    have hpow_le : (((2 ^ (2 ^ (26 * k)) : ℕ) : ℝ)) ≤ (2 : ℝ) ^ (2 : ℝ) ^ (c * n) := by
      have h1 : (2 : ℝ) ^ ((26 * k : ℕ) : ℝ) ≤ (2 : ℝ) ^ (c * (n : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by exact_mod_cast hk_le)
      have h2 := Real.rpow_le_rpow_of_exponent_le (x := (2 : ℝ)) (by norm_num) h1
      have he1 : (2 : ℝ) ^ ((26 * k : ℕ) : ℝ) = ((2 ^ (26 * k) : ℕ) : ℝ) := by
        rw [Real.rpow_natCast]; norm_cast
      rw [he1, Real.rpow_natCast] at h2
      exact_mod_cast h2
    have hm_ge : 2 ^ (2 ^ (26 * k)) ≤ hypergraphRamsey 3 n := by
      exact_mod_cast hpow_le.trans hn
    exact ⟨k, hdk, four_color_tower_upper_nat hm_ge⟩

private theorem lossless_offdiag_from_double_exp
    (hde : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      (2 : ℝ) ^ (2 : ℝ) ^ (c * n) ≤ hypergraphRamsey 3 n) :
    (∃ c₁ : ℝ, 0 < c₁ ∧ ∀ᶠ n : ℕ in atTop, ∃ k : ℕ, c₁ * n ≤ k ∧
      ∀ f : Finset (Fin (hypergraphRamsey 3 n)) → Fin 4,
        ∃ S : Finset (Fin (hypergraphRamsey 3 n)), ∃ b : Fin 4,
          S.card = (if b.val < 2 then k else 4) ∧
          ∀ e : Finset (Fin (hypergraphRamsey 3 n)), e ⊆ S → e.card = 3 → f e = b) ∧
    (∃ c₂ : ℝ, 0 < c₂ ∧ ∀ᶠ k : ℕ in atTop, ∀ m : ℕ,
      (∀ f : Finset (Fin m) → Fin 4,
        ∃ S : Finset (Fin m), ∃ b : Fin 4,
          S.card = (if b.val < 2 then k else 4) ∧
          ∀ e : Finset (Fin m), e ⊆ S → e.card = 3 → f e = b) →
      ∃ r s : ℕ, c₂ * k ≤ r ∧ r ≤ s ^ 2 ∧
        ∀ f : Finset (Fin m) → Fin 4,
          ∃ S : Finset (Fin m), ∃ b : Fin 4,
            S.card = (if b.val < 2 then r else s) ∧
            ∀ e : Finset (Fin m), e ⊆ S → e.card = 3 → f e = b) ∧
    (∃ c₃ : ℝ, 0 < c₃ ∧ ∀ᶠ r : ℕ in atTop, ∀ m s : ℕ, r ≤ s ^ 2 →
      (∀ f : Finset (Fin m) → Fin 4,
        ∃ S : Finset (Fin m), ∃ b : Fin 4,
          S.card = (if b.val < 2 then r else s) ∧
          ∀ e : Finset (Fin m), e ⊆ S → e.card = 3 → f e = b) →
      ∀ f : Finset (Fin m) → Fin 4,
        ∃ U : Finset (Fin m), (2 : ℝ) ^ (c₃ * r) ≤ U.card ∧
          ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, ∀ z' ∈ U,
            x < y → y < z → y < z' → f {x, y, z} = f {x, y, z'}) := by
  have hr2 : OMA.R_Erdos564_erdos_564_R2.H2 := r2_h2_iff_double_exponential.mpr hde
  obtain ⟨d, hd, hforce⟩ := hr2
  obtain ⟨c, hc, hlow⟩ := hde
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp hlow
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨d, hd, ?_⟩
    filter_upwards [hforce, eventually_ge_atTop (⌈(4 : ℝ) / d⌉₊ + 1)] with n hn hlarge
    obtain ⟨k, hdk, hkforce⟩ := hn
    have hk4 : 4 ≤ k := by
      have hdiv : (4 : ℝ) / d ≤ n :=
        (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_of_succ_le hlarge))
      have : (4 : ℝ) ≤ d * n := by have := (div_le_iff₀ hd).mp hdiv; linarith
      have : (4 : ℝ) ≤ k := this.trans hdk
      exact_mod_cast this
    refine ⟨k, hdk, fun f => ?_⟩
    obtain ⟨S, hScard, b, hSmono⟩ := hkforce f
    by_cases hb2 : b.val < 2
    · exact ⟨S, b, by rw [if_pos hb2, hScard], hSmono⟩
    · obtain ⟨T, hTS, hT4⟩ := Finset.exists_subset_card_eq (by omega : 4 ≤ S.card)
      exact ⟨T, b, by rw [if_neg hb2, hT4], fun e heT he3 => hSmono e (heT.trans hTS) he3⟩
  · refine ⟨c / 52, by positivity, ?_⟩
    filter_upwards [eventually_ge_atTop (max n₀ (⌈(52 : ℝ) / c⌉₊ + 1))] with k hk m hoff
    have hm_ram : hypergraphRamsey 3 k ≤ m :=
      Nat.sInf_le (offdiag_forces_two_color_ramsey (by decide : 3 ≤ 4) hoff)
    have hlow_k : (2 : ℝ) ^ (2 : ℝ) ^ (c * k) ≤ hypergraphRamsey 3 k :=
      hn₀ k (le_of_max_le_left hk)
    let r : ℕ := ⌈(c / 52) * (k : ℝ)⌉₊
    have hcr : (c / 52) * (k : ℝ) ≤ r := Nat.le_ceil _
    have hr_sq : r ≤ r ^ 2 := by
      rcases Nat.eq_zero_or_pos r with hr0 | hrpos
      · rw [hr0]; simp
      · nlinarith
    have hck_ge : (52 : ℝ) ≤ c * (k : ℝ) := by
      have hdiv : (52 : ℝ) / c ≤ k :=
        (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_of_succ_le (le_of_max_le_right hk)))
      have := (div_le_iff₀ hc).mp hdiv
      linarith
    have hr_le : (26 * r : ℝ) ≤ c * (k : ℝ) := by
      have hceil_lt : (r : ℝ) < (c / 52) * (k : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
      linarith
    have hpow_le : (((2 ^ (2 ^ (26 * r)) : ℕ) : ℝ)) ≤ (2 : ℝ) ^ (2 : ℝ) ^ (c * k) := by
      have h1 : (2 : ℝ) ^ ((26 * r : ℕ) : ℝ) ≤ (2 : ℝ) ^ (c * (k : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by exact_mod_cast hr_le)
      have h2 := Real.rpow_le_rpow_of_exponent_le (x := (2 : ℝ)) (by norm_num) h1
      have he1 : (2 : ℝ) ^ ((26 * r : ℕ) : ℝ) = ((2 ^ (26 * r) : ℕ) : ℝ) := by
        rw [Real.rpow_natCast]; norm_cast
      rw [he1, Real.rpow_natCast] at h2
      exact_mod_cast h2
    have hm_ge : 2 ^ (2 ^ (26 * r)) ≤ m := by
      have hram_ge : 2 ^ (2 ^ (26 * r)) ≤ hypergraphRamsey 3 k := by
        exact_mod_cast hpow_le.trans hlow_k
      exact hram_ge.trans hm_ram
    refine ⟨r, r, hcr, hr_sq, fun f => ?_⟩
    obtain ⟨S, hScard, b, hSmono⟩ := four_color_tower_upper_nat hm_ge f
    exact ⟨S, b, by simp [hScard], hSmono⟩
  · refine ⟨c / 6, by positivity, ?_⟩
    filter_upwards [eventually_ge_atTop (max (max n₀ 9) (⌈(12 : ℝ) / c⌉₊ + 1))] with r hr m s hrs hoff f
    have hs3 : 3 ≤ s := by
      have hr9 : 9 ≤ r := le_of_max_le_right (le_of_max_le_left hr)
      nlinarith
    have hm_ram : hypergraphRamsey 3 r ≤ m :=
      Nat.sInf_le (offdiag_forces_two_color_ramsey hs3 hoff)
    have hlow_r : (2 : ℝ) ^ (2 : ℝ) ^ (c * r) ≤ hypergraphRamsey 3 r :=
      hn₀ r (le_of_max_le_left (le_of_max_le_left hr))
    let R : ℕ := ⌈(2 : ℝ) ^ ((c / 6) * (r : ℝ))⌉₊
    have hR_ge : (2 : ℝ) ^ ((c / 6) * (r : ℝ)) ≤ R := Nat.le_ceil _
    have hcr_ge12 : (12 : ℝ) ≤ c * (r : ℝ) := by
      have hdiv : (12 : ℝ) / c ≤ r :=
        (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_of_succ_le (le_of_max_le_right hr)))
      have := (div_le_iff₀ hc).mp hdiv
      linarith
    have hR_le_pow : (R : ℝ) ≤ (2 : ℝ) ^ ((c / 3) * (r : ℝ)) := by
      have hceil_lt : (R : ℝ) < (2 : ℝ) ^ ((c / 6) * (r : ℝ)) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have hge2 : (2 : ℝ) ≤ (2 : ℝ) ^ ((c / 6) * (r : ℝ)) := by
        calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
          _ ≤ (2 : ℝ) ^ ((c / 6) * (r : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have hlt2 : (R : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ ((c / 6) * (r : ℝ)) := by
        rw [Real.rpow_one]; linarith
      apply hlt2.trans
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have h5R2_le : (((5 ^ (R ^ 2) : ℕ) : ℝ)) ≤ (2 : ℝ) ^ (2 : ℝ) ^ (c * r) := by
      have hR2_le : (3 * (R ^ 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (c * (r : ℝ)) := by
        have hsq : ((R : ℝ) ^ 2) ≤ ((2 : ℝ) ^ ((c / 3) * (r : ℝ))) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hR_le_pow 2
        have hsq_eq : ((2 : ℝ) ^ ((c / 3) * (r : ℝ))) ^ 2 = (2 : ℝ) ^ ((2 * c / 3) * (r : ℝ)) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
          ring_nf
        have h4 : (4 : ℝ) * (2 : ℝ) ^ ((2 * c / 3) * (r : ℝ)) ≤ (2 : ℝ) ^ (c * (r : ℝ)) := by
          have h4eq : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
          rw [h4eq, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        have hpos_pow : 0 ≤ (2 : ℝ) ^ ((2 * c / 3) * (r : ℝ)) := by positivity
        push_cast
        linarith
      have h5_8 : 5 ^ (R ^ 2) ≤ 2 ^ (3 * R ^ 2) := by
        calc 5 ^ (R ^ 2) ≤ (2 ^ 3) ^ (R ^ 2) := Nat.pow_le_pow_left (by decide) (R ^ 2)
          _ = 2 ^ (3 * R ^ 2) := (pow_mul 2 3 (R ^ 2)).symm
      have hcast1 : (((5 ^ (R ^ 2) : ℕ) : ℝ)) ≤ (((2 ^ (3 * R ^ 2) : ℕ) : ℝ)) := by
        exact_mod_cast h5_8
      have hcast2 : (((2 ^ (3 * R ^ 2) : ℕ) : ℝ)) ≤ (2 : ℝ) ^ (2 : ℝ) ^ (c * r) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by exact_mod_cast hR2_le)
      exact hcast1.trans hcast2
    have hm_5R2 : 5 ^ (R ^ 2) ≤ m := by
      have : 5 ^ (R ^ 2) ≤ hypergraphRamsey 3 r := by exact_mod_cast h5R2_le.trans hlow_r
      exact this.trans hm_ram
    obtain ⟨U, hUcard, hUcanon⟩ := erdos_rado_left_canonical hm_5R2 f
    exact ⟨U, by simpa [hUcard] using hR_ge, hUcanon⟩

end EquivalenceAndLosslessBridges

/-- Constant-defect off-diagonal four-colour forcing at the two-colour Ramsey threshold:
on `hypergraphRamsey 3 n` vertices, every 4-colouring of triples either yields a
monochromatic subset of linear size `k ≥ c₁ * n` in colours `0, 1` or a monochromatic
4-subset in colours `2, 3`. -/
def H1 : Prop :=
  ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ᶠ n : ℕ in atTop, ∃ k : ℕ, c₁ * n ≤ k ∧
    ∀ f : Finset (Fin (hypergraphRamsey 3 n)) → Fin 4,
      ∃ S : Finset (Fin (hypergraphRamsey 3 n)), ∃ b : Fin 4,
        S.card = (if b.val < 2 then k else 4) ∧
        ∀ e : Finset (Fin (hypergraphRamsey 3 n)), e ⊆ S → e.card = 3 → f e = b

/-- Off-diagonal defect amplification from bounded size `4` to polynomial root scale `s` (`r ≤ s^2`):
whenever `Fin m` forces `(k, k, 4, 4)` across all 4-colourings of triples, it also forces
`(r, r, s, s)` for some `r ≥ c₂ * k` and `s` satisfying `r ≤ s ^ 2`. -/
def H2 : Prop :=
  ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ᶠ k : ℕ in atTop, ∀ m : ℕ,
    (∀ f : Finset (Fin m) → Fin 4,
      ∃ S : Finset (Fin m), ∃ b : Fin 4,
        S.card = (if b.val < 2 then k else 4) ∧
        ∀ e : Finset (Fin m), e ⊆ S → e.card = 3 → f e = b) →
    ∃ r s : ℕ, c₂ * k ≤ r ∧ r ≤ s ^ 2 ∧
      ∀ f : Finset (Fin m) → Fin 4,
        ∃ S : Finset (Fin m), ∃ b : Fin 4,
          S.card = (if b.val < 2 then r else s) ∧
          ∀ e : Finset (Fin m), e ⊆ S → e.card = 3 → f e = b

/-- Exponential Erdős–Rado left-pair-canonical extraction from root-balanced off-diagonal forcing:
whenever `Fin m` forces `(r, r, s, s)` with `r ≤ s ^ 2`, every 4-colouring of triples on `Fin m`
admits a subset `U` of exponential size `U.card ≥ 2 ^ (c₃ * r)` on which triple colours depend
only on the two smallest elements of each triple. -/
def H3 : Prop :=
  ∃ c₃ : ℝ, 0 < c₃ ∧ ∀ᶠ r : ℕ in atTop, ∀ m s : ℕ, r ≤ s ^ 2 →
    (∀ f : Finset (Fin m) → Fin 4,
      ∃ S : Finset (Fin m), ∃ b : Fin 4,
        S.card = (if b.val < 2 then r else s) ∧
        ∀ e : Finset (Fin m), e ⊆ S → e.card = 3 → f e = b) →
    ∀ f : Finset (Fin m) → Fin 4,
      ∃ U : Finset (Fin m), (2 : ℝ) ^ (c₃ * r) ≤ U.card ∧
        ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, ∀ z' ∈ U,
          x < y → y < z → y < z' → f {x, y, z} = f {x, y, z'}

theorem main : H1 → H2 → H3 → OMA.R_Erdos564_erdos_564_R2.H2 := by
  rintro ⟨c₁, hc₁, h1⟩ ⟨c₂, hc₂, h2⟩ ⟨c₃, hc₃, h3⟩
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp h2
  obtain ⟨r₀, hr₀⟩ := eventually_atTop.mp h3
  let prod : ℝ := c₃ * (c₂ * c₁)
  have hprod : 0 < prod := by positivity
  let d : ℝ := prod / 24
  have hd : 0 < d := by positivity
  refine ⟨d, hd, ?_⟩
  let N₀ : ℕ := max (max ⌈(k₀ : ℝ) / c₁⌉₊ ⌈(r₀ : ℝ) / (c₂ * c₁)⌉₊) (⌈(24 : ℝ) / prod⌉₊ + 1)
  filter_upwards [h1, eventually_ge_atTop N₀] with n hn hN₀
  have hn_k₀ : ⌈(k₀ : ℝ) / c₁⌉₊ ≤ n := le_of_max_le_left (le_of_max_le_left hN₀)
  have hn_r₀ : ⌈(r₀ : ℝ) / (c₂ * c₁)⌉₊ ≤ n := le_of_max_le_right (le_of_max_le_left hN₀)
  have hn_prod : ⌈(24 : ℝ) / prod⌉₊ + 1 ≤ n := le_of_max_le_right hN₀
  obtain ⟨k, hck, hkforce⟩ := hn
  have hk_ge_k₀ : k₀ ≤ k := by
    have hdiv : (k₀ : ℝ) / c₁ ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hn_k₀)
    have : (k₀ : ℝ) ≤ c₁ * n := by have := (div_le_iff₀ hc₁).mp hdiv; linarith
    exact_mod_cast this.trans hck
  obtain ⟨r, s, hcr, hrs, hrforce⟩ := hk₀ k hk_ge_k₀ (hypergraphRamsey 3 n) hkforce
  have hr_ge_c₂c₁ : (c₂ * c₁) * (n : ℝ) ≤ r := by
    calc (c₂ * c₁) * (n : ℝ) = c₂ * (c₁ * (n : ℝ)) := by ring
      _ ≤ c₂ * (k : ℝ) := mul_le_mul_of_nonneg_left hck hc₂.le
      _ ≤ (r : ℝ) := hcr
  have hr_ge_r₀ : r₀ ≤ r := by
    have hc₂₁ : 0 < c₂ * c₁ := mul_pos hc₂ hc₁
    have hdiv : (r₀ : ℝ) / (c₂ * c₁) ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hn_r₀)
    have : (r₀ : ℝ) ≤ (c₂ * c₁) * (n : ℝ) := by have := (div_le_iff₀ hc₂₁).mp hdiv; linarith
    exact_mod_cast this.trans hr_ge_c₂c₁
  have hc₃r_ge : prod * (n : ℝ) ≤ c₃ * (r : ℝ) := by
    dsimp [prod]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hr_ge_c₂c₁ hc₃.le
  have hprod_n_ge24 : (24 : ℝ) ≤ prod * (n : ℝ) := by
    have hdiv : (24 : ℝ) / prod ≤ n :=
      (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_of_succ_le hn_prod))
    have := (div_le_iff₀ hprod).mp hdiv
    linarith
  let l : ℕ := ⌈d * (n : ℝ)⌉₊
  have hdl : d * (n : ℝ) ≤ l := Nat.le_ceil _
  have hl_pos : 1 ≤ l := by
    have hd_n_ge1 : (1 : ℝ) ≤ d * (n : ℝ) := by dsimp [d]; linarith
    have : (1 : ℝ) ≤ l := hd_n_ge1.trans hdl
    exact_mod_cast this
  have h11l_le : (11 * l : ℝ) ≤ c₃ * (r : ℝ) := by
    have hceil_lt : (l : ℝ) < d * (n : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    dsimp [d] at hceil_lt
    linarith
  refine ⟨l, hdl, fun f => ?_⟩
  obtain ⟨U, hU_exp, hU_canon⟩ := hr₀ r hr_ge_r₀ (hypergraphRamsey 3 n) s hrs hrforce f
  have h5_le_2_11 : 5 ^ (4 * l) + 1 ≤ 2 ^ (11 * l) := by
    have h5_4 : 5 ^ 4 ≤ 2 ^ 10 := by decide
    have hpow1 : 5 ^ (4 * l) ≤ 2 ^ (10 * l) := by
      rw [pow_mul, pow_mul]
      exact Nat.pow_le_pow_left h5_4 l
    have h1_le : 1 ≤ 2 ^ (10 * l) := Nat.one_le_pow _ 2 (by decide)
    have hpow3 : 2 * 2 ^ (10 * l) ≤ 2 ^ (11 * l) := by
      have : 10 * l + 1 ≤ 11 * l := by omega
      calc 2 * 2 ^ (10 * l) = 2 ^ (10 * l + 1) := by rw [pow_succ, mul_comm]
        _ ≤ 2 ^ (11 * l) := Nat.pow_le_pow_right (by decide) this
    omega
  have hU_card_ge : 5 ^ (4 * l) + 1 ≤ U.card := by
    have hreal : (((2 ^ (11 * l) : ℕ) : ℝ)) ≤ U.card := by
      calc (((2 ^ (11 * l) : ℕ) : ℝ))
          = (2 : ℝ) ^ ((11 * l : ℕ) : ℝ) := by rw [Real.rpow_natCast]; norm_cast
        _ ≤ (2 : ℝ) ^ (c₃ * (r : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by exact_mod_cast h11l_le)
        _ ≤ U.card := hU_exp
    have h2_le_U : 2 ^ (11 * l) ≤ U.card := by exact_mod_cast hreal
    exact h5_le_2_11.trans h2_le_U
  obtain ⟨S, _, hScard, b, hSmono⟩ := clique_of_left_pair_canonical hU_card_ge f hU_canon
  exact ⟨S, hScard, b, hSmono⟩

end OMA.R_Erdos564_erdos_564_R2_H2_R2
