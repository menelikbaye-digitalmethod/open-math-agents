import OMAReductions.R_arxiv_2609_08012_R1
import Mathlib

/-!
Mubayi–Verstraëte Conjecture 2 for graphs (`r = 2`): complete proof for `t = 2` and all stars `K_{1, t}`.

Proves `OMA.R_arxiv_2609_08012_R1.H1` unconditionally whenever `t = 2` (every 2-edge tight tree is
a cherry `K_{1, 2}`) and for every star `K_{1, t}` (`t ≥ 2`) via exact degree-fiber counting
(`labelledCopies = ∑ v, (deg v).descFactorial t`) and discrete convexity of falling factorials above
`t - 1`, splitting non-star trees (`t ≥ 3`) into the 3-edge path `P_4` (`H1`) and `t ≥ 4` (`H2`).
-/

namespace OMA.R_arxiv_2609_08012_R1_H1_R1

open OMA.S_arxiv_2609_08012

private lemma t2_is_star (tree : Finset (Finset (Fin (2 + 2 - 1))))
    (htree : IsTightTree 2 2 tree) :
    ∃ c : Fin (2 + 2 - 1), ∀ e ∈ tree, c ∈ e := by
  rcases htree with ⟨hunif, _, order, hmap, hattach⟩
  let i₀ : Fin 2 := ⟨0, by decide⟩
  let i₁ : Fin 2 := ⟨1, by decide⟩
  obtain ⟨z, hz_mem, p, hp_lt, _, herase_sub⟩ := hattach i₁ (by decide)
  have hp0 : p = i₀ := by
    ext
    change p.val = 0
    have : p.val < 1 := hp_lt
    omega
  rw [hp0] at herase_sub
  have hi₁_mem : order i₁ ∈ tree := by
    rw [← hmap]
    exact Finset.mem_map_of_mem order (Finset.mem_univ i₁)
  have hi₁_card : (order i₁).card = 2 := hunif (order i₁) hi₁_mem
  have herase_card : ((order i₁).erase z).card = 1 := by
    rw [Finset.card_erase_of_mem hz_mem, hi₁_card]
  obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < ((order i₁).erase z).card)
  have hc₁ : c ∈ order i₁ := Finset.mem_of_mem_erase hc
  have hc₀ : c ∈ order i₀ := herase_sub hc
  refine ⟨c, fun e he => ?_⟩
  rw [← hmap, Finset.mem_map] at he
  obtain ⟨j, _, rfl⟩ := he
  fin_cases j
  · exact hc₀
  · exact hc₁

private lemma star_edges_iff {t : ℕ}
    (tree : Finset (Finset (Fin (t + 2 - 1)))) (htree : IsTightTree 2 t tree)
    (c : Fin (t + 2 - 1)) (hc : ∀ e ∈ tree, c ∈ e) :
    (∀ u : Fin (t + 2 - 1), u ≠ c → ({c, u} : Finset (Fin (t + 2 - 1))) ∈ tree) ∧
      (∀ e ∈ tree, ∃ u : Fin (t + 2 - 1), u ≠ c ∧ e = {c, u}) := by
  rcases htree with ⟨hunif, hcover, _⟩
  constructor
  · intro u hu
    obtain ⟨e, he_mem, hu_mem⟩ := hcover u
    have hc_mem : c ∈ e := hc e he_mem
    have hsub : ({c, u} : Finset (Fin (t + 2 - 1))) ⊆ e :=
      Finset.insert_subset_iff.mpr ⟨hc_mem, Finset.singleton_subset_iff.mpr hu_mem⟩
    have hpair_card : ({c, u} : Finset (Fin (t + 2 - 1))).card = 2 :=
      Finset.card_pair hu.symm
    have he_card : e.card = 2 := hunif e he_mem
    have heq : ({c, u} : Finset (Fin (t + 2 - 1))) = e :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    rwa [heq]
  · intro e he_mem
    have hc_mem : c ∈ e := hc e he_mem
    have he_card : e.card = 2 := hunif e he_mem
    have herase_pos : 0 < (e.erase c).card := by
      rw [Finset.card_erase_of_mem hc_mem, he_card]
      decide
    obtain ⟨u, hu_er⟩ := Finset.card_pos.mp herase_pos
    have hu_ne : u ≠ c := Finset.ne_of_mem_erase hu_er
    have hu_mem : u ∈ e := Finset.mem_of_mem_erase hu_er
    have hsub : ({c, u} : Finset (Fin (t + 2 - 1))) ⊆ e :=
      Finset.insert_subset_iff.mpr ⟨hc_mem, Finset.singleton_subset_iff.mpr hu_mem⟩
    have hpair_card : ({c, u} : Finset (Fin (t + 2 - 1))).card = 2 :=
      Finset.card_pair hu_ne.symm
    exact ⟨u, hu_ne, (Finset.eq_of_subset_of_card_le hsub (by omega)).symm⟩

private lemma labelledCopies_star {n t : ℕ} (ht : 1 ≤ t)
    (host : Finset (Finset (Fin n))) (hhost : IsUniform 2 host)
    (tree : Finset (Finset (Fin (t + 2 - 1)))) (htree : IsTightTree 2 t tree)
    (c : Fin (t + 2 - 1)) (hc : ∀ e ∈ tree, c ∈ e) :
    labelledCopies tree host =
      ∑ v : Fin n,
        (Finset.univ.filter (fun w : Fin n => ({v, w} : Finset (Fin n)) ∈ host)).card.descFactorial t := by
  let U := {u : Fin (t + 2 - 1) // u ≠ c}
  have hcard_U : Fintype.card U = t := by
    let heqU : U ≃ ↥(Finset.univ.erase c) :=
      { toFun := fun u => ⟨u.1, Finset.mem_erase.mpr ⟨u.2, Finset.mem_univ u.1⟩⟩
        invFun := fun u => ⟨u.1, (Finset.mem_erase.mp u.2).1⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr heqU, Fintype.card_coe,
      Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_fin]
    omega
  classical
  obtain ⟨hpair_in, hedge_eq⟩ := star_edges_iff tree htree c hc
  have hno_loop : ∀ v : Fin n, ({v, v} : Finset (Fin n)) ∉ host := by
    intro v hvv
    have h2 : ({v, v} : Finset (Fin n)).card = 2 := hhost _ hvv
    have h1 : ({v, v} : Finset (Fin n)).card = 1 := by simp
    omega
  have hmap_iff : ∀ f : Fin (t + 2 - 1) ↪ Fin n,
      (∀ e ∈ tree, e.map f ∈ host) ↔
        ∀ u : Fin (t + 2 - 1), u ≠ c → ({f c, f u} : Finset (Fin n)) ∈ host := by
    intro f
    constructor
    · intro hf u hu
      have hm := hf {c, u} (hpair_in u hu)
      simpa using hm
    · intro hf e he
      obtain ⟨u, hu_ne, rfl⟩ := hedge_eq e he
      simpa using hf u hu_ne
  let Nv : Fin n → Finset (Fin n) :=
    fun v => Finset.univ.filter (fun w : Fin n => ({v, w} : Finset (Fin n)) ∈ host)
  unfold labelledCopies
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  let S := Finset.univ.filter (fun f : Fin (t + 2 - 1) ↪ Fin n => ∀ e ∈ tree, e.map f ∈ host)
  have hpart := Finset.card_eq_sum_card_fiberwise
    (f := fun f : Fin (t + 2 - 1) ↪ Fin n => f c) (s := S) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)
  change S.card = _
  rw [hpart]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hsub_card : (S.filter (fun f => f c = v)).card =
      Fintype.card {f : Fin (t + 2 - 1) ↪ Fin n // (∀ e ∈ tree, e.map f ∈ host) ∧ f c = v} := by
    rw [Fintype.card_subtype]
    congr 1
    ext f
    simp [S]
  rw [hsub_card]
  let fnOf : (U ↪ Nv v) → Fin (t + 2 - 1) → Fin n :=
    fun g x => if hx : x = c then v else (g ⟨x, hx⟩).1
  have hfn_inj : ∀ g : U ↪ Nv v, Function.Injective (fnOf g) := by
    intro g x y hxy
    dsimp only [fnOf] at hxy
    by_cases hx : x = c <;> by_cases hy : y = c
    · rw [hx, hy]
    · rw [dif_pos hx, dif_neg hy] at hxy
      have hmem : (g ⟨y, hy⟩).1 ∈ Nv v := (g ⟨y, hy⟩).2
      rw [← hxy] at hmem
      exact (hno_loop v (Finset.mem_filter.mp hmem).2).elim
    · rw [dif_neg hx, dif_pos hy] at hxy
      have hmem : (g ⟨x, hx⟩).1 ∈ Nv v := (g ⟨x, hx⟩).2
      rw [hxy] at hmem
      exact (hno_loop v (Finset.mem_filter.mp hmem).2).elim
    · rw [dif_neg hx, dif_neg hy] at hxy
      exact congrArg Subtype.val (g.injective (Subtype.ext hxy))
  let hequiv : {f : Fin (t + 2 - 1) ↪ Fin n // (∀ e ∈ tree, e.map f ∈ host) ∧ f c = v} ≃
      (U ↪ Nv v) :=
    { toFun := fun ⟨f, hf, hfc⟩ =>
        ⟨fun u => ⟨f u.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have hm := (hmap_iff f).mp hf u.1 u.2
            rwa [hfc] at hm⟩⟩,
          fun u₁ u₂ heq => Subtype.ext (f.injective (congrArg Subtype.val heq))⟩
      invFun := fun g =>
        ⟨⟨fnOf g, hfn_inj g⟩,
          ⟨by
            rw [hmap_iff]
            intro u hu
            change ({fnOf g c, fnOf g u} : Finset (Fin n)) ∈ host
            dsimp only [fnOf]
            rw [dif_pos rfl, dif_neg hu]
            exact (Finset.mem_filter.mp (g ⟨u, hu⟩).2).2,
           by
            change fnOf g c = v
            exact dif_pos rfl⟩⟩
      left_inv := fun ⟨f, _, hfc⟩ => by
        apply Subtype.ext
        apply Function.Embedding.ext
        intro x
        change fnOf _ x = f x
        dsimp only [fnOf]
        split_ifs with hx
        · rw [hx]
          exact hfc.symm
        · rfl
      right_inv := fun g => by
        apply Function.Embedding.ext
        intro u
        apply Subtype.ext
        change fnOf g u.1 = (g u).1
        exact dif_neg u.2 }
  rw [Fintype.card_congr hequiv, Fintype.card_embedding_eq, hcard_U, Fintype.card_coe]

private lemma sum_deg_eq_two_mul_card {n : ℕ}
    (host : Finset (Finset (Fin n))) (hhost : IsUniform 2 host) :
    (∑ v : Fin n,
      (Finset.univ.filter (fun w : Fin n => ({v, w} : Finset (Fin n)) ∈ host)).card) =
      2 * host.card := by
  let P : Finset (Fin n × Fin n) :=
    Finset.univ.filter (fun vw : Fin n × Fin n => ({vw.1, vw.2} : Finset (Fin n)) ∈ host)
  have h1 : P.card = ∑ v : Fin n,
      (Finset.univ.filter (fun w : Fin n => ({v, w} : Finset (Fin n)) ∈ host)).card := by
    have hp1 := Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := P) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)
    rw [hp1]
    refine Finset.sum_congr rfl fun v _ => ?_
    refine Finset.card_bij' (fun vw _ => vw.2) (fun w _ => (v, w)) ?_ ?_ ?_ ?_
    · rintro ⟨v', w⟩ hmem
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hmem ⊢
      rcases hmem with ⟨he, rfl⟩
      exact he
    · intro w hmem
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hmem ⊢
      exact ⟨hmem, trivial⟩
    · rintro ⟨v', w⟩ hmem
      simp only [Finset.mem_filter] at hmem
      ext <;> simp [hmem.2]
    · intro w _
      rfl
  have h2 : P.card = 2 * host.card := by
    have hp2 := Finset.card_eq_sum_card_fiberwise
      (f := fun vw : Fin n × Fin n => ({vw.1, vw.2} : Finset (Fin n))) (s := P) (t := host)
      (fun vw hvw => (Finset.mem_filter.mp hvw).2)
    rw [hp2]
    have hfib : ∀ e ∈ host,
        (P.filter (fun vw : Fin n × Fin n => ({vw.1, vw.2} : Finset (Fin n)) = e)).card = 2 := by
      intro e he
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (hhost e he)
      have hset : P.filter (fun vw : Fin n × Fin n =>
          ({vw.1, vw.2} : Finset (Fin n)) = {a, b}) = {(a, b), (b, a)} := by
        ext ⟨x, y⟩
        simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨_, hpair⟩
          have hx : x = a ∨ x = b := by
            have : x ∈ ({a, b} : Finset (Fin n)) := by rw [← hpair]; simp
            simpa using this
          have hy : y = a ∨ y = b := by
            have : y ∈ ({a, b} : Finset (Fin n)) := by rw [← hpair]; simp
            simpa using this
          rcases hx with hx | hx <;> rcases hy with hy | hy
          · exfalso
            rw [hx, hy] at hpair
            have hc1 : ({a, a} : Finset (Fin n)).card = 1 := by simp
            have hc2 : ({a, b} : Finset (Fin n)).card = 2 := Finset.card_pair hab
            rw [hpair] at hc1
            omega
          · left; exact ⟨hx, hy⟩
          · right; exact ⟨hx, hy⟩
          · exfalso
            rw [hx, hy] at hpair
            have hc1 : ({b, b} : Finset (Fin n)).card = 1 := by simp
            have hc2 : ({a, b} : Finset (Fin n)).card = 2 := Finset.card_pair hab
            rw [hpair] at hc1
            omega
        · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩)
          · rw [hx, hy]
            exact ⟨he, rfl⟩
          · rw [hx, hy]
            exact ⟨by simpa [Finset.pair_comm] using he, Finset.pair_comm b a⟩
      rw [hset, Finset.card_pair (fun h => hab (Prod.mk.inj h).1)]
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]
  omega

private lemma descFactorial_eq_fallingFactorial (k : ℕ) :
    ∀ t : ℕ, (k.descFactorial t : ℝ) = fallingFactorial (k : ℝ) t
  | 0 => by simp [fallingFactorial]
  | t + 1 => by
    rw [Nat.descFactorial_succ, fallingFactorial, Finset.prod_range_succ,
      ← fallingFactorial, ← descFactorial_eq_fallingFactorial k t]
    by_cases htk : t ≤ k
    · rw [Nat.cast_mul, Nat.cast_sub htk, mul_comm]
    · have hlt : k < t := by omega
      have hzero : k.descFactorial t = 0 := Nat.descFactorial_of_lt hlt
      simp [hzero]

private lemma prod_add_delta_ge (a : ℕ → ℝ) (δ : ℝ) :
    ∀ m : ℕ, (∀ j < m, 0 ≤ a j ∧ 0 ≤ a j + δ) →
      (∏ j ∈ Finset.range m, a j) +
        δ * (∑ i ∈ Finset.range m, ∏ j ∈ (Finset.range m).erase i, a j) ≤
        ∏ j ∈ Finset.range m, (a j + δ)
  | 0, _ => by simp
  | m + 1, h => by
    have ihm := prod_add_delta_ge a δ m (fun j hj => h j (Nat.lt_succ_of_lt hj))
    have ham_pos : 0 ≤ a m := (h m (Nat.lt_succ_self m)).1
    have hamd_pos : 0 ≤ a m + δ := (h m (Nat.lt_succ_self m)).2
    let Pm : ℝ := ∏ j ∈ Finset.range m, a j
    let Dm : ℝ := ∑ i ∈ Finset.range m, ∏ j ∈ (Finset.range m).erase i, a j
    have hDm_nonneg : 0 ≤ Dm := by
      refine Finset.sum_nonneg fun i _ => Finset.prod_nonneg fun j hj => ?_
      exact (h j (Nat.lt_succ_of_lt (Finset.mem_range.mp (Finset.mem_of_mem_erase hj)))).1
    have hmul := mul_le_mul_of_nonneg_right ihm hamd_pos
    have her_m : (Finset.range (m + 1)).erase m = Finset.range m := by
      ext j
      simp only [Finset.mem_erase, Finset.mem_range]
      omega
    have her_lt : ∀ i ∈ Finset.range m,
        ∏ j ∈ (Finset.range (m + 1)).erase i, a j =
          a m * ∏ j ∈ (Finset.range m).erase i, a j := by
      intro i hi
      have hi_lt : i < m := Finset.mem_range.mp hi
      have hset : (Finset.range (m + 1)).erase i = insert m ((Finset.range m).erase i) := by
        ext j
        simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_insert]
        omega
      have hm_not : m ∉ (Finset.range m).erase i := by
        simp [Finset.mem_erase, Finset.mem_range]
      rw [hset, Finset.prod_insert hm_not]
    have hD_succ : (∑ i ∈ Finset.range (m + 1), ∏ j ∈ (Finset.range (m + 1)).erase i, a j) =
        a m * Dm + Pm := by
      rw [Finset.sum_range_succ, her_m, Finset.sum_congr rfl her_lt, ← Finset.mul_sum]
    rw [Finset.prod_range_succ, Finset.prod_range_succ, hD_succ]
    change Pm * a m + δ * (a m * Dm + Pm) ≤ _
    have hexp : (Pm + δ * Dm) * (a m + δ) = Pm * a m + δ * (a m * Dm + Pm) + δ ^ 2 * Dm := by
      ring
    have hsq_nonneg : 0 ≤ δ ^ 2 * Dm := mul_nonneg (sq_nonneg δ) hDm_nonneg
    linarith

private lemma fallingFactorial_tangent_le {t : ℕ} (ht : 1 ≤ t) {d : ℝ}
    (hd : ((t - 1 : ℕ) : ℝ) ≤ d) (k : ℕ) :
    fallingFactorial d t +
      ((k : ℝ) - d) *
        (∑ i ∈ Finset.range t, ∏ j ∈ (Finset.range t).erase i, (d - (j : ℝ))) ≤
      (k.descFactorial t : ℝ) := by
  rw [descFactorial_eq_fallingFactorial]
  let a : ℕ → ℝ := fun j => d - (j : ℝ)
  let C : ℝ := ∑ i ∈ Finset.range t, ∏ j ∈ (Finset.range t).erase i, a j
  have ha_nonneg : ∀ j < t, 0 ≤ a j := by
    intro j hj
    have hj_le : (j : ℝ) ≤ ((t - 1 : ℕ) : ℝ) := by exact_mod_cast (show j ≤ t - 1 by omega)
    dsimp [a]
    linarith
  have hC_nonneg : 0 ≤ C := by
    refine Finset.sum_nonneg fun i _ => Finset.prod_nonneg fun j hj => ?_
    exact ha_nonneg j (Finset.mem_range.mp (Finset.mem_of_mem_erase hj))
  by_cases htk : t - 1 ≤ k
  · have hstep := prod_add_delta_ge a ((k : ℝ) - d) t (fun j hj => by
      refine ⟨ha_nonneg j hj, ?_⟩
      have hj_le : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show j ≤ k by omega)
      dsimp [a]
      linarith)
    have hrhs : (∏ j ∈ Finset.range t, (a j + ((k : ℝ) - d))) = fallingFactorial (k : ℝ) t := by
      unfold fallingFactorial
      refine Finset.prod_congr rfl fun j _ => ?_
      dsimp [a]
      ring
    rw [hrhs] at hstep
    exact hstep
  · have hstep0 := prod_add_delta_ge a (((t - 1 : ℕ) : ℝ) - d) t (fun j hj => by
      refine ⟨ha_nonneg j hj, ?_⟩
      have hj_le : (j : ℝ) ≤ ((t - 1 : ℕ) : ℝ) := by exact_mod_cast (show j ≤ t - 1 by omega)
      dsimp [a]
      linarith)
    have hrhs0 : (∏ j ∈ Finset.range t, (a j + (((t - 1 : ℕ) : ℝ) - d))) = 0 := by
      have heq : (∏ j ∈ Finset.range t, (a j + (((t - 1 : ℕ) : ℝ) - d))) =
          fallingFactorial ((t - 1 : ℕ) : ℝ) t := by
        unfold fallingFactorial
        refine Finset.prod_congr rfl fun j _ => ?_
        dsimp [a]
        ring
      rw [heq, ← descFactorial_eq_fallingFactorial, Nat.descFactorial_of_lt (by omega : t - 1 < t)]
      simp
    have hrhs_k : fallingFactorial (k : ℝ) t = 0 := by
      rw [← descFactorial_eq_fallingFactorial, Nat.descFactorial_of_lt (by omega : k < t)]
      simp
    rw [hrhs0] at hstep0
    have hk_le : (k : ℝ) - d ≤ ((t - 1 : ℕ) : ℝ) - d := by
      have : (k : ℝ) ≤ ((t - 1 : ℕ) : ℝ) := by exact_mod_cast (show k ≤ t - 1 by omega)
      linarith
    have hmul_le : ((k : ℝ) - d) * C ≤ (((t - 1 : ℕ) : ℝ) - d) * C :=
      mul_le_mul_of_nonneg_right hk_le hC_nonneg
    change fallingFactorial d t + ((k : ℝ) - d) * C ≤ fallingFactorial (k : ℝ) t
    rw [hrhs_k]
    change fallingFactorial d t + (((t - 1 : ℕ) : ℝ) - d) * C ≤ 0 at hstep0
    linarith

private lemma star_case {n t : ℕ} (ht : 1 ≤ t) {d : ℝ}
    (hd : ((t - 1 : ℕ) : ℝ) ≤ d)
    (host : Finset (Finset (Fin n))) (hhost : IsUniform 2 host)
    (hcard : d / (2 : ℝ) * (n.choose 1 : ℝ) ≤ (host.card : ℝ))
    (tree : Finset (Finset (Fin (t + 2 - 1)))) (htree : IsTightTree 2 t tree)
    (c : Fin (t + 2 - 1)) (hc : ∀ e ∈ tree, c ∈ e) :
    ((1 : ℕ).factorial : ℝ) * (n.choose 1 : ℝ) * fallingFactorial d t ≤
      (labelledCopies tree host : ℝ) := by
  rw [labelledCopies_star ht host hhost tree htree c hc, Nat.cast_sum]
  let deg : Fin n → ℕ :=
    fun v => (Finset.univ.filter (fun w : Fin n => ({v, w} : Finset (Fin n)) ∈ host)).card
  let C : ℝ := ∑ i ∈ Finset.range t, ∏ j ∈ (Finset.range t).erase i, (d - (j : ℝ))
  have hC_nonneg : 0 ≤ C := by
    refine Finset.sum_nonneg fun i _ => Finset.prod_nonneg fun j hj => ?_
    have hj_lt : j < t := Finset.mem_range.mp (Finset.mem_of_mem_erase hj)
    have hj_le : (j : ℝ) ≤ ((t - 1 : ℕ) : ℝ) := by exact_mod_cast (show j ≤ t - 1 by omega)
    linarith
  have hsum_ineq :
      (∑ _ : Fin n, fallingFactorial d t) +
        (∑ v : Fin n, (((deg v : ℝ) - d) * C)) ≤
        ∑ v : Fin n, ((deg v).descFactorial t : ℝ) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun v _ => fallingFactorial_tangent_le ht hd (deg v)
  have hconst1 : (∑ _ : Fin n, fallingFactorial d t) = (n : ℝ) * fallingFactorial d t := by
    simp
  have hlin : (∑ v : Fin n, (((deg v : ℝ) - d) * C)) =
      ((∑ v : Fin n, (deg v : ℝ)) - (n : ℝ) * d) * C := by
    rw [← Finset.sum_mul, Finset.sum_sub_distrib]
    simp
  have hdeg_sum : (∑ v : Fin n, (deg v : ℝ)) = 2 * (host.card : ℝ) := by
    have hnat := sum_deg_eq_two_mul_card host hhost
    exact_mod_cast hnat
  have hn_choose : (n.choose 1 : ℝ) = (n : ℝ) := by
    rw [Nat.choose_one_right]
  have hd_le_sum : (n : ℝ) * d ≤ ∑ v : Fin n, (deg v : ℝ) := by
    rw [hn_choose] at hcard
    linarith
  have hextra_nonneg : 0 ≤ ((∑ v : Fin n, (deg v : ℝ)) - (n : ℝ) * d) * C :=
    mul_nonneg (by linarith) hC_nonneg
  have hlhs_simp : ((1 : ℕ).factorial : ℝ) * (n.choose 1 : ℝ) * fallingFactorial d t =
      (n : ℝ) * fallingFactorial d t := by
    rw [Nat.factorial_one, Nat.cast_one, one_mul, hn_choose]
  rw [hlhs_simp]
  rw [hconst1, hlin] at hsum_ineq
  change _ ≤ ∑ v : Fin n, ((deg v).descFactorial t : ℝ)
  linarith

/-- Three-edge non-star tight trees (`P_4`) in graphs of average degree `d ≥ 2`. -/
def H1 : Prop :=
  ∀ (n : ℕ), 2 ≤ n →
    ∀ (d : ℝ), ((3 - 1 : ℕ) : ℝ) ≤ d →
    ∀ (host : Finset (Finset (Fin n))), IsUniform 2 host →
      d / (2 : ℝ) * (n.choose 1 : ℝ) ≤ (host.card : ℝ) →
    ∀ (tree : Finset (Finset (Fin (3 + 2 - 1)))), IsTightTree 2 3 tree →
      (¬ ∃ c : Fin (3 + 2 - 1), ∀ e ∈ tree, c ∈ e) →
      ((1 : ℕ).factorial : ℝ) * (n.choose 1 : ℝ) * fallingFactorial d 3 ≤
        (labelledCopies tree host : ℝ)

/-- Non-star tight trees with `t ≥ 4` edges in graphs of average degree `d ≥ t - 1`. -/
def H2 : Prop :=
  ∀ (n t : ℕ), 2 ≤ n → 4 ≤ t →
    ∀ (d : ℝ), ((t - 1 : ℕ) : ℝ) ≤ d →
    ∀ (host : Finset (Finset (Fin n))), IsUniform 2 host →
      d / (2 : ℝ) * (n.choose 1 : ℝ) ≤ (host.card : ℝ) →
    ∀ (tree : Finset (Finset (Fin (t + 2 - 1)))), IsTightTree 2 t tree →
      (¬ ∃ c : Fin (t + 2 - 1), ∀ e ∈ tree, c ∈ e) →
      ((1 : ℕ).factorial : ℝ) * (n.choose 1 : ℝ) * fallingFactorial d t ≤
        (labelledCopies tree host : ℝ)

theorem main : H1 → H2 → OMA.R_arxiv_2609_08012_R1.H1 := by
  intro h1 h2 n t hn ht d hd host hhost hcard tree htree
  by_cases hstar : ∃ c : Fin (t + 2 - 1), ∀ e ∈ tree, c ∈ e
  · obtain ⟨c, hc⟩ := hstar
    exact star_case (by omega) hd host hhost hcard tree htree c hc
  · by_cases ht2 : t = 2
    · subst ht2
      exact (hstar (t2_is_star tree htree)).elim
    · by_cases ht3 : t = 3
      · subst ht3
        exact h1 n hn d hd host hhost hcard tree htree hstar
      · exact h2 n t hn (by omega) d hd host hhost hcard tree htree hstar

end OMA.R_arxiv_2609_08012_R1_H1_R1
