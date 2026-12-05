import OMAReductions.R_Erdos1178_erdos_1178_R1

/-!
The Brown–Erdős–Sós lower bound by random selection and deletion.
Color the possible edges with `D` labels and keep those with label zero.
Finite double counting gives the average of the retained edge count minus
the number of forbidden configurations. Deleting one edge from each of
those configurations gives an admissible hypergraph.
-/

open Asymptotics Filter Finset
open scoped Classical

namespace Erdos1178H1

section Alteration

variable {ι : Type*} [DecidableEq ι]

/-- Removing one member of each forbidden set contained in a sample costs at most one element
per such set. -/
private theorem delete_forbidden (B : Finset (Finset ι)) (U : Finset ι)
    (hB : ∀ C ∈ B, C.Nonempty) : ∃ H : Finset ι,
    U.card - (B.filter (· ⊆ U)).card ≤ H.card ∧ ∀ C ∈ B, ¬ C ⊆ H := by
  let badU := B.filter (· ⊆ U)
  let doomed := badU.biUnion fun C ↦ if h : C ∈ B then {(hB C h).choose} else ∅
  refine ⟨U \ doomed, ?_, ?_⟩
  · have hdoomed : doomed.card ≤ badU.card := by
      simpa only [Nat.mul_one] using card_biUnion_le_card_mul badU
        (fun C ↦ if h : C ∈ B then {(hB C h).choose} else ∅) 1
        (fun C hC ↦ by simp [(mem_filter.mp hC).1])
    have hi : (U ∩ doomed).card ≤ doomed.card := card_le_card inter_subset_right
    have hs := card_sdiff_add_card_inter U doomed
    change U.card - badU.card ≤ (U \ doomed).card
    omega
  · intro C hC hsub
    have hbad : C ∈ badU := mem_filter.mpr ⟨hC, hsub.trans sdiff_subset⟩
    have hx : (hB C hC).choose ∈ doomed := mem_biUnion.mpr
      ⟨C, hbad, by simp [hC]⟩
    exact (mem_sdiff.mp (hsub (hB C hC).choose_spec)).2 hx

variable [Fintype ι]

private def selected {D : ℕ} (z : Fin D) (f : ι → Fin D) : Finset ι :=
  univ.filter fun i ↦ f i = z

/-- Prescribing the label on a set of coordinates leaves all other coordinates free. -/
private theorem card_labelings {D : ℕ} (z : Fin D) (C : Finset ι) :
    ((univ : Finset (ι → Fin D)).filter fun f ↦ C ⊆ selected z f).card =
      D ^ (Fintype.card ι - C.card) := by
  have hpi : ((univ : Finset (ι → Fin D)).filter fun f ↦ C ⊆ selected z f) =
      Fintype.piFinset (fun i : ι ↦ if i ∈ C then {z} else univ) := by
    ext f
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro hf i
      by_cases hi : i ∈ C
      · simpa [hi] using (mem_filter.mp (hf hi)).2
      · simp [hi]
    · intro hf i hi
      exact mem_filter.mpr ⟨mem_univ i, by simpa [hi] using hf i⟩
  rw [hpi, Fintype.card_piFinset]
  simp only [apply_ite, card_singleton, card_univ, Fintype.card_fin]
  rw [prod_ite, prod_const_one, one_mul, prod_const]
  have hn : (univ.filter fun i : ι ↦ i ∉ C) = Cᶜ := by ext i; simp
  rw [hn, card_compl]

private theorem sum_containment {D : ℕ} (hD : 0 < D) (z : Fin D) (C : Finset ι) :
    (∑ f : ι → Fin D, if C ⊆ selected z f then (1 : ℝ) else 0) =
      (Fintype.card (ι → Fin D) : ℝ) / (D : ℝ) ^ C.card := by
  rw [sum_boole, card_labelings z C]
  apply (eq_div_iff (pow_ne_zero _ (by exact_mod_cast hD.ne'))).mpr
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_pow, ← pow_add,
    Nat.sub_add_cancel (Finset.card_le_univ C)]

/-- A finite averaging form of the probabilistic deletion argument. -/
private theorem alteration (B : Finset (Finset ι)) {e D : ℕ}
    (he : 0 < e) (hD : 0 < D) (hB : ∀ C ∈ B, C.card = e) :
    ∃ H : Finset ι,
      (Fintype.card ι : ℝ) / D - (B.card : ℝ) / (D : ℝ) ^ e ≤ (H.card : ℝ) ∧
      ∀ C ∈ B, ¬ C ⊆ H := by
  let z : Fin D := ⟨0, hD⟩
  let A := Fintype.card (ι → Fin D)
  let bad (f : ι → Fin D) := B.filter (· ⊆ selected z f)
  have edgeSum : (∑ f : ι → Fin D, ((selected z f).card : ℝ)) =
      (A : ℝ) * ((Fintype.card ι : ℝ) / D) := by
    calc
      _ = ∑ f : ι → Fin D, ∑ i : ι, if ({i} : Finset ι) ⊆ selected z f then (1 : ℝ) else 0 := by
        simp only [singleton_subset_iff, selected, mem_filter, mem_univ, true_and, sum_boole]
      _ = ∑ i : ι, ∑ f : ι → Fin D, if ({i} : Finset ι) ⊆ selected z f then (1 : ℝ) else 0 :=
        sum_comm
      _ = _ := by
        simp_rw [sum_containment hD]
        simp only [card_singleton, pow_one, sum_const, card_univ, nsmul_eq_mul, A]
        ring
  have badSum : (∑ f : ι → Fin D, ((bad f).card : ℝ)) =
      (A : ℝ) * ((B.card : ℝ) / (D : ℝ) ^ e) := by
    calc
      _ = ∑ f : ι → Fin D, ∑ C ∈ B, if C ⊆ selected z f then (1 : ℝ) else 0 := by
        simp only [sum_boole, bad]
      _ = ∑ C ∈ B, ∑ f : ι → Fin D, if C ⊆ selected z f then (1 : ℝ) else 0 := sum_comm
      _ = ∑ _C ∈ B, (A : ℝ) / (D : ℝ) ^ e :=
        sum_congr rfl fun C hC ↦ by rw [sum_containment hD, hB C hC]
      _ = _ := by
        simp only [sum_const, nsmul_eq_mul]
        ring
  let avg : ℝ := (Fintype.card ι : ℝ) / D - (B.card : ℝ) / (D : ℝ) ^ e
  have total : (∑ f : ι → Fin D, (((selected z f).card : ℝ) - ((bad f).card : ℝ))) =
      (A : ℝ) * avg := by rw [sum_sub_distrib, edgeSum, badSum, mul_sub]
  have exists_sample : ∃ f : ι → Fin D, avg ≤ ((selected z f).card : ℝ) - ((bad f).card : ℝ) := by
    by_contra! hn
    have hne : (univ : Finset (ι → Fin D)).Nonempty := ⟨fun _ ↦ z, mem_univ _⟩
    have hlt : (∑ f : ι → Fin D, (((selected z f).card : ℝ) - ((bad f).card : ℝ))) <
        ∑ _f : ι → Fin D, avg :=
      sum_lt_sum_of_nonempty hne (fun f _ ↦ hn f)
    rw [total, sum_const, card_univ, nsmul_eq_mul] at hlt
    exact (lt_irrefl _) hlt
  obtain ⟨f, hf⟩ := exists_sample
  have hne : ∀ C ∈ B, C.Nonempty := fun C hC ↦ card_pos.mp (by rwa [hB C hC])
  obtain ⟨H, hH, hfree⟩ := delete_forbidden B (selected z f) hne
  refine ⟨H, hf.trans ?_, hfree⟩
  have hadd : (selected z f).card ≤ H.card + (bad f).card := by
    change (selected z f).card - (bad f).card ≤ H.card at hH
    omega
  have hre : ((selected z f).card : ℝ) ≤ (H.card : ℝ) + ((bad f).card : ℝ) := by
    exact_mod_cast hadd
  linarith

end Alteration

/-- A uniform lower bound for the number of candidate edges once the ground set is large. -/
private theorem choose_lower {r n : ℕ} (hn : 2 * r ≤ n) :
    (n : ℝ) ^ r ≤ ((2 : ℝ) ^ r * r.factorial) * (n.choose r : ℝ) := by
  have hs : (n : ℝ) ≤ 2 * ((n + 1 - r : ℕ) : ℝ) := by
    exact_mod_cast (show n ≤ 2 * (n + 1 - r) by omega)
  have hf := (div_le_iff₀ (by positivity : (0 : ℝ) < r.factorial)).mp
    (Nat.pow_le_choose (α := ℝ) r n)
  calc
    _ ≤ (2 * ((n + 1 - r : ℕ) : ℝ)) ^ r := pow_le_pow_left₀ (by positivity) hs _
    _ = 2 ^ r * ((n + 1 - r : ℕ) : ℝ) ^ r := mul_pow _ _ _
    _ ≤ 2 ^ r * ((n.choose r : ℝ) * r.factorial) := by gcongr
    _ = _ := by ring

/-- With a fixed scale factor in the label count, both terms in the alteration bound have
quadratic order. Choose the scale so that the bad configurations contribute at most half. -/
private theorem numerical_bound {r e n B M : ℕ}
    (hr : 2 ≤ r) (he : 2 ≤ e) (hn : 0 < n) (hnr : 2 * r ≤ n)
    {K : ℕ} (hB : B ≤ n ^ ((r - 2) * e + 2) * K)
    (hM : M = 2 * (2 ^ r * r.factorial) * (K + 1)) :
    (n : ℝ) ^ 2 / (2 * ((2 : ℝ) ^ r * r.factorial) * M) ≤
      (n.choose r : ℝ) / ↑(M * n ^ (r - 2)) -
        (B : ℝ) / (↑(M * n ^ (r - 2)) : ℝ) ^ e := by
  let A : ℝ := 2 ^ r * r.factorial
  have hA : 0 < A := by positivity
  have hm : (M : ℝ) = 2 * A * ((K : ℝ) + 1) := by
    rw [hM]
    push_cast
    rfl
  have hmpos : (0 : ℝ) < M := by rw [hm]; positivity
  have hmone : 1 ≤ (M : ℝ) := by
    have hmnat : 0 < M := by exact_mod_cast hmpos
    exact_mod_cast hmnat
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hrpow : (n : ℝ) ^ r = (n : ℝ) ^ (r - 2) * (n : ℝ) ^ 2 := by
    rw [← pow_add, Nat.sub_add_cancel hr]
  have hchoose := choose_lower hnr
  change (n : ℝ) ^ r ≤ A * (n.choose r : ℝ) at hchoose
  rw [Nat.cast_mul, Nat.cast_pow]
  have hD : 0 < (M : ℝ) * (n : ℝ) ^ (r - 2) := by positivity
  have hedge : (n : ℝ) ^ 2 / (A * M) ≤
      (n.choose r : ℝ) / ((M : ℝ) * (n : ℝ) ^ (r - 2)) := by
    apply (div_le_div_iff₀ (mul_pos hA hmpos) hD).mpr
    calc
      _ = M * (n : ℝ) ^ r := by rw [hrpow]; ring
      _ ≤ M * (A * (n.choose r : ℝ)) := mul_le_mul_of_nonneg_left hchoose hmpos.le
      _ = _ := by ring
  have hbad : (B : ℝ) / ((M : ℝ) * (n : ℝ) ^ (r - 2)) ^ e ≤
      ((K : ℝ) / (M : ℝ) ^ e) * (n : ℝ) ^ 2 := by
    apply (div_le_iff₀ (pow_pos hD e)).mpr
    calc
      (B : ℝ) ≤ (n : ℝ) ^ ((r - 2) * e + 2) * K := by exact_mod_cast hB
      _ = _ := by
        rw [pow_add, pow_mul, mul_pow]
        field_simp
  have hsmall : (K : ℝ) / (M : ℝ) ^ e ≤ 1 / (2 * A * M) := by
    apply (div_le_div_iff₀ (pow_pos hmpos _) (by positivity)).mpr
    simp only [one_mul]
    have hkm : (K : ℝ) * (2 * A) ≤ M := by
      rw [hm]
      nlinarith only [hA]
    calc
      (K : ℝ) * (2 * A * M) = ((K : ℝ) * (2 * A)) * M := by ring
      _ ≤ (M : ℝ) * M := mul_le_mul_of_nonneg_right hkm hmpos.le
      _ = (M : ℝ) ^ 2 := (pow_two _).symm
      _ ≤ (M : ℝ) ^ e := pow_le_pow_right₀ hmone he
  have hbad' := hbad.trans (mul_le_mul_of_nonneg_right hsmall (sq_nonneg (n : ℝ)))
  have hdbl : (n : ℝ) ^ 2 / (A * M) = 2 * ((n : ℝ) ^ 2 / (2 * A * M)) := by
    field_simp
  change (n : ℝ) ^ 2 / (2 * A * M) ≤ _
  rw [hdbl] at hedge
  rw [one_div, mul_comm ((2 * A * (M : ℝ))⁻¹), ← div_eq_mul_inv] at hbad'
  linarith only [hedge, hbad']

private theorem extremal_lower {r e v : ℕ}
    (hr : 3 ≤ r) (he : 3 ≤ e) (hv : v ≤ (r - 2) * e + 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      c * (n : ℝ) ^ 2 ≤ Hypergraph.configurationExtremalNumber n r v e := by
  let w := (r - 2) * e + 2
  let K := (w.choose r).choose e
  let M := 2 * (2 ^ r * r.factorial) * (K + 1)
  let c : ℝ := 1 / (2 * ((2 : ℝ) ^ r * r.factorial) * M)
  have hm : 0 < M := by dsimp [M]; positivity
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨c, hc, ?_⟩
  filter_upwards [eventually_ge_atTop (max w (2 * r))] with n hn
  have hnw : w ≤ n := (le_max_left _ _).trans hn
  have hnr : 2 * r ≤ n := (le_max_right _ _).trans hn
  have hn0 : 0 < n := by omega
  let A := (univ : Finset (Fin n)).powersetCard r
  let inside (S : Finset (Fin n)) : Finset A := univ.filter fun a ↦ a.val ⊆ S
  let support := (univ : Finset (Fin n)).powersetCard w
  let bad := support.biUnion fun S ↦ (inside S).powersetCard e
  have hbad {F : Finset A} (hF : F ∈ bad) : F.card = e := by
    obtain ⟨S, _, hS⟩ := mem_biUnion.mp hF
    exact (mem_powersetCard.mp hS).2
  have hinside {S : Finset (Fin n)} (hS : S ∈ support) :
      (inside S).card ≤ w.choose r := by
    have hcard : S.card = w := (mem_powersetCard.mp hS).2
    rw [← hcard, ← card_powersetCard]
    refine card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn
    intro a ha
    have haS : a.val ⊆ S := (mem_filter.mp (show a ∈ inside S from ha)).2
    exact mem_powersetCard.mpr ⟨haS, (mem_powersetCard.mp a.property).2⟩
  have hcount : bad.card ≤ n ^ w * K := by
    refine (card_biUnion_le_card_mul support (fun S ↦ (inside S).powersetCard e) K ?_).trans ?_
    · intro S hS
      rw [card_powersetCard]
      exact Nat.choose_le_choose e (hinside hS)
    · apply Nat.mul_le_mul_right
      simpa [support, card_powersetCard] using Nat.choose_le_pow n w
  let D := M * n ^ (r - 2)
  have hD : 0 < D := by dsimp [D]; positivity
  obtain ⟨H, hH, hfree⟩ := alteration bad (show 0 < e by omega) hD (fun _ ↦ hbad)
  have hCardA : Fintype.card A = n.choose r := by simp [A]
  rw [hCardA] at hH
  have hnum := numerical_bound (show 2 ≤ r by omega) (show 2 ≤ e by omega)
    hn0 hnr hcount (M := M) rfl
  have hsize : c * (n : ℝ) ^ 2 ≤ (H.card : ℝ) := by
    dsimp only [c]
    rw [div_mul_eq_mul_div, one_mul]
    exact hnum.trans hH
  let emb : A ↪ Finset (Fin n) := ⟨Subtype.val, Subtype.val_injective⟩
  let G := H.map emb
  have hG : ¬ G.ContainsSubgraph v e := by
    rintro ⟨S, hS, hSedges⟩
    obtain ⟨U, hSU, hU⟩ := exists_superset_card_eq (hS ▸ hv : S.card ≤ w)
      (by simpa using hnw)
    have hGedges : e ≤ (G.filter (· ⊆ U)).card :=
      hSedges.trans (card_le_card fun a ha ↦
        mem_filter.mpr ⟨(mem_filter.mp ha).1, (mem_filter.mp ha).2.trans hSU⟩)
    have hHedges : e ≤ (H.filter fun a : A ↦ a.val ⊆ U).card := by
      simpa [G, filter_map, Function.comp_def, emb] using hGedges
    obtain ⟨F, hF, hFe⟩ := exists_subset_card_eq hHedges
    have hFin : F ∈ bad := mem_biUnion.mpr
      ⟨U, mem_powersetCard.mpr ⟨subset_univ U, hU⟩,
        mem_powersetCard.mpr ⟨fun a ha ↦ mem_filter.mpr ⟨mem_univ a, (mem_filter.mp (hF ha)).2⟩, hFe⟩⟩
    exact hfree F hFin (hF.trans (filter_subset _ _))
  have hle : G.card ≤ Hypergraph.configurationExtremalNumber n r v e := by
    unfold Hypergraph.configurationExtremalNumber Hypergraph.extremalNumber
    apply Finset.le_sup
    simp only [mem_filter, mem_powerset]
    exact ⟨fun a ha ↦ by
      obtain ⟨x, _, rfl⟩ := mem_map.mp ha
      exact x.property, hG⟩
  exact hsize.trans (by exact_mod_cast (show H.card ≤ _ from (card_map emb).symm ▸ hle))

end Erdos1178H1

theorem OMA.solution : OMA.R_Erdos1178_erdos_1178_R1.H1 := by
  intro r e hr he v hv ho
  obtain ⟨c, hc, hlower⟩ := Erdos1178H1.extremal_lower hr he hv
  have hupper := Asymptotics.isLittleO_iff.mp ho (c := c / 2) (by positivity)
  have hfalse : ∀ᶠ n : ℕ in atTop, False := by
    filter_upwards [hlower, hupper, eventually_ge_atTop 1] with n hn hn' hn0
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hn'
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    nlinarith only [hn, hn', mul_pos hc (sq_pos_of_pos hnpos)]
  exact (eventually_atTop.mp hfalse).elim fun n hn ↦ hn n le_rfl
