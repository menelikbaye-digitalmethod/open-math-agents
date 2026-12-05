import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1

/-!
# The cost of covering by three-term-progression-free sets

If a finite set of integers has E nonconstant three-term progressions,
a random k-coloring leaves at most E/k² monochromatic triples. Remove
one point from each such triple and cover the removed points using fresh
colors. The resulting finite bound is independent of four-freeness.
Our split retains the actual number E in the residual density condition.

The ascending greedy cover in the first lemmas is from @Mapika's PR 37407.
Board note 197928 by @ssupt also uses random coloring and alteration for a
cardinality-only bound in the neighboring sparse branch.
-/
-- Reduction Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R1.H1.R2 of the dense covering step
-- Credit: @Mapika, @ssupt

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1_H1_R2

open Finset Filter
open scoped Classical

/-- k ordinary colors and k fresh colors suffice at the indicated triple budget. -/
def H1 : Prop :=
  ∀ (S : Finset ℕ) (k : ℕ), 0 < k →
    2 * ((S.powersetCard 3).filter (fun A => ∃ a d : ℕ, 0 < d ∧ A = {a,a+d,a+2*d})).card ≤ k^3*(k+1) →
    ∃ B : Fin (k+k) → Finset ℕ, S ⊆ Finset.univ.biUnion B ∧
      ∀ i, B i ⊆ S ∧ ((B i : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3

/-- The surviving dense case has more than (N/|S|)² progressions. -/
def H2 : Prop :=
  ∃ D : ℝ, 2 ≤ D ∧ ∀ᶠ N : ℕ in atTop, ∀ S : Finset ℕ,
    S ⊆ Finset.Icc 1 N → (S : Set ℕ).IsAPOfLengthFree 4 → N < S.card^2 →
    N^2 < ((S.powersetCard 3).filter (fun A => ∃ a d : ℕ, 0 < d ∧ A = {a,a+d,a+2*d})).card*S.card^2 →
    ∃ (q : ℕ) (B : Fin q → Finset ℕ), S ⊆ Finset.univ.biUnion B ∧
      (∀ i, B i ⊆ Finset.Icc 1 N ∧ ((B i : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3) ∧
      (q : ℝ)^2 * S.card ≤ D^3 * N

theorem bridge (G : Finset ℕ) (h : (∀ a d : ℕ, 0 < d → a ∈ G → a+d ∈ G → a+2*d ∈ G → False)) : ((G : Set ℕ)).IsAPOfLengthFree 3 := by
  intro t ht hAP
  exfalso
  obtain ⟨a, d, hcard, heq⟩ := hAP
  have h0 : a ∈ t := by rw [heq]; exact ⟨0, by norm_num, by simp⟩
  have h1 : a + d ∈ t := by rw [heq]; exact ⟨1, by norm_num, by simp⟩
  have h2 : a + 2 * d ∈ t := by rw [heq]; exact ⟨2, by norm_num, by simp⟩
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    have ht1 : t = {a} := by
      rw [heq]; ext x
      simp only [smul_zero, add_zero, Set.mem_singleton_iff]
      show (∃ n : ℕ, ∃ _ : (n : ℕ∞) < 3, a = x) ↔ x = a
      constructor
      · rintro ⟨n, _, hn⟩; exact hn.symm
      · rintro rfl; exact ⟨0, by norm_num, rfl⟩
    rw [ht1] at hcard
    simp at hcard
  · exact h a d hd (Finset.mem_coe.mp (ht h0)) (Finset.mem_coe.mp (ht h1))
      (Finset.mem_coe.mp (ht h2))

theorem free_of_card_le_two (S : Finset ℕ) (hS : S.card ≤ 2) : (∀ a d : ℕ, 0 < d → a ∈ S → a+d ∈ S → a+2*d ∈ S → False) := by
  intro a d hd ha h1 h2
  have hsub : ({a, a + d, a + 2 * d} : Finset ℕ) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have h3 : ({a, a + d, a + 2 * d} : Finset ℕ).card = 3 :=
    Finset.card_eq_three.mpr ⟨a, a + d, a + 2 * d, by omega, by omega, by omega, rfl⟩
  have := Finset.card_le_card hsub
  omega

theorem greedy (S : Finset ℕ) : ∃ G ⊆ S, (∀ a d : ℕ, 0 < d → a ∈ G → a+d ∈ G → a+2*d ∈ G → False) ∧
    ∀ y ∈ S, y ∉ G → ∃ w ∈ G, ∃ z ∈ G, w < z ∧ y + w = 2 * z := by
  induction S using Finset.induction_on_max with
  | empty => exact ⟨∅, Finset.Subset.refl _, fun a d _ ha => by simp at ha, fun y hy => by simp at hy⟩
  | insert x S hlt ih =>
    obtain ⟨G, hGS, hG, hrest⟩ := ih
    have hGlt : ∀ y ∈ G, y < x := fun y hy => hlt y (hGS hy)
    by_cases hfree : (∀ a d : ℕ, 0 < d → a ∈ (insert x G) → a+d ∈ (insert x G) → a+2*d ∈ (insert x G) → False)
    · refine ⟨insert x G, Finset.insert_subset_insert x hGS, hfree, ?_⟩
      intro y hy hyG
      rw [Finset.mem_insert] at hy hyG
      push Not at hyG
      rcases hy with rfl | hy
      · exact absurd rfl hyG.1
      · obtain ⟨w, hw, z, hz, hwz, he⟩ := hrest y hy hyG.2
        exact ⟨w, Finset.mem_insert_of_mem hw, z, Finset.mem_insert_of_mem hz, hwz, he⟩
    · refine ⟨G, hGS.trans (Finset.subset_insert x S), hG, ?_⟩
      intro y hy hyG
      rw [Finset.mem_insert] at hy
      rcases hy with rfl | hy
      · push Not at hfree
        obtain ⟨a, d, hd, ha, had, ha2d⟩ := hfree
        rw [Finset.mem_insert] at ha had ha2d
        rcases ha with ha | ha
        · rcases had with had | had
          · omega
          · have := hGlt _ had; omega
        rcases had with had | had
        · rcases ha2d with ha2d | ha2d
          · omega
          · have := hGlt _ ha2d; omega
        rcases ha2d with ha2d | ha2d
        · exact ⟨a, ha, a + d, had, by omega, by omega⟩
        · exact absurd (hG a d hd ha had ha2d) id
      · exact hrest y hy hyG

theorem count (G S : Finset ℕ)
    (h : ∀ y ∈ S, ∃ w ∈ G, ∃ z ∈ G, w < z ∧ y + w = 2 * z) :
    2 * S.card ≤ G.card * (G.card - 1) := by
  have h1 : S ⊆ ((G ×ˢ G).filter (fun p : ℕ × ℕ => p.1 < p.2)).image
      (fun p : ℕ × ℕ => 2 * p.2 - p.1) := by
    intro y hy
    obtain ⟨w, hw, z, hz, hwz, he⟩ := h y hy
    rw [Finset.mem_image]
    exact ⟨(w, z), by simp [hw, hz, hwz], by simp only; omega⟩
  have h2 : ((G ×ˢ G).filter (fun p : ℕ × ℕ => p.1 < p.2)).card ≤ (G.powersetCard 2).card := by
    apply Finset.card_le_card_of_injOn (fun p : ℕ × ℕ => ({p.1, p.2} : Finset ℕ))
    · intro p hp
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp
      simp only [Finset.mem_coe, Finset.mem_powersetCard]
      refine ⟨?_, ?_⟩
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hp.1.1
        · exact hp.1.2
      · exact Finset.card_pair (by omega)
    · intro p hp p' hp' he
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp hp'
      simp only at he
      have e1 : p.1 ∈ ({p'.1, p'.2} : Finset ℕ) := by
        rw [← he]; simp
      have e2 : p.2 ∈ ({p'.1, p'.2} : Finset ℕ) := by
        rw [← he]; simp
      have e3 : p'.1 ∈ ({p.1, p.2} : Finset ℕ) := by
        rw [he]; simp
      have e4 : p'.2 ∈ ({p.1, p.2} : Finset ℕ) := by
        rw [he]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at e1 e2 e3 e4
      exact Prod.ext (by omega) (by omega)
  have h3 := (Finset.card_le_card h1).trans (Finset.card_image_le.trans h2)
  rw [Finset.card_powersetCard, Nat.choose_two_right] at h3
  have := Nat.mul_div_le (G.card * (G.card - 1)) 2
  omega

theorem rounds : ∀ (m : ℕ) (S : Finset ℕ), 2 * S.card ≤ m * (m + 1) →
    ∃ B : Fin m → Finset ℕ, S ⊆ Finset.univ.biUnion B ∧ ∀ i, B i ⊆ S ∧ (∀ a d : ℕ, 0 < d → a ∈ (B i) → a+d ∈ (B i) → a+2*d ∈ (B i) → False) := by
  intro m
  induction m with
  | zero =>
    intro S hS
    have : S = ∅ := Finset.card_eq_zero.mp (by omega)
    subst this
    exact ⟨fun _ => ∅, Finset.empty_subset _, fun i => i.elim0⟩
  | succ m ih =>
    intro S hS
    obtain ⟨G, hGS, hG, hrest⟩ := greedy S
    have hT := Finset.card_sdiff_add_card_eq_card hGS
    have hcnt := count G (S \ G) (fun y hy => by
      rw [Finset.mem_sdiff] at hy
      exact hrest y hy.1 hy.2)
    have hbound : 2 * (S \ G).card ≤ m * (m + 1) := by
      rcases Nat.lt_or_ge m G.card with hk | hk
      · nlinarith
      · calc 2 * (S \ G).card ≤ G.card * (G.card - 1) := hcnt
          _ ≤ m * (m + 1) := Nat.mul_le_mul hk (by omega)
    obtain ⟨B', hcov, hB'⟩ := ih (S \ G) hbound
    refine ⟨(Fin.cons G B' : Fin (m + 1) → Finset ℕ), ?_, ?_⟩
    · intro y hy
      rw [Finset.mem_biUnion]
      by_cases hyG : y ∈ G
      · exact ⟨0, Finset.mem_univ _, by simpa using hyG⟩
      · have hy' : y ∈ S \ G := Finset.mem_sdiff.mpr ⟨hy, hyG⟩
        obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp (hcov hy')
        exact ⟨i.succ, Finset.mem_univ _, by simpa using hi⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using ⟨hGS, hG⟩
      · simp only [Fin.cons_succ]
        exact ⟨(hB' j).1.trans Finset.sdiff_subset, (hB' j).2⟩


lemma constant_color_count {V : Type*} [Fintype V] (A : Finset V) (hA : A.card=3)
    (k : ℕ) :
    k^2 * ((Finset.univ : Finset (V → Fin k)).filter
      (fun c => ∃ i : Fin k, ∀ v ∈ A, c v=i)).card ≤
      Fintype.card (V → Fin k) := by
  let X := fun i : Fin k => Fintype.piFinset (fun x : V => if x∈A then {i} else Finset.univ)
  have cover : ((Finset.univ : Finset (V → Fin k)).filter
      (fun c => ∃ i : Fin k, ∀ v ∈ A, c v=i)) ⊆ Finset.univ.biUnion X := by
    intro c hc
    obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hc).2
    apply Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, ?_⟩
    apply Fintype.mem_piFinset.mpr
    intro v
    by_cases h : v ∈ A
    · simp [h,hi v h]
    · simp [h]
  have cardX (i : Fin k) : (X i).card = k^(Fintype.card V-3) := by
    simp only [X, Fintype.card_piFinset]
    have prod : (∏ v : V, (if v∈A then ({i}:Finset (Fin k)) else univ).card) =
        ∏ v : V, (if v∈A then 1 else k) := by
      apply prod_congr rfl
      intro v _
      split_ifs <;> simp
    rw [prod, Finset.prod_ite]
    have eq : (univ.filter (fun v : V => v ∉ A)) = univ \ A := by ext x; simp
    simp [eq, Finset.card_sdiff_of_subset (Finset.subset_univ A),hA]
  have hc := (Finset.card_le_card cover).trans (Finset.card_biUnion_le ..)
  simp only [cardX, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hc
  have hN : 3 ≤ Fintype.card V := hA ▸ A.card_le_univ
  calc
    _ ≤ k^2 * (k * k^(Fintype.card V-3)) := Nat.mul_le_mul_left _ hc
    _ = k^(Fintype.card V) := by
      rw [← mul_assoc, show k^2 * k = k^3 by ring, ←pow_add]
      congr 1
      omega
    _ = _ := by simp

lemma few_monochrom {V E : Type*} [Fintype V] (T : Finset E) (vertices : E→Finset V)
    (sizes : ∀ e ∈ T, (vertices e).card=3) (k : ℕ) (hk : 0<k) :
    ∃ c : V→Fin k, k^2 * (T.filter fun e => ∃ i : Fin k, ∀ v ∈ vertices e, c v=i).card ≤ T.card := by
  classical
  let U := (univ : Finset (V → Fin k))
  let R := fun (c : V→Fin k) (e : E) => ∃ i : Fin k, ∀ v ∈ vertices e, c v=i
  have count := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow R (s:=U) (t:=T)
  change (∑ c ∈ U, (T.filter (R c)).card) = ∑ e ∈ T, (U.filter (fun c => R c e)).card at count
  have total : (∑ c ∈ U, k^2 * (T.filter (R c)).card) ≤ U.card*T.card := by
    rw [←Finset.mul_sum, count, Finset.mul_sum]
    calc
      _ ≤ ∑ _ ∈ T, U.card := Finset.sum_le_sum fun e he =>
        constant_color_count (vertices e) (sizes e he) k
      _ = _ := by simp [mul_comm]
  by_contra! bad
  have hne : U.Nonempty := ⟨fun _ => ⟨0,hk⟩, mem_univ _⟩
  have lt : (∑ _ ∈ U, T.card) < ∑ c ∈ U, k^2 * (T.filter (R c)).card :=
    Finset.sum_lt_sum_of_nonempty hne fun c _ => bad c
  simpa using (not_lt_of_ge total) (by simpa using lt)
lemma monochrom_family {V E : Type*} [Fintype V] (T : Finset E) (v : E → Finset V)
    (sizes : ∀ e ∈ T, (v e).card = 3) (k : ℕ) (hk : 0 < k) :
    ∃ (c : V → Fin k) (M : Finset E),
      (∀ e, e ∈ M ↔ e ∈ T ∧ ∃ i : Fin k, ∀ x ∈ v e, c x = i) ∧ k^2*M.card ≤ T.card := by
  obtain ⟨c,h⟩ := few_monochrom T v sizes k hk
  exact ⟨c,_,fun _ => Finset.mem_filter,h⟩


/-- A sparse family of monochromatic triples has a small vertex cover. -/
theorem progression_cover : H1 := by
  intro S k hk budget
  let P := ((S.powersetCard 3).filter (fun A => ∃ a d : ℕ, 0 < d ∧ A = {a,a+d,a+2*d}))
  let vertices : Finset ℕ → Finset ↥S := fun e => S.attach.filter (fun x => (x : ℕ) ∈ e)
  have props {e : Finset ℕ} (he : e∈P) : e⊆S ∧ e.card=3 :=
    Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1
  have vsize : ∀ e ∈ P, (vertices e).card=3 := by
    intro e he
    have eq : S.filter (fun x => x ∈ e) = e := by
      ext x
      simp only [mem_filter]
      exact ⟨And.right, fun h => ⟨(props he).1 h,h⟩⟩
    change (S.attach.filter _).card = 3
    have hh := congrArg Finset.card (Finset.filter_attach (fun x : ℕ => x ∈ e) S)
    exact hh.trans (by simp only [Finset.card_map, Finset.card_attach, eq, (props he).2])
  obtain ⟨c,M,hM,hmono⟩ := monochrom_family (V:=↥S) P vertices vsize k hk
  let pick := fun e : Finset ℕ => if h : e.Nonempty then e.min' h else 0
  let U := M.image pick
  have pick_mem {e : Finset ℕ} (he : e∈M) : pick e ∈ e := by
    have sz := (props ((hM e).mp he).1).2
    have hn : e.Nonempty := Finset.card_pos.mp (by omega)
    simp [pick,hn,Finset.min'_mem]
  have usub : U ⊆ S := by
    intro x hx
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    exact (props ((hM e).mp he).1).1 (pick_mem he)
  have hu : U.card ≤ M.card := Finset.card_image_le (s:=M) (f:=pick)
  have ucount : k^2*U.card ≤ P.card := (Nat.mul_le_mul_left (k^2) hu).trans hmono
  have usize : 2*U.card ≤ k*(k+1) := by
    apply Nat.le_of_mul_le_mul_left (c:=k^2) _ (by positivity)
    calc
      _ = 2*(k^2*U.card) := by ring
      _ ≤ 2*P.card := Nat.mul_le_mul_left 2 ucount
      _ ≤ k^3*(k+1) := budget
      _ = _ := by ring
  obtain ⟨B₁,hcov₁,hB₁⟩ := rounds k U usize
  let B₀ := fun i : Fin k => (S \ U).filter (fun x => ∀ h : x∈S, c ⟨x,h⟩=i)
  have fiber {i : Fin k} {x : ℕ} (hx : x∈B₀ i) :
      ∃ h : x∈S, x∉U ∧ c ⟨x,h⟩=i := by
    obtain ⟨hu, h⟩ := mem_filter.mp hx
    obtain ⟨hxS,hxU⟩ := mem_sdiff.mp hu
    exact ⟨hxS,hxU,h hxS⟩
  have hfree (i : Fin k) : ((B₀ i : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3 := by
    apply bridge
    intro a d hd ha hb hc
    let e : Finset ℕ := {a,a+d,a+2*d}
    have eB : e ⊆ B₀ i := by
      intro x hx
      simp only [e,mem_insert,mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have eS : e ⊆ S := fun x hx => (fiber (eB hx)).choose
    have eP : e∈P := by
      apply mem_filter.mpr
      refine ⟨mem_powersetCard.mpr ⟨eS, ?_⟩,a,d,hd,rfl⟩
      exact Finset.card_eq_three.mpr ⟨a,a+d,a+2*d,by omega,by omega,by omega,rfl⟩
    have eM : e∈M := by
      apply (hM e).mpr ⟨eP,i,?_⟩
      intro v hv
      exact (fiber (eB (mem_filter.mp hv).2)).choose_spec.2
    have inU : pick e ∈ U := mem_image_of_mem _ eM
    exact (fiber (eB (pick_mem eM))).choose_spec.1 inU
  refine ⟨Fin.append B₀ B₁, ?_, ?_⟩
  · intro x hx
    apply mem_biUnion.mpr
    by_cases h : x∈U
    · obtain ⟨i,_,hi⟩ := mem_biUnion.mp (hcov₁ h)
      exact ⟨Fin.natAdd k i,mem_univ _,by simpa only [Fin.append_right] using hi⟩
    · let i := c ⟨x,hx⟩
      have hi : x∈B₀ i := mem_filter.mpr ⟨mem_sdiff.mpr ⟨hx,h⟩,fun _ => rfl⟩
      exact ⟨Fin.castAdd k i,mem_univ _,by simpa using hi⟩
  · intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa using (show B₀ j ⊆ S ∧ ((B₀ j : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3 from
        ⟨fun x hx => (fiber hx).choose,hfree j⟩)
    · simpa only [Fin.append_right] using And.intro ((hB₁ j).1.trans usub) (bridge _ (hB₁ j).2)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1.H1 := by
  intro color residual
  obtain ⟨D,hD,eventual⟩ := residual
  refine ⟨max D 4, (le_max_left ..).trans' hD, ?_⟩
  filter_upwards [eventual] with N hr
  intro S hSN hf dense
  let P := ((S.powersetCard 3).filter (fun A => ∃ a d : ℕ, 0 < d ∧ A = {a,a+d,a+2*d}))
  by_cases h : N^2 < P.card*S.card^2
  · obtain ⟨q,B,hcov,hB,hprice⟩ := hr S hSN hf dense h
    exact ⟨q,B,hcov,hB,hprice.trans (by gcongr; exact le_max_left ..)⟩
  have hm : 0 < S.card := by
    by_contra! hn
    have hz : S.card = 0 := by omega
    simp [hz] at dense
  have leN : S.card ≤ N := by simpa using Finset.card_le_card hSN
  let t := (N/S.card).sqrt
  let k := t+1
  have posT : 0<t := Nat.sqrt_pos.mpr ((Nat.le_div_iff_mul_le hm).mpr (by simpa using leN))
  have lo : t^2*S.card ≤ N := (Nat.le_div_iff_mul_le hm).mp (Nat.sqrt_le' _)
  have hi : N < k^2*S.card := (Nat.div_lt_iff_lt_mul hm).mp (Nat.lt_succ_sqrt' _)
  have eBound : P.card ≤ k^4 := by
    apply Nat.le_of_mul_le_mul_right (c:=S.card^2) _ (by positivity)
    calc
      _ ≤ N^2 := Nat.le_of_not_gt h
      _ ≤ (k^2*S.card)^2 := Nat.pow_le_pow_left hi.le 2
      _ = _ := by ring
  have budget : 2*P.card ≤ (2*k)^3*(2*k+1) := by nlinarith
  obtain ⟨B, cov, good⟩ := color S (2*k) (by dsimp [k]; omega) budget
  have size : k ≤ 2*t := by dsimp [k]; omega
  have price : ((2*k+2*k)^2)*S.card ≤ 64*N := by
    calc
      _ = 16*(k^2*S.card) := by ring
      _ ≤ 16*((2*t)^2*S.card) := by gcongr
      _ = 64*(t^2*S.card) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ lo
  refine ⟨_,B,cov,fun i => ⟨(good i).1.trans hSN,(good i).2⟩, ?_⟩
  have hreal : ((2*k+2*k : ℕ) : ℝ)^2 * S.card ≤ (4:ℝ)^3*N := by
    norm_num
    exact_mod_cast price
  exact hreal.trans (by gcongr; exact le_max_right ..)

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1_H1_R2
