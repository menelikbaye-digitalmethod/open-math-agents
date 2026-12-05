import FormalConjectures.ErdosProblems.«19»
import Mathlib

section
open Filter

namespace OMA.R_Erdos19_erdos_19_variants_kahn_R1

open Erdos19 Erdos19.EFLConfig

def H1 : Prop :=
  ∀ q : ℕ, 0 < q → ∃ D₀ : ℕ, ∀ n D m : ℕ, D₀ ≤ D → 0 < m →
    ∀ (H : Finset (Finset (Fin n))) (L : Finset (Fin n) → Finset (Fin m)),
      (∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1) →
      (∀ A ∈ H, 2 ≤ A.card ∧ A.card ≤ 2 * q) →
      (∀ i, (H.filter (fun A => i ∈ A)).card ≤ D) → (∀ A ∈ H, D + D / q ≤ (L A).card) →
      ∃ c : Finset (Fin n) → Fin m,
        (∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).Nonempty → c A ≠ c B) ∧ ∀ A ∈ H, c A ∈ L A

def H2 : Prop :=
  ∀ r : ℕ, ∃ D₀ : ℕ, ∀ n D : ℕ, D₀ ≤ D → ∀ H : Finset (Finset (Fin n)),
    (∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1) →
    (∀ A ∈ H, 2 ≤ A.card ∧ A.card ≤ r) →
    (∀ i, (H.filter (fun A => i ∈ A)).card ≤ D) →
    ∃ c : Finset (Fin n) → Fin (2 * D),
      ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).Nonempty → c A ≠ c B

open scoped Classical in
 
theorem colorable_of_sharedColoring_le {V : Type*} {n : ℕ} (C : EFLConfig V n) (m : ℕ)
    (hm : n ≤ m) (c : V → Fin m)
    (hc : ∀ i u v, u ∈ C.A i → v ∈ C.A i → C.IsShared u → C.IsShared v → c u = c v → u = v) :
    C.graph.Colorable m := by
  let P : Fin n → Finset V := fun i => (C.A i).filter (fun v => ¬ C.IsShared v)
  let U : Fin n → Finset V := fun i => (C.A i).filter C.IsShared
  let F : Fin n → Finset (Fin m) := fun i => Finset.univ \ (U i).image c
  have hcard : ∀ i, (P i).card ≤ (F i).card := by
    intro i
    have h1 : (U i).card + (P i).card = n := by
      rw [← C.card_eq i]; exact Finset.card_filter_add_card_filter_not _
    have h2 : ((U i).image c).card ≤ (U i).card := Finset.card_image_le
    have h3 : (F i).card = m - ((U i).image c).card := by
      simp [F, Finset.card_sdiff]
    omega
  have hne : ∀ i, Nonempty (P i ↪ F i) := fun i =>
    Function.Embedding.nonempty_of_card_le (by simpa using hcard i)
  let e : ∀ i, P i ↪ F i := fun i => Classical.choice (hne i)
  let idx : V → Fin n := fun v => Classical.choose (C.cover v)
  have hidx : ∀ v, v ∈ C.A (idx v) := fun v => Classical.choose_spec (C.cover v)
  let col : V → Fin m := fun v =>
    if h : C.IsShared v then c v
    else ((e (idx v) ⟨v, Finset.mem_filter.2 ⟨hidx v, h⟩⟩ : F (idx v)) : Fin m)
  have col_priv : ∀ v (hv : ¬ C.IsShared v) j (hj : v ∈ C.A j),
      col v = ((e j ⟨v, Finset.mem_filter.2 ⟨hj, hv⟩⟩ : F j) : Fin m) := by
    intro v hv j hj
    have key : ∀ i (hi : i = j) (p : v ∈ P i), ((e i ⟨v, p⟩ : F i) : Fin m) =
        ((e j ⟨v, Finset.mem_filter.2 ⟨hj, hv⟩⟩ : F j) : Fin m) := by
      rintro i rfl p; rfl
    simp only [col, dif_neg hv]
    exact key _ (C.eq_of_not_shared hv (hidx v) hj) _
  have col_free : ∀ v (hv : ¬ C.IsShared v) j (hj : v ∈ C.A j), col v ∈ F j := by
    intro v hv j hj
    rw [col_priv v hv j hj]; exact Subtype.property _
  refine ⟨SimpleGraph.Coloring.mk col ?_⟩
  rintro u v ⟨huv, j, hu, hv⟩ heq
  by_cases su : C.IsShared u <;> by_cases sv : C.IsShared v
  · have : col u = c u := dif_pos su
    have : col v = c v := dif_pos sv
    exact huv (hc j u v hu hv su sv (by simp_all))
  · have h1 := col_free v sv j hv
    have : col u = c u := dif_pos su
    simp only [F, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_image] at h1
    exact h1 ⟨u, Finset.mem_filter.2 ⟨hu, su⟩, by rw [← this, heq]⟩
  · have h1 := col_free u su j hu
    have : col v = c v := dif_pos sv
    simp only [F, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_image] at h1
    exact h1 ⟨v, Finset.mem_filter.2 ⟨hv, sv⟩, by rw [← this, ← heq]⟩
  · rw [col_priv u su j hu, col_priv v sv j hv] at heq
    have := (e j).injective (Subtype.ext heq)
    exact huv (congrArg Subtype.val this)

theorem le_floor_mul (ε : ℝ) (hε : 0 < ε) (n : ℕ) : n ≤ ⌊(1 + ε) * n⌋₊ := by
  apply Nat.le_floor
  have : (0 : ℝ) ≤ ε * n := by positivity
  nlinarith

open Finset
open scoped BigOperators

theorem linear_mono {n : ℕ} {H K : Finset (Finset (Fin n))}
    (h : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1)
    (hKH : K ⊆ H) : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1 :=
  fun A hA B hB => h A (hKH hA) B (hKH hB)

theorem incident_mul_le {n : ℕ} {H : Finset (Finset (Fin n))} (h : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1)
    (r : ℕ) (hr : ∀ A ∈ H, r + 1 ≤ A.card) (i : Fin n) :
    r * (H.filter (fun A => i ∈ A)).card ≤ n := by
  let K := H.filter (fun A => i ∈ A)
  have hd : (K : Set (Finset (Fin n))).PairwiseDisjoint (fun A => A.erase i) := by
    intro A hA B hB hAB
    obtain ⟨hA', hiA⟩ := mem_filter.mp hA
    obtain ⟨hB', hiB⟩ := mem_filter.mp hB
    apply Finset.disjoint_left.mpr
    intro j hjA hjB
    have hji := (Finset.mem_erase.mp hjA).1
    exact hji (Finset.card_le_one.mp (h A hA' B hB' hAB) j
      (mem_inter.mpr ⟨mem_of_mem_erase hjA, mem_of_mem_erase hjB⟩)
      i (mem_inter.mpr ⟨hiA, hiB⟩))
  calc
    r * K.card = ∑ _A ∈ K, r := by simp [Nat.mul_comm]
    _ ≤ ∑ A ∈ K, (A.erase i).card := by
      apply Finset.sum_le_sum
      intro A hA
      obtain ⟨hA', hiA⟩ := mem_filter.mp hA
      rw [Finset.card_erase_of_mem hiA]
      have := hr A hA'
      omega
    _ = (K.biUnion (fun A => A.erase i)).card := (Finset.card_biUnion hd).symm
    _ ≤ n := by simpa using Finset.card_le_univ (K.biUnion (fun A => A.erase i))

theorem meeting_card_le {n : ℕ} (H : Finset (Finset (Fin n))) (A : Finset (Fin n))
    (d : ℕ) (hd : ∀ i ∈ A, (H.filter (fun A => i ∈ A)).card ≤ d) :
    (H.filter (fun B => (A ∩ B).Nonempty)).card ≤ A.card * d := by
  have heq : H.filter (fun B => (A ∩ B).Nonempty) = A.biUnion (fun i => H.filter (fun A => i ∈ A)) := by
    ext B
    simp only [mem_filter, mem_biUnion, Finset.Nonempty, mem_inter]
    constructor
    · rintro ⟨hB, i, hiA, hiB⟩
      exact ⟨i, hiA, hB, hiB⟩
    · rintro ⟨i, hiA, hB, hiB⟩
      exact ⟨hB, i, hiA, hiB⟩
  calc
    (H.filter (fun B => (A ∩ B).Nonempty)).card = (A.biUnion (fun i => H.filter (fun A => i ∈ A))).card := congrArg Finset.card heq
    _ ≤ ∑ i ∈ A, (H.filter (fun A => i ∈ A)).card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ A, d := Finset.sum_le_sum hd
    _ = A.card * d := by simp

theorem large_rank_color {n : ℕ} (H : Finset (Finset (Fin n))) (q m : ℕ)
    (hq : 0 < q) (hm : n + n / q < m) (h : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1)
    (hsize : ∀ A ∈ H, q + 1 ≤ A.card) :
    ∃ c : Finset (Fin n) → Fin m, (∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).Nonempty → c A ≠ c B) := by
  induction H using Finset.strongInductionOn with
  | _ H ih =>
    by_cases hH : H.Nonempty
    · obtain ⟨A, hA, hmin⟩ := H.exists_min_image Finset.card hH
      let K := H.erase A
      have hKH : K ⊆ H := Finset.erase_subset _ _
      obtain ⟨c, hc⟩ := ih K (Finset.erase_ssubset hA) (linear_mono h hKH)
        (fun B hB => hsize B (hKH hB))
      let s := A.card - 1
      have hs : A.card = s + 1 := by
        have := hsize A hA
        dsimp [s]
        omega
      have hqs : q ≤ s := by have := hsize A hA; omega
      have hsp : 0 < s := hq.trans_le hqs
      have hmeet : (K.filter (fun B => (A ∩ B).Nonempty)).card ≤ n + n / q := by
        calc
          (K.filter (fun B => (A ∩ B).Nonempty)).card ≤ A.card * (n / s) := by
            apply meeting_card_le
            intro i _
            rw [Nat.le_div_iff_mul_le hsp, Nat.mul_comm]
            exact incident_mul_le (linear_mono h hKH) s
              (fun B hB => hs ▸ hmin B (hKH hB)) i
          _ = s * (n / s) + n / s := by rw [hs, Nat.add_mul, Nat.one_mul]
          _ ≤ n + n / q := Nat.add_le_add
            (by rw [Nat.mul_comm]; exact Nat.div_mul_le_self _ _)
            ((Nat.le_div_iff_mul_le hq).mpr <|
              (Nat.mul_le_mul_left (n / s) hqs).trans (Nat.div_mul_le_self _ _))
      let blocked := (K.filter (fun B => (A ∩ B).Nonempty)).image c
      have hblocked : blocked.card < m := (Finset.card_image_le.trans hmeet).trans_lt hm
      have hfree : (univ \ blocked).Nonempty := by
        apply Finset.card_pos.mp
        rwa [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          Fintype.card_fin, Nat.sub_pos_iff_lt]
      obtain ⟨w, hw⟩ := hfree
      have hne : ∀ B ∈ K, (A ∩ B).Nonempty → w ≠ c B := by
        intro B hB hi he
        exact (mem_sdiff.mp hw).2 (he ▸ mem_image_of_mem c (mem_filter.mpr ⟨hB, hi⟩))
      refine ⟨fun B => if B = A then w else c B, ?_⟩
      intro B hB D hD hBD hi
      by_cases hBA : B = A
      · subst B
        have hDA := Ne.symm hBD
        simpa only [if_pos rfl, if_true, if_neg hDA] using hne D (mem_erase.mpr ⟨hDA, hD⟩) hi
      by_cases hDA : D = A
      · subst D
        have hi' : (A ∩ B).Nonempty := by simpa only [Finset.inter_comm] using hi
        simpa only [if_pos rfl, if_true, if_neg hBA] using
          (hne B (mem_erase.mpr ⟨hBA, hB⟩) hi').symm
      simpa only [if_neg hBA, if_neg hDA] using
        hc B (mem_erase.mpr ⟨hBA, hB⟩) D (mem_erase.mpr ⟨hDA, hD⟩) hBD hi
    · have : 0 < m := Nat.zero_le _ |>.trans_lt hm
      exact ⟨fun _ => ⟨0, this⟩, fun A hA => (hH ⟨A, hA⟩).elim⟩

open scoped Classical in
theorem mem_support {V : Type*} {n : ℕ} (C : EFLConfig V n) (v : V) (i : Fin n) :
    i ∈ (univ.filter (fun i => v ∈ C.A i)) ↔ v ∈ C.A i := by
  simp

open scoped Classical in
theorem support_inter_le {V : Type*} {n : ℕ} (C : EFLConfig V n) {u v : V}
    (huv : u ≠ v) : ((univ.filter (fun i => u ∈ C.A i)) ∩
      (univ.filter (fun i => v ∈ C.A i))).card ≤ 1 := by
  classical
  apply Finset.card_le_one.mpr
  intro i hi j hj
  by_contra h
  obtain ⟨hiu, hiv⟩ := mem_inter.mp hi
  obtain ⟨hju, hjv⟩ := mem_inter.mp hj
  exact huv (Finset.card_le_one.mp (C.inter_le i j h) u
    (mem_inter.mpr ⟨(mem_support C u i).mp hiu, (mem_support C u j).mp hju⟩) v
    (mem_inter.mpr ⟨(mem_support C v i).mp hiv, (mem_support C v j).mp hjv⟩))

open scoped Classical in
theorem shared_of_linear_color {V : Type*} {n m : ℕ} (C : EFLConfig V n)
    (hcol : ∀ H : Finset (Finset (Fin n)), (∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1) → (∀ A ∈ H, 2 ≤ A.card) →
      ∃ c : Finset (Fin n) → Fin m, (∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).Nonempty → c A ≠ c B)) :
    ∃ c : V → Fin m, ∀ i u v, u ∈ C.A i → v ∈ C.A i → C.IsShared u →
      C.IsShared v → c u = c v → u = v := by
  let H := C.sharedSet.image (fun v => (univ.filter (fun i => v ∈ C.A i)))
  have mem_shared (v : V) (hv : C.IsShared v) : v ∈ C.sharedSet := by
    obtain ⟨i, hi⟩ := C.cover v
    exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨i, mem_univ _, hi⟩, hv⟩
  have size (v : V) (hv : C.IsShared v) : 2 ≤ ((univ.filter (fun i => v ∈ C.A i))).card := by
    obtain ⟨i, j, hij, hi, hj⟩ := hv
    exact Finset.one_lt_card.mpr ⟨i, (mem_support C v i).mpr hi, j,
      (mem_support C v j).mpr hj, hij⟩
  obtain ⟨c, hc⟩ := hcol H (by
    intro A hA B hB hAB
    obtain ⟨u, _, rfl⟩ := mem_image.mp hA
    obtain ⟨v, _, rfl⟩ := mem_image.mp hB
    exact support_inter_le C (fun e => hAB (congrArg (fun v => (univ.filter (fun i => v ∈ C.A i))) e))) (by
    intro A hA
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hA
    exact size v (mem_filter.mp hv).2)
  refine ⟨c ∘ (fun v => (univ.filter (fun i => v ∈ C.A i))), ?_⟩
  intro i u v hu hv hsu hsv he
  by_contra huv
  have hs : (univ.filter (fun i => u ∈ C.A i)) ≠ (univ.filter (fun i => v ∈ C.A i)) := by
    intro h
    have hle := support_inter_le C huv
    rw [← h, Finset.inter_self] at hle
    exact (Nat.not_succ_le_self 1) ((size u hsu).trans hle)
  exact hc _ (mem_image_of_mem _ (mem_shared u hsu))
    _ (mem_image_of_mem _ (mem_shared v hsv)) hs
    ⟨i, mem_inter.mpr ⟨(mem_support C u i).mpr hu, (mem_support C v i).mpr hv⟩⟩ he

theorem properOn_map {n : ℕ} {κ τ : Type*} {H : Finset (Finset (Fin n))}
    {c : Finset (Fin n) → κ} (hc : (∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).Nonempty → c A ≠ c B)) {f : κ → τ}
    (hf : Function.Injective f) :
    (∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).Nonempty → (f ∘ c) A ≠ (f ∘ c) B) :=
  fun A hA B hB hAB hi he => hc A hA B hB hAB hi (hf he)

theorem properOn_piecewise {n : ℕ} {κ : Type*} {H K : Finset (Finset (Fin n))}
    {c d : Finset (Fin n) → κ} (hc : (∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).Nonempty → c A ≠ c B)) 
    (hd : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).Nonempty → d A ≠ d B)
    (hcross : ∀ A ∈ H, ∀ B ∈ K, (A ∩ B).Nonempty → c A ≠ d B) :
    ∀ A ∈ H ∪ K, ∀ B ∈ H ∪ K, A ≠ B → (A ∩ B).Nonempty →
      (fun A => if A ∈ H then c A else d A) A ≠ (fun A => if A ∈ H then c A else d A) B := by
  intro A hA B hB hAB hi
  by_cases ha : A ∈ H <;> by_cases hb : B ∈ H
  · simpa only [if_pos ha, if_pos hb] using hc A ha B hb hAB hi
  · simpa only [if_pos ha, if_neg hb] using
      hcross A ha B ((mem_union.mp hB).resolve_left hb) hi
  · have hi' : (B ∩ A).Nonempty := by simpa only [Finset.inter_comm] using hi
    simpa only [if_neg ha, if_pos hb] using
      (hcross B hb A ((mem_union.mp hA).resolve_left ha) hi').symm
  · simpa only [if_neg ha, if_neg hb] using
      hd A ((mem_union.mp hA).resolve_left ha) B ((mem_union.mp hB).resolve_left hb) hAB hi

theorem linear_color (h1 : H1) (h2 : H2) (q : ℕ) (hq : 0 < q) :
    ∀ᶠ n in atTop, ∀ H : Finset (Finset (Fin n)), (∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1) →
      (∀ A ∈ H, 2 ≤ A.card) →
      ∃ c : Finset (Fin n) → Fin ((n + 2 * (n / q) + 1) + (n / q + 1)), (∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).Nonempty → c A ≠ c B) := by
  let lo := 2 * q
  let hi := lo * q
  have hlo : 0 < lo := by dsimp [lo]; omega
  have hlohi : lo ≤ hi := by
    dsimp [hi]
    exact Nat.le_mul_of_pos_right _ hq
  have hqhi : q ≤ hi := by
    dsimp [hi]
    exact Nat.le_mul_of_pos_left _ hlo
  have hhi : 0 < hi := hlo.trans_le hlohi
  obtain ⟨Ds, hs⟩ := h1 q hq
  obtain ⟨Dm, hm⟩ := h2 hi
  filter_upwards [eventually_ge_atTop Ds, eventually_ge_atTop (Dm * lo)] with n hDs hDm H hH hmin
  let S := H.filter (fun A => A.card ≤ lo)
  let M := H.filter (fun A => lo < A.card ∧ A.card ≤ hi)
  let B := H.filter (fun A => hi < A.card)
  have hSH : S ⊆ H := filter_subset _ _
  have hMH : M ⊆ H := filter_subset _ _
  have hBH : B ⊆ H := filter_subset _ _
  let m₁ := n + 2 * (n / q) + 1
  let m₂ := n / q + 1
  obtain ⟨b, hb⟩ := large_rank_color B q m₁ hq (by dsimp [m₁]; omega) (linear_mono hH hBH)
    (fun A hA => Nat.succ_le_of_lt (hqhi.trans_lt (mem_filter.mp hA).2))
  have hBdeg (i : Fin n) : (B.filter (fun A => i ∈ A)).card ≤ n / hi := by
    rw [Nat.le_div_iff_mul_le hhi, Nat.mul_comm]
    exact incident_mul_le (linear_mono hH hBH) hi (fun A hA => (mem_filter.mp hA).2) i
  let blocked (A : Finset (Fin n)) := (B.filter (fun D => (A ∩ D).Nonempty)).image b
  have hblocked (A : Finset (Fin n)) (hA : A ∈ S) : (blocked A).card ≤ n / q := by
    calc
      (blocked A).card ≤ (B.filter (fun D => (A ∩ D).Nonempty)).card := Finset.card_image_le
      _ ≤ A.card * (n / hi) := meeting_card_le B A _ (fun i _ => hBdeg i)
      _ ≤ lo * (n / hi) := Nat.mul_le_mul_right _ (mem_filter.mp hA).2
      _ ≤ n / q := (Nat.le_div_iff_mul_le hq).mpr (by
        calc
          lo * (n / hi) * q = (n / hi) * hi := by dsimp [hi]; ac_rfl
          _ ≤ n := Nat.div_mul_le_self _ _)
  obtain ⟨s, hsp, hsl⟩ := hs n n m₁ hDs (by dsimp [m₁]; omega) S
    (fun A => univ \ blocked A) (linear_mono hH hSH)
    (fun A hA => ⟨hmin A (hSH hA), (mem_filter.mp hA).2⟩) (by
      intro i
      simpa using incident_mul_le (linear_mono hH hSH) 1 (fun A hA => hmin A (hSH hA)) i) (by
      intro A hA
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      have := hblocked A hA
      dsimp [m₁]
      omega)
  have h2lo : 2 * (n / lo) ≤ m₂ := by
    have h : 2 * (n / lo) ≤ n / q := (Nat.le_div_iff_mul_le hq).mpr (by
      calc
        2 * (n / lo) * q = (n / lo) * lo := by dsimp [lo]; ac_rfl
        _ ≤ n := Nat.div_mul_le_self _ _)
    dsimp [m₂]
    omega
  obtain ⟨c₀, hc₀⟩ := hm n (n / lo) ((Nat.le_div_iff_mul_le hlo).mpr hDm)
    M (linear_mono hH hMH)
    (fun A hA => ⟨hmin A (hMH hA), (mem_filter.mp hA).2.2⟩) (by
      intro i
      rw [Nat.le_div_iff_mul_le hlo, Nat.mul_comm]
      exact incident_mul_le (linear_mono hH hMH) lo (fun A hA => (mem_filter.mp hA).2.1) i)
  let c : Finset (Fin n) → Fin m₂ := fun A => Fin.castLE h2lo (c₀ A)
  have hc : ∀ A ∈ M, ∀ D ∈ M, A ≠ D → (A ∩ D).Nonempty → c A ≠ c D :=
    properOn_map hc₀ (Fin.castLE_injective h2lo)
  let first (A : Finset (Fin n)) := if A ∈ S then s A else b A
  have hfirst : ∀ A ∈ S ∪ B, ∀ D ∈ S ∪ B, A ≠ D → (A ∩ D).Nonempty → first A ≠ first D :=
    properOn_piecewise hsp hb (by
    intro A hA D hD hAD he
    have hmem : b D ∈ blocked A := mem_image_of_mem b (mem_filter.mpr ⟨hD, hAD⟩)
    exact (mem_sdiff.mp (hsl A hA)).2 (he.symm ▸ hmem))
  have hunion : (S ∪ B) ∪ M = H := by
    ext A
    simp only [S, B, M, mem_union, mem_filter]
    constructor
    · rintro ((h | h) | h) <;> exact h.1
    · intro hA
      by_cases hsmall : A.card ≤ lo
      · exact Or.inl (Or.inl ⟨hA, hsmall⟩)
      by_cases hlarge : hi < A.card
      · exact Or.inl (Or.inr ⟨hA, hlarge⟩)
      exact Or.inr ⟨hA, Nat.lt_of_not_ge hsmall, Nat.le_of_not_gt hlarge⟩
  have hoff : Function.Injective (@Fin.natAdd m₂ m₁) := by
    intro a b he
    apply Fin.ext
    have he' := congrArg Fin.val he
    change m₁ + a.val = m₁ + b.val at he'
    omega
  have hproper := properOn_piecewise (properOn_map hfirst (Fin.castAdd_injective m₁ m₂))
    (properOn_map hc hoff) (by
    intro A _ D _ _ he
    have he' := congrArg Fin.val he
    change (first A).val = m₁ + (c D).val at he'
    have hlt := (first A).isLt
    omega)
  rw [hunion] at hproper
  exact ⟨_, hproper⟩

theorem palette_le_floor (ε : ℝ) (hε : 0 < ε) :
    ∃ q : ℕ, 0 < q ∧ ∀ᶠ n : ℕ in atTop,
      (n + 2 * (n / q) + 1) + (n / q + 1) ≤ ⌊(1 + ε) * (n : ℝ)⌋₊ := by
  obtain ⟨q, hq⟩ := exists_nat_gt (6 / ε)
  have hεq : (6 : ℝ) < ε * q := by
    rw [mul_comm]
    exact (div_lt_iff₀ hε).mp hq
  have hqpos : 0 < q := by
    rcases Nat.eq_zero_or_pos q with h | h
    · rw [h] at hεq
      norm_num at hεq
    · exact h
  obtain ⟨N, hN⟩ := exists_nat_gt (4 / ε)
  refine ⟨q, hqpos, ?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  have hεn : 4 ≤ ε * (n : ℝ) := by
    have h : (4 : ℝ) < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
    have hle : (N : ℝ) ≤ n := by exact_mod_cast hn
    rw [mul_comm]
    exact h.le.trans (mul_le_mul_of_nonneg_right hle hε.le)
  have hd : (↑(n / q : ℕ) : ℝ) * q ≤ n := by
    exact_mod_cast Nat.div_mul_le_self n q
  have hbound : 6 * (↑(n / q : ℕ) : ℝ) ≤ ε * n := by
    calc
      _ ≤ (ε * q) * (↑(n / q : ℕ) : ℝ) := mul_le_mul_of_nonneg_right hεq.le (by positivity)
      _ = ε * ((↑(n / q : ℕ) : ℝ) * q) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hd hε.le
  apply Nat.le_floor
  push_cast
  nlinarith

theorem kahn_shared (h1 : H1) (h2 : H2) : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ (V : Type) (C : EFLConfig V n),
    ∃ c : V → Fin ⌊(1 + ε) * n⌋₊, ∀ i u v, u ∈ C.A i → v ∈ C.A i → C.IsShared u →
      C.IsShared v → c u = c v → u = v := by
  intro ε hε
  obtain ⟨q, hq, hfloor⟩ := palette_le_floor ε hε
  filter_upwards [linear_color h1 h2 q hq, hfloor] with n hn hf V C
  apply shared_of_linear_color C
  intro H hH hm
  obtain ⟨c, hc⟩ := hn H hH hm
  exact ⟨_, properOn_map hc (Fin.castLE_injective hf)⟩

theorem main : H1 → H2 → type_of% @Erdos19.erdos_19.variants.kahn := by
  intro h1 h2 ε hε
  filter_upwards [kahn_shared h1 h2 ε hε] with n hn V C
  obtain ⟨c, hc⟩ := hn V C
  exact colorable_of_sharedColoring_le C _ (le_floor_mul ε hε n) c hc

end OMA.R_Erdos19_erdos_19_variants_kahn_R1
end

section
namespace Erdos19H1

open Finset
open scoped BigOperators Classical

section LLL

noncomputable def good {Ω I : Type*} [Fintype Ω] [DecidableEq Ω]
    (A : I → Finset Ω) (T : Finset I) : Finset Ω :=
  Finset.univ.filter (fun ω => ∀ j ∈ T, ω ∉ A j)

lemma good_empty {Ω I : Type*} [Fintype Ω] [DecidableEq Ω] (A : I → Finset Ω) :
    good A ∅ = Finset.univ := by
  ext ω; simp [good]

lemma good_insert {Ω I : Type*} [Fintype Ω] [DecidableEq Ω] [DecidableEq I]
    (A : I → Finset Ω) (i : I) (T : Finset I) :
    good A (insert i T) = (good A T).filter (fun ω => ω ∉ A i) := by
  ext ω
  simp only [good, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    forall_eq_or_imp]
  exact and_comm

lemma good_card_split {Ω I : Type*} [Fintype Ω] [DecidableEq Ω] [DecidableEq I]
    (A : I → Finset Ω) (i : I) (T : Finset I) :
    (good A T).card = (good A (insert i T)).card + (A i ∩ good A T).card := by
  rw [good_insert]
  have hsub : A i ∩ good A T = (good A T).filter (fun ω => ω ∈ A i) := by
    ext ω; simp [and_comm]
  rw [hsub]
  have h := Finset.card_filter_add_card_filter_not (s := good A T) (p := fun ω => ω ∈ A i)
  omega

lemma good_antitone {Ω I : Type*} [Fintype Ω] [DecidableEq Ω]
    (A : I → Finset Ω) {T₁ T₂ : Finset I} (h : T₁ ⊆ T₂) :
    good A T₂ ⊆ good A T₁ := by
  intro ω hω
  simp only [good, Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
  exact fun j hj => hω j (h hj)

lemma one_sub_mul_le_pow_aux (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    ∀ n : ℕ, 1 - (n : ℝ) * a ≤ (1 - a) ^ n
  | 0 => by simp
  | n + 1 => by
    have ih := one_sub_mul_le_pow_aux a ha0 ha1 n
    have hmul : (1 - (n : ℝ) * a) * (1 - a) ≤ (1 - a) ^ n * (1 - a) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    have hsq : 0 ≤ (n : ℝ) * a ^ 2 := mul_nonneg (Nat.cast_nonneg n) (sq_nonneg a)
    rw [pow_succ]
    push_cast
    nlinarith

lemma lll_step_chain {Ω I : Type*} [Fintype Ω] [DecidableEq Ω] [DecidableEq I]
    (A : I → Finset Ω) (α : ℝ) (hα1 : α ≤ 1) (n : ℕ)
    (ih : ∀ U : Finset I, U.card < n → ∀ j ∉ U,
      ((good A U).card : ℝ) * (1 - α) ≤ ((good A (insert j U)).card : ℝ)) :
    ∀ S T₂ : Finset I, Disjoint S T₂ → (S ∪ T₂).card ≤ n →
      ((good A T₂).card : ℝ) * (1 - α) ^ S.card ≤ ((good A (S ∪ T₂)).card : ℝ) := by
  intro S
  induction S using Finset.induction_on with
  | empty => intro T₂ _ _; simp
  | @insert x S₀ hx ihS =>
    intro T₂ hdisj hcard
    have hdisj₀ : Disjoint S₀ T₂ := hdisj.mono_left (Finset.subset_insert x S₀)
    have hxT₂ : x ∉ T₂ := Finset.disjoint_left.mp hdisj (Finset.mem_insert_self x S₀)
    have hxU : x ∉ S₀ ∪ T₂ := by simp [hx, hxT₂]
    have hsub : S₀ ∪ T₂ ⊂ insert x S₀ ∪ T₂ := by
      rw [Finset.insert_union]; exact Finset.ssubset_insert hxU
    have hcard₀_lt : (S₀ ∪ T₂).card < n := lt_of_lt_of_le (Finset.card_lt_card hsub) hcard
    have h1 := ihS T₂ hdisj₀ hcard₀_lt.le
    have h2 := ih (S₀ ∪ T₂) hcard₀_lt x hxU
    rw [Finset.insert_union, Finset.card_insert_of_notMem hx, pow_succ]
    calc ((good A T₂).card : ℝ) * ((1 - α) ^ S₀.card * (1 - α))
        = ((good A T₂).card : ℝ) * (1 - α) ^ S₀.card * (1 - α) := by ring
      _ ≤ ((good A (S₀ ∪ T₂)).card : ℝ) * (1 - α) :=
          mul_le_mul_of_nonneg_right h1 (by linarith)
      _ ≤ ((good A (insert x (S₀ ∪ T₂))).card : ℝ) := h2

theorem lll_symmetric {Ω I : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype I] [DecidableEq I]
    [Nonempty Ω]
    (A : I → Finset Ω) (Γ : I → Finset I) (p : ℝ) (d : ℕ)
    (hp : 0 ≤ p) (hpd : 4 * p * ((d : ℝ) + 1) ≤ 1)
    (hΓ : ∀ i, (Γ i).card ≤ d)
    (hlop : ∀ i : I, ∀ T : Finset I, i ∉ T → (∀ j ∈ T, j ∉ Γ i) →
      ((A i ∩ good A T).card : ℝ) ≤ p * ((good A T).card : ℝ)) :
    ∃ ω : Ω, ∀ i : I, ω ∉ A i := by
  have hp4 : 4 * p ≤ 1 := by
    have hd0 : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) d]
    nlinarith
  have h2p0 : 0 ≤ 2 * p := by linarith
  have h2p1 : 2 * p ≤ 1 := by linarith
  have hmain : ∀ n : ℕ, ∀ T : Finset I, T.card ≤ n → ∀ i ∉ T,
      ((good A T).card : ℝ) * (1 - 2 * p) ≤ ((good A (insert i T)).card : ℝ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro T hTn i hiT
      let S₁ : Finset I := T ∩ Γ i
      let S₂ : Finset I := T \ Γ i
      have hT_eq : S₁ ∪ S₂ = T := by
        ext x; simp only [S₁, S₂, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
      have hdisj : Disjoint S₁ S₂ := disjoint_sdiff_self_right.mono_left Finset.inter_subset_right
      have hS₁_le : S₁.card ≤ d := (Finset.card_le_card Finset.inter_subset_right).trans (hΓ i)
      have hiS₂ : i ∉ S₂ := fun h => hiT (Finset.sdiff_subset h)
      have hS₂_Γ : ∀ j ∈ S₂, j ∉ Γ i := fun j hj => (Finset.mem_sdiff.mp hj).2
      have hbad_le : ((A i ∩ good A T).card : ℝ) ≤ p * ((good A S₂).card : ℝ) := by
        have hsub : A i ∩ good A T ⊆ A i ∩ good A S₂ :=
          Finset.inter_subset_inter_left (good_antitone A Finset.sdiff_subset)
        exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (hlop i S₂ hiS₂ hS₂_Γ)
      have hgood_ge : (1 / 2 : ℝ) * ((good A S₂).card : ℝ) ≤ ((good A T).card : ℝ) := by
        have hih : ∀ U : Finset I, U.card < n → ∀ j ∉ U,
            ((good A U).card : ℝ) * (1 - 2 * p) ≤ ((good A (insert j U)).card : ℝ) :=
          fun U hU => ih U.card hU U le_rfl
        have hchain := lll_step_chain A (2 * p) h2p1 n hih S₁ S₂ hdisj
          (by rw [hT_eq]; exact hTn)
        rw [hT_eq] at hchain
        have hpow_ge : (1 / 2 : ℝ) ≤ (1 - 2 * p) ^ S₁.card := by
          rcases Nat.eq_zero_or_pos S₁.card with h0 | _
          · rw [h0, pow_zero]; norm_num
          · have hpow_mono : (1 - 2 * p) ^ d ≤ (1 - 2 * p) ^ S₁.card :=
              pow_le_pow_of_le_one (by linarith) (by linarith) hS₁_le
            have hbern := one_sub_mul_le_pow_aux (2 * p) h2p0 h2p1 d
            have h4pd : 4 * p * (d : ℝ) ≤ 1 := by nlinarith [Nat.cast_nonneg (α := ℝ) d]
            linarith
        calc (1 / 2 : ℝ) * ((good A S₂).card : ℝ)
            ≤ (1 - 2 * p) ^ S₁.card * ((good A S₂).card : ℝ) :=
              mul_le_mul_of_nonneg_right hpow_ge (Nat.cast_nonneg _)
          _ = ((good A S₂).card : ℝ) * (1 - 2 * p) ^ S₁.card := mul_comm _ _
          _ ≤ ((good A T).card : ℝ) := hchain
      have hbad_T : ((A i ∩ good A T).card : ℝ) ≤ 2 * p * ((good A T).card : ℝ) := by
        linarith [mul_le_mul_of_nonneg_left hgood_ge (by linarith : 0 ≤ 2 * p)]
      have hsplit : ((good A T).card : ℝ) =
          ((good A (insert i T)).card : ℝ) + ((A i ∩ good A T).card : ℝ) := by
        exact_mod_cast good_card_split A i T
      linarith
  have hpos_all : ∀ S : Finset I, 0 < (good A S).card := by
    intro S
    induction S using Finset.induction_on with
    | empty => rw [good_empty, Finset.card_univ]; exact Fintype.card_pos
    | @insert i S hi ih =>
      have hstep := hmain S.card S le_rfl i hi
      have hS_pos : (0 : ℝ) < (good A S).card := Nat.cast_pos.mpr ih
      have h12p : (0 : ℝ) < 1 - 2 * p := by linarith
      exact Nat.cast_pos.mp (lt_of_lt_of_le (mul_pos hS_pos h12p) hstep)
  obtain ⟨ω, hω⟩ := Finset.card_pos.mp (hpos_all Finset.univ)
  simp only [good, Finset.mem_filter, Finset.mem_univ, true_and] at hω
  exact ⟨ω, fun i => hω i trivial⟩

def DependsOn {X α : Type*} (S : Finset X) (E : Finset (X → α)) : Prop :=
  ∀ f g : X → α, (∀ x ∈ S, f x = g x) → (f ∈ E ↔ g ∈ E)

lemma dependsOn_mono {X α : Type*} {S T : Finset X} {E : Finset (X → α)}
    (hST : S ⊆ T) (hE : DependsOn S E) : DependsOn T E :=
  fun f g hfg => hE f g fun x hx => hfg x (hST hx)

lemma dependsOn_union {X α : Type*} [DecidableEq X] [Fintype X] [Fintype α] [DecidableEq α]
    {S : Finset X} {E F : Finset (X → α)}
    (hE : DependsOn S E) (hF : DependsOn S F) : DependsOn S (E ∪ F) := by
  intro f g hfg
  simp only [Finset.mem_union]
  exact or_congr (hE f g hfg) (hF f g hfg)

lemma dependsOn_good {X α I : Type*} [Fintype X] [DecidableEq X] [Fintype α] [DecidableEq α]
    (A : I → Finset (X → α)) (S : I → Finset X)
    (hS : ∀ i, DependsOn (S i) (A i)) (T : Finset I) :
    DependsOn (T.biUnion S) (good A T) := by
  intro f g hfg
  simp only [good, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hf j hj hmem
    exact hf j hj ((hS j f g (fun x hx => hfg x (Finset.mem_biUnion.mpr ⟨j, hj, hx⟩))).mpr hmem)
  · intro hg j hj hmem
    exact hg j hj ((hS j f g (fun x hx => hfg x (Finset.mem_biUnion.mpr ⟨j, hj, hx⟩))).mp hmem)

def splitProdEquiv {X α : Type*} (S : Finset X) [DecidablePred (fun x => x ∈ S)] :
    (X → α) ≃ (({x : X // x ∈ S} → α) × ({x : X // x ∉ S} → α)) where
  toFun f := (fun x => f x.1, fun y => f y.1)
  invFun p x := if hx : x ∈ S then p.1 ⟨x, hx⟩ else p.2 ⟨x, hx⟩
  left_inv f := funext fun x => by by_cases hx : x ∈ S <;> simp [hx]
  right_inv p := by ext x <;> simp [x.2]

theorem card_inter_of_dependsOn_disjoint {X α : Type*}
    [Fintype X] [DecidableEq X] [Fintype α] [DecidableEq α] [Nonempty α]
    {S T : Finset X} (hdisj : Disjoint S T) {E F : Finset (X → α)}
    (hE : DependsOn S E) (hF : DependsOn T F) :
    (E ∩ F).card * Fintype.card (X → α) = E.card * F.card := by
  obtain ⟨a₀⟩ := ‹Nonempty α›
  let e := splitProdEquiv (α := α) S
  let E₁ : Finset ({x : X // x ∈ S} → α) :=
    Finset.univ.filter (fun g => e.symm (g, fun _ => a₀) ∈ E)
  let F₂ : Finset ({x : X // x ∉ S} → α) :=
    Finset.univ.filter (fun h => e.symm (fun _ => a₀, h) ∈ F)
  have hEiff : ∀ f : X → α, f ∈ E ↔ (e f).1 ∈ E₁ := fun f => by
    simp only [E₁, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hE f (e.symm ((e f).1, fun _ => a₀)) fun x hx => by simp [e, splitProdEquiv, hx]
  have hFiff : ∀ f : X → α, f ∈ F ↔ (e f).2 ∈ F₂ := fun f => by
    simp only [F₂, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hF f (e.symm (fun _ => a₀, (e f).2)) fun x hx => by
      have hxS : x ∉ S := Finset.disjoint_right.mp hdisj hx
      simp [e, splitProdEquiv, hxS]
  have himE : E.image e = E₁ ×ˢ Finset.univ := by
    ext p; simp only [Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true]
    exact ⟨fun ⟨f, hf, hfp⟩ => hfp ▸ (hEiff f).mp hf,
      fun hp => ⟨e.symm p, (hEiff (e.symm p)).mpr (by simpa using hp), e.apply_symm_apply p⟩⟩
  have himF : F.image e = Finset.univ ×ˢ F₂ := by
    ext p; simp only [Finset.mem_image, Finset.mem_product, Finset.mem_univ, true_and]
    exact ⟨fun ⟨f, hf, hfp⟩ => hfp ▸ (hFiff f).mp hf,
      fun hp => ⟨e.symm p, (hFiff (e.symm p)).mpr (by simpa using hp), e.apply_symm_apply p⟩⟩
  have himEF : (E ∩ F).image e = E₁ ×ˢ F₂ := by
    ext p; simp only [Finset.mem_image, Finset.mem_inter, Finset.mem_product]
    exact ⟨fun ⟨f, ⟨hfE, hfF⟩, hfp⟩ => hfp ▸ ⟨(hEiff f).mp hfE, (hFiff f).mp hfF⟩,
      fun ⟨hp1, hp2⟩ => ⟨e.symm p, ⟨(hEiff (e.symm p)).mpr (by simpa using hp1),
        (hFiff (e.symm p)).mpr (by simpa using hp2)⟩, e.apply_symm_apply p⟩⟩
  have hcE : E.card = E₁.card * Fintype.card ({x : X // x ∉ S} → α) := by
    rw [← Finset.card_image_of_injective E e.injective, himE, Finset.card_product, Finset.card_univ]
  have hcF : F.card = Fintype.card ({x : X // x ∈ S} → α) * F₂.card := by
    rw [← Finset.card_image_of_injective F e.injective, himF, Finset.card_product, Finset.card_univ]
  have hcEF : (E ∩ F).card = E₁.card * F₂.card := by
    rw [← Finset.card_image_of_injective (E ∩ F) e.injective, himEF, Finset.card_product]
  have hcTot : Fintype.card (X → α) =
      Fintype.card ({x : X // x ∈ S} → α) * Fintype.card ({x : X // x ∉ S} → α) := by
    rw [Fintype.card_congr e, Fintype.card_prod]
  rw [hcEF, hcTot, hcE, hcF]; ring

theorem lll_of_dependsOn {X α I : Type*} [Fintype X] [DecidableEq X] [Fintype α] [DecidableEq α]
    [Nonempty α] [Fintype I] [DecidableEq I]
    (A : I → Finset (X → α)) (S : I → Finset X) (p : ℝ) (d : ℕ)
    (hp : 0 ≤ p) (hpd : 4 * p * ((d : ℝ) + 1) ≤ 1)
    (hdep : ∀ i, DependsOn (S i) (A i))
    (hprob : ∀ i, ((A i).card : ℝ) ≤ p * (Fintype.card (X → α) : ℝ))
    (hdeg : ∀ i, (Finset.univ.filter (fun j : I => j ≠ i ∧ ¬ Disjoint (S i) (S j))).card ≤ d) :
    ∃ ω : X → α, ∀ i : I, ω ∉ A i := by
  let Γ : I → Finset I := fun i =>
    Finset.univ.filter (fun j : I => j ≠ i ∧ ¬ Disjoint (S i) (S j))
  refine lll_symmetric A Γ p d hp hpd hdeg fun i T hiT hTΓ => ?_
  have hdisj : Disjoint (S i) (T.biUnion S) := by
    rw [Finset.disjoint_biUnion_right]
    intro j hj
    by_contra hnd
    have hji : j ≠ i := fun h => hiT (h ▸ hj)
    exact hTΓ j hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hji, hnd⟩)
  have hmul : ((A i ∩ good A T).card : ℝ) * (Fintype.card (X → α) : ℝ) =
      ((A i).card : ℝ) * ((good A T).card : ℝ) := by
    exact_mod_cast card_inter_of_dependsOn_disjoint hdisj (hdep i) (dependsOn_good A S hdep T)
  have hpos : (0 : ℝ) < (Fintype.card (X → α) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hle : ((A i ∩ good A T).card : ℝ) * (Fintype.card (X → α) : ℝ) ≤
      (p * ((good A T).card : ℝ)) * (Fintype.card (X → α) : ℝ) := by
    rw [hmul]
    calc ((A i).card : ℝ) * ((good A T).card : ℝ)
        ≤ (p * (Fintype.card (X → α) : ℝ)) * ((good A T).card : ℝ) :=
          mul_le_mul_of_nonneg_right (hprob i) (Nat.cast_nonneg _)
      _ = (p * ((good A T).card : ℝ)) * (Fintype.card (X → α) : ℝ) := by ring
  exact le_of_mul_le_mul_right hle hpos

end LLL

section Concentration

lemma exp_sub_one_sub_le_sq {x : ℝ} (hx : |x| ≤ 1) :
    Real.exp x - 1 - x ≤ x ^ 2 := by
  have h := Real.exp_bound (x := x) (n := 2) hx (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  have h1 := (le_abs_self _).trans h
  nlinarith [sq_nonneg x]

lemma bernoulli_mgf_step {p x : ℝ} (hp0 : 0 ≤ p) (_hp1 : p ≤ 1) (hx : |x| ≤ 1) :
    p * Real.exp ((1 - p) * x) + (1 - p) * Real.exp (-p * x) ≤ Real.exp (p * x ^ 2) := by
  have hfac : p * Real.exp ((1 - p) * x) + (1 - p) * Real.exp (-p * x) =
      Real.exp (-p * x) * (1 + p * (Real.exp x - 1)) := by
    have he : Real.exp ((1 - p) * x) = Real.exp (-p * x) * Real.exp x := by
      rw [← Real.exp_add]; congr 1; ring
    rw [he]; ring
  rw [hfac]
  have h1 : 1 + p * (Real.exp x - 1) ≤ Real.exp (p * (Real.exp x - 1)) := by
    linarith [Real.add_one_le_exp (p * (Real.exp x - 1))]
  calc Real.exp (-p * x) * (1 + p * (Real.exp x - 1))
      ≤ Real.exp (-p * x) * Real.exp (p * (Real.exp x - 1)) :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    _ = Real.exp (p * (Real.exp x - 1 - x)) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (p * x ^ 2) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (exp_sub_one_sub_le_sq hx) hp0)

lemma one_sub_ge_exp_neg_sub_sq {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) :
    Real.exp (-p - p ^ 2) ≤ 1 - p := by
  have hmono : MonotoneOn (fun t : ℝ => (1 - t) * Real.exp (t + t ^ 2)) (Set.Icc 0 (1 / 2)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
    · exact ((continuous_const.sub continuous_id).mul
        (Real.continuous_exp.comp (continuous_id.add (continuous_id.pow 2)))).continuousOn
    · intro x _
      exact ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x) |>.mul
        (((hasDerivAt_id x).add ((hasDerivAt_pow 2 x))).exp)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hd : HasDerivAt (fun t : ℝ => (1 - t) * Real.exp (t + t ^ 2))
          ((0 - 1) * Real.exp (x + x ^ 2) +
            (1 - x) * (Real.exp (x + x ^ 2) * (1 + (2 : ℕ) * x ^ (2 - 1)))) x :=
        ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).mul
          (((hasDerivAt_id x).add (hasDerivAt_pow 2 x)).exp)
      rw [hd.deriv]
      have hx0 : 0 ≤ x := le_of_lt hx.1
      have hx1 : x ≤ 1 / 2 := le_of_lt hx.2
      have hfac : (0 - 1) * Real.exp (x + x ^ 2) +
          (1 - x) * (Real.exp (x + x ^ 2) * (1 + (2 : ℕ) * x ^ (2 - 1))) =
          x * (1 - 2 * x) * Real.exp (x + x ^ 2) := by norm_num; ring
      rw [hfac]
      exact mul_nonneg (mul_nonneg hx0 (by linarith)) (Real.exp_pos _).le
  have h01 : (1 : ℝ) ≤ (1 - p) * Real.exp (p + p ^ 2) := by
    have h0 := hmono (Set.left_mem_Icc.mpr (by norm_num)) ⟨hp0, hp1⟩ hp0
    simpa using h0
  calc Real.exp (-p - p ^ 2)
      = (Real.exp (p + p ^ 2))⁻¹ := by rw [← Real.exp_neg]; congr 1; ring
    _ = 1 * (Real.exp (p + p ^ 2))⁻¹ := (one_mul _).symm
    _ ≤ ((1 - p) * Real.exp (p + p ^ 2)) * (Real.exp (p + p ^ 2))⁻¹ :=
        mul_le_mul_of_nonneg_right h01 (inv_nonneg.mpr (Real.exp_pos _).le)
    _ = 1 - p := mul_inv_cancel_right₀ (Real.exp_pos _).ne' _

lemma one_sub_pow_le_quad {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ n : ℕ, (1 - p) ^ n ≤ 1 - (n : ℝ) * p + ((n : ℝ) * ((n : ℝ) - 1) / 2) * p ^ 2
  | 0 => by simp
  | n + 1 => by
    have ih := one_sub_pow_le_quad hp0 hp1 n
    have hmul : (1 - p) ^ n * (1 - p) ≤
        (1 - (n : ℝ) * p + ((n : ℝ) * ((n : ℝ) - 1) / 2) * p ^ 2) * (1 - p) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    have hnn : 0 ≤ ((n : ℝ) * ((n : ℝ) - 1) / 2) * p ^ 3 := by
      rcases n with _ | n
      · simp
      · push_cast
        have : (n : ℝ) + 1 - 1 = (n : ℝ) := by ring
        rw [this]
        positivity
    rw [pow_succ]
    push_cast
    nlinarith

lemma exp_ge_pow_five_div {x : ℝ} (hx : 0 ≤ x) : x ^ 5 / 120 ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 6
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  have h0 : (0 : ℝ) ≤ x ^ 0 / (Nat.factorial 0 : ℝ) := by positivity
  have h1 : (0 : ℝ) ≤ x ^ 1 / (Nat.factorial 1 : ℝ) := by positivity
  have h2 : (0 : ℝ) ≤ x ^ 2 / (Nat.factorial 2 : ℝ) := by positivity
  have h3 : (0 : ℝ) ≤ x ^ 3 / (Nat.factorial 3 : ℝ) := by positivity
  have h4 : (0 : ℝ) ≤ x ^ 4 / (Nat.factorial 4 : ℝ) := by positivity
  have h5 : x ^ 5 / (Nat.factorial 5 : ℝ) = x ^ 5 / 120 := by norm_num [Nat.factorial]
  linarith

lemma exp_mul_sub_one_le {t u : ℝ} (_ht : 0 ≤ t) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    Real.exp (t * u) - 1 ≤ u * (Real.exp t - 1) := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ t)
    (show 0 ≤ 1 - u by linarith) hu0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
  rw [mul_comm t u]
  linarith

lemma mgf_bernoulli_mcdiarmid (Q : ℕ) (hQ : 0 < Q) (lam : ℝ) :
    ∀ (m : ℕ) (c : Fin m → ℝ) (f : (Fin m → Fin Q) → ℝ),
    (∀ i, 0 ≤ c i) → (∀ i, |lam| * c i ≤ 1) →
    (∀ i ω (a b : Fin Q), a.val ≠ 0 → b.val ≠ 0 →
      f (Function.update ω i a) = f (Function.update ω i b)) →
    (∀ i ω (a : Fin Q), a.val ≠ 0 →
      |f (Function.update ω i ⟨0, hQ⟩) - f (Function.update ω i a)| ≤ c i) →
    ((∑ ω : Fin m → Fin Q, Real.exp (lam * (f ω -
      (∑ τ : Fin m → Fin Q, f τ) / (Q ^ m : ℝ)))) / (Q ^ m : ℝ)) ≤
      Real.exp (lam ^ 2 / (Q : ℝ) * ∑ i : Fin m, (c i) ^ 2) := by
  intro m
  induction m with
  | zero =>
    intro c f _ _ _ _
    have hcard : Fintype.card (Fin 0 → Fin Q) = 1 := by simp
    have hsum : ∀ g : (Fin 0 → Fin Q) → ℝ, ∑ ω : Fin 0 → Fin Q, g ω = g Fin.elim0 := by
      intro g
      rw [Finset.sum_eq_single Fin.elim0]
      · intro ω _ hne; exact absurd (Subsingleton.elim ω Fin.elim0) hne
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum, hsum]
    simp
  | succ m ih =>
    intro c f hc0 hlam hconst hlip
    have hQpos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
    have hQmpos : (0 : ℝ) < (Q ^ m : ℝ) := pow_pos hQpos m
    have hQm1pos : (0 : ℝ) < (Q ^ (m + 1) : ℝ) := pow_pos hQpos (m + 1)
    let e : (Fin (m + 1) → Fin Q) ≃ Fin Q × (Fin m → Fin Q) :=
      Fin.consEquiv (fun _ => Fin Q) |>.symm
    let h : Fin Q → (Fin m → Fin Q) → ℝ := fun a ω' => f (Fin.cons a ω')
    let μ : Fin Q → ℝ := fun a => (∑ ω' : Fin m → Fin Q, h a ω') / (Q ^ m : ℝ)
    let μtot : ℝ := (∑ τ : Fin (m + 1) → Fin Q, f τ) / (Q ^ (m + 1) : ℝ)
    have hsum_split : ∀ g : (Fin (m + 1) → Fin Q) → ℝ,
        ∑ ω : Fin (m + 1) → Fin Q, g ω = ∑ a : Fin Q, ∑ ω' : Fin m → Fin Q, g (Fin.cons a ω') := by
      intro g
      rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
      rfl
    have hμtot : μtot = (∑ a : Fin Q, μ a) / (Q : ℝ) := by
      simp only [μtot, μ, hsum_split f, h]
      rw [← Finset.sum_div, div_div, ← pow_succ]
    have hcons_upd : ∀ (a : Fin Q) (ω' : Fin m → Fin Q) (b : Fin Q),
        Function.update (Fin.cons (α := fun _ => Fin Q) a ω') (0 : Fin (m + 1)) b =
          Fin.cons (α := fun _ => Fin Q) b ω' := by
      intro a ω' b; ext j; refine Fin.cases ?_ ?_ j <;> simp
    have hcons_succ : ∀ (a : Fin Q) (ω' : Fin m → Fin Q) (i : Fin m) (b : Fin Q),
        Fin.cons (α := fun _ => Fin Q) a (Function.update ω' i b) =
          Function.update (Fin.cons (α := fun _ => Fin Q) a ω') i.succ b := by
      intro a ω' i b; ext j; refine Fin.cases ?_ ?_ j
      · simp [Function.update_of_ne (Fin.succ_ne_zero i).symm]
      · intro k; by_cases hk : k = i <;> simp [hk]
    have hih : ∀ a : Fin Q,
        (∑ ω' : Fin m → Fin Q, Real.exp (lam * (h a ω' - μ a))) / (Q ^ m : ℝ) ≤
          Real.exp (lam ^ 2 / (Q : ℝ) * ∑ i : Fin m, (c i.succ) ^ 2) := by
      intro a
      refine ih (fun i => c i.succ) (h a) (fun i => hc0 i.succ) (fun i => hlam i.succ) ?_ ?_
      · intro i ω' b₁ b₂ hb₁ hb₂
        simp only [h, hcons_succ]
        exact hconst i.succ (Fin.cons a ω') b₁ b₂ hb₁ hb₂
      · intro i ω' b hb
        simp only [h, hcons_succ]
        exact hlip i.succ (Fin.cons a ω') b hb
    have hstep_sum :
        (∑ ω : Fin (m + 1) → Fin Q, Real.exp (lam * (f ω - μtot))) / (Q ^ (m + 1) : ℝ) ≤
          ((∑ a : Fin Q, Real.exp (lam * (μ a - μtot))) / (Q : ℝ)) *
            Real.exp (lam ^ 2 / (Q : ℝ) * ∑ i : Fin m, (c i.succ) ^ 2) := by
      rw [hsum_split]
      have hrewrite : ∀ a : Fin Q,
          ∑ ω' : Fin m → Fin Q, Real.exp (lam * (h a ω' - μtot)) =
            Real.exp (lam * (μ a - μtot)) *
              ∑ ω' : Fin m → Fin Q, Real.exp (lam * (h a ω' - μ a)) := by
        intro a
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ω' _ => ?_
        rw [← Real.exp_add]; congr 1; ring
      have hterm : ∀ a : Fin Q,
          (∑ ω' : Fin m → Fin Q, Real.exp (lam * (h a ω' - μtot))) / (Q ^ m : ℝ) ≤
            Real.exp (lam * (μ a - μtot)) *
              Real.exp (lam ^ 2 / (Q : ℝ) * ∑ i : Fin m, (c i.succ) ^ 2) := by
        intro a
        rw [hrewrite a, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (hih a) (Real.exp_pos _).le
      calc (∑ a : Fin Q, ∑ ω' : Fin m → Fin Q, Real.exp (lam * (h a ω' - μtot))) / (Q ^ (m + 1) : ℝ)
          = (∑ a : Fin Q, (∑ ω' : Fin m → Fin Q, Real.exp (lam * (h a ω' - μtot))) / (Q ^ m : ℝ)) /
              (Q : ℝ) := by rw [← Finset.sum_div, div_div, ← pow_succ]
        _ ≤ (∑ a : Fin Q, Real.exp (lam * (μ a - μtot)) *
              Real.exp (lam ^ 2 / (Q : ℝ) * ∑ i : Fin m, (c i.succ) ^ 2)) / (Q : ℝ) :=
            div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ => hterm a) hQpos.le
        _ = ((∑ a : Fin Q, Real.exp (lam * (μ a - μtot))) / (Q : ℝ)) *
              Real.exp (lam ^ 2 / (Q : ℝ) * ∑ i : Fin m, (c i.succ) ^ 2) := by
            rw [← Finset.sum_mul, mul_div_right_comm]
    have h0_bound : (∑ a : Fin Q, Real.exp (lam * (μ a - μtot))) / (Q : ℝ) ≤
        Real.exp (lam ^ 2 / (Q : ℝ) * (c 0) ^ 2) := by
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hQ) with hQ1 | hQ2
      · have hsub : Subsingleton (Fin Q) := by
          rw [← hQ1]; infer_instance
        have hzero : ∀ a : Fin Q, a = ⟨0, hQ⟩ := fun a => Subsingleton.elim a ⟨0, hQ⟩
        have hQ1R : (Q : ℝ) = 1 := by exact_mod_cast hQ1.symm
        have hμeq : μtot = μ ⟨0, hQ⟩ := by
          rw [hμtot, Finset.sum_eq_single ⟨0, hQ⟩]
          · rw [hQ1R, div_one]
          · intro b _ hb; exact absurd (hzero b) hb
          · intro h0; exact absurd (Finset.mem_univ _) h0
        rw [Finset.sum_eq_single ⟨0, hQ⟩]
        · rw [hμeq, sub_self, mul_zero, Real.exp_zero, hQ1R, div_one]
          exact Real.one_le_exp (by positivity)
        · intro b _ hb; exact absurd (hzero b) hb
        · intro h0; exact absurd (Finset.mem_univ _) h0
      · let a₁ : Fin Q := ⟨1, hQ2⟩
        have ha₁ : a₁.val ≠ 0 := by simp [a₁]
        have hμ_eq : ∀ a : Fin Q, a.val ≠ 0 → μ a = μ a₁ := by
          intro a ha
          simp only [μ, h]
          congr 1
          refine Finset.sum_congr rfl fun ω' _ => ?_
          have h1 := hconst 0 (Fin.cons a ω') a a₁ ha ha₁
          simpa only [hcons_upd] using h1
        let z0 : Fin Q := ⟨0, hQ⟩
        have hsplitQ : ∀ g : Fin Q → ℝ, (∀ a : Fin Q, a.val ≠ 0 → g a = g a₁) →
            (∑ a : Fin Q, g a) / (Q : ℝ) = (1 / (Q : ℝ)) * g z0 + (1 - 1 / (Q : ℝ)) * g a₁ := by
          intro g hg
          have h1 : ∑ a : Fin Q, g a = g z0 + ∑ a ∈ Finset.univ.erase z0, g a :=
            (Finset.add_sum_erase _ _ (Finset.mem_univ z0)).symm
          have h2 : ∑ a ∈ Finset.univ.erase z0, g a = ((Q - 1 : ℕ) : ℝ) * g a₁ := by
            calc ∑ a ∈ Finset.univ.erase z0, g a
                = ∑ _a ∈ Finset.univ.erase z0, g a₁ :=
                  Finset.sum_congr rfl fun a ha => hg a (fun h0 => (Finset.mem_erase.mp ha).1 (Fin.ext h0))
              _ = ((Finset.univ.erase z0).card : ℝ) * g a₁ := by simp
              _ = ((Q - 1 : ℕ) : ℝ) * g a₁ := by simp
          rw [h1, h2, Nat.cast_sub (Nat.succ_le_of_lt hQ), Nat.cast_one]
          field_simp
        have hμtot' : μtot = (1 / (Q : ℝ)) * μ z0 + (1 - 1 / (Q : ℝ)) * μ a₁ := by
          rw [hμtot]; exact hsplitQ μ hμ_eq
        let u : ℝ := μ z0 - μ a₁
        have hu_le : |u| ≤ c 0 := by
          have hsub : u = (∑ ω' : Fin m → Fin Q, (h z0 ω' - h a₁ ω')) / (Q ^ m : ℝ) := by
            simp only [u, μ, ← sub_div, ← Finset.sum_sub_distrib]
          rw [hsub, abs_div, abs_of_pos hQmpos]
          rw [div_le_iff₀ hQmpos]
          calc |∑ ω' : Fin m → Fin Q, (h z0 ω' - h a₁ ω')|
              ≤ ∑ ω' : Fin m → Fin Q, |h z0 ω' - h a₁ ω'| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _ω' : Fin m → Fin Q, c 0 := Finset.sum_le_sum fun ω' _ => by
                have h1 := hlip 0 (Fin.cons z0 ω') a₁ ha₁
                simpa only [h, hcons_upd] using h1
            _ = c 0 * (Q ^ m : ℝ) := by
                simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
                  nsmul_eq_mul, Nat.cast_pow, mul_comm]
        have hdiff0 : μ z0 - μtot = (1 - 1 / (Q : ℝ)) * u := by rw [hμtot']; dsimp [u]; ring
        have hdiff1 : μ a₁ - μtot = -(1 / (Q : ℝ)) * u := by rw [hμtot']; dsimp [u]; ring
        have hexp_split := hsplitQ (fun a => Real.exp (lam * (μ a - μtot)))
          (fun a ha => by rw [hμ_eq a ha])
        rw [hexp_split, hdiff0, hdiff1]
        have hx1 : |lam * u| ≤ 1 := by
          rw [abs_mul]
          exact (mul_le_mul_of_nonneg_left hu_le (abs_nonneg lam)).trans (hlam 0)
        have hp0 : (0 : ℝ) ≤ 1 / (Q : ℝ) := by positivity
        have hp1 : (1 / (Q : ℝ)) ≤ 1 := by
          rw [div_le_one hQpos]; exact_mod_cast Nat.succ_le_of_lt hQ
        have hmgf := bernoulli_mgf_step hp0 hp1 hx1
        have hmul_eq1 : lam * ((1 - 1 / (Q : ℝ)) * u) = (1 - 1 / (Q : ℝ)) * (lam * u) := by ring
        have hmul_eq2 : lam * (-(1 / (Q : ℝ)) * u) = -(1 / (Q : ℝ)) * (lam * u) := by ring
        rw [hmul_eq1, hmul_eq2]
        refine hmgf.trans (Real.exp_le_exp.mpr ?_)
        have hu_sq : u ^ 2 ≤ (c 0) ^ 2 := by
          nlinarith [abs_le.mp hu_le, hc0 0]
        calc 1 / (Q : ℝ) * (lam * u) ^ 2
            = lam ^ 2 / (Q : ℝ) * u ^ 2 := by ring
          _ ≤ lam ^ 2 / (Q : ℝ) * (c 0) ^ 2 :=
              mul_le_mul_of_nonneg_left hu_sq (by positivity)
    calc (∑ ω : Fin (m + 1) → Fin Q, Real.exp (lam * (f ω - μtot))) / (Q ^ (m + 1) : ℝ)
        ≤ Real.exp (lam ^ 2 / (Q : ℝ) * (c 0) ^ 2) *
            Real.exp (lam ^ 2 / (Q : ℝ) * ∑ i : Fin m, (c i.succ) ^ 2) :=
          hstep_sum.trans (mul_le_mul_of_nonneg_right h0_bound (Real.exp_pos _).le)
      _ = Real.exp (lam ^ 2 / (Q : ℝ) * ((c 0) ^ 2 + ∑ i : Fin m, (c i.succ) ^ 2)) := by
          rw [← Real.exp_add]; congr 1; ring
      _ = Real.exp (lam ^ 2 / (Q : ℝ) * ∑ i : Fin (m + 1), (c i) ^ 2) := by
          rw [Fin.sum_univ_succ]

theorem bernoulli_mcdiarmid_sub {X : Type*} [Fintype X] [DecidableEq X]
    (Q : ℕ) (hQ : 0 < Q) (S : Finset X) (c : X → ℝ) (f : (X → Fin Q) → ℝ)
    (k_max V t : ℝ) (hk : 0 < k_max) (hV : 0 < V) (ht : 0 < t)
    (hc0 : ∀ x ∈ S, 0 ≤ c x) (hck : ∀ x ∈ S, c x ≤ k_max)
    (hV_ge : (∑ x ∈ S, (c x) ^ 2) / (Q : ℝ) ≤ V)
    (hdep : ∀ ω₁ ω₂ : X → Fin Q, (∀ x ∈ S, ω₁ x = ω₂ x) → f ω₁ = f ω₂)
    (hconst : ∀ x ∈ S, ∀ ω (a b : Fin Q), a.val ≠ 0 → b.val ≠ 0 →
      f (Function.update ω x a) = f (Function.update ω x b))
    (hlip : ∀ x ∈ S, ∀ ω (a : Fin Q), a.val ≠ 0 →
      |f (Function.update ω x ⟨0, hQ⟩) - f (Function.update ω x a)| ≤ c x) :
    let μ : ℝ := (∑ ω : X → Fin Q, f ω) / (Fintype.card (X → Fin Q) : ℝ)
    ((Finset.univ.filter (fun ω : X → Fin Q => t ≤ |f ω - μ|)).card : ℝ) ≤
      2 * Real.exp (-min (t ^ 2 / (4 * V)) (t / (2 * k_max))) * (Fintype.card (X → Fin Q) : ℝ) := by
  intro μ
  have : Nonempty (Fin Q) := ⟨⟨0, hQ⟩⟩
  let a₀ : Fin Q := ⟨0, hQ⟩
  let eS := splitProdEquiv (α := Fin Q) S
  let eFin : {x : X // x ∈ S} ≃ Fin S.card := Fintype.equivFinOfCardEq (Fintype.card_coe S)
  let g : (Fin S.card → Fin Q) → ℝ := fun τ => f (eS.symm (τ ∘ eFin, fun _ => a₀))
  have hf_eq : ∀ ω : X → Fin Q, f ω = g ((eS ω).1 ∘ eFin.symm) := fun ω => by
    apply hdep
    intro x hx
    simp only [eS, splitProdEquiv, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk, hx, dite_true,
      Function.comp_apply, Equiv.symm_apply_apply]
  let E_all : (X → Fin Q) ≃ (Fin S.card → Fin Q) × ({x : X // x ∉ S} → Fin Q) :=
    eS.trans (Equiv.prodCongr (Equiv.arrowCongr eFin (Equiv.refl (Fin Q))) (Equiv.refl _))
  have hf_E : ∀ ω : X → Fin Q, f ω = g (E_all ω).1 := fun ω => by
    simpa [E_all, Equiv.arrowCongr] using hf_eq ω
  have hcardQ : (Fintype.card (Fin S.card → Fin Q) : ℝ) = (Q ^ S.card : ℝ) := by
    simp
  have hcardTot : (Fintype.card (X → Fin Q) : ℝ) =
      (Q ^ S.card : ℝ) * (Fintype.card ({x : X // x ∉ S} → Fin Q) : ℝ) := by
    have h1 : Fintype.card (X → Fin Q) =
        Fintype.card (Fin S.card → Fin Q) * Fintype.card ({x : X // x ∉ S} → Fin Q) := by
      rw [Fintype.card_congr E_all, Fintype.card_prod]
    rw [← hcardQ]; exact_mod_cast h1
  have hRest_pos : (0 : ℝ) < (Fintype.card ({x : X // x ∉ S} → Fin Q) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hQpos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
  have hQmpos : (0 : ℝ) < (Q ^ S.card : ℝ) := pow_pos hQpos S.card
  have hμ_eq : μ = (∑ τ : Fin S.card → Fin Q, g τ) / (Q ^ S.card : ℝ) := by
    have hsum : ∑ ω : X → Fin Q, f ω =
        (∑ τ : Fin S.card → Fin Q, g τ) * (Fintype.card ({x : X // x ∉ S} → Fin Q) : ℝ) := by
      calc ∑ ω : X → Fin Q, f ω
          = ∑ ω : X → Fin Q, g (E_all ω).1 := Finset.sum_congr rfl fun ω _ => hf_E ω
        _ = ∑ p : (Fin S.card → Fin Q) × ({x : X // x ∉ S} → Fin Q), g p.1 :=
            Equiv.sum_comp E_all (fun p => g p.1)
        _ = ∑ τ : Fin S.card → Fin Q, ∑ _r : {x : X // x ∉ S} → Fin Q, g τ :=
            Fintype.sum_prod_type _
        _ = (∑ τ : Fin S.card → Fin Q, g τ) * (Fintype.card ({x : X // x ∉ S} → Fin Q) : ℝ) := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            rw [← Finset.mul_sum, mul_comm]
    simp only [μ, hsum, hcardTot]
    rw [mul_div_mul_right _ _ hRest_pos.ne']
  have hsum_c : ∑ i : Fin S.card, (c (eFin.symm i).1) ^ 2 = ∑ x ∈ S, (c x) ^ 2 := by
    calc ∑ i : Fin S.card, (c (eFin.symm i).1) ^ 2
        = ∑ s : {x : X // x ∈ S}, (c s.1) ^ 2 := Equiv.sum_comp eFin.symm (fun s => (c s.1) ^ 2)
      _ = ∑ x ∈ S, (c x) ^ 2 := Finset.sum_coe_sort S (fun x => (c x) ^ 2)
  have hg_upd : ∀ (i : Fin S.card) (τ : Fin S.card → Fin Q) (a : Fin Q),
      g (Function.update τ i a) =
        f (Function.update (eS.symm (τ ∘ eFin, fun _ => a₀)) (eFin.symm i).1 a) := by
    intro i τ a
    apply hdep
    intro x hx
    by_cases hxi : x = (eFin.symm i).1
    · subst hxi
      have heq : eFin ⟨(eFin.symm i).1, hx⟩ = i := by
        have hsub : (⟨(eFin.symm i).1, hx⟩ : {y : X // y ∈ S}) = eFin.symm i := Subtype.ext rfl
        rw [hsub, eFin.apply_symm_apply]
      simp only [eS, splitProdEquiv, Equiv.coe_fn_symm_mk, hx, dite_true, Function.comp_apply,
        heq, Function.update_self]
    · have hne : eFin ⟨x, hx⟩ ≠ i := fun h => hxi (by
        have := congrArg (fun s : {y : X // y ∈ S} => s.1) (eFin.symm_apply_eq.mpr h.symm)
        exact this.symm)
      simp only [eS, splitProdEquiv, Equiv.coe_fn_symm_mk, hx, dite_true, Function.comp_apply,
        Function.update_of_ne hne, Function.update_of_ne hxi]
  have hone_side : ∀ (sgn : ℝ), (sgn = 1 ∨ sgn = -1) →
      ((Finset.univ.filter (fun τ : Fin S.card → Fin Q => t ≤ sgn * (g τ - μ))).card : ℝ) ≤
        Real.exp (-min (t ^ 2 / (4 * V)) (t / (2 * k_max))) * (Q ^ S.card : ℝ) := by
    intro sgn hsgn
    let θ : ℝ := min (1 / k_max) (t / (2 * V))
    have hθ_pos : 0 < θ := lt_min (one_div_pos.mpr hk) (div_pos ht (by linarith))
    have hθ_k : θ ≤ 1 / k_max := min_le_left _ _
    have hθ_V : θ ≤ t / (2 * V) := min_le_right _ _
    let lam : ℝ := sgn * θ
    have habs_sgn : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
    have hlam_abs : |lam| = θ := by rw [abs_mul, habs_sgn, one_mul, abs_of_pos hθ_pos]
    have hmgf := mgf_bernoulli_mcdiarmid Q hQ lam S.card (fun i => c (eFin.symm i).1) g
      (fun i => hc0 _ (eFin.symm i).2)
      (fun i => by
        rw [hlam_abs]
        calc θ * c (eFin.symm i).1 ≤ (1 / k_max) * k_max :=
              mul_le_mul hθ_k (hck _ (eFin.symm i).2) (hc0 _ (eFin.symm i).2) (by positivity)
          _ = 1 := one_div_mul_cancel hk.ne')
      (fun i τ a b ha hb => by
        rw [hg_upd, hg_upd]; exact hconst _ (eFin.symm i).2 _ a b ha hb)
      (fun i τ a ha => by
        rw [hg_upd, hg_upd]; exact hlip _ (eFin.symm i).2 _ a ha)
    rw [← hμ_eq, hsum_c] at hmgf
    have hlam_sq : lam ^ 2 = θ ^ 2 := by
      rcases hsgn with rfl | rfl <;> simp [lam]
    have hmgf' : (∑ τ : Fin S.card → Fin Q, Real.exp (lam * (g τ - μ))) ≤
        Real.exp (θ ^ 2 * V) * (Q ^ S.card : ℝ) := by
      have h1 : (∑ τ : Fin S.card → Fin Q, Real.exp (lam * (g τ - μ))) ≤
          Real.exp (lam ^ 2 / (Q : ℝ) * ∑ x ∈ S, (c x) ^ 2) * (Q ^ S.card : ℝ) :=
        (div_le_iff₀ hQmpos).mp hmgf
      refine h1.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hQmpos.le)
      rw [hlam_sq]
      calc θ ^ 2 / (Q : ℝ) * ∑ x ∈ S, (c x) ^ 2
          = θ ^ 2 * ((∑ x ∈ S, (c x) ^ 2) / (Q : ℝ)) := by ring
        _ ≤ θ ^ 2 * V := mul_le_mul_of_nonneg_left hV_ge (sq_nonneg θ)
    have hmarkov : Real.exp (θ * t) *
        ((Finset.univ.filter (fun τ : Fin S.card → Fin Q => t ≤ sgn * (g τ - μ))).card : ℝ) ≤
        ∑ τ : Fin S.card → Fin Q, Real.exp (lam * (g τ - μ)) := by
      calc Real.exp (θ * t) *
            ((Finset.univ.filter (fun τ : Fin S.card → Fin Q => t ≤ sgn * (g τ - μ))).card : ℝ)
          = ∑ _τ ∈ Finset.univ.filter (fun τ : Fin S.card → Fin Q => t ≤ sgn * (g τ - μ)),
              Real.exp (θ * t) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ τ ∈ Finset.univ.filter (fun τ : Fin S.card → Fin Q => t ≤ sgn * (g τ - μ)),
              Real.exp (lam * (g τ - μ)) := by
            refine Finset.sum_le_sum fun τ hτ => Real.exp_le_exp.mpr ?_
            have hle : t ≤ sgn * (g τ - μ) := (Finset.mem_filter.mp hτ).2
            calc θ * t ≤ θ * (sgn * (g τ - μ)) := mul_le_mul_of_nonneg_left hle hθ_pos.le
              _ = lam * (g τ - μ) := by simp only [lam]; ring
        _ ≤ ∑ τ : Fin S.card → Fin Q, Real.exp (lam * (g τ - μ)) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => (Real.exp_pos _).le
    have hcomb := (le_div_iff₀' (Real.exp_pos (θ * t))).mpr (hmarkov.trans hmgf')
    have hexp_bound : θ ^ 2 * V - θ * t ≤ -min (t ^ 2 / (4 * V)) (t / (2 * k_max)) := by
      have hquad : θ ^ 2 * V - θ * t ≤ -(θ * t) / 2 := by
        have h1 : θ * V ≤ t / 2 := by
          have := mul_le_mul_of_nonneg_right hθ_V hV.le
          have h2 : t / (2 * V) * V = t / 2 := by field_simp
          linarith
        nlinarith
      have hmin : min (t ^ 2 / (4 * V)) (t / (2 * k_max)) ≤ (θ * t) / 2 := by
        rcases le_total (1 / k_max) (t / (2 * V)) with hle | hle
        · have hθe : θ = 1 / k_max := min_eq_left hle
          rw [hθe]
          calc min (t ^ 2 / (4 * V)) (t / (2 * k_max)) ≤ t / (2 * k_max) := min_le_right _ _
            _ = 1 / k_max * t / 2 := by ring
        · have hθe : θ = t / (2 * V) := min_eq_right hle
          rw [hθe]
          calc min (t ^ 2 / (4 * V)) (t / (2 * k_max)) ≤ t ^ 2 / (4 * V) := min_le_left _ _
            _ = t / (2 * V) * t / 2 := by ring
      linarith
    calc ((Finset.univ.filter (fun τ : Fin S.card → Fin Q => t ≤ sgn * (g τ - μ))).card : ℝ)
        ≤ Real.exp (θ ^ 2 * V) * (Q ^ S.card : ℝ) / Real.exp (θ * t) := hcomb
      _ = Real.exp (θ ^ 2 * V - θ * t) * (Q ^ S.card : ℝ) := by
          rw [mul_div_right_comm, ← Real.exp_sub]
      _ ≤ Real.exp (-min (t ^ 2 / (4 * V)) (t / (2 * k_max))) * (Q ^ S.card : ℝ) :=
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hexp_bound) hQmpos.le
  let E_sub : Finset (Fin S.card → Fin Q) :=
    Finset.univ.filter (fun τ => t ≤ |g τ - μ|)
  have hE_sub : (E_sub.card : ℝ) ≤
      2 * Real.exp (-min (t ^ 2 / (4 * V)) (t / (2 * k_max))) * (Q ^ S.card : ℝ) := by
    have hcov : E_sub ⊆
        Finset.univ.filter (fun τ => t ≤ (1 : ℝ) * (g τ - μ)) ∪
        Finset.univ.filter (fun τ => t ≤ (-1 : ℝ) * (g τ - μ)) := by
      intro τ hτ
      simp only [E_sub, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hτ ⊢
      rcases le_or_gt 0 (g τ - μ) with hnn | hneg
      · left; rw [abs_of_nonneg hnn] at hτ; linarith
      · right; rw [abs_of_neg hneg] at hτ; linarith
    have hcu : (E_sub.card : ℝ) ≤
        ((Finset.univ.filter (fun τ => t ≤ (1 : ℝ) * (g τ - μ))).card : ℝ) +
        ((Finset.univ.filter (fun τ => t ≤ (-1 : ℝ) * (g τ - μ))).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
    linarith [hone_side 1 (Or.inl rfl), hone_side (-1) (Or.inr rfl)]
  have him : (Finset.univ.filter (fun ω : X → Fin Q => t ≤ |f ω - μ|)).image E_all =
      E_sub ×ˢ Finset.univ := by
    ext p
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
      and_true, E_sub]
    constructor
    · rintro ⟨ω, hω, rfl⟩; rwa [← hf_E ω]
    · intro hp; refine ⟨E_all.symm p, ?_, E_all.apply_symm_apply p⟩
      rw [hf_E (E_all.symm p), E_all.apply_symm_apply p]; exact hp
  have hcard_eq : ((Finset.univ.filter (fun ω : X → Fin Q => t ≤ |f ω - μ|)).card : ℝ) =
      (E_sub.card : ℝ) * (Fintype.card ({x : X // x ∉ S} → Fin Q) : ℝ) := by
    have h1 : (Finset.univ.filter (fun ω : X → Fin Q => t ≤ |f ω - μ|)).card =
        E_sub.card * Fintype.card ({x : X // x ∉ S} → Fin Q) := by
      rw [← Finset.card_image_of_injective _ E_all.injective, him, Finset.card_product,
        Finset.card_univ]
    exact_mod_cast h1
  rw [hcard_eq, hcardTot]
  calc (E_sub.card : ℝ) * (Fintype.card ({x : X // x ∉ S} → Fin Q) : ℝ)
      ≤ (2 * Real.exp (-min (t ^ 2 / (4 * V)) (t / (2 * k_max))) * (Q ^ S.card : ℝ)) *
          (Fintype.card ({x : X // x ∉ S} → Fin Q) : ℝ) :=
        mul_le_mul_of_nonneg_right hE_sub hRest_pos.le
    _ = 2 * Real.exp (-min (t ^ 2 / (4 * V)) (t / (2 * k_max))) *
          ((Q ^ S.card : ℝ) * (Fintype.card ({x : X // x ∉ S} → Fin Q) : ℝ)) := by ring

theorem weighted_chernoff_sub {X : Type*} [Fintype X] [DecidableEq X]
    (Q : ℕ) (hQ : 0 < Q) (S : Finset X) (w : X → ℝ) (k μ₀ : ℝ)
    (hk : 0 < k) (hμ₀ : 0 ≤ μ₀)
    (hw0 : ∀ x ∈ S, 0 ≤ w x) (hwk : ∀ x ∈ S, w x ≤ k)
    (hmean : (∑ x ∈ S, w x) / (Q : ℝ) ≤ μ₀) :
    ((Finset.univ.filter (fun ω : X → Fin Q =>
        2 * μ₀ ≤ ∑ x ∈ S, if (ω x).val = 0 then w x else 0)).card : ℝ) ≤
      Real.exp (-(1 / (3 * k)) * μ₀) * (Fintype.card (X → Fin Q) : ℝ) := by
  have : Nonempty (Fin Q) := ⟨⟨0, hQ⟩⟩
  have hQpos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
  let eS := splitProdEquiv (α := Fin Q) S
  let lam : ℝ := Real.log 2 / k
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlam_pos : 0 < lam := div_pos hlog2_pos hk
  have hexp_sum :
      ∑ τ : {x : X // x ∈ S} → Fin Q,
        Real.exp (lam * ∑ s : {x : X // x ∈ S}, if (τ s).val = 0 then w s.1 else 0) =
      ∏ s : {x : X // x ∈ S}, (((Q - 1 : ℕ) : ℝ) + Real.exp (lam * w s.1)) := by
    have hterm : ∀ τ : {x : X // x ∈ S} → Fin Q,
        Real.exp (lam * ∑ s : {x : X // x ∈ S}, if (τ s).val = 0 then w s.1 else 0) =
        ∏ s : {x : X // x ∈ S}, if (τ s).val = 0 then Real.exp (lam * w s.1) else 1 := by
      intro τ
      rw [Finset.mul_sum, Real.exp_sum]
      refine Finset.prod_congr rfl fun s _ => ?_
      split_ifs <;> simp
    simp_rw [hterm]
    have hpi : (Finset.univ : Finset ({x : X // x ∈ S} → Fin Q)) =
        Fintype.piFinset (fun _ : {x : X // x ∈ S} => (Finset.univ : Finset (Fin Q))) := by
      ext τ; simp
    have hswap := (Finset.prod_univ_sum (fun _ : {x : X // x ∈ S} => (Finset.univ : Finset (Fin Q)))
      (fun (s : {x : X // x ∈ S}) (a : Fin Q) =>
        if a.val = 0 then Real.exp (lam * w s.1) else (1 : ℝ))).symm
    rw [hpi, hswap]
    refine Finset.prod_congr rfl fun s _ => ?_
    let z0 : Fin Q := ⟨0, hQ⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0)]
    have hz0 : (if z0.val = 0 then Real.exp (lam * w s.1) else (1 : ℝ)) = Real.exp (lam * w s.1) := by
      simp [z0]
    have hrest : ∑ a ∈ Finset.univ.erase z0,
        (if a.val = 0 then Real.exp (lam * w s.1) else (1 : ℝ)) = ((Q - 1 : ℕ) : ℝ) := by
      calc ∑ a ∈ Finset.univ.erase z0, (if a.val = 0 then Real.exp (lam * w s.1) else (1 : ℝ))
          = ∑ _a ∈ Finset.univ.erase z0, (1 : ℝ) :=
            Finset.sum_congr rfl fun a ha => by
              have hne : a.val ≠ 0 := fun h0 => (Finset.mem_erase.mp ha).1 (Fin.ext h0)
              simp [hne]
        _ = ((Q - 1 : ℕ) : ℝ) := by simp
    rw [hz0, hrest, add_comm]
  have hprod_le :
      (∏ s : {x : X // x ∈ S}, (((Q - 1 : ℕ) : ℝ) + Real.exp (lam * w s.1))) ≤
        Real.exp (μ₀ / k) * (Fintype.card ({x : X // x ∈ S} → Fin Q) : ℝ) := by
    have hcardS : (Fintype.card ({x : X // x ∈ S} → Fin Q) : ℝ) =
        ∏ _s : {x : X // x ∈ S}, (Q : ℝ) := by
      rw [Fintype.card_fun, Nat.cast_pow, Finset.prod_const, Finset.card_univ]; simp
    have hfac : (∏ s : {x : X // x ∈ S}, (((Q - 1 : ℕ) : ℝ) + Real.exp (lam * w s.1))) =
        (∏ s : {x : X // x ∈ S}, (1 + (Real.exp (lam * w s.1) - 1) / (Q : ℝ))) *
          (∏ _s : {x : X // x ∈ S}, (Q : ℝ)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun s _ => ?_
      rw [Nat.cast_sub (Nat.succ_le_of_lt hQ), Nat.cast_one]
      field_simp; ring
    have hexp_bound : (∏ s : {x : X // x ∈ S}, (1 + (Real.exp (lam * w s.1) - 1) / (Q : ℝ))) ≤
        Real.exp (μ₀ / k) := by
      calc (∏ s : {x : X // x ∈ S}, (1 + (Real.exp (lam * w s.1) - 1) / (Q : ℝ)))
          ≤ ∏ s : {x : X // x ∈ S}, Real.exp ((Real.exp (lam * w s.1) - 1) / (Q : ℝ)) := by
            refine Finset.prod_le_prod (fun s _ => ?_) (fun s _ => ?_)
            · have hge : (1 : ℝ) ≤ Real.exp (lam * w s.1) :=
                Real.one_le_exp (mul_nonneg hlam_pos.le (hw0 s.1 s.2))
              have : 0 ≤ (Real.exp (lam * w s.1) - 1) / (Q : ℝ) :=
                div_nonneg (by linarith) hQpos.le
              linarith
            · linarith [Real.add_one_le_exp ((Real.exp (lam * w s.1) - 1) / (Q : ℝ))]
        _ = Real.exp (∑ s : {x : X // x ∈ S}, (Real.exp (lam * w s.1) - 1) / (Q : ℝ)) := by
            rw [Real.exp_sum]
        _ ≤ Real.exp (μ₀ / k) := by
            apply Real.exp_le_exp.mpr
            have hterm_le : ∀ s : {x : X // x ∈ S},
                (Real.exp (lam * w s.1) - 1) / (Q : ℝ) ≤ (w s.1 / k) / (Q : ℝ) := by
              intro s
              refine div_le_div_of_nonneg_right ?_ hQpos.le
              have hcv := exp_mul_sub_one_le (t := Real.log 2) (u := w s.1 / k) hlog2_pos.le
                (div_nonneg (hw0 s.1 s.2) hk.le) ((div_le_one hk).mpr (hwk s.1 s.2))
              have harg : Real.log 2 * (w s.1 / k) = lam * w s.1 := by simp only [lam]; ring
              rw [harg, Real.exp_log (by norm_num)] at hcv
              linarith
            calc ∑ s : {x : X // x ∈ S}, (Real.exp (lam * w s.1) - 1) / (Q : ℝ)
                ≤ ∑ s : {x : X // x ∈ S}, (w s.1 / k) / (Q : ℝ) :=
                  Finset.sum_le_sum fun s _ => hterm_le s
              _ = ((∑ x ∈ S, w x) / (Q : ℝ)) / k := by
                  rw [← Finset.sum_coe_sort S w, Finset.sum_div, Finset.sum_div]
                  refine Finset.sum_congr rfl fun s _ => ?_; ring
              _ ≤ μ₀ / k := div_le_div_of_nonneg_right hmean hk.le
    rw [hfac, hcardS]
    exact mul_le_mul_of_nonneg_right hexp_bound (Finset.prod_nonneg fun _ _ => hQpos.le)
  let E₁ : Finset ({x : X // x ∈ S} → Fin Q) :=
    Finset.univ.filter (fun τ => 2 * μ₀ ≤ ∑ s : {x : X // x ∈ S}, if (τ s).val = 0 then w s.1 else 0)
  have hE₁ : (E₁.card : ℝ) ≤
      Real.exp (-(1 / (3 * k)) * μ₀) * (Fintype.card ({x : X // x ∈ S} → Fin Q) : ℝ) := by
    have hmarkov : Real.exp (lam * (2 * μ₀)) * (E₁.card : ℝ) ≤
        ∑ τ : {x : X // x ∈ S} → Fin Q,
          Real.exp (lam * ∑ s : {x : X // x ∈ S}, if (τ s).val = 0 then w s.1 else 0) := by
      calc Real.exp (lam * (2 * μ₀)) * (E₁.card : ℝ)
          = ∑ _τ ∈ E₁, Real.exp (lam * (2 * μ₀)) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ τ ∈ E₁, Real.exp (lam * ∑ s : {x : X // x ∈ S}, if (τ s).val = 0 then w s.1 else 0) :=
            Finset.sum_le_sum fun τ hτ =>
              Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hτ).2 hlam_pos.le)
        _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun _ => (Real.exp_pos _).le
    have hcomb := (le_div_iff₀' (Real.exp_pos (lam * (2 * μ₀)))).mpr
      (hmarkov.trans (hexp_sum ▸ hprod_le))
    have hlog2_lb : (2 / 3 : ℝ) < Real.log 2 := by
      have h1 : Real.exp (2 / 3 : ℝ) < 2 := by
        have hb := Real.exp_bound (x := 2 / 3) (n := 3) (by norm_num) (by norm_num)
        norm_num [Finset.sum_range_succ, Nat.factorial] at hb
        linarith [(le_abs_self _).trans hb]
      calc (2 / 3 : ℝ) = Real.log (Real.exp (2 / 3)) := (Real.log_exp _).symm
        _ < Real.log 2 := Real.log_lt_log (Real.exp_pos _) h1
    have hexp_le : μ₀ / k - lam * (2 * μ₀) ≤ -(1 / (3 * k)) * μ₀ := by
      have h1 : (1 / k - 2 * Real.log 2 / k) ≤ -(1 / (3 * k)) := by
        have : 1 - 2 * Real.log 2 ≤ -(1 / 3 : ℝ) := by linarith
        calc 1 / k - 2 * Real.log 2 / k = (1 - 2 * Real.log 2) / k := by ring
          _ ≤ (-(1 / 3 : ℝ)) / k := div_le_div_of_nonneg_right this hk.le
          _ = -(1 / (3 * k)) := by ring
      calc μ₀ / k - lam * (2 * μ₀) = (1 / k - 2 * Real.log 2 / k) * μ₀ := by simp only [lam]; ring
        _ ≤ -(1 / (3 * k)) * μ₀ := mul_le_mul_of_nonneg_right h1 hμ₀
    calc (E₁.card : ℝ)
        ≤ Real.exp (μ₀ / k) * (Fintype.card ({x : X // x ∈ S} → Fin Q) : ℝ) /
            Real.exp (lam * (2 * μ₀)) := hcomb
      _ = Real.exp (μ₀ / k - lam * (2 * μ₀)) * (Fintype.card ({x : X // x ∈ S} → Fin Q) : ℝ) := by
          rw [mul_div_right_comm, ← Real.exp_sub]
      _ ≤ Real.exp (-(1 / (3 * k)) * μ₀) * (Fintype.card ({x : X // x ∈ S} → Fin Q) : ℝ) :=
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hexp_le) (Nat.cast_nonneg _)
  have him : (Finset.univ.filter (fun ω : X → Fin Q =>
      2 * μ₀ ≤ ∑ x ∈ S, if (ω x).val = 0 then w x else 0)).image eS = E₁ ×ˢ Finset.univ := by
    ext p
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
      and_true, E₁]
    have hsum_eq : ∀ ω : X → Fin Q,
        (∑ x ∈ S, if (ω x).val = 0 then w x else 0) =
        (∑ s : {x : X // x ∈ S}, if ((eS ω).1 s).val = 0 then w s.1 else 0) := fun ω => by
      rw [← Finset.sum_coe_sort S]; rfl
    constructor
    · rintro ⟨ω, hω, rfl⟩; rwa [← hsum_eq ω]
    · intro hp; refine ⟨eS.symm p, ?_, eS.apply_symm_apply p⟩
      rw [hsum_eq (eS.symm p), eS.apply_symm_apply p]; exact hp
  have hcardE : ((Finset.univ.filter (fun ω : X → Fin Q =>
      2 * μ₀ ≤ ∑ x ∈ S, if (ω x).val = 0 then w x else 0)).card : ℝ) =
      (E₁.card : ℝ) * (Fintype.card ({x : X // x ∉ S} → Fin Q) : ℝ) := by
    have h1 : (Finset.univ.filter (fun ω : X → Fin Q =>
        2 * μ₀ ≤ ∑ x ∈ S, if (ω x).val = 0 then w x else 0)).card =
        E₁.card * Fintype.card ({x : X // x ∉ S} → Fin Q) := by
      rw [← Finset.card_image_of_injective _ eS.injective, him, Finset.card_product, Finset.card_univ]
    exact_mod_cast h1
  have hcardTot : (Fintype.card (X → Fin Q) : ℝ) =
      (Fintype.card ({x : X // x ∈ S} → Fin Q) : ℝ) *
      (Fintype.card ({x : X // x ∉ S} → Fin Q) : ℝ) := by
    have h1 : Fintype.card (X → Fin Q) =
        Fintype.card ({x : X // x ∈ S} → Fin Q) * Fintype.card ({x : X // x ∉ S} → Fin Q) := by
      rw [Fintype.card_congr eS, Fintype.card_prod]
    exact_mod_cast h1
  rw [hcardE, hcardTot]
  calc (E₁.card : ℝ) * (Fintype.card ({x : X // x ∉ S} → Fin Q) : ℝ)
      ≤ (Real.exp (-(1 / (3 * k)) * μ₀) * (Fintype.card ({x : X // x ∈ S} → Fin Q) : ℝ)) *
          (Fintype.card ({x : X // x ∉ S} → Fin Q) : ℝ) :=
        mul_le_mul_of_nonneg_right hE₁ (Nat.cast_nonneg _)
    _ = Real.exp (-(1 / (3 * k)) * μ₀) *
          ((Fintype.card ({x : X // x ∈ S} → Fin Q) : ℝ) *
          (Fintype.card ({x : X // x ∉ S} → Fin Q) : ℝ)) := by ring

end Concentration

lemma abs_card_sub_le {β : Type*} [DecidableEq β] {A B C : Finset β}
    (hAB : A ⊆ B) (hBC : B ⊆ A ∪ C) :
    |(A.card : ℝ) - (B.card : ℝ)| ≤ (C.card : ℝ) := by
  have h1 : A.card ≤ B.card := Finset.card_le_card hAB
  have h2 : B.card ≤ A.card + C.card := (Finset.card_le_card hBC).trans (Finset.card_union_le A C)
  have h1' : (A.card : ℝ) ≤ (B.card : ℝ) := Nat.cast_le.mpr h1
  have h2' : (B.card : ℝ) ≤ (A.card : ℝ) + (C.card : ℝ) := by exact_mod_cast h2
  rw [abs_le]; constructor <;> linarith

lemma avg_forall_ne_zero {X : Type*} [Fintype X] [DecidableEq X]
    (Q : ℕ) (hQ : 0 < Q) (A : Finset X) :
    ((Finset.univ.filter (fun ω : X → Fin Q => ∀ x ∈ A, (ω x).val ≠ 0)).card : ℝ) =
      (1 - 1 / (Q : ℝ)) ^ A.card * (Fintype.card (X → Fin Q) : ℝ) := by
  have : Nonempty (Fin Q) := ⟨⟨0, hQ⟩⟩
  let e := splitProdEquiv (α := Fin Q) A
  let z0 : Fin Q := ⟨0, hQ⟩
  let G₁ : Finset ({x : X // x ∈ A} → Fin Q) :=
    Fintype.piFinset (fun _ : {x : X // x ∈ A} => Finset.univ.erase z0)
  have him : (Finset.univ.filter (fun ω : X → Fin Q => ∀ x ∈ A, (ω x).val ≠ 0)).image e =
      G₁ ×ˢ Finset.univ := by
    ext p
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
      and_true, G₁, Fintype.mem_piFinset, Finset.mem_erase, z0]
    constructor
    · rintro ⟨ω, hω, rfl⟩ s
      exact fun h => hω s.1 s.2 (congrArg Fin.val h)
    · intro hp
      refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
      intro x hx h0
      have hne := hp ⟨x, hx⟩
      have heq : (e.symm p) x = p.1 ⟨x, hx⟩ := by simp [e, splitProdEquiv, hx]
      rw [heq] at h0
      exact hne (Fin.ext h0)
  have hG₁ : G₁.card = (Q - 1) ^ A.card := by
    simp only [G₁, Fintype.card_piFinset, Finset.card_erase_of_mem (Finset.mem_univ z0),
      Finset.card_univ, Fintype.card_fin, Finset.prod_const, Fintype.card_coe]
  have hcA : Fintype.card ({x : X // x ∈ A} → Fin Q) = Q ^ A.card := by simp
  have hcTot : Fintype.card (X → Fin Q) = Q ^ A.card * Fintype.card ({x : X // x ∉ A} → Fin Q) := by
    rw [Fintype.card_congr e, Fintype.card_prod, hcA]
  have hcF : (Finset.univ.filter (fun ω : X → Fin Q => ∀ x ∈ A, (ω x).val ≠ 0)).card =
      (Q - 1) ^ A.card * Fintype.card ({x : X // x ∉ A} → Fin Q) := by
    rw [← Finset.card_image_of_injective _ e.injective, him, Finset.card_product, Finset.card_univ,
      hG₁]
  have hQpos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
  have hrat : (1 - 1 / (Q : ℝ)) ^ A.card * (Q : ℝ) ^ A.card = ((Q - 1 : ℕ) : ℝ) ^ A.card := by
    rw [← mul_pow, Nat.cast_sub (Nat.succ_le_of_lt hQ), Nat.cast_one]
    congr 1
    field_simp
  rw [hcF, hcTot]
  push_cast
  rw [← hrat]
  ring

lemma avg_sum_disjoint_filter {X ι : Type*} [Fintype X] [DecidableEq X] [DecidableEq ι]
    (Q : ℕ) (hQ : 0 < Q) (J : Finset ι) (B : ι → Finset X) :
    (∑ ω : X → Fin Q, ((J.filter (fun j => ∀ x ∈ B j, (ω x).val ≠ 0)).card : ℝ)) /
        (Fintype.card (X → Fin Q) : ℝ) =
      ∑ j ∈ J, (1 - 1 / (Q : ℝ)) ^ (B j).card := by
  have : Nonempty (Fin Q) := ⟨⟨0, hQ⟩⟩
  have hTot_pos : (0 : ℝ) < (Fintype.card (X → Fin Q) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hrew : ∀ ω : X → Fin Q,
      ((J.filter (fun j => ∀ x ∈ B j, (ω x).val ≠ 0)).card : ℝ) =
      ∑ j ∈ J, if ∀ x ∈ B j, (ω x).val ≠ 0 then (1 : ℝ) else 0 := fun ω => by
    rw [Finset.card_filter]; simp
  simp_rw [hrew]
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hcard : (∑ ω : X → Fin Q, if ∀ x ∈ B j, (ω x).val ≠ 0 then (1 : ℝ) else 0) =
      ((Finset.univ.filter (fun ω : X → Fin Q => ∀ x ∈ B j, (ω x).val ≠ 0)).card : ℝ) := by
    rw [Finset.card_filter]; simp
  rw [hcard, avg_forall_ne_zero Q hQ (B j), mul_div_cancel_right₀ _ hTot_pos.ne']

lemma avg_sum_card_filter_zero {X : Type*} [Fintype X] [DecidableEq X]
    (Q : ℕ) (hQ : 0 < Q) (A : Finset X) :
    (∑ ω : X → Fin Q, ((A.filter (fun x => (ω x).val = 0)).card : ℝ)) /
        (Fintype.card (X → Fin Q) : ℝ) =
      (A.card : ℝ) / (Q : ℝ) := by
  have : Nonempty (Fin Q) := ⟨⟨0, hQ⟩⟩
  have hTot_pos : (0 : ℝ) < (Fintype.card (X → Fin Q) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcomp : ∀ ω : X → Fin Q,
      ((A.filter (fun x => (ω x).val = 0)).card : ℝ) =
      (A.card : ℝ) - ((A.filter (fun x => ∀ y ∈ ({x} : Finset X), (ω y).val ≠ 0)).card : ℝ) := by
    intro ω
    have h1 : (A.filter (fun x => (ω x).val = 0)).card +
        (A.filter (fun x => ¬ (ω x).val = 0)).card = A.card :=
      Finset.card_filter_add_card_filter_not _
    have h2 : A.filter (fun x => ∀ y ∈ ({x} : Finset X), (ω y).val ≠ 0) =
        A.filter (fun x => ¬ (ω x).val = 0) := by
      ext x; simp
    rw [h2]
    have h1' : ((A.filter (fun x => (ω x).val = 0)).card : ℝ) +
        ((A.filter (fun x => ¬ (ω x).val = 0)).card : ℝ) = (A.card : ℝ) := by exact_mod_cast h1
    linarith
  simp_rw [hcomp]
  rw [Finset.sum_sub_distrib, sub_div, avg_sum_disjoint_filter Q hQ A (fun x => {x})]
  have hc1 : (∑ _ω : X → Fin Q, (A.card : ℝ)) / (Fintype.card (X → Fin Q) : ℝ) = (A.card : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hTot_pos.ne']
  rw [hc1]
  have hc2 : ∑ x ∈ A, (1 - 1 / (Q : ℝ)) ^ ({x} : Finset X).card =
      (A.card : ℝ) * (1 - 1 / (Q : ℝ)) := by
    simp [Finset.sum_const, nsmul_eq_mul]; ring
  rw [hc2]; ring

lemma exp_ge_pow_six_div {x : ℝ} (hx : 0 ≤ x) : x ^ 6 / 720 ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 7
  have h6 : x ^ 6 / (Nat.factorial 6 : ℝ) ≤ ∑ i ∈ Finset.range 7, x ^ i / (Nat.factorial i : ℝ) :=
    Finset.single_le_sum (f := fun i => x ^ i / (Nat.factorial i : ℝ))
      (fun i _ => by positivity) (Finset.mem_range.mpr (by decide))
  have hf6 : (Nat.factorial 6 : ℝ) = 720 := by norm_num [Nat.factorial]
  rw [hf6] at h6
  exact h6.trans h

lemma exp_neg_le_one_sub_add_sq {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1 - x + x ^ 2 := by
  have hsum : 1 + x + x ^ 2 / 2 ≤ Real.exp x := by
    have h := Real.sum_le_exp_of_nonneg hx 3
    simp [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have hprod : 1 ≤ (1 + x + x ^ 2 / 2) * (1 - x + x ^ 2) := by
    nlinarith [sq_nonneg x]
  have hexp_pos : 0 < Real.exp x := Real.exp_pos x
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀' hexp_pos]
  have hnn : 0 ≤ 1 - x + x ^ 2 := by nlinarith [sq_nonneg (x - 1 / 2)]
  exact hprod.trans (mul_le_mul_of_nonneg_right hsum hnn)

lemma one_sub_ge_exp_neg_sub_sq_half {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) :
    Real.exp (-p - p ^ 2) ≤ 1 - p := by
  have hu : 0 ≤ p + p ^ 2 := by nlinarith
  have hsum : 1 + (p + p ^ 2) + (p + p ^ 2) ^ 2 / 2 ≤ Real.exp (p + p ^ 2) := by
    have h := Real.sum_le_exp_of_nonneg hu 3
    simp [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have hprod : 1 ≤ (1 + (p + p ^ 2) + (p + p ^ 2) ^ 2 / 2) * (1 - p) := by
    have h2 : p ^ 2 ≤ p / 2 := by nlinarith
    have h3 : p ^ 3 ≤ p ^ 2 / 2 := by nlinarith
    have h4 : p ^ 4 ≤ p ^ 2 / 4 := by nlinarith
    have h5 : p ^ 5 ≤ p ^ 2 / 8 := by nlinarith
    nlinarith [sq_nonneg p]
  have hneg : -p - p ^ 2 = -(p + p ^ 2) := by ring
  rw [hneg, Real.exp_neg, inv_le_iff_one_le_mul₀' (Real.exp_pos _)]
  exact hprod.trans (mul_le_mul_of_nonneg_right hsum (by linarith))

lemma exp_le_one_add_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp x ≤ 1 + 2 * x := by
  have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have h2 : 1 ≤ (1 - x) * (1 + 2 * x) := by nlinarith
  have h3 : 1 ≤ Real.exp (-x) * (1 + 2 * x) :=
    h2.trans (mul_le_mul_of_nonneg_right h1 (by linarith))
  have h4 := mul_le_mul_of_nonneg_left h3 (Real.exp_pos x).le
  rw [mul_one, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h4
  exact h4

lemma exp_le_one_add_add_two_sq {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp x ≤ 1 + x + 2 * x ^ 2 := by
  have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have h2 : 1 ≤ (1 - x) * (1 + x + 2 * x ^ 2) := by
    have hsq : 0 ≤ x ^ 2 * (1 - 2 * x) := mul_nonneg (sq_nonneg x) (by linarith)
    nlinarith
  have h3 : 1 ≤ Real.exp (-x) * (1 + x + 2 * x ^ 2) :=
    h2.trans (mul_le_mul_of_nonneg_right h1 (by nlinarith))
  have h4 := mul_le_mul_of_nonneg_left h3 (Real.exp_pos x).le
  rw [mul_one, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h4
  exact h4

lemma one_sub_pow_bounds {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (m : ℕ) :
    (m : ℝ) * p - ((m : ℝ) * p) ^ 2 ≤ 1 - (1 - p) ^ m ∧ 1 - (1 - p) ^ m ≤ (m : ℝ) * p := by
  constructor
  · have h1 : 1 - p ≤ Real.exp (-p) := by linarith [Real.add_one_le_exp (-p)]
    have h2 : (1 - p) ^ m ≤ Real.exp (-((m : ℝ) * p)) := by
      calc (1 - p) ^ m ≤ (Real.exp (-p)) ^ m := pow_le_pow_left₀ (by linarith) h1 m
        _ = Real.exp ((m : ℝ) * (-p)) := (Real.exp_nat_mul (-p) m).symm
        _ = Real.exp (-((m : ℝ) * p)) := by ring_nf
    have h3 : Real.exp (-((m : ℝ) * p)) ≤ 1 - (m : ℝ) * p + ((m : ℝ) * p) ^ 2 :=
      exp_neg_le_one_sub_add_sq (mul_nonneg (Nat.cast_nonneg m) hp0)
    linarith
  · have h1 := one_sub_mul_le_pow_aux p hp0 hp1 m
    linarith

lemma card_filter_cond_split {X : Type*} [Fintype X] [DecidableEq X]
    {Q : ℕ} (hQ : 0 < Q) (S : Finset X) {ι : Type*}
    (idx : (X → Fin Q) → ι)
    (hidx : ∀ ω₁ ω₂, (∀ x ∈ S, ω₁ x = ω₂ x) → idx ω₁ = idx ω₂)
    (P : ι → (X → Fin Q) → Prop)
    (hP_indep : ∀ i ω₁ ω₂, (∀ x, x ∉ S → ω₁ x = ω₂ x) → (P i ω₁ ↔ P i ω₂))
    (p : ℝ)
    (hP_bound : ∀ i, ((Finset.univ.filter (fun ω : X → Fin Q => P i ω)).card : ℝ) ≤
      p * (Fintype.card (X → Fin Q) : ℝ)) :
    ((Finset.univ.filter (fun ω : X → Fin Q => P (idx ω) ω)).card : ℝ) ≤
      p * (Fintype.card (X → Fin Q) : ℝ) := by
  have : Nonempty (Fin Q) := ⟨⟨0, hQ⟩⟩
  let a₀ : Fin Q := ⟨0, hQ⟩
  let eS := splitProdEquiv (α := Fin Q) S
  have hcardTot : (Fintype.card (X → Fin Q) : ℝ) =
      (Fintype.card ({x : X // x ∈ S} → Fin Q) : ℝ) *
      (Fintype.card ({x : X // x ∉ S} → Fin Q) : ℝ) := by
    have h1 : Fintype.card (X → Fin Q) =
        Fintype.card ({x : X // x ∈ S} → Fin Q) * Fintype.card ({x : X // x ∉ S} → Fin Q) := by
      rw [Fintype.card_congr eS, Fintype.card_prod]
    exact_mod_cast h1
  have hSpos : (0 : ℝ) < (Fintype.card ({x : X // x ∈ S} → Fin Q) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  let i₀ : ({x : X // x ∈ S} → Fin Q) → ι := fun τ => idx (eS.symm (τ, fun _ => a₀))
  have hidx_eq : ∀ τ σ, idx (eS.symm (τ, σ)) = i₀ τ := fun τ σ => by
    apply hidx
    intro x hx
    simp [eS, splitProdEquiv, hx]
  let G : ({x : X // x ∈ S} → Fin Q) → Finset ({x : X // x ∉ S} → Fin Q) :=
    fun τ => Finset.univ.filter (fun σ => P (i₀ τ) (eS.symm (τ, σ)))
  have hG_bound : ∀ τ, ((G τ).card : ℝ) ≤ p * (Fintype.card ({x : X // x ∉ S} → Fin Q) : ℝ) := by
    intro τ
    have him : (Finset.univ.filter (fun ω : X → Fin Q => P (i₀ τ) ω)).image eS =
        Finset.univ ×ˢ G τ := by
      ext q
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
        G]
      constructor
      · rintro ⟨ω, hω, rfl⟩
        have hEq : ∀ x, x ∉ S → ω x = (eS.symm (τ, (eS ω).2)) x := fun x hx => by
          simp [eS, splitProdEquiv, hx]
        exact (hP_indep (i₀ τ) ω _ hEq).mp hω
      · intro hq
        refine ⟨eS.symm q, ?_, eS.apply_symm_apply q⟩
        have hEq : ∀ x, x ∉ S → (eS.symm (τ, q.2)) x = (eS.symm q) x := fun x hx => by
          simp [eS, splitProdEquiv, hx]
        exact (hP_indep (i₀ τ) _ _ hEq).mp hq
    have hcard_i : ((Finset.univ.filter (fun ω : X → Fin Q => P (i₀ τ) ω)).card : ℝ) =
        (Fintype.card ({x : X // x ∈ S} → Fin Q) : ℝ) * ((G τ).card : ℝ) := by
      have h1 : (Finset.univ.filter (fun ω : X → Fin Q => P (i₀ τ) ω)).card =
          Fintype.card ({x : X // x ∈ S} → Fin Q) * (G τ).card := by
        rw [← Finset.card_image_of_injective _ eS.injective, him, Finset.card_product,
          Finset.card_univ]
      exact_mod_cast h1
    have hb := hP_bound (i₀ τ)
    rw [hcard_i, hcardTot] at hb
    nlinarith only [hb, hSpos]
  have hsum_card : ((Finset.univ.filter (fun ω : X → Fin Q => P (idx ω) ω)).card : ℝ) =
      ∑ τ : {x : X // x ∈ S} → Fin Q, ((G τ).card : ℝ) := by
    have h1 : ((Finset.univ.filter (fun ω : X → Fin Q => P (idx ω) ω)).card : ℝ) =
        ∑ ω : X → Fin Q, if P (idx ω) ω then (1 : ℝ) else 0 := by
      rw [Finset.card_filter]; simp
    rw [h1, ← Equiv.sum_comp eS.symm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun τ _ => ?_
    have h2 : ((G τ).card : ℝ) =
        ∑ σ : {x : X // x ∉ S} → Fin Q, if P (i₀ τ) (eS.symm (τ, σ)) then (1 : ℝ) else 0 := by
      simp only [G, Finset.card_filter]; simp
    rw [h2]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [hidx_eq τ σ]
  rw [hsum_card, hcardTot]
  calc ∑ τ : {x : X // x ∈ S} → Fin Q, ((G τ).card : ℝ)
      ≤ ∑ _τ : {x : X // x ∈ S} → Fin Q, p * (Fintype.card ({x : X // x ∉ S} → Fin Q) : ℝ) :=
        Finset.sum_le_sum fun τ _ => hG_bound τ
    _ = p * ((Fintype.card ({x : X // x ∈ S} → Fin Q) : ℝ) *
          (Fintype.card ({x : X // x ∉ S} → Fin Q) : ℝ)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

section ListNibbleRound

abbrev LCoord {n : ℕ} (K : Finset (Finset (Fin n))) (m C_int : ℕ) : Type :=
  (↥K × Fin m) ⊕ (Fin n × Fin m × Fin C_int)

def coordColor {n m C_int : ℕ} {K : Finset (Finset (Fin n))} :
    LCoord K m C_int → Fin m
  | Sum.inl (_, c) => c
  | Sum.inr (_, c, _) => c

def realVC {n m C_int : ℕ} (K : Finset (Finset (Fin n)))
    (L : Finset (Fin n) → Finset (Fin m)) (x : Fin n) (c : Fin m) :
    Finset (LCoord K m C_int) :=
  ((Finset.univ : Finset ↥K).filter (fun A => x ∈ A.1 ∧ c ∈ L A.1)).image
    (fun A => Sum.inl (A, c))

def dummyCoord {n m C_int : ℕ} (K : Finset (Finset (Fin n)))
    (L : Finset (Fin n) → Finset (Fin m)) (x : Fin n) (c : Fin m) :
    Finset (LCoord K m C_int) :=
  (Finset.univ.filter (fun j : Fin C_int =>
    j.val < C_int - (K.filter (fun A => x ∈ A ∧ c ∈ L A)).card)).image
      (fun j => Sum.inr (x, c, j))

def blockCoord {n m C_int : ℕ} (K : Finset (Finset (Fin n)))
    (L : Finset (Fin n) → Finset (Fin m)) (x : Fin n) (c : Fin m) :
    Finset (LCoord K m C_int) :=
  realVC K L x c ∪ dummyCoord K L x c

def blockCoordNe {n m C_int : ℕ} (K : Finset (Finset (Fin n)))
    (L : Finset (Fin n) → Finset (Fin m)) (A : ↥K) (x : Fin n) (c : Fin m) :
    Finset (LCoord K m C_int) :=
  (blockCoord K L x c).erase (Sum.inl (A, c))

def edgeColorBlock {n m C_int : ℕ} (K : Finset (Finset (Fin n)))
    (L : Finset (Fin n) → Finset (Fin m)) (A : ↥K) (c : Fin m) :
    Finset (LCoord K m C_int) :=
  A.1.biUnion (fun y => blockCoordNe K L A y c)

def depList {n m C_int : ℕ} (K : Finset (Finset (Fin n)))
    (L : Finset (Fin n) → Finset (Fin m)) (A : ↥K) :
    Finset (LCoord K m C_int) :=
  (L A.1).biUnion (fun c => edgeColorBlock K L A c)

def depEdge {n m C_int : ℕ} (K : Finset (Finset (Fin n)))
    (L : Finset (Fin n) → Finset (Fin m)) (A : ↥K) :
    Finset (LCoord K m C_int) :=
  ((L A.1).image (fun c => Sum.inl (A, c))) ∪ depList K L A

def depSubset {n m C_int : ℕ} (K : Finset (Finset (Fin n)))
    (L : Finset (Fin n) → Finset (Fin m)) (F : Finset ↥K) :
    Finset (LCoord K m C_int) :=
  F.biUnion (fun A => depEdge K L A)

def listSub {n m : ℕ} {K : Finset (Finset (Fin n))}
    (L : Finset (Fin n) → Finset (Fin m)) (c_excl : Option (Fin m)) (A : ↥K) :
    Finset (Fin m) :=
  match c_excl with
  | none => L A.1
  | some c => (L A.1).erase c

def depSubsetExcl {n m C_int : ℕ} (K : Finset (Finset (Fin n)))
    (L : Finset (Fin n) → Finset (Fin m)) (F : Finset ↥K) (c_excl : Option (Fin m)) :
    Finset (LCoord K m C_int) :=
  F.biUnion (fun A =>
    ((L A.1).image (fun c' => Sum.inl (A, c'))) ∪
    (listSub L c_excl A).biUnion (fun c' => edgeColorBlock K L A c'))

def incVC {n m : ℕ} (K : Finset (Finset (Fin n)))
    (L : Finset (Fin n) → Finset (Fin m)) (x : Fin n) (c : Fin m) : Finset ↥K :=
  Finset.univ.filter (fun A : ↥K => x ∈ A.1 ∧ c ∈ L A.1)

def extVC {n m C_int : ℕ} (K : Finset (Finset (Fin n)))
    (L : Finset (Fin n) → Finset (Fin m)) (x : Fin n) (c : Fin m) :
    Finset (LCoord K m C_int) :=
  (incVC K L x c).biUnion (fun A => (A.1.erase x).biUnion (fun y => blockCoordNe K L A y c))

def isColored {n m C_int Q : ℕ} (K : Finset (Finset (Fin n)))
    (L : Finset (Fin n) → Finset (Fin m)) (ω : LCoord K m C_int → Fin Q)
    (A : ↥K) (c : Fin m) : Prop :=
  c ∈ L A.1 ∧ (ω (Sum.inl (A, c))).val = 0 ∧
  (∀ c' ∈ L A.1, c' ≠ c → (ω (Sum.inl (A, c'))).val ≠ 0) ∧
  (∀ e ∈ edgeColorBlock K L A c, (ω e).val ≠ 0)

noncomputable def nextList {n m C_int Q : ℕ} (K : Finset (Finset (Fin n)))
    (L : Finset (Fin n) → Finset (Fin m)) (ω : LCoord K m C_int → Fin Q)
    (A : ↥K) : Finset (Fin m) :=
  (L A.1).filter (fun c => ∀ e ∈ edgeColorBlock K L A c, (ω e).val ≠ 0)

noncomputable def survEdges {n m C_int Q : ℕ} (K : Finset (Finset (Fin n)))
    (L : Finset (Fin n) → Finset (Fin m)) (ω : LCoord K m C_int → Fin Q) :
    Finset (Finset (Fin n)) :=
  K.filter (fun A => ∀ hA : A ∈ K, ∀ c ∈ L A, ¬ isColored K L ω ⟨A, hA⟩ c)

noncomputable def roundColoring {n m C_int Q : ℕ} (K : Finset (Finset (Fin n)))
    (L : Finset (Fin n) → Finset (Fin m)) (hm : 0 < m)
    (ω : LCoord K m C_int → Fin Q) (A : Finset (Fin n)) : Fin m :=
  if h : ∃ (hA : A ∈ K) (c : Fin m), isColored K L ω ⟨A, hA⟩ c then
    Classical.choose (Classical.choose_spec h)
  else ⟨0, hm⟩

lemma coordColor_mem_blockCoord {n m C_int : ℕ} {K : Finset (Finset (Fin n))}
    {L : Finset (Fin n) → Finset (Fin m)} {x : Fin n} {c : Fin m} {e : LCoord K m C_int}
    (he : e ∈ blockCoord K L x c) : coordColor e = c := by
  simp only [blockCoord, realVC, dummyCoord, Finset.mem_union, Finset.mem_image] at he
  rcases he with ⟨A, _, rfl⟩ | ⟨j, _, rfl⟩ <;> rfl

lemma coordColor_mem_blockCoordNe {n m C_int : ℕ} {K : Finset (Finset (Fin n))}
    {L : Finset (Fin n) → Finset (Fin m)} {A : ↥K} {x : Fin n} {c : Fin m}
    {e : LCoord K m C_int} (he : e ∈ blockCoordNe K L A x c) : coordColor e = c :=
  coordColor_mem_blockCoord (Finset.mem_of_mem_erase he)

lemma coordColor_mem_edgeColorBlock {n m C_int : ℕ} {K : Finset (Finset (Fin n))}
    {L : Finset (Fin n) → Finset (Fin m)} {A : ↥K} {c : Fin m} {e : LCoord K m C_int}
    (he : e ∈ edgeColorBlock K L A c) : coordColor e = c := by
  simp only [edgeColorBlock, Finset.mem_biUnion] at he
  rcases he with ⟨y, _, hy⟩
  exact coordColor_mem_blockCoordNe hy

lemma coordColor_mem_extVC {n m C_int : ℕ} {K : Finset (Finset (Fin n))}
    {L : Finset (Fin n) → Finset (Fin m)} {x : Fin n} {c : Fin m} {e : LCoord K m C_int}
    (he : e ∈ extVC K L x c) : coordColor e = c := by
  simp only [extVC, Finset.mem_biUnion] at he
  rcases he with ⟨A, _, y, _, hy⟩
  exact coordColor_mem_blockCoordNe hy

lemma card_incVC {n m : ℕ} (K : Finset (Finset (Fin n)))
    (L : Finset (Fin n) → Finset (Fin m)) (x : Fin n) (c : Fin m) :
    (incVC K L x c).card = (K.filter (fun A => x ∈ A ∧ c ∈ L A)).card := by
  refine Finset.card_bij (fun A _ => A.1) ?_ ?_ ?_
  · intro A hA
    simp only [incVC, Finset.mem_filter, Finset.mem_univ, true_and] at hA
    exact Finset.mem_filter.mpr ⟨A.2, hA⟩
  · intro A₁ _ A₂ _ h; exact Subtype.ext h
  · intro A hA
    rcases Finset.mem_filter.mp hA with ⟨hAK, hx, hc⟩
    exact ⟨⟨A, hAK⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx, hc⟩, rfl⟩

lemma card_realVC {n m C_int : ℕ} (K : Finset (Finset (Fin n)))
    (L : Finset (Fin n) → Finset (Fin m)) (x : Fin n) (c : Fin m) :
    (realVC K L (C_int := C_int) x c).card = (K.filter (fun A => x ∈ A ∧ c ∈ L A)).card := by
  unfold realVC
  rw [Finset.card_image_of_injective]
  · exact card_incVC K L x c
  · intro A₁ A₂ h
    exact congrArg Prod.fst (Sum.inl.inj h)

lemma card_dummyCoord {n m C_int : ℕ} (K : Finset (Finset (Fin n)))
    (L : Finset (Fin n) → Finset (Fin m)) (x : Fin n) (c : Fin m)
    (_hdeg : (K.filter (fun A => x ∈ A ∧ c ∈ L A)).card ≤ C_int) :
    (dummyCoord K L (C_int := C_int) x c).card =
      C_int - (K.filter (fun A => x ∈ A ∧ c ∈ L A)).card := by
  unfold dummyCoord
  rw [Finset.card_image_of_injective]
  · set d := C_int - (K.filter (fun A => x ∈ A ∧ c ∈ L A)).card
    have hd : d ≤ C_int := Nat.sub_le _ _
    let emb : Fin d ↪ Fin C_int :=
      ⟨fun i => ⟨i.val, lt_of_lt_of_le i.isLt hd⟩,
       fun _ _ h => Fin.ext (congrArg (fun j : Fin C_int => j.val) h)⟩
    have heq : Finset.univ.filter (fun j : Fin C_int => j.val < d) = Finset.univ.map emb := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb]
      constructor
      · intro hj; exact ⟨⟨j.val, hj⟩, Fin.ext rfl⟩
      · rintro ⟨i, rfl⟩; exact i.isLt
    rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  · intro j₁ j₂ h
    exact congrArg (fun p : Fin n × Fin m × Fin C_int => p.2.2) (Sum.inr.inj h)

lemma card_blockCoord {n m C_int : ℕ} (K : Finset (Finset (Fin n)))
    (L : Finset (Fin n) → Finset (Fin m)) (x : Fin n) (c : Fin m)
    (hdeg : (K.filter (fun A => x ∈ A ∧ c ∈ L A)).card ≤ C_int) :
    (blockCoord K L (C_int := C_int) x c).card = C_int := by
  unfold blockCoord
  have hdisj : Disjoint (realVC K L (C_int := C_int) x c) (dummyCoord K L x c) := by
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    simp only [realVC, Finset.mem_image] at he₁
    simp only [dummyCoord, Finset.mem_image] at he₂
    rcases he₁ with ⟨_, _, rfl⟩
    rcases he₂ with ⟨_, _, h⟩
    exact Sum.inl_ne_inr h.symm
  rw [Finset.card_union_of_disjoint hdisj, card_realVC, card_dummyCoord K L x c hdeg]
  omega

lemma mem_blockCoord_self {n m C_int : ℕ} (K : Finset (Finset (Fin n)))
    (L : Finset (Fin n) → Finset (Fin m)) {A : ↥K} {x : Fin n} {c : Fin m}
    (hx : x ∈ A.1) (hc : c ∈ L A.1) :
    (Sum.inl (A, c) : LCoord K m C_int) ∈ blockCoord K L x c := by
  apply Finset.mem_union_left
  simp only [realVC, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨A, ⟨hx, hc⟩, rfl⟩

lemma card_blockCoordNe {n m C_int : ℕ} (K : Finset (Finset (Fin n)))
    (L : Finset (Fin n) → Finset (Fin m)) {A : ↥K} {x : Fin n} {c : Fin m}
    (hdeg : (K.filter (fun B => x ∈ B ∧ c ∈ L B)).card ≤ C_int)
    (hx : x ∈ A.1) (hc : c ∈ L A.1) :
    (blockCoordNe K L (C_int := C_int) A x c).card = C_int - 1 := by
  unfold blockCoordNe
  rw [Finset.card_erase_of_mem (mem_blockCoord_self K L hx hc), card_blockCoord K L x c hdeg]

lemma disjoint_blockCoordNe_vert {n m C_int : ℕ} (K : Finset (Finset (Fin n)))
    (L : Finset (Fin n) → Finset (Fin m))
    (hlin : ∀ E ∈ K, ∀ F ∈ K, E ≠ F → (E ∩ F).card ≤ 1)
    (A : ↥K) (c : Fin m) {y₁ y₂ : Fin n}
    (hy₁ : y₁ ∈ A.1) (hy₂ : y₂ ∈ A.1) (hne : y₁ ≠ y₂) :
    Disjoint (blockCoordNe K L (C_int := C_int) A y₁ c) (blockCoordNe K L A y₂ c) := by
  rw [Finset.disjoint_left]
  intro e he₁ he₂
  have hneA : e ≠ Sum.inl (A, c) := (Finset.mem_erase.mp he₁).1
  have hb₁ := Finset.mem_of_mem_erase he₁
  have hb₂ := Finset.mem_of_mem_erase he₂
  simp only [blockCoord, realVC, dummyCoord, Finset.mem_union, Finset.mem_image,
    Finset.mem_filter, Finset.mem_univ, true_and] at hb₁ hb₂
  rcases hb₁ with ⟨B₁, ⟨hy₁B₁, _⟩, rfl⟩ | ⟨j₁, _, rfl⟩
  · rcases hb₂ with ⟨B₂, ⟨hy₂B₂, _⟩, hEq⟩ | ⟨_, _, hEq⟩
    · have hB : B₁ = B₂ := congrArg Prod.fst (Sum.inl.inj hEq.symm)
      subst hB
      have hAB : A.1 ≠ B₁.1 := fun h => hneA (by rw [Subtype.ext h])
      have h2 : ({y₁, y₂} : Finset (Fin n)) ⊆ A.1 ∩ B₁.1 := by
        intro v hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨hy₁, hy₁B₁⟩
        · exact Finset.mem_inter.mpr ⟨hy₂, hy₂B₂⟩
      have hcard : 2 ≤ (A.1 ∩ B₁.1).card := by
        have hp : ({y₁, y₂} : Finset (Fin n)).card = 2 := Finset.card_pair hne
        exact hp ▸ Finset.card_le_card h2
      have hle := hlin A.1 A.2 B₁.1 B₁.2 hAB
      omega
    · exact Sum.inl_ne_inr hEq.symm
  · rcases hb₂ with ⟨_, _, hEq⟩ | ⟨j₂, _, hEq⟩
    · exact Sum.inl_ne_inr hEq
    · exact hne (congrArg Prod.fst (Sum.inr.inj hEq.symm))

lemma card_edgeColorBlock {n m C_int r : ℕ} (K : Finset (Finset (Fin n)))
    (L : Finset (Fin n) → Finset (Fin m))
    (hunif : ∀ E ∈ K, E.card = r)
    (hlin : ∀ E ∈ K, ∀ F ∈ K, E ≠ F → (E ∩ F).card ≤ 1)
    (hdeg : ∀ x c, (K.filter (fun B => x ∈ B ∧ c ∈ L B)).card ≤ C_int)
    (A : ↥K) {c : Fin m} (hc : c ∈ L A.1) :
    (edgeColorBlock K L (C_int := C_int) A c).card = r * (C_int - 1) := by
  unfold edgeColorBlock
  rw [Finset.card_biUnion]
  · calc ∑ y ∈ A.1, (blockCoordNe K L (C_int := C_int) A y c).card
        = ∑ _y ∈ A.1, (C_int - 1) :=
          Finset.sum_congr rfl fun y hy => card_blockCoordNe K L (hdeg y c) hy hc
      _ = A.1.card * (C_int - 1) := by simp
      _ = r * (C_int - 1) := by rw [hunif A.1 A.2]
  · intro y₁ hy₁ y₂ hy₂ hne
    exact disjoint_blockCoordNe_vert K L hlin A c hy₁ hy₂ hne

lemma card_edgeColorBlock_erase {n m C_int r : ℕ} (K : Finset (Finset (Fin n)))
    (L : Finset (Fin n) → Finset (Fin m))
    (hunif : ∀ E ∈ K, E.card = r)
    (hlin : ∀ E ∈ K, ∀ F ∈ K, E ≠ F → (E ∩ F).card ≤ 1)
    (hdeg : ∀ x c, (K.filter (fun B => x ∈ B ∧ c ∈ L B)).card ≤ C_int)
    (A : ↥K) {x : Fin n} (hx : x ∈ A.1) {c : Fin m} (hc : c ∈ L A.1) :
    ((A.1.erase x).biUnion (fun y => blockCoordNe K L (C_int := C_int) A y c)).card =
      (r - 1) * (C_int - 1) := by
  rw [Finset.card_biUnion]
  · calc ∑ y ∈ A.1.erase x, (blockCoordNe K L (C_int := C_int) A y c).card
        = ∑ _y ∈ A.1.erase x, (C_int - 1) :=
          Finset.sum_congr rfl fun y hy =>
            card_blockCoordNe K L (hdeg y c) (Finset.mem_of_mem_erase hy) hc
      _ = (A.1.erase x).card * (C_int - 1) := by simp
      _ = (r - 1) * (C_int - 1) := by rw [Finset.card_erase_of_mem hx, hunif A.1 A.2]
  · intro y₁ hy₁ y₂ hy₂ hne
    exact disjoint_blockCoordNe_vert K L hlin A c
      (Finset.mem_of_mem_erase hy₁) (Finset.mem_of_mem_erase hy₂) hne

lemma isColored_proper {n m C_int Q : ℕ} (K : Finset (Finset (Fin n)))
    (L : Finset (Fin n) → Finset (Fin m)) (ω : LCoord K m C_int → Fin Q)
    {A B : ↥K} (hAB : A ≠ B) (hinter : (A.1 ∩ B.1).Nonempty)
    {c₁ c₂ : Fin m} (hA : isColored K L ω A c₁) (hB : isColored K L ω B c₂) :
    c₁ ≠ c₂ := by
  intro heq
  subst heq
  rcases hinter with ⟨y, hy⟩
  rcases Finset.mem_inter.mp hy with ⟨hyA, hyB⟩
  have hmem : (Sum.inl (B, c₁) : LCoord K m C_int) ∈ edgeColorBlock K L A c₁ := by
    refine Finset.mem_biUnion.mpr ⟨y, hyA, Finset.mem_erase.mpr ⟨?_, mem_blockCoord_self K L hyB hB.1⟩⟩
    intro h
    exact hAB (congrArg Prod.fst (Sum.inl.inj h)).symm
  exact hA.2.2.2 _ hmem hB.2.1

lemma isColored_disjoint_nextList {n m C_int Q : ℕ} (K : Finset (Finset (Fin n)))
    (L : Finset (Fin n) → Finset (Fin m)) (ω : LCoord K m C_int → Fin Q)
    {A B : ↥K} (hAB : A ≠ B) (hinter : (A.1 ∩ B.1).Nonempty)
    {c : Fin m} (hB : isColored K L ω B c) :
    c ∉ nextList K L ω A := by
  intro hc
  rcases hinter with ⟨y, hy⟩
  rcases Finset.mem_inter.mp hy with ⟨hyA, hyB⟩
  have hmem : (Sum.inl (B, c) : LCoord K m C_int) ∈ edgeColorBlock K L A c := by
    refine Finset.mem_biUnion.mpr ⟨y, hyA, Finset.mem_erase.mpr ⟨?_, mem_blockCoord_self K L hyB hB.1⟩⟩
    intro h
    exact hAB (congrArg Prod.fst (Sum.inl.inj h)).symm
  exact (Finset.mem_filter.mp hc).2 _ hmem hB.2.1

lemma roundColoring_isColored {n m C_int Q : ℕ} (K : Finset (Finset (Fin n)))
    (L : Finset (Fin n) → Finset (Fin m)) (hm : 0 < m)
    (ω : LCoord K m C_int → Fin Q) {A : Finset (Fin n)} (hA : A ∈ K \ survEdges K L ω) :
    ∃ hAK : A ∈ K, isColored K L ω ⟨A, hAK⟩ (roundColoring K L hm ω A) := by
  rcases Finset.mem_sdiff.mp hA with ⟨hAK, hns⟩
  simp only [survEdges, Finset.mem_filter] at hns
  push Not at hns
  rcases hns hAK with ⟨_, c, _, hc⟩
  have hex : ∃ (hAK'' : A ∈ K) (c : Fin m), isColored K L ω ⟨A, hAK''⟩ c := ⟨hAK, c, hc⟩
  refine ⟨hAK, ?_⟩
  have hspec := Classical.choose_spec (Classical.choose_spec hex)
  simpa only [roundColoring, dif_pos hex] using hspec

lemma list_bad_bound {n m C_int r Q L_int : ℕ}
    (K : Finset (Finset (Fin n))) (L : Finset (Fin n) → Finset (Fin m))
    (hr : 4 ≤ r) (hQ : 0 < Q)
    (hunif : ∀ E ∈ K, E.card = r)
    (hlin : ∀ E ∈ K, ∀ F ∈ K, E ≠ F → (E ∩ F).card ≤ 1)
    (hL_card : ∀ E ∈ K, (L E).card = L_int)
    (hdeg : ∀ x c, (K.filter (fun B => x ∈ B ∧ c ∈ L B)).card ≤ C_int)
    (ε η L_t C_t : ℝ)
    (hε0 : 0 < ε) (hη0 : 0 < η) (hηε : η ≤ ε) (hrε : (r : ℝ) * ε ^ 2 ≤ 1)
    (hC0 : 0 < C_t) (hCL : C_t ≤ L_t)
    (hC_int_le : (C_int : ℝ) ≤ C_t)
    (hL_int_lo : L_t - 1 ≤ (L_int : ℝ)) (hL_int_hi : (L_int : ℝ) ≤ L_t)
    (hQp : 1 / (Q : ℝ) ≤ ε / L_t) (hQ2 : 1 / (Q : ℝ) ≤ 1 / 2)
    (hL_big : 2 / η ≤ L_t)
    (A : ↥K) :
    ((Finset.univ.filter (fun ω : LCoord K m C_int → Fin Q =>
      ((nextList K L ω A).card : ℝ) <
        L_t * (Real.exp (-(r : ℝ) * ε * (C_t / L_t)) - 2 * η))).card : ℝ) ≤
      2 * Real.exp (-(η ^ 2 / (32 * (r : ℝ) ^ 3 * ε)) * C_t) *
        (Fintype.card (LCoord K m C_int → Fin Q) : ℝ) := by
  have hL0 : 0 < L_t := lt_of_lt_of_le hC0 hCL
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hr4 : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hQpos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
  let f : (LCoord K m C_int → Fin Q) → ℝ := fun ω => ((nextList K L ω A).card : ℝ)
  let S := depList K L (C_int := C_int) A
  have hS_card : (S.card : ℝ) ≤ (r : ℝ) * L_t * C_t := by
    have h1 : S.card ≤ ∑ c ∈ L A.1, (edgeColorBlock K L (C_int := C_int) A c).card :=
      Finset.card_biUnion_le
    have h2 : ∑ c ∈ L A.1, (edgeColorBlock K L (C_int := C_int) A c).card =
        L_int * (r * (C_int - 1)) := by
      calc ∑ c ∈ L A.1, (edgeColorBlock K L (C_int := C_int) A c).card
          = ∑ _c ∈ L A.1, (r * (C_int - 1)) :=
            Finset.sum_congr rfl fun c hc => card_edgeColorBlock K L hunif hlin hdeg A hc
        _ = (L A.1).card * (r * (C_int - 1)) := by simp
        _ = L_int * (r * (C_int - 1)) := by rw [hL_card A.1 A.2]
    have h3 : S.card ≤ L_int * (r * C_int) :=
      h1.trans (h2.le.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))))
    have h3' : (S.card : ℝ) ≤ (L_int : ℝ) * ((r : ℝ) * (C_int : ℝ)) := by exact_mod_cast h3
    have h4 : (L_int : ℝ) * ((r : ℝ) * (C_int : ℝ)) ≤ L_t * ((r : ℝ) * C_t) := by
      have hrc : (r : ℝ) * (C_int : ℝ) ≤ (r : ℝ) * C_t :=
        mul_le_mul_of_nonneg_left hC_int_le hr_pos.le
      exact mul_le_mul hL_int_hi hrc (by positivity) hL0.le
    linarith [h3', h4]
  have hV_ge : (∑ _e ∈ S, (1 : ℝ) ^ 2) / (Q : ℝ) ≤ (r : ℝ) * ε * C_t := by
    simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one]
    calc (S.card : ℝ) / (Q : ℝ) = (S.card : ℝ) * (1 / (Q : ℝ)) := by ring
      _ ≤ ((r : ℝ) * L_t * C_t) * (ε / L_t) :=
        mul_le_mul hS_card hQp (by positivity) (by positivity)
      _ = (r : ℝ) * ε * C_t := by field_simp
  have hdep : ∀ ω₁ ω₂ : LCoord K m C_int → Fin Q, (∀ e ∈ S, ω₁ e = ω₂ e) → f ω₁ = f ω₂ := by
    intro ω₁ ω₂ hEq
    simp only [f, nextList]
    congr 2
    refine Finset.filter_congr fun c hc => forall₂_congr fun e he => ?_
    rw [hEq e (Finset.mem_biUnion.mpr ⟨c, hc, he⟩)]
  have hconst : ∀ e ∈ S, ∀ ω (a b : Fin Q), a.val ≠ 0 → b.val ≠ 0 →
      f (Function.update ω e a) = f (Function.update ω e b) := by
    intro e _ ω a b ha hb
    simp only [f, nextList]
    congr 2
    refine Finset.filter_congr fun c _ => forall₂_congr fun e' _ => ?_
    by_cases h : e' = e
    · subst h; simp [ha, hb]
    · simp [Function.update_of_ne h]
  have hlip : ∀ e ∈ S, ∀ ω (a : Fin Q), a.val ≠ 0 →
      |f (Function.update ω e ⟨0, hQ⟩) - f (Function.update ω e a)| ≤ 1 := by
    intro e _ ω a ha
    have hsub₁ : nextList K L (Function.update ω e ⟨0, hQ⟩) A ⊆
        nextList K L (Function.update ω e a) A := by
      intro c hc
      rcases Finset.mem_filter.mp hc with ⟨hcL, hall⟩
      refine Finset.mem_filter.mpr ⟨hcL, fun e' he' => ?_⟩
      by_cases h : e' = e
      · subst h; simpa using ha
      · simpa [Function.update_of_ne h] using hall e' he'
    have hsub₂ : nextList K L (Function.update ω e a) A ⊆
        nextList K L (Function.update ω e ⟨0, hQ⟩) A ∪ {coordColor e} := by
      intro c hc
      rcases Finset.mem_filter.mp hc with ⟨hcL, hall⟩
      by_cases hcc : c = coordColor e
      · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr hcc)
      · apply Finset.mem_union_left
        refine Finset.mem_filter.mpr ⟨hcL, fun e' he' => ?_⟩
        have hne : e' ≠ e := fun h => hcc (h ▸ coordColor_mem_edgeColorBlock he').symm
        simpa [Function.update_of_ne hne] using hall e' he'
    have habs := abs_card_sub_le hsub₁ hsub₂
    simpa [f] using habs
  have hμ_eq : (∑ ω : LCoord K m C_int → Fin Q, f ω) /
      (Fintype.card (LCoord K m C_int → Fin Q) : ℝ) =
      (L_int : ℝ) * (1 - 1 / (Q : ℝ)) ^ (r * (C_int - 1)) := by
    have havg := avg_sum_disjoint_filter (X := LCoord K m C_int) Q hQ (L A.1)
      (fun c => edgeColorBlock K L A c)
    have hμ1 : (∑ ω : LCoord K m C_int → Fin Q, f ω) /
        (Fintype.card (LCoord K m C_int → Fin Q) : ℝ) =
        ∑ c ∈ L A.1, (1 - 1 / (Q : ℝ)) ^ (edgeColorBlock K L (C_int := C_int) A c).card := by
      refine (congrArg (· / (Fintype.card (LCoord K m C_int → Fin Q) : ℝ))
        (Finset.sum_congr rfl fun ω _ => ?_)).trans havg
      simp only [f, nextList]
      exact congrArg (fun s : Finset (Fin m) => (s.card : ℝ)) (by ext c; simp only [Finset.mem_filter])
    rw [hμ1]
    calc ∑ c ∈ L A.1, (1 - 1 / (Q : ℝ)) ^ (edgeColorBlock K L (C_int := C_int) A c).card
        = ∑ _c ∈ L A.1, (1 - 1 / (Q : ℝ)) ^ (r * (C_int - 1)) :=
          Finset.sum_congr rfl fun c hc => by rw [card_edgeColorBlock K L hunif hlin hdeg A hc]
      _ = (L_int : ℝ) * (1 - 1 / (Q : ℝ)) ^ (r * (C_int - 1)) := by
          rw [Finset.sum_const, nsmul_eq_mul, hL_card A.1 A.2]
  have hμ_lo : L_t * (Real.exp (-(r : ℝ) * ε * (C_t / L_t)) - 2 * η) + η * L_t ≤
      (L_int : ℝ) * (1 - 1 / (Q : ℝ)) ^ (r * (C_int - 1)) := by
    have hp0 : 0 ≤ 1 / (Q : ℝ) := by positivity
    have hbase : Real.exp (-(1 / (Q : ℝ)) - (1 / (Q : ℝ)) ^ 2) ≤ 1 - 1 / (Q : ℝ) :=
      one_sub_ge_exp_neg_sub_sq_half hp0 hQ2
    have hpow : Real.exp (-((r * (C_int - 1) : ℕ) : ℝ) * (1 / (Q : ℝ) + (1 / (Q : ℝ)) ^ 2)) ≤
        (1 - 1 / (Q : ℝ)) ^ (r * (C_int - 1)) := by
      calc Real.exp (-((r * (C_int - 1) : ℕ) : ℝ) * (1 / (Q : ℝ) + (1 / (Q : ℝ)) ^ 2))
          = Real.exp (((r * (C_int - 1) : ℕ) : ℝ) * (-(1 / (Q : ℝ)) - (1 / (Q : ℝ)) ^ 2)) := by
            congr 1; ring
        _ = (Real.exp (-(1 / (Q : ℝ)) - (1 / (Q : ℝ)) ^ 2)) ^ (r * (C_int - 1)) :=
            Real.exp_nat_mul _ _
        _ ≤ (1 - 1 / (Q : ℝ)) ^ (r * (C_int - 1)) :=
            pow_le_pow_left₀ (Real.exp_pos _).le hbase _
    have hCsub : ((C_int - 1 : ℕ) : ℝ) ≤ C_t :=
      (Nat.cast_le.mpr (Nat.sub_le C_int 1)).trans hC_int_le
    have harg_le : ((r * (C_int - 1) : ℕ) : ℝ) * (1 / (Q : ℝ) + (1 / (Q : ℝ)) ^ 2) ≤
        (r : ℝ) * ε * (C_t / L_t) + (r : ℝ) * ε ^ 2 / L_t := by
      have hrc : ((r * (C_int - 1) : ℕ) : ℝ) ≤ (r : ℝ) * C_t := by
        rw [Nat.cast_mul]; exact mul_le_mul_of_nonneg_left hCsub hr_pos.le
      have hqsq : (1 / (Q : ℝ)) ^ 2 ≤ (ε / L_t) ^ 2 :=
        pow_le_pow_left₀ hp0 hQp 2
      have hsum : 1 / (Q : ℝ) + (1 / (Q : ℝ)) ^ 2 ≤ ε / L_t + (ε / L_t) ^ 2 := add_le_add hQp hqsq
      have h1 : ((r * (C_int - 1) : ℕ) : ℝ) * (1 / (Q : ℝ) + (1 / (Q : ℝ)) ^ 2) ≤
          ((r : ℝ) * C_t) * (ε / L_t + (ε / L_t) ^ 2) :=
        mul_le_mul hrc hsum (by positivity) (by positivity)
      have h2 : ((r : ℝ) * C_t) * (ε / L_t) ^ 2 ≤ (r : ℝ) * ε ^ 2 / L_t := by
        have hCL' : C_t / L_t ≤ 1 := (div_le_one hL0).mpr hCL
        calc ((r : ℝ) * C_t) * (ε / L_t) ^ 2 = (C_t / L_t) * ((r : ℝ) * ε ^ 2 / L_t) := by
              field_simp
          _ ≤ 1 * ((r : ℝ) * ε ^ 2 / L_t) :=
              mul_le_mul_of_nonneg_right hCL' (by positivity)
          _ = (r : ℝ) * ε ^ 2 / L_t := one_mul _
      have h3 : ((r : ℝ) * C_t) * (ε / L_t + (ε / L_t) ^ 2) =
          (r : ℝ) * ε * (C_t / L_t) + ((r : ℝ) * C_t) * (ε / L_t) ^ 2 := by ring
      linarith [h1, h2, h3]
    have hexp_lo : Real.exp (-(r : ℝ) * ε * (C_t / L_t)) - (r : ℝ) * ε ^ 2 / L_t ≤
        (1 - 1 / (Q : ℝ)) ^ (r * (C_int - 1)) := by
      have ha : 0 ≤ (r : ℝ) * ε * (C_t / L_t) := by positivity
      have hb : 0 ≤ (r : ℝ) * ε ^ 2 / L_t := by positivity
      have hstep1 : Real.exp (-(r : ℝ) * ε * (C_t / L_t) - (r : ℝ) * ε ^ 2 / L_t) ≤
          (1 - 1 / (Q : ℝ)) ^ (r * (C_int - 1)) := by
        refine (Real.exp_le_exp.mpr ?_).trans hpow
        linarith [harg_le]
      have hstep2 : Real.exp (-(r : ℝ) * ε * (C_t / L_t)) - (r : ℝ) * ε ^ 2 / L_t ≤
          Real.exp (-(r : ℝ) * ε * (C_t / L_t) - (r : ℝ) * ε ^ 2 / L_t) := by
        rw [show -(r : ℝ) * ε * (C_t / L_t) - (r : ℝ) * ε ^ 2 / L_t =
            -(r : ℝ) * ε * (C_t / L_t) + -((r : ℝ) * ε ^ 2 / L_t) by ring, Real.exp_add]
        have h1 : 1 - (r : ℝ) * ε ^ 2 / L_t ≤ Real.exp (-((r : ℝ) * ε ^ 2 / L_t)) := by
          linarith [Real.add_one_le_exp (-((r : ℝ) * ε ^ 2 / L_t))]
        have hle1 : Real.exp (-(r : ℝ) * ε * (C_t / L_t)) ≤ 1 := by
          rw [Real.exp_le_one_iff]; nlinarith [ha]
        have h2 : Real.exp (-(r : ℝ) * ε * (C_t / L_t)) * (1 - (r : ℝ) * ε ^ 2 / L_t) ≤
            Real.exp (-(r : ℝ) * ε * (C_t / L_t)) * Real.exp (-((r : ℝ) * ε ^ 2 / L_t)) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
        have h3 : Real.exp (-(r : ℝ) * ε * (C_t / L_t)) * ((r : ℝ) * ε ^ 2 / L_t) ≤
            (r : ℝ) * ε ^ 2 / L_t := by
          calc Real.exp (-(r : ℝ) * ε * (C_t / L_t)) * ((r : ℝ) * ε ^ 2 / L_t)
              ≤ 1 * ((r : ℝ) * ε ^ 2 / L_t) := mul_le_mul_of_nonneg_right hle1 hb
            _ = (r : ℝ) * ε ^ 2 / L_t := one_mul _
        linarith [h2, h3]
      exact hstep2.trans hstep1
    have hL_eta : 2 ≤ η * L_t := by
      have := mul_le_mul_of_nonneg_left hL_big hη0.le
      have hcan : η * (2 / η) = 2 := by field_simp
      linarith [this, hcan]
    have hL1_nn : 0 ≤ L_t - 1 := by
      have hε_half : ε ≤ 1 / 2 := by nlinarith only [hr4, hrε, hε0]
      nlinarith only [hL_eta, hηε, hε_half, hL0, hη0]
    have hprod1 : (L_t - 1) * (Real.exp (-(r : ℝ) * ε * (C_t / L_t)) - (r : ℝ) * ε ^ 2 / L_t) ≤
        (L_int : ℝ) * (1 - 1 / (Q : ℝ)) ^ (r * (C_int - 1)) := by
      have hpow_nn : 0 ≤ (1 - 1 / (Q : ℝ)) ^ (r * (C_int - 1)) := pow_nonneg (by linarith) _
      calc (L_t - 1) * (Real.exp (-(r : ℝ) * ε * (C_t / L_t)) - (r : ℝ) * ε ^ 2 / L_t)
          ≤ (L_t - 1) * (1 - 1 / (Q : ℝ)) ^ (r * (C_int - 1)) :=
            mul_le_mul_of_nonneg_left hexp_lo hL1_nn
        _ ≤ (L_int : ℝ) * (1 - 1 / (Q : ℝ)) ^ (r * (C_int - 1)) :=
            mul_le_mul_of_nonneg_right hL_int_lo hpow_nn
    have hle1 : Real.exp (-(r : ℝ) * ε * (C_t / L_t)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : 0 ≤ (r : ℝ) * ε * (C_t / L_t) := by positivity
      linarith
    have hmul_eq : L_t * ((r : ℝ) * ε ^ 2 / L_t) = (r : ℝ) * ε ^ 2 := by field_simp
    have hdiv_nn : 0 ≤ (r : ℝ) * ε ^ 2 / L_t := by positivity
    linarith [hprod1, hle1, hmul_eq, hdiv_nn, hrε, hL_eta]
  have hmc := bernoulli_mcdiarmid_sub Q hQ S (fun _ => 1) f 1 ((r : ℝ) * ε * C_t) (η * L_t)
    one_pos (by positivity) (by positivity)
    (fun _ _ => zero_le_one) (fun _ _ => le_rfl) hV_ge hdep hconst hlip
  have hsub_ev : Finset.univ.filter (fun ω : LCoord K m C_int → Fin Q =>
      f ω < L_t * (Real.exp (-(r : ℝ) * ε * (C_t / L_t)) - 2 * η)) ⊆
      Finset.univ.filter (fun ω : LCoord K m C_int → Fin Q =>
        η * L_t ≤ |f ω - (∑ ω' : LCoord K m C_int → Fin Q, f ω') /
          (Fintype.card (LCoord K m C_int → Fin Q) : ℝ)|) := by
    intro ω hω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
    rw [hμ_eq]
    have : η * L_t ≤ (L_int : ℝ) * (1 - 1 / (Q : ℝ)) ^ (r * (C_int - 1)) - f ω := by
      linarith [hω, hμ_lo]
    exact this.trans (by rw [← neg_sub]; exact neg_le_abs _)
  have hexp_cmp : η ^ 2 / (32 * (r : ℝ) ^ 3 * ε) * C_t ≤
      min ((η * L_t) ^ 2 / (4 * ((r : ℝ) * ε * C_t))) (η * L_t / (2 * 1)) := by
    apply le_min
    · have h1 : (η * L_t) ^ 2 / (4 * ((r : ℝ) * ε * C_t)) ≥
          (η * C_t) ^ 2 / (4 * ((r : ℝ) * ε * C_t)) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hCL hη0.le) 2
      have h2 : (η * C_t) ^ 2 / (4 * ((r : ℝ) * ε * C_t)) = η ^ 2 / (4 * (r : ℝ) * ε) * C_t := by
        field_simp
      have hr2 : (1 : ℝ) ≤ (r : ℝ) ^ 2 := by nlinarith only [hr4]
      have hden : 4 * (r : ℝ) * ε ≤ 32 * (r : ℝ) ^ 3 * ε := by
        have : (r : ℝ) ≤ 8 * (r : ℝ) ^ 3 := by nlinarith only [hr4, hr2]
        nlinarith only [this, hε0]
      have h3 : η ^ 2 / (32 * (r : ℝ) ^ 3 * ε) ≤ η ^ 2 / (4 * (r : ℝ) * ε) :=
        div_le_div_of_nonneg_left (sq_nonneg η) (by positivity) hden
      have h4 := mul_le_mul_of_nonneg_right h3 hC0.le
      linarith [h1, h2, h4]
    · have hr2 : (1 : ℝ) ≤ (r : ℝ) ^ 2 := by nlinarith only [hr4]
      have hr3 : (1 : ℝ) ≤ (r : ℝ) ^ 3 := by nlinarith only [hr4, hr2]
      have hrat : η ^ 2 / (32 * (r : ℝ) ^ 3 * ε) ≤ η / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h1 : 2 * η ≤ 32 * (r : ℝ) ^ 3 * ε := by nlinarith only [hηε, hr3, hε0]
        nlinarith only [h1, hη0]
      calc η ^ 2 / (32 * (r : ℝ) ^ 3 * ε) * C_t ≤ (η / 2) * C_t :=
            mul_le_mul_of_nonneg_right hrat hC0.le
        _ ≤ (η / 2) * L_t := mul_le_mul_of_nonneg_left hCL (by positivity)
        _ = η * L_t / (2 * 1) := by ring
  calc ((Finset.univ.filter (fun ω : LCoord K m C_int → Fin Q =>
          f ω < L_t * (Real.exp (-(r : ℝ) * ε * (C_t / L_t)) - 2 * η))).card : ℝ)
      ≤ ((Finset.univ.filter (fun ω : LCoord K m C_int → Fin Q =>
          η * L_t ≤ |f ω - (∑ ω' : LCoord K m C_int → Fin Q, f ω') /
            (Fintype.card (LCoord K m C_int → Fin Q) : ℝ)|)).card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card hsub_ev)
    _ ≤ 2 * Real.exp (-min ((η * L_t) ^ 2 / (4 * ((r : ℝ) * ε * C_t))) (η * L_t / (2 * 1))) *
          (Fintype.card (LCoord K m C_int → Fin Q) : ℝ) := hmc
    _ ≤ 2 * Real.exp (-(η ^ 2 / (32 * (r : ℝ) ^ 3 * ε)) * C_t) *
          (Fintype.card (LCoord K m C_int → Fin Q) : ℝ) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity))
          (Nat.cast_nonneg _)
        rw [Real.exp_le_exp]; linarith [hexp_cmp]

def subTrials {n m C_int : ℕ} (K : Finset (Finset (Fin n)))
    (L : Finset (Fin n) → Finset (Fin m)) (F : Finset ↥K) (c_excl : Option (Fin m)) :
    Finset (LCoord K m C_int) :=
  F.biUnion (fun A => (listSub L c_excl A).image (fun c' => Sum.inl (A, c')))

noncomputable def selTrials {n m C_int Q : ℕ} (K : Finset (Finset (Fin n)))
    (L : Finset (Fin n) → Finset (Fin m)) (F : Finset ↥K) (c_excl : Option (Fin m))
    (ω : LCoord K m C_int → Fin Q) : Finset (LCoord K m C_int) :=
  (subTrials K L F c_excl).filter (fun e => (ω e).val = 0)

noncomputable def rowHit {n m C_int Q : ℕ} (K : Finset (Finset (Fin n)))
    (L : Finset (Fin n) → Finset (Fin m)) (F : Finset ↥K) (c_excl : Option (Fin m))
    (ω : LCoord K m C_int → Fin Q) : Finset ↥K :=
  F.filter (fun A => ∃ c' ∈ listSub L c_excl A, (ω (Sum.inl (A, c'))).val = 0)

noncomputable def colHit {n m C_int Q : ℕ} (K : Finset (Finset (Fin n)))
    (L : Finset (Fin n) → Finset (Fin m)) (F : Finset ↥K) (c_excl : Option (Fin m))
    (ω : LCoord K m C_int → Fin Q) : Finset (Fin m) :=
  Finset.univ.filter (fun c' => ∃ A ∈ F, c' ∈ listSub L c_excl A ∧ (ω (Sum.inl (A, c'))).val = 0)

noncomputable def cleanPairs {n m C_int Q : ℕ} (K : Finset (Finset (Fin n)))
    (L : Finset (Fin n) → Finset (Fin m)) (F : Finset ↥K) (c_excl : Option (Fin m))
    (ω : LCoord K m C_int → Fin Q) : Finset (↥K × Fin m) :=
  (F ×ˢ (Finset.univ : Finset (Fin m))).filter (fun p =>
    p.2 ∈ listSub L c_excl p.1 ∧ (ω (Sum.inl p)).val = 0 ∧
    (∀ c'' ∈ listSub L c_excl p.1, c'' ≠ p.2 → (ω (Sum.inl (p.1, c''))).val ≠ 0) ∧
    (∀ B ∈ F, B ≠ p.1 → p.2 ∈ listSub L c_excl B → (ω (Sum.inl (B, p.2))).val ≠ 0))

def hitCoords {n m C_int : ℕ} (K : Finset (Finset (Fin n)))
    (L : Finset (Fin n) → Finset (Fin m)) (F : Finset ↥K) (c_excl : Option (Fin m))
    (p : ↥K × Fin m) : Finset (LCoord K m C_int) :=
  ((L p.1.1 \ listSub L c_excl p.1).image (fun c'' => Sum.inl (p.1, c''))) ∪
  (edgeColorBlock K L p.1 p.2 \ subTrials K L F c_excl)

noncomputable def hitClean {n m C_int Q : ℕ} (K : Finset (Finset (Fin n)))
    (L : Finset (Fin n) → Finset (Fin m)) (F : Finset ↥K) (c_excl : Option (Fin m))
    (ω : LCoord K m C_int → Fin Q) : Finset (↥K × Fin m) :=
  (cleanPairs K L F c_excl ω).filter (fun p => ∃ e ∈ hitCoords K L F c_excl p, (ω e).val = 0)

noncomputable def uncoloredSub {n m C_int Q : ℕ} (K : Finset (Finset (Fin n)))
    (L : Finset (Fin n) → Finset (Fin m)) (F : Finset ↥K) (c_excl : Option (Fin m))
    (ω : LCoord K m C_int → Fin Q) : Finset ↥K :=
  F.filter (fun A => ∀ c' ∈ listSub L c_excl A, ¬ isColored K L ω A c')

lemma card_uncoloredSub_le {n m C_int Q : ℕ} (K : Finset (Finset (Fin n)))
    (L : Finset (Fin n) → Finset (Fin m)) (F : Finset ↥K) (c_excl : Option (Fin m))
    (ω : LCoord K m C_int → Fin Q) :
    ((uncoloredSub K L F c_excl ω).card : ℝ) ≤
      ((F.card : ℝ) - ((rowHit K L F c_excl ω).card : ℝ)) +
      (((selTrials K L F c_excl ω).card : ℝ) - ((rowHit K L F c_excl ω).card : ℝ)) +
      2 * (((selTrials K L F c_excl ω).card : ℝ) - ((colHit K L F c_excl ω).card : ℝ)) +
      ((hitClean K L F c_excl ω).card : ℝ) := by
  let S := selTrials K L F c_excl ω
  let U := rowHit K L F c_excl ω
  let Col := colHit K L F c_excl ω
  let rowS : ↥K → Finset (Fin m) := fun A =>
    (listSub L c_excl A).filter (fun c' => (ω (Sum.inl (A, c'))).val = 0)
  let colS : Fin m → Finset ↥K := fun c' =>
    F.filter (fun A => c' ∈ listSub L c_excl A ∧ (ω (Sum.inl (A, c'))).val = 0)
  have hS_row : S.card = ∑ A ∈ U, (rowS A).card := by
    have heq : S = U.biUnion (fun A => (rowS A).image (fun c' => Sum.inl (A, c'))) := by
      ext e
      simp only [S, selTrials, subTrials, U, rowHit, rowS, Finset.mem_filter, Finset.mem_biUnion,
        Finset.mem_image]
      constructor
      · rintro ⟨⟨A, hAF, c', hc', rfl⟩, h0⟩
        exact ⟨A, ⟨hAF, c', hc', h0⟩, c', ⟨hc', h0⟩, rfl⟩
      · rintro ⟨A, ⟨hAF, _⟩, c', ⟨hc', h0⟩, rfl⟩
        exact ⟨⟨A, hAF, c', hc', rfl⟩, h0⟩
    rw [heq, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun A _ => Finset.card_image_of_injective _ ?_
      intro c₁ c₂ h; exact congrArg Prod.snd (Sum.inl.inj h)
    · intro A₁ _ A₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro e h₁ h₂
      rcases Finset.mem_image.mp h₁ with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp h₂ with ⟨_, _, hEq⟩
      exact hne (congrArg Prod.fst (Sum.inl.inj hEq.symm))
  have hS_col : S.card = ∑ c' ∈ Col, (colS c').card := by
    have heq : S = Col.biUnion (fun c' => (colS c').image (fun A => Sum.inl (A, c'))) := by
      ext e
      simp only [S, selTrials, subTrials, Col, colHit, colS, Finset.mem_filter, Finset.mem_biUnion,
        Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨A, hAF, c', hc', rfl⟩, h0⟩
        exact ⟨c', ⟨A, hAF, hc', h0⟩, A, ⟨hAF, hc', h0⟩, rfl⟩
      · rintro ⟨c', _, A, ⟨hAF, hc', h0⟩, rfl⟩
        exact ⟨⟨A, hAF, c', hc', rfl⟩, h0⟩
    rw [heq, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun c' _ => Finset.card_image_of_injective _ ?_
      intro A₁ A₂ h; exact congrArg Prod.fst (Sum.inl.inj h)
    · intro c₁ _ c₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro e h₁ h₂
      rcases Finset.mem_image.mp h₁ with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp h₂ with ⟨_, _, hEq⟩
      exact hne (congrArg Prod.snd (Sum.inl.inj hEq.symm))
  have hU_le_F : U.card ≤ F.card := Finset.card_le_card (Finset.filter_subset _ _)
  have hU_le_S : U.card ≤ S.card := by
    rw [hS_row]
    calc U.card = ∑ _A ∈ U, 1 := by simp
      _ ≤ ∑ A ∈ U, (rowS A).card := Finset.sum_le_sum fun A hA => by
          rcases (Finset.mem_filter.mp hA).2 with ⟨c', hc', h0⟩
          exact Finset.card_pos.mpr ⟨c', Finset.mem_filter.mpr ⟨hc', h0⟩⟩
  have hCol_le_S : Col.card ≤ S.card := by
    rw [hS_col]
    calc Col.card = ∑ _c' ∈ Col, 1 := by simp
      _ ≤ ∑ c' ∈ Col, (colS c').card := Finset.sum_le_sum fun c' hc' => by
          rcases (Finset.mem_filter.mp hc').2 with ⟨A, hAF, hcL, h0⟩
          exact Finset.card_pos.mpr ⟨A, Finset.mem_filter.mpr ⟨hAF, hcL, h0⟩⟩
  let P1 := F \ U
  let P2 := U.filter (fun A => 2 ≤ (rowS A).card)
  let P3 := (U \ P2).filter (fun A => ∃ c' ∈ rowS A, 2 ≤ (colS c').card)
  let P4 := (uncoloredSub K L F c_excl ω).filter
    (fun A => A ∈ U ∧ (rowS A).card = 1 ∧ ∀ c' ∈ rowS A, (colS c').card = 1)
  have hcov : uncoloredSub K L F c_excl ω ⊆ P1 ∪ P2 ∪ P3 ∪ P4 := by
    intro A hA
    have hAF : A ∈ F := (Finset.mem_filter.mp hA).1
    by_cases hAU : A ∈ U
    · have hpos : 1 ≤ (rowS A).card := by
        rcases (Finset.mem_filter.mp hAU).2 with ⟨c', hc', h0⟩
        exact Finset.card_pos.mpr ⟨c', Finset.mem_filter.mpr ⟨hc', h0⟩⟩
      by_cases h2 : 2 ≤ (rowS A).card
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hAU, h2⟩)))
      · have hr1 : (rowS A).card = 1 := by omega
        by_cases h3 : ∃ c' ∈ rowS A, 2 ≤ (colS c').card
        · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
          exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hAU, fun h => h2 (Finset.mem_filter.mp h).2⟩, h3⟩
        · push Not at h3
          refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hA, hAU, hr1, fun c' hc' => ?_⟩)
          have hcp : 1 ≤ (colS c').card := by
            rcases Finset.mem_filter.mp hc' with ⟨hcL, h0⟩
            exact Finset.card_pos.mpr ⟨A, Finset.mem_filter.mpr ⟨hAF, hcL, h0⟩⟩
          have hlt := h3 c' hc'
          omega
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hAF, hAU⟩)))
  have hP1 : P1.card = F.card - U.card := by
    have h1 : P1.card + U.card = F.card :=
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ F : U ⊆ F)
    omega
  have hP2 : P2.card ≤ S.card - U.card := by
    have hsum : ∑ A ∈ U, 1 + P2.card ≤ ∑ A ∈ U, (rowS A).card := by
      have h1 : P2.card = ∑ A ∈ U, if 2 ≤ (rowS A).card then 1 else 0 := by
        dsimp only [P2]; rw [Finset.card_filter]
      rw [h1, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun A hA => ?_
      split_ifs with h2
      · omega
      · rcases (Finset.mem_filter.mp hA).2 with ⟨c', hc', h0⟩
        have hpos : 0 < (rowS A).card := by
          dsimp only [rowS]; exact Finset.card_pos.mpr ⟨c', Finset.mem_filter.mpr ⟨hc', h0⟩⟩
        omega
    rw [Finset.sum_const, smul_eq_mul, mul_one, ← hS_row] at hsum
    omega
  have hP3 : P3.card ≤ 2 * (S.card - Col.card) := by
    let colMulti := (Col.filter (fun c' => 2 ≤ (colS c').card)).biUnion
      (fun c' => (colS c').image (fun A => (A, c')))
    have hP3_sub : P3 ⊆ colMulti.image Prod.fst := by
      intro A hA
      rcases Finset.mem_filter.mp hA with ⟨hAU2, c', hc'r, hc'2⟩
      have hAU : A ∈ U := (Finset.mem_sdiff.mp hAU2).1
      have hAF : A ∈ F := (Finset.mem_filter.mp hAU).1
      rcases Finset.mem_filter.mp hc'r with ⟨hc'L, h0⟩
      refine Finset.mem_image.mpr ⟨(A, c'), ?_, rfl⟩
      refine Finset.mem_biUnion.mpr ⟨c', Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨A, hAF, hc'L, h0⟩⟩, hc'2⟩,
        Finset.mem_image.mpr ⟨A, Finset.mem_filter.mpr ⟨hAF, hc'L, h0⟩, rfl⟩⟩
    have hP3_le_m : P3.card ≤ colMulti.card :=
      (Finset.card_le_card hP3_sub).trans Finset.card_image_le
    have hm_le : colMulti.card ≤ ∑ c' ∈ Col, if 2 ≤ (colS c').card then (colS c').card else 0 := by
      calc colMulti.card
          ≤ ∑ c' ∈ Col.filter (fun c' => 2 ≤ (colS c').card),
              ((colS c').image (fun A => (A, c'))).card := Finset.card_biUnion_le
        _ ≤ ∑ c' ∈ Col.filter (fun c' => 2 ≤ (colS c').card), (colS c').card :=
            Finset.sum_le_sum fun c' _ => Finset.card_image_le
        _ = ∑ c' ∈ Col, if 2 ≤ (colS c').card then (colS c').card else 0 := by
            rw [Finset.sum_filter]
    have hsum_le : (∑ c' ∈ Col, if 2 ≤ (colS c').card then (colS c').card else 0) + 2 * Col.card ≤
        2 * S.card := by
      rw [hS_col, Finset.mul_sum]
      have h2c : 2 * Col.card = ∑ _c' ∈ Col, 2 := by simp [mul_comm]
      rw [h2c, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun c' hc' => ?_
      split_ifs with h2
      · omega
      · rcases (Finset.mem_filter.mp hc').2 with ⟨A, hAF, hcL, h0⟩
        have hpos : 0 < (colS c').card := by
          dsimp only [colS]; exact Finset.card_pos.mpr ⟨A, Finset.mem_filter.mpr ⟨hAF, hcL, h0⟩⟩
        omega
    omega
  have hP4 : P4.card ≤ (hitClean K L F c_excl ω).card := by
    have hP4_sub : P4 ⊆ (hitClean K L F c_excl ω).image Prod.fst := by
      intro A hA
      rcases Finset.mem_filter.mp hA with ⟨hAunc, hAU, hrow1, hcol1⟩
      have hAF : A ∈ F := (Finset.mem_filter.mp hAU).1
      rcases Finset.card_eq_one.mp hrow1 with ⟨c', hrc'⟩
      have hc'mem : c' ∈ rowS A := by rw [hrc']; exact Finset.mem_singleton_self c'
      rcases Finset.mem_filter.mp hc'mem with ⟨hc'L, h0⟩
      have hclean : (A, c') ∈ cleanPairs K L F c_excl ω := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hAF, Finset.mem_univ c'⟩,
          hc'L, h0, ?_, ?_⟩
        · intro c'' hc''L hne h0''
          have hmem'' : c'' ∈ rowS A := Finset.mem_filter.mpr ⟨hc''L, h0''⟩
          rw [hrc', Finset.mem_singleton] at hmem''
          exact hne hmem''
        · intro B hBF hBA hc'B h0B
          have hAcol : A ∈ colS c' := Finset.mem_filter.mpr ⟨hAF, hc'L, h0⟩
          have hBcol : B ∈ colS c' := Finset.mem_filter.mpr ⟨hBF, hc'B, h0B⟩
          have hcard1 := hcol1 c' hc'mem
          exact hBA (Finset.card_le_one.mp hcard1.le B hBcol A hAcol)
      have hnotcol : ¬ isColored K L ω A c' := (Finset.mem_filter.mp hAunc).2 c' hc'L
      have hc'LA : c' ∈ L A.1 := by
        cases c_excl with
        | none => exact hc'L
        | some c => exact Finset.mem_of_mem_erase hc'L
      have hhit : ∃ e ∈ hitCoords K L F c_excl (A, c'), (ω e).val = 0 := by
        by_contra hno
        push Not at hno
        apply hnotcol
        refine ⟨hc'LA, h0, ?_, ?_⟩
        · intro c'' hc''L hne
          by_cases hsub : c'' ∈ listSub L c_excl A
          · exact (Finset.mem_filter.mp hclean).2.2.2.1 c'' hsub hne
          · apply hno (Sum.inl (A, c''))
            exact Finset.mem_union_left _ (Finset.mem_image.mpr
              ⟨c'', Finset.mem_sdiff.mpr ⟨hc''L, hsub⟩, rfl⟩)
        · intro e he
          by_cases heT : e ∈ subTrials K L F c_excl
          · simp only [subTrials, Finset.mem_biUnion, Finset.mem_image] at heT
            rcases heT with ⟨B, hBF, c'', hc''B, rfl⟩
            have hc''_eq : c'' = c' := coordColor_mem_edgeColorBlock he
            subst hc''_eq
            have hBA : B ≠ A := by
              intro hEq
              subst hEq
              simp only [edgeColorBlock, blockCoordNe, Finset.mem_biUnion, Finset.mem_erase] at he
              rcases he with ⟨_, _, hne, _⟩
              exact hne rfl
            exact (Finset.mem_filter.mp hclean).2.2.2.2 B hBF hBA hc''B
          · exact hno e (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨he, heT⟩))
      exact Finset.mem_image.mpr ⟨(A, c'), Finset.mem_filter.mpr ⟨hclean, hhit⟩, rfl⟩
    exact (Finset.card_le_card hP4_sub).trans Finset.card_image_le
  have htot : (uncoloredSub K L F c_excl ω).card ≤ P1.card + P2.card + P3.card + P4.card := by
    calc (uncoloredSub K L F c_excl ω).card
        ≤ (P1 ∪ P2 ∪ P3 ∪ P4).card := Finset.card_le_card hcov
      _ ≤ (P1 ∪ P2 ∪ P3).card + P4.card := Finset.card_union_le _ _
      _ ≤ (P1 ∪ P2).card + P3.card + P4.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ P1.card + P2.card + P3.card + P4.card :=
          Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _
  have htot_nat : (uncoloredSub K L F c_excl ω).card ≤
      (F.card - U.card) + (S.card - U.card) + 2 * (S.card - Col.card) +
        (hitClean K L F c_excl ω).card := by omega
  have h1 : ((F.card - U.card : ℕ) : ℝ) = (F.card : ℝ) - (U.card : ℝ) :=
    Nat.cast_sub hU_le_F
  have h2 : ((S.card - U.card : ℕ) : ℝ) = (S.card : ℝ) - (U.card : ℝ) :=
    Nat.cast_sub hU_le_S
  have h3 : ((S.card - Col.card : ℕ) : ℝ) = (S.card : ℝ) - (Col.card : ℝ) :=
    Nat.cast_sub hCol_le_S
  have htot_real : ((uncoloredSub K L F c_excl ω).card : ℝ) ≤
      ((F.card - U.card : ℕ) : ℝ) + ((S.card - U.card : ℕ) : ℝ) +
      2 * ((S.card - Col.card : ℕ) : ℝ) + ((hitClean K L F c_excl ω).card : ℝ) := by
    exact_mod_cast htot_nat
  linarith [htot_real, h1, h2, h3]

lemma sub_mcdiarmid_exp_le {r : ℕ} (hr : 4 ≤ r) {ε η C_t B_cap : ℝ}
    (hε0 : 0 < ε) (hη0 : 0 < η) (hηε : η ≤ ε) (hC0 : 0 < C_t) (hCB : C_t ≤ B_cap) :
    η ^ 2 / (32 * (r : ℝ) ^ 3 * ε) * C_t ≤
      min ((η * B_cap) ^ 2 / (4 * (ε * B_cap))) (η * B_cap / (2 * 1)) := by
  have hr4 : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr2 : (1 : ℝ) ≤ (r : ℝ) ^ 2 := by nlinarith only [hr4]
  have hr3 : (1 : ℝ) ≤ (r : ℝ) ^ 3 := by nlinarith only [hr4, hr2]
  have hB0 : 0 < B_cap := lt_of_lt_of_le hC0 hCB
  apply le_min
  · have heq : (η * B_cap) ^ 2 / (4 * (ε * B_cap)) = η ^ 2 / (4 * ε) * B_cap := by field_simp
    rw [heq]
    have hden : 4 * ε ≤ 32 * (r : ℝ) ^ 3 * ε := by nlinarith only [hr3, hε0]
    have hrat : η ^ 2 / (32 * (r : ℝ) ^ 3 * ε) ≤ η ^ 2 / (4 * ε) :=
      div_le_div_of_nonneg_left (sq_nonneg η) (by positivity) hden
    calc η ^ 2 / (32 * (r : ℝ) ^ 3 * ε) * C_t
        ≤ η ^ 2 / (4 * ε) * C_t := mul_le_mul_of_nonneg_right hrat hC0.le
      _ ≤ η ^ 2 / (4 * ε) * B_cap := mul_le_mul_of_nonneg_left hCB (by positivity)
  · have hrat : η ^ 2 / (32 * (r : ℝ) ^ 3 * ε) ≤ η / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : 2 * η ≤ 32 * (r : ℝ) ^ 3 * ε := by nlinarith only [hηε, hr3, hε0]
      nlinarith only [h1, hη0]
    calc η ^ 2 / (32 * (r : ℝ) ^ 3 * ε) * C_t
        ≤ (η / 2) * C_t := mul_le_mul_of_nonneg_right hrat hC0.le
      _ ≤ (η / 2) * B_cap := mul_le_mul_of_nonneg_left hCB (by positivity)
      _ = η * B_cap / (2 * 1) := by ring

lemma card_subTrials_le {n m C_int L_int : ℕ} (K : Finset (Finset (Fin n)))
    (L : Finset (Fin n) → Finset (Fin m)) (hL_card : ∀ E ∈ K, (L E).card = L_int)
    (F : Finset ↥K) (c_excl : Option (Fin m)) :
    (subTrials K L (C_int := C_int) F c_excl).card ≤ F.card * L_int := by
  calc (subTrials K L (C_int := C_int) F c_excl).card
      ≤ ∑ A ∈ F, ((listSub L c_excl A).image (fun c' => (Sum.inl (A, c') : LCoord K m C_int))).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ A ∈ F, (listSub L c_excl A).card := Finset.sum_le_sum fun _ _ => Finset.card_image_le
    _ ≤ ∑ _A ∈ F, L_int := Finset.sum_le_sum fun A _ => by
        cases c_excl with
        | none => exact (hL_card A.1 A.2).le
        | some c => exact (Finset.card_erase_le.trans (hL_card A.1 A.2).le)
    _ = F.card * L_int := by simp

lemma card_subTrials_eq_sum_col {n m C_int : ℕ} (K : Finset (Finset (Fin n)))
    (L : Finset (Fin n) → Finset (Fin m)) (F : Finset ↥K) (c_excl : Option (Fin m)) :
    (subTrials K L (C_int := C_int) F c_excl).card =
      ∑ c' : Fin m, (F.filter (fun A => c' ∈ listSub L c_excl A)).card := by
  have heq : subTrials K L (C_int := C_int) F c_excl =
      (Finset.univ : Finset (Fin m)).biUnion
        (fun c' => (F.filter (fun A => c' ∈ listSub L c_excl A)).image (fun A => Sum.inl (A, c'))) := by
    ext e
    simp only [subTrials, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_filter]
    constructor
    · rintro ⟨A, hAF, c', hc', rfl⟩
      exact ⟨c', A, ⟨hAF, hc'⟩, rfl⟩
    · rintro ⟨c', A, ⟨hAF, hc'⟩, rfl⟩
      exact ⟨A, hAF, c', hc', rfl⟩
  rw [heq, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun c' _ => Finset.card_image_of_injective _ ?_
    intro A₁ A₂ h; exact congrArg Prod.fst (Sum.inl.inj h)
  · intro c₁ _ c₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro e h₁ h₂
    rcases Finset.mem_image.mp h₁ with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp h₂ with ⟨_, _, hEq⟩
    exact hne (congrArg Prod.snd (Sum.inl.inj hEq.symm))

lemma subset_mcdiarmid_bounds {n m C_int r Q L_int : ℕ}
    (K : Finset (Finset (Fin n))) (L : Finset (Fin n) → Finset (Fin m))
    (hr : 4 ≤ r) (hQ : 0 < Q)
    (hL_card : ∀ E ∈ K, (L E).card = L_int)
    (hdeg : ∀ x c, (K.filter (fun B => x ∈ B ∧ c ∈ L B)).card ≤ C_int)
    (ε η L_t C_t B_cap : ℝ)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hη0 : 0 < η) (hηε : η ≤ ε)
    (hC0 : 0 < C_t) (hCL : C_t ≤ L_t) (hCB : C_t ≤ B_cap)
    (hC_int_le : (C_int : ℝ) ≤ C_t)
    (hL_int_lo : L_t - 1 ≤ (L_int : ℝ)) (hL_int_hi : (L_int : ℝ) ≤ L_t)
    (hQp_lo : (ε / L_t) * (1 - ε / L_t) ≤ 1 / (Q : ℝ))
    (hQp_hi : 1 / (Q : ℝ) ≤ ε / L_t) (hQ2 : 1 / (Q : ℝ) ≤ 1 / 2)
    (hL_big : 8 / η ≤ L_t)
    (x : Fin n) (F : Finset ↥K) (hFx : ∀ A ∈ F, x ∈ A.1) (hFB : (F.card : ℝ) ≤ B_cap)
    (c_excl : Option (Fin m)) :
    let μS : ℝ := ((subTrials K L (C_int := C_int) F c_excl).card : ℝ) / (Q : ℝ)
    ((Finset.univ.filter (fun ω : LCoord K m C_int → Fin Q =>
      ((rowHit K L F c_excl ω).card : ℝ) <
        (F.card : ℝ) * ε - (ε ^ 2 + 3 / 2 * η) * B_cap)).card : ℝ) ≤
        2 * Real.exp (-(η ^ 2 / (32 * (r : ℝ) ^ 3 * ε)) * C_t) *
          (Fintype.card (LCoord K m C_int → Fin Q) : ℝ) ∧
    ((Finset.univ.filter (fun ω : LCoord K m C_int → Fin Q =>
      μS + η * B_cap < ((selTrials K L F c_excl ω).card : ℝ))).card : ℝ) ≤
        2 * Real.exp (-(η ^ 2 / (32 * (r : ℝ) ^ 3 * ε)) * C_t) *
          (Fintype.card (LCoord K m C_int → Fin Q) : ℝ) ∧
    ((Finset.univ.filter (fun ω : LCoord K m C_int → Fin Q =>
      ((colHit K L F c_excl ω).card : ℝ) < μS - (ε ^ 2 + η) * B_cap)).card : ℝ) ≤
        2 * Real.exp (-(η ^ 2 / (32 * (r : ℝ) ^ 3 * ε)) * C_t) *
          (Fintype.card (LCoord K m C_int → Fin Q) : ℝ) := by
  intro μS
  have hL0 : 0 < L_t := lt_of_lt_of_le hC0 hCL
  have hB0 : 0 < B_cap := lt_of_lt_of_le hC0 hCB
  have hQpos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
  have hp0 : 0 ≤ 1 / (Q : ℝ) := by positivity
  have hp1 : 1 / (Q : ℝ) ≤ 1 := by linarith [hQ2]
  let S := subTrials K L (C_int := C_int) F c_excl
  have hS_card : (S.card : ℝ) ≤ B_cap * L_t := by
    have h1 : (S.card : ℝ) ≤ (F.card : ℝ) * (L_int : ℝ) := by
      exact_mod_cast card_subTrials_le K L hL_card F c_excl
    exact h1.trans (mul_le_mul hFB hL_int_hi (Nat.cast_nonneg _) hB0.le)
  have hV_ge : (∑ _e ∈ S, (1 : ℝ) ^ 2) / (Q : ℝ) ≤ ε * B_cap := by
    simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one]
    calc (S.card : ℝ) / (Q : ℝ) = (S.card : ℝ) * (1 / (Q : ℝ)) := by ring
      _ ≤ (B_cap * L_t) * (ε / L_t) := mul_le_mul hS_card hQp_hi hp0 (by positivity)
      _ = ε * B_cap := by field_simp
  have hexp_le := sub_mcdiarmid_exp_le hr hε0 hη0 hηε hC0 hCB
  have hμS_le : μS ≤ ε * B_cap := by
    calc μS = (S.card : ℝ) * (1 / (Q : ℝ)) := by simp only [μS, S]; ring
      _ ≤ (B_cap * L_t) * (ε / L_t) := mul_le_mul hS_card hQp_hi hp0 (by positivity)
      _ = ε * B_cap := by field_simp
  refine ⟨?_, ?_, ?_⟩
  · 
    let fU : (LCoord K m C_int → Fin Q) → ℝ := fun ω => ((rowHit K L F c_excl ω).card : ℝ)
    have hdepU : ∀ ω₁ ω₂, (∀ e ∈ S, ω₁ e = ω₂ e) → fU ω₁ = fU ω₂ := by
      intro ω₁ ω₂ hEq
      simp only [fU, rowHit]; congr 2
      refine Finset.filter_congr fun A hAF => exists_congr fun c' => and_congr_right fun hc' => ?_
      rw [hEq (Sum.inl (A, c')) (Finset.mem_biUnion.mpr ⟨A, hAF, Finset.mem_image.mpr ⟨c', hc', rfl⟩⟩)]
    have hconstU : ∀ e ∈ S, ∀ ω (a b : Fin Q), a.val ≠ 0 → b.val ≠ 0 →
        fU (Function.update ω e a) = fU (Function.update ω e b) := by
      intro e _ ω a b ha hb
      simp only [fU, rowHit]; congr 2
      refine Finset.filter_congr fun A _ => exists_congr fun c' => and_congr_right fun _ => ?_
      by_cases h : (Sum.inl (A, c') : LCoord K m C_int) = e
      · rw [h]; simp [ha, hb]
      · simp [Function.update_of_ne h]
    have hlipU : ∀ e ∈ S, ∀ ω (a : Fin Q), a.val ≠ 0 →
        |fU (Function.update ω e ⟨0, hQ⟩) - fU (Function.update ω e a)| ≤ 1 := by
      intro e he ω a ha
      simp only [S, subTrials, Finset.mem_biUnion, Finset.mem_image] at he
      rcases he with ⟨A₀, _, c₀, _, rfl⟩
      have hsub₁ : rowHit K L F c_excl (Function.update ω (Sum.inl (A₀, c₀)) a) ⊆
          rowHit K L F c_excl (Function.update ω (Sum.inl (A₀, c₀)) ⟨0, hQ⟩) := by
        intro A hA
        rcases Finset.mem_filter.mp hA with ⟨hAF, c', hc', h0⟩
        refine Finset.mem_filter.mpr ⟨hAF, c', hc', ?_⟩
        by_cases h : (Sum.inl (A, c') : LCoord K m C_int) = Sum.inl (A₀, c₀)
        · rw [h] at h0; simp only [Function.update_self] at h0; exact absurd h0 ha
        · simpa [Function.update_of_ne h] using h0
      have hsub₂ : rowHit K L F c_excl (Function.update ω (Sum.inl (A₀, c₀)) ⟨0, hQ⟩) ⊆
          rowHit K L F c_excl (Function.update ω (Sum.inl (A₀, c₀)) a) ∪ {A₀} := by
        intro A hA
        rcases Finset.mem_filter.mp hA with ⟨hAF, c', hc', h0⟩
        by_cases hA0 : A = A₀
        · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr hA0)
        · apply Finset.mem_union_left
          refine Finset.mem_filter.mpr ⟨hAF, c', hc', ?_⟩
          have hne : (Sum.inl (A, c') : LCoord K m C_int) ≠ Sum.inl (A₀, c₀) :=
            fun h => hA0 (congrArg Prod.fst (Sum.inl.inj h))
          simpa [Function.update_of_ne hne] using h0
      have habs := abs_card_sub_le hsub₁ hsub₂
      rw [abs_sub_comm] at habs
      simpa [fU] using habs
    have hμU_eq : (∑ ω : LCoord K m C_int → Fin Q, fU ω) /
        (Fintype.card (LCoord K m C_int → Fin Q) : ℝ) =
        ∑ A ∈ F, (1 - (1 - 1 / (Q : ℝ)) ^ (listSub L c_excl A).card) := by
      have : Nonempty (Fin Q) := ⟨⟨0, hQ⟩⟩
      have hTot_pos : (0 : ℝ) < (Fintype.card (LCoord K m C_int → Fin Q) : ℝ) :=
        Nat.cast_pos.mpr Fintype.card_pos
      have hcomp : ∀ ω : LCoord K m C_int → Fin Q,
          fU ω = (F.card : ℝ) -
            ((F.filter (fun A => ∀ e ∈ (listSub L c_excl A).image
              (fun c' => (Sum.inl (A, c') : LCoord K m C_int)), (ω e).val ≠ 0)).card : ℝ) := by
        intro ω
        have h1 : (rowHit K L F c_excl ω).card +
            (F.filter (fun A => ¬ ∃ c' ∈ listSub L c_excl A, (ω (Sum.inl (A, c'))).val = 0)).card =
            F.card := Finset.card_filter_add_card_filter_not _
        have h2 : F.filter (fun A => ∀ e ∈ (listSub L c_excl A).image
              (fun c' => (Sum.inl (A, c') : LCoord K m C_int)), (ω e).val ≠ 0) =
            F.filter (fun A => ¬ ∃ c' ∈ listSub L c_excl A, (ω (Sum.inl (A, c'))).val = 0) := by
          ext A
          simp only [Finset.mem_filter, Finset.mem_image, not_exists, not_and]
          refine and_congr_right fun _ => ?_
          constructor
          · intro h c' hc' h0; exact h _ ⟨c', hc', rfl⟩ h0
          · rintro h e ⟨c', hc', rfl⟩ h0; exact h c' hc' h0
        rw [h2]
        have h1' : (fU ω) + ((F.filter (fun A =>
            ¬ ∃ c' ∈ listSub L c_excl A, (ω (Sum.inl (A, c'))).val = 0)).card : ℝ) =
            (F.card : ℝ) := by dsimp only [fU]; exact_mod_cast h1
        linarith
      simp_rw [hcomp]
      rw [Finset.sum_sub_distrib, sub_div]
      have havgU := avg_sum_disjoint_filter (X := LCoord K m C_int) Q hQ F
        (fun A => (listSub L c_excl A).image (fun c' => (Sum.inl (A, c') : LCoord K m C_int)))
      have havgU' : (∑ ω : LCoord K m C_int → Fin Q,
          ((F.filter (fun A => ∀ e ∈ (listSub L c_excl A).image
            (fun c' => (Sum.inl (A, c') : LCoord K m C_int)), (ω e).val ≠ 0)).card : ℝ)) /
          (Fintype.card (LCoord K m C_int → Fin Q) : ℝ) =
          ∑ A ∈ F, (1 - 1 / (Q : ℝ)) ^
            ((listSub L c_excl A).image (fun c' => (Sum.inl (A, c') : LCoord K m C_int))).card := by
        refine (congrArg (· / (Fintype.card (LCoord K m C_int → Fin Q) : ℝ))
          (Finset.sum_congr rfl fun ω _ => ?_)).trans havgU
        exact congrArg (fun s : Finset ↥K => (s.card : ℝ)) (by ext A; simp only [Finset.mem_filter])
      rw [havgU']
      have hc1 : (∑ _ω : LCoord K m C_int → Fin Q, (F.card : ℝ)) /
          (Fintype.card (LCoord K m C_int → Fin Q) : ℝ) = (F.card : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hTot_pos.ne']
      rw [hc1, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 1
      refine Finset.sum_congr rfl fun A _ => ?_
      rw [Finset.card_image_of_injective _ (fun (c₁ c₂ : Fin m)
        (h : (Sum.inl (A, c₁) : LCoord K m C_int) = Sum.inl (A, c₂)) =>
        congrArg Prod.snd (Sum.inl.inj h))]
    have hμU_lo : (F.card : ℝ) * ε - (ε ^ 2 + 1 / 2 * η) * B_cap ≤
        ∑ A ∈ F, (1 - (1 - 1 / (Q : ℝ)) ^ (listSub L c_excl A).card) := by
      have hterm : ∀ A ∈ F, ε - ε ^ 2 - 1 / 2 * η ≤
          1 - (1 - 1 / (Q : ℝ)) ^ (listSub L c_excl A).card := by
        intro A _
        have hpb := (one_sub_pow_bounds hp0 hp1 (listSub L c_excl A).card).1
        have hle_L : ((listSub L c_excl A).card : ℝ) ≤ L_t := by
          have h1 : (listSub L c_excl A).card ≤ L_int := by
            cases c_excl with
            | none => exact (hL_card A.1 A.2).le
            | some c => exact Finset.card_erase_le.trans (hL_card A.1 A.2).le
          exact (Nat.cast_le.mpr h1).trans hL_int_hi
        have hge_L : L_t - 2 ≤ ((listSub L c_excl A).card : ℝ) := by
          have hL_ge2 : (2 : ℝ) ≤ L_t := by
            have h1 : 8 ≤ η * L_t := by
              have := mul_le_mul_of_nonneg_left hL_big hη0.le
              have hc : η * (8 / η) = 8 := by field_simp
              linarith
            nlinarith only [h1, hηε, hε1, hL0, hη0]
          have h1 : L_int - 1 ≤ (listSub L c_excl A).card := by
            cases c_excl with
            | none => dsimp only [listSub]; rw [hL_card A.1 A.2]; omega
            | some c =>
              dsimp only [listSub]
              have := Finset.pred_card_le_card_erase (s := L A.1) (a := c)
              rw [hL_card A.1 A.2] at this; exact this
          have hL_int_pos : 1 ≤ L_int := by
            have : (1 : ℝ) ≤ (L_int : ℝ) := by linarith
            exact_mod_cast this
          have h1' : (L_int : ℝ) - 1 ≤ ((listSub L c_excl A).card : ℝ) := by
            have hsub : ((L_int - 1 : ℕ) : ℝ) = (L_int : ℝ) - 1 := by
              rw [Nat.cast_sub hL_int_pos, Nat.cast_one]
            linarith [Nat.cast_le (α := ℝ).mpr h1, hsub]
          linarith [h1', hL_int_lo]
        have hmp_hi : ((listSub L c_excl A).card : ℝ) * (1 / (Q : ℝ)) ≤ ε := by
          calc ((listSub L c_excl A).card : ℝ) * (1 / (Q : ℝ))
              ≤ L_t * (ε / L_t) := mul_le_mul hle_L hQp_hi hp0 hL0.le
            _ = ε := by field_simp
        have hmp_sq : (((listSub L c_excl A).card : ℝ) * (1 / (Q : ℝ))) ^ 2 ≤ ε ^ 2 :=
          pow_le_pow_left₀ (by positivity) hmp_hi 2
        have hmp_lo : ε - 1 / 2 * η ≤ ((listSub L c_excl A).card : ℝ) * (1 / (Q : ℝ)) := by
          have hL_eta : 8 ≤ η * L_t := by
            have := mul_le_mul_of_nonneg_left hL_big hη0.le
            have hc : η * (8 / η) = 8 := by field_simp
            linarith
          have hL2_nn : 0 ≤ L_t - 2 := by nlinarith only [hL_eta, hηε, hε1, hL0, hη0]
          have h1 : (L_t - 2) * ((ε / L_t) * (1 - ε / L_t)) ≤
              ((listSub L c_excl A).card : ℝ) * (1 / (Q : ℝ)) := by
            have hnn : 0 ≤ (ε / L_t) * (1 - ε / L_t) := by
              have : ε / L_t ≤ 1 := (div_le_one hL0).mpr (by nlinarith only [hL_eta, hηε, hε1, hL0, hη0])
              exact mul_nonneg (by positivity) (by linarith)
            exact mul_le_mul hge_L hQp_lo hnn (Nat.cast_nonneg _)
          have h2 : (L_t - 2) * ((ε / L_t) * (1 - ε / L_t)) =
              ε - (2 * ε + ε ^ 2) / L_t + 2 * ε ^ 2 / L_t ^ 2 := by field_simp; ring
          have h3 : (2 * ε + ε ^ 2) / L_t ≤ 1 / 2 * η := by
            rw [div_le_iff₀ hL0]
            have hnum : 2 * ε + ε ^ 2 ≤ 4 := by nlinarith only [hε0, hε1]
            nlinarith only [hnum, hL_eta]
          have h4 : 0 ≤ 2 * ε ^ 2 / L_t ^ 2 := by positivity
          linarith [h1, h2, h3, h4]
        linarith [hpb, hmp_sq, hmp_lo]
      have hsum : (F.card : ℝ) * (ε - ε ^ 2 - 1 / 2 * η) ≤
          ∑ A ∈ F, (1 - (1 - 1 / (Q : ℝ)) ^ (listSub L c_excl A).card) := by
        calc (F.card : ℝ) * (ε - ε ^ 2 - 1 / 2 * η)
            = ∑ _A ∈ F, (ε - ε ^ 2 - 1 / 2 * η) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ A ∈ F, (1 - (1 - 1 / (Q : ℝ)) ^ (listSub L c_excl A).card) :=
              Finset.sum_le_sum hterm
      have herr : (F.card : ℝ) * (ε ^ 2 + 1 / 2 * η) ≤ B_cap * (ε ^ 2 + 1 / 2 * η) :=
        mul_le_mul_of_nonneg_right hFB (by positivity)
      linarith [hsum, herr]
    have hmc := bernoulli_mcdiarmid_sub Q hQ S (fun _ => 1) fU 1 (ε * B_cap) (η * B_cap)
      one_pos (by positivity) (by positivity)
      (fun _ _ => zero_le_one) (fun _ _ => le_rfl) hV_ge hdepU hconstU hlipU
    have hsub : Finset.univ.filter (fun ω : LCoord K m C_int → Fin Q =>
        fU ω < (F.card : ℝ) * ε - (ε ^ 2 + 3 / 2 * η) * B_cap) ⊆
        Finset.univ.filter (fun ω : LCoord K m C_int → Fin Q =>
          η * B_cap ≤ |fU ω - (∑ ω' : LCoord K m C_int → Fin Q, fU ω') /
            (Fintype.card (LCoord K m C_int → Fin Q) : ℝ)|) := by
      intro ω hω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
      rw [hμU_eq]
      have h1 : η * B_cap ≤ (∑ A ∈ F, (1 - (1 - 1 / (Q : ℝ)) ^ (listSub L c_excl A).card)) - fU ω := by
        linarith [hω, hμU_lo]
      exact h1.trans (by rw [← neg_sub]; exact neg_le_abs _)
    calc ((Finset.univ.filter (fun ω : LCoord K m C_int → Fin Q =>
            fU ω < (F.card : ℝ) * ε - (ε ^ 2 + 3 / 2 * η) * B_cap)).card : ℝ)
        ≤ ((Finset.univ.filter (fun ω : LCoord K m C_int → Fin Q =>
            η * B_cap ≤ |fU ω - (∑ ω' : LCoord K m C_int → Fin Q, fU ω') /
              (Fintype.card (LCoord K m C_int → Fin Q) : ℝ)|)).card : ℝ) :=
          Nat.cast_le.mpr (Finset.card_le_card hsub)
      _ ≤ 2 * Real.exp (-min ((η * B_cap) ^ 2 / (4 * (ε * B_cap))) (η * B_cap / (2 * 1))) *
            (Fintype.card (LCoord K m C_int → Fin Q) : ℝ) := hmc
      _ ≤ 2 * Real.exp (-(η ^ 2 / (32 * (r : ℝ) ^ 3 * ε)) * C_t) *
            (Fintype.card (LCoord K m C_int → Fin Q) : ℝ) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity))
            (Nat.cast_nonneg _)
          rw [Real.exp_le_exp]; linarith [hexp_le]
  · 
    let fS : (LCoord K m C_int → Fin Q) → ℝ := fun ω => ((selTrials K L F c_excl ω).card : ℝ)
    have hdepS : ∀ ω₁ ω₂, (∀ e ∈ S, ω₁ e = ω₂ e) → fS ω₁ = fS ω₂ := by
      intro ω₁ ω₂ hEq
      simp only [fS, selTrials]; congr 2
      exact Finset.filter_congr fun e he => by rw [hEq e he]
    have hconstS : ∀ e ∈ S, ∀ ω (a b : Fin Q), a.val ≠ 0 → b.val ≠ 0 →
        fS (Function.update ω e a) = fS (Function.update ω e b) := by
      intro e _ ω a b ha hb
      simp only [fS, selTrials]; congr 2
      refine Finset.filter_congr fun e' _ => ?_
      by_cases h : e' = e
      · subst h; simp [ha, hb]
      · simp [Function.update_of_ne h]
    have hlipS : ∀ e ∈ S, ∀ ω (a : Fin Q), a.val ≠ 0 →
        |fS (Function.update ω e ⟨0, hQ⟩) - fS (Function.update ω e a)| ≤ 1 := by
      intro e _ ω a ha
      have hsub₁ : selTrials K L F c_excl (Function.update ω e a) ⊆
          selTrials K L F c_excl (Function.update ω e ⟨0, hQ⟩) := by
        intro e' he'
        rcases Finset.mem_filter.mp he' with ⟨he'S, h0⟩
        refine Finset.mem_filter.mpr ⟨he'S, ?_⟩
        by_cases h : e' = e
        · subst h; simp only [Function.update_self] at h0; exact absurd h0 ha
        · simpa [Function.update_of_ne h] using h0
      have hsub₂ : selTrials K L F c_excl (Function.update ω e ⟨0, hQ⟩) ⊆
          selTrials K L F c_excl (Function.update ω e a) ∪ {e} := by
        intro e' he'
        rcases Finset.mem_filter.mp he' with ⟨he'S, h0⟩
        by_cases h : e' = e
        · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr h)
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
            ⟨he'S, by simpa [Function.update_of_ne h] using h0⟩)
      have habs := abs_card_sub_le hsub₁ hsub₂
      rw [abs_sub_comm] at habs
      simpa [fS] using habs
    have hμS_eq : (∑ ω : LCoord K m C_int → Fin Q, fS ω) /
        (Fintype.card (LCoord K m C_int → Fin Q) : ℝ) = μS :=
      avg_sum_card_filter_zero Q hQ S
    have hmc := bernoulli_mcdiarmid_sub Q hQ S (fun _ => 1) fS 1 (ε * B_cap) (η * B_cap)
      one_pos (by positivity) (by positivity)
      (fun _ _ => zero_le_one) (fun _ _ => le_rfl) hV_ge hdepS hconstS hlipS
    have hsub : Finset.univ.filter (fun ω : LCoord K m C_int → Fin Q =>
        μS + η * B_cap < fS ω) ⊆
        Finset.univ.filter (fun ω : LCoord K m C_int → Fin Q =>
          η * B_cap ≤ |fS ω - (∑ ω' : LCoord K m C_int → Fin Q, fS ω') /
            (Fintype.card (LCoord K m C_int → Fin Q) : ℝ)|) := by
      intro ω hω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
      rw [hμS_eq]
      have h1 : η * B_cap ≤ fS ω - μS := by linarith [hω]
      exact h1.trans (le_abs_self _)
    calc ((Finset.univ.filter (fun ω : LCoord K m C_int → Fin Q =>
            μS + η * B_cap < fS ω)).card : ℝ)
        ≤ ((Finset.univ.filter (fun ω : LCoord K m C_int → Fin Q =>
            η * B_cap ≤ |fS ω - (∑ ω' : LCoord K m C_int → Fin Q, fS ω') /
              (Fintype.card (LCoord K m C_int → Fin Q) : ℝ)|)).card : ℝ) :=
          Nat.cast_le.mpr (Finset.card_le_card hsub)
      _ ≤ 2 * Real.exp (-min ((η * B_cap) ^ 2 / (4 * (ε * B_cap))) (η * B_cap / (2 * 1))) *
            (Fintype.card (LCoord K m C_int → Fin Q) : ℝ) := hmc
      _ ≤ 2 * Real.exp (-(η ^ 2 / (32 * (r : ℝ) ^ 3 * ε)) * C_t) *
            (Fintype.card (LCoord K m C_int → Fin Q) : ℝ) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity))
            (Nat.cast_nonneg _)
          rw [Real.exp_le_exp]; linarith [hexp_le]
  · 
    let fC : (LCoord K m C_int → Fin Q) → ℝ := fun ω => ((colHit K L F c_excl ω).card : ℝ)
    have hdepC : ∀ ω₁ ω₂, (∀ e ∈ S, ω₁ e = ω₂ e) → fC ω₁ = fC ω₂ := by
      intro ω₁ ω₂ hEq
      simp only [fC, colHit]; congr 2
      refine Finset.filter_congr fun c' _ => exists_congr fun A =>
        and_congr_right fun hAF => and_congr_right fun hc' => ?_
      rw [hEq (Sum.inl (A, c')) (Finset.mem_biUnion.mpr ⟨A, hAF, Finset.mem_image.mpr ⟨c', hc', rfl⟩⟩)]
    have hconstC : ∀ e ∈ S, ∀ ω (a b : Fin Q), a.val ≠ 0 → b.val ≠ 0 →
        fC (Function.update ω e a) = fC (Function.update ω e b) := by
      intro e _ ω a b ha hb
      simp only [fC, colHit]; congr 2
      refine Finset.filter_congr fun c' _ => exists_congr fun A =>
        and_congr_right fun _ => and_congr_right fun _ => ?_
      by_cases h : (Sum.inl (A, c') : LCoord K m C_int) = e
      · rw [h]; simp [ha, hb]
      · simp [Function.update_of_ne h]
    have hlipC : ∀ e ∈ S, ∀ ω (a : Fin Q), a.val ≠ 0 →
        |fC (Function.update ω e ⟨0, hQ⟩) - fC (Function.update ω e a)| ≤ 1 := by
      intro e he ω a ha
      simp only [S, subTrials, Finset.mem_biUnion, Finset.mem_image] at he
      rcases he with ⟨A₀, _, c₀, _, rfl⟩
      have hsub₁ : colHit K L F c_excl (Function.update ω (Sum.inl (A₀, c₀)) a) ⊆
          colHit K L F c_excl (Function.update ω (Sum.inl (A₀, c₀)) ⟨0, hQ⟩) := by
        intro c' hc'
        rcases Finset.mem_filter.mp hc' with ⟨_, A, hAF, hc'L, h0⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, A, hAF, hc'L, ?_⟩
        by_cases h : (Sum.inl (A, c') : LCoord K m C_int) = Sum.inl (A₀, c₀)
        · rw [h] at h0; simp only [Function.update_self] at h0; exact absurd h0 ha
        · simpa [Function.update_of_ne h] using h0
      have hsub₂ : colHit K L F c_excl (Function.update ω (Sum.inl (A₀, c₀)) ⟨0, hQ⟩) ⊆
          colHit K L F c_excl (Function.update ω (Sum.inl (A₀, c₀)) a) ∪ {c₀} := by
        intro c' hc'
        rcases Finset.mem_filter.mp hc' with ⟨_, A, hAF, hc'L, h0⟩
        by_cases hc0 : c' = c₀
        · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr hc0)
        · apply Finset.mem_union_left
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, A, hAF, hc'L, ?_⟩
          have hne : (Sum.inl (A, c') : LCoord K m C_int) ≠ Sum.inl (A₀, c₀) :=
            fun h => hc0 (congrArg Prod.snd (Sum.inl.inj h))
          simpa [Function.update_of_ne hne] using h0
      have habs := abs_card_sub_le hsub₁ hsub₂
      rw [abs_sub_comm] at habs
      simpa [fC] using habs
    let dF : Fin m → ℕ := fun c' => (F.filter (fun A => c' ∈ listSub L c_excl A)).card
    have hμC_eq : (∑ ω : LCoord K m C_int → Fin Q, fC ω) /
        (Fintype.card (LCoord K m C_int → Fin Q) : ℝ) =
        ∑ c' : Fin m, (1 - (1 - 1 / (Q : ℝ)) ^ dF c') := by
      have : Nonempty (Fin Q) := ⟨⟨0, hQ⟩⟩
      have hTot_pos : (0 : ℝ) < (Fintype.card (LCoord K m C_int → Fin Q) : ℝ) :=
        Nat.cast_pos.mpr Fintype.card_pos
      have hcomp : ∀ ω : LCoord K m C_int → Fin Q,
          fC ω = ((Finset.univ : Finset (Fin m)).card : ℝ) -
            (((Finset.univ : Finset (Fin m)).filter (fun c' =>
              ∀ e ∈ (F.filter (fun A => c' ∈ listSub L c_excl A)).image
                (fun A => (Sum.inl (A, c') : LCoord K m C_int)), (ω e).val ≠ 0)).card : ℝ) := by
        intro ω
        have h1 : (colHit K L F c_excl ω).card +
            ((Finset.univ : Finset (Fin m)).filter (fun c' =>
              ¬ ∃ A ∈ F, c' ∈ listSub L c_excl A ∧ (ω (Sum.inl (A, c'))).val = 0)).card =
            (Finset.univ : Finset (Fin m)).card := Finset.card_filter_add_card_filter_not _
        have h2 : (Finset.univ : Finset (Fin m)).filter (fun c' =>
              ∀ e ∈ (F.filter (fun A => c' ∈ listSub L c_excl A)).image
                (fun A => (Sum.inl (A, c') : LCoord K m C_int)), (ω e).val ≠ 0) =
            (Finset.univ : Finset (Fin m)).filter (fun c' =>
              ¬ ∃ A ∈ F, c' ∈ listSub L c_excl A ∧ (ω (Sum.inl (A, c'))).val = 0) := by
          ext c'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, not_exists,
            not_and]
          constructor
          · intro h A hAF hc'L h0
            exact h _ ⟨A, ⟨hAF, hc'L⟩, rfl⟩ h0
          · rintro h e ⟨A, ⟨hAF, hc'L⟩, rfl⟩ h0
            exact h A hAF hc'L h0
        rw [h2]
        have h1' : (fC ω) + (((Finset.univ : Finset (Fin m)).filter (fun c' =>
            ¬ ∃ A ∈ F, c' ∈ listSub L c_excl A ∧ (ω (Sum.inl (A, c'))).val = 0)).card : ℝ) =
            ((Finset.univ : Finset (Fin m)).card : ℝ) := by dsimp only [fC]; exact_mod_cast h1
        linarith
      simp_rw [hcomp]
      rw [Finset.sum_sub_distrib, sub_div]
      have havgC := avg_sum_disjoint_filter (X := LCoord K m C_int) Q hQ (Finset.univ : Finset (Fin m))
        (fun c' => (F.filter (fun A => c' ∈ listSub L c_excl A)).image
          (fun A => (Sum.inl (A, c') : LCoord K m C_int)))
      have havgC' : (∑ ω : LCoord K m C_int → Fin Q,
          (((Finset.univ : Finset (Fin m)).filter (fun c' =>
            ∀ e ∈ (F.filter (fun A => c' ∈ listSub L c_excl A)).image
              (fun A => (Sum.inl (A, c') : LCoord K m C_int)), (ω e).val ≠ 0)).card : ℝ)) /
          (Fintype.card (LCoord K m C_int → Fin Q) : ℝ) =
          ∑ c' : Fin m, (1 - 1 / (Q : ℝ)) ^
            ((F.filter (fun A => c' ∈ listSub L c_excl A)).image
              (fun A => (Sum.inl (A, c') : LCoord K m C_int))).card := by
        refine (congrArg (· / (Fintype.card (LCoord K m C_int → Fin Q) : ℝ))
          (Finset.sum_congr rfl fun ω _ => ?_)).trans havgC
        exact congrArg (fun s : Finset (Fin m) => (s.card : ℝ))
          (by ext c'; simp only [Finset.mem_filter])
      rw [havgC']
      have hc1 : (∑ _ω : LCoord K m C_int → Fin Q, ((Finset.univ : Finset (Fin m)).card : ℝ)) /
          (Fintype.card (LCoord K m C_int → Fin Q) : ℝ) = ((Finset.univ : Finset (Fin m)).card : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hTot_pos.ne']
      rw [hc1, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 1
      refine Finset.sum_congr rfl fun c' _ => ?_
      rw [Finset.card_image_of_injective _ (fun (A₁ A₂ : ↥K)
        (h : (Sum.inl (A₁, c') : LCoord K m C_int) = Sum.inl (A₂, c')) =>
        congrArg Prod.fst (Sum.inl.inj h))]
    have hμC_lo : μS - ε ^ 2 * B_cap ≤ ∑ c' : Fin m, (1 - (1 - 1 / (Q : ℝ)) ^ dF c') := by
      have hdF_le : ∀ c' : Fin m, (dF c' : ℝ) ≤ C_t := fun c' => by
        have h1 : dF c' ≤ (incVC K L x c').card := by
          apply Finset.card_le_card
          intro A hA
          rcases Finset.mem_filter.mp hA with ⟨hAF, hc'L⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hFx A hAF, ?_⟩
          cases c_excl with
          | none => exact hc'L
          | some c => exact Finset.mem_of_mem_erase hc'L
        have h2 : dF c' ≤ C_int := h1.trans ((card_incVC K L x c').le.trans (hdeg x c'))
        exact (Nat.cast_le.mpr h2).trans hC_int_le
      have hsum_dF : (∑ c' : Fin m, (dF c' : ℝ)) / (Q : ℝ) = μS := by
        have h1 : (S.card : ℝ) = ∑ c' : Fin m, (dF c' : ℝ) := by
          exact_mod_cast card_subTrials_eq_sum_col K L F c_excl
        simp only [μS, S, h1]
      have hterm : ∀ c' : Fin m,
          (dF c' : ℝ) * (1 / (Q : ℝ)) - ε * ((dF c' : ℝ) * (1 / (Q : ℝ))) ≤
          1 - (1 - 1 / (Q : ℝ)) ^ dF c' := fun c' => by
        have hpb := (one_sub_pow_bounds hp0 hp1 (dF c')).1
        have hdp_le : (dF c' : ℝ) * (1 / (Q : ℝ)) ≤ ε := by
          calc (dF c' : ℝ) * (1 / (Q : ℝ)) ≤ C_t * (ε / L_t) :=
                mul_le_mul (hdF_le c') hQp_hi hp0 hC0.le
            _ = (C_t / L_t) * ε := by ring
            _ ≤ 1 * ε := mul_le_mul_of_nonneg_right ((div_le_one hL0).mpr hCL) hε0.le
            _ = ε := one_mul ε
        have hsq : ((dF c' : ℝ) * (1 / (Q : ℝ))) ^ 2 ≤ ε * ((dF c' : ℝ) * (1 / (Q : ℝ))) := by
          rw [sq]; exact mul_le_mul_of_nonneg_right hdp_le (by positivity)
        linarith [hpb, hsq]
      have hsum_lo : ∑ c' : Fin m, ((dF c' : ℝ) * (1 / (Q : ℝ)) -
          ε * ((dF c' : ℝ) * (1 / (Q : ℝ)))) ≤
          ∑ c' : Fin m, (1 - (1 - 1 / (Q : ℝ)) ^ dF c') :=
        Finset.sum_le_sum fun c' _ => hterm c'
      have hsum_eval : ∑ c' : Fin m, ((dF c' : ℝ) * (1 / (Q : ℝ)) -
          ε * ((dF c' : ℝ) * (1 / (Q : ℝ)))) = (1 - ε) * μS := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← div_eq_mul_one_div,
          hsum_dF]
        ring
      have hprod : ε * μS ≤ ε ^ 2 * B_cap := by
        calc ε * μS ≤ ε * (ε * B_cap) := mul_le_mul_of_nonneg_left hμS_le hε0.le
          _ = ε ^ 2 * B_cap := by ring
      linarith [hsum_lo, hsum_eval, hprod]
    have hmc := bernoulli_mcdiarmid_sub Q hQ S (fun _ => 1) fC 1 (ε * B_cap) (η * B_cap)
      one_pos (by positivity) (by positivity)
      (fun _ _ => zero_le_one) (fun _ _ => le_rfl) hV_ge hdepC hconstC hlipC
    have hsub : Finset.univ.filter (fun ω : LCoord K m C_int → Fin Q =>
        fC ω < μS - (ε ^ 2 + η) * B_cap) ⊆
        Finset.univ.filter (fun ω : LCoord K m C_int → Fin Q =>
          η * B_cap ≤ |fC ω - (∑ ω' : LCoord K m C_int → Fin Q, fC ω') /
            (Fintype.card (LCoord K m C_int → Fin Q) : ℝ)|) := by
      intro ω hω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
      rw [hμC_eq]
      have h1 : η * B_cap ≤ (∑ c' : Fin m, (1 - (1 - 1 / (Q : ℝ)) ^ dF c')) - fC ω := by
        linarith [hω, hμC_lo]
      exact h1.trans (by rw [← neg_sub]; exact neg_le_abs _)
    calc ((Finset.univ.filter (fun ω : LCoord K m C_int → Fin Q =>
            fC ω < μS - (ε ^ 2 + η) * B_cap)).card : ℝ)
        ≤ ((Finset.univ.filter (fun ω : LCoord K m C_int → Fin Q =>
            η * B_cap ≤ |fC ω - (∑ ω' : LCoord K m C_int → Fin Q, fC ω') /
              (Fintype.card (LCoord K m C_int → Fin Q) : ℝ)|)).card : ℝ) :=
          Nat.cast_le.mpr (Finset.card_le_card hsub)
      _ ≤ 2 * Real.exp (-min ((η * B_cap) ^ 2 / (4 * (ε * B_cap))) (η * B_cap / (2 * 1))) *
            (Fintype.card (LCoord K m C_int → Fin Q) : ℝ) := hmc
      _ ≤ 2 * Real.exp (-(η ^ 2 / (32 * (r : ℝ) ^ 3 * ε)) * C_t) *
            (Fintype.card (LCoord K m C_int → Fin Q) : ℝ) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity))
            (Nat.cast_nonneg _)
          rw [Real.exp_le_exp]; linarith [hexp_le]

lemma hitClean_bad_bound {n m C_int r Q : ℕ}
    (K : Finset (Finset (Fin n))) (L : Finset (Fin n) → Finset (Fin m))
    (hr : 4 ≤ r) (hQ : 0 < Q)
    (hunif : ∀ E ∈ K, E.card = r)
    (hlin : ∀ E ∈ K, ∀ F ∈ K, E ≠ F → (E ∩ F).card ≤ 1)
    (hdeg : ∀ x c, (K.filter (fun B => x ∈ B ∧ c ∈ L B)).card ≤ C_int)
    (ε η L_t C_t B_cap : ℝ)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hη0 : 0 < η) (hηε2 : η ≤ ε ^ 2)
    (hC0 : 0 < C_t) (hCL : C_t ≤ L_t) (hCB : C_t ≤ B_cap)
    (hC_int_le : (C_int : ℝ) ≤ C_t) (hC_int_pos : 1 ≤ C_int)
    (hQp_hi : 1 / (Q : ℝ) ≤ ε / L_t)
    (F : Finset ↥K) (c_excl : Option (Fin m)) :
    ((Finset.univ.filter (fun ω : LCoord K m C_int → Fin Q =>
      ((cleanPairs K L F c_excl ω).card : ℝ) ≤ 2 * ε * B_cap ∧
      4 * (r : ℝ) * ε ^ 2 * B_cap ≤ ((hitClean K L F c_excl ω).card : ℝ))).card : ℝ) ≤
      Real.exp (-(η ^ 2 / (32 * (r : ℝ) ^ 3 * ε)) * C_t) *
        (Fintype.card (LCoord K m C_int → Fin Q) : ℝ) := by
  have hL0 : 0 < L_t := lt_of_lt_of_le hC0 hCL
  have hB0 : 0 < B_cap := lt_of_lt_of_le hC0 hCB
  have hr4 : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  let S := subTrials K L (C_int := C_int) F c_excl
  let isClean : Finset (↥K × Fin m) → Prop := fun C₀ =>
    (∀ p ∈ C₀, p.1 ∈ F ∧ p.2 ∈ listSub L c_excl p.1) ∧
    (∀ p₁ ∈ C₀, ∀ p₂ ∈ C₀, p₁ ≠ p₂ → p₁.1 ≠ p₂.1 ∧ p₁.2 ≠ p₂.2)
  have hclean_ok : ∀ ω : LCoord K m C_int → Fin Q, isClean (cleanPairs K L F c_excl ω) := by
    intro ω
    constructor
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hprod, hLsub, _⟩
      exact ⟨(Finset.mem_product.mp hprod).1, hLsub⟩
    · intro p₁ hp₁ p₂ hp₂ hne
      rcases Finset.mem_filter.mp hp₁ with ⟨hpr₁, hL₁, h0₁, hrow₁, hcol₁⟩
      rcases Finset.mem_filter.mp hp₂ with ⟨hpr₂, hL₂, h0₂, _, _⟩
      have hF₂ : p₂.1 ∈ F := (Finset.mem_product.mp hpr₂).1
      constructor
      · intro hA
        have hc_ne : p₂.2 ≠ p₁.2 := fun hc => hne (Prod.ext hA hc.symm)
        have hL₂' : p₂.2 ∈ listSub L c_excl p₁.1 := hA ▸ hL₂
        have h0₂' : (ω (Sum.inl (p₁.1, p₂.2))).val = 0 := hA ▸ h0₂
        exact hrow₁ p₂.2 hL₂' hc_ne h0₂'
      · intro hc
        have hA_ne : p₂.1 ≠ p₁.1 := fun hA => hne (Prod.ext hA.symm hc)
        have hL₂' : p₁.2 ∈ listSub L c_excl p₂.1 := hc ▸ hL₂
        have h0₂' : (ω (Sum.inl (p₂.1, p₁.2))).val = 0 := hc ▸ h0₂
        exact hcol₁ p₂.1 hF₂ hA_ne hL₂' h0₂'
  let P : Finset (↥K × Fin m) → (LCoord K m C_int → Fin Q) → Prop := fun C₀ ω =>
    isClean C₀ ∧ (C₀.card : ℝ) ≤ 2 * ε * B_cap ∧
    4 * (r : ℝ) * ε ^ 2 * B_cap ≤
      ((C₀.filter (fun p => ∃ e ∈ hitCoords K L F c_excl p, (ω e).val = 0)).card : ℝ)
  have hsub_ev : Finset.univ.filter (fun ω : LCoord K m C_int → Fin Q =>
      ((cleanPairs K L F c_excl ω).card : ℝ) ≤ 2 * ε * B_cap ∧
      4 * (r : ℝ) * ε ^ 2 * B_cap ≤ ((hitClean K L F c_excl ω).card : ℝ)) ⊆
      Finset.univ.filter (fun ω : LCoord K m C_int → Fin Q =>
        P (cleanPairs K L F c_excl ω) ω) := by
    intro ω hω
    rcases (Finset.mem_filter.mp hω).2 with ⟨h1, h2⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hclean_ok ω, h1, h2⟩
  refine (Nat.cast_le.mpr (Finset.card_le_card hsub_ev)).trans ?_
  refine (le_of_eq (congrArg (fun s : Finset _ => (s.card : ℝ))
    (by ext ω; simp only [Finset.mem_filter, Finset.mem_univ, true_and]))).trans
    (card_filter_cond_split hQ S (cleanPairs K L F c_excl) ?_ P ?_
      (Real.exp (-(η ^ 2 / (32 * (r : ℝ) ^ 3 * ε)) * C_t)) ?_)
  · intro ω₁ ω₂ hEq
    refine Finset.filter_congr fun p hp => ?_
    have hF1 : p.1 ∈ F := (Finset.mem_product.mp hp).1
    refine and_congr_right fun hL1 => ?_
    have hmem1 : (Sum.inl p : LCoord K m C_int) ∈ S :=
      Finset.mem_biUnion.mpr ⟨p.1, hF1, Finset.mem_image.mpr ⟨p.2, hL1, rfl⟩⟩
    rw [hEq _ hmem1]
    refine and_congr_right fun _ => and_congr ?_ ?_
    · refine forall₂_congr fun c'' hc'' => imp_congr_right fun _ => ?_
      have hm : (Sum.inl (p.1, c'') : LCoord K m C_int) ∈ S :=
        Finset.mem_biUnion.mpr ⟨p.1, hF1, Finset.mem_image.mpr ⟨c'', hc'', rfl⟩⟩
      rw [hEq _ hm]
    · refine forall₂_congr fun B hBF => imp_congr_right fun _ => imp_congr_right fun hcB => ?_
      have hm : (Sum.inl (B, p.2) : LCoord K m C_int) ∈ S :=
        Finset.mem_biUnion.mpr ⟨B, hBF, Finset.mem_image.mpr ⟨p.2, hcB, rfl⟩⟩
      rw [hEq _ hm]
  · intro C₀ ω₁ ω₂ hEq
    have hdisj : ∀ p ∈ C₀, ∀ e ∈ hitCoords K L F c_excl p, e ∉ S := by
      intro p _ e he heS
      rcases Finset.mem_union.mp he with he1 | he2
      · rcases Finset.mem_image.mp he1 with ⟨c'', hc''s, rfl⟩
        simp only [S, subTrials, Finset.mem_biUnion, Finset.mem_image] at heS
        rcases heS with ⟨B, _, c₃, hc₃, hInj⟩
        have hBp : B = p.1 := congrArg Prod.fst (Sum.inl.inj hInj)
        have hcp : c₃ = c'' := congrArg Prod.snd (Sum.inl.inj hInj)
        subst hBp; subst hcp
        exact (Finset.mem_sdiff.mp hc''s).2 hc₃
      · exact (Finset.mem_sdiff.mp he2).2 heS
    have hfilt : C₀.filter (fun p => ∃ e ∈ hitCoords K L F c_excl p, (ω₁ e).val = 0) =
        C₀.filter (fun p => ∃ e ∈ hitCoords K L F c_excl p, (ω₂ e).val = 0) := by
      refine Finset.filter_congr fun p hp => exists_congr fun e => and_congr_right fun he => ?_
      rw [hEq e (hdisj p hp e he)]
    simp only [P, hfilt]
  · intro C₀
    by_cases hcond : isClean C₀ ∧ (C₀.card : ℝ) ≤ 2 * ε * B_cap
    · rcases hcond with ⟨hC_clean, hC_card⟩
      let Out : Finset (LCoord K m C_int) := C₀.biUnion (hitCoords K L F c_excl)
      have hpair_disj : ∀ p₁ ∈ C₀, ∀ p₂ ∈ C₀, p₁ ≠ p₂ →
          Disjoint (hitCoords K L (C_int := C_int) F c_excl p₁) (hitCoords K L F c_excl p₂) := by
        intro p₁ hp₁ p₂ hp₂ hne
        have hne12 := hC_clean.2 p₁ hp₁ p₂ hp₂ hne
        have hL₁ := (hC_clean.1 p₁ hp₁).2
        have hL₂ := (hC_clean.1 p₂ hp₂).2
        rw [Finset.disjoint_left]
        intro e he₁ he₂
        rcases Finset.mem_union.mp he₁ with ha₁ | hb₁
        · rcases Finset.mem_image.mp ha₁ with ⟨c₁, hc₁, rfl⟩
          rcases Finset.mem_union.mp he₂ with ha₂ | hb₂
          · rcases Finset.mem_image.mp ha₂ with ⟨c₂, _, hEq⟩
            exact hne12.1 (congrArg Prod.fst (Sum.inl.inj hEq)).symm
          · have hcol : c₁ = p₂.2 := coordColor_mem_edgeColorBlock (Finset.mem_sdiff.mp hb₂).1
            cases c_excl with
            | none => exact (Finset.mem_sdiff.mp hc₁).2 (Finset.mem_sdiff.mp hc₁).1
            | some c =>
              have hc₁_eq : c₁ = c := by
                have h1 := (Finset.mem_sdiff.mp hc₁).1
                have h2 := (Finset.mem_sdiff.mp hc₁).2
                simp only [listSub, Finset.mem_erase, not_and] at h2
                by_contra hnc; exact h2 hnc h1
              have hne_c : p₂.2 ≠ c := (Finset.mem_erase.mp hL₂).1
              exact hne_c (hcol.symm.trans hc₁_eq)
        · rcases Finset.mem_union.mp he₂ with ha₂ | hb₂
          · rcases Finset.mem_image.mp ha₂ with ⟨c₂, hc₂, rfl⟩
            have hcol : c₂ = p₁.2 := coordColor_mem_edgeColorBlock (Finset.mem_sdiff.mp hb₁).1
            cases c_excl with
            | none => exact (Finset.mem_sdiff.mp hc₂).2 (Finset.mem_sdiff.mp hc₂).1
            | some c =>
              have hc₂_eq : c₂ = c := by
                have h1 := (Finset.mem_sdiff.mp hc₂).1
                have h2 := (Finset.mem_sdiff.mp hc₂).2
                simp only [listSub, Finset.mem_erase, not_and] at h2
                by_contra hnc; exact h2 hnc h1
              have hne_c : p₁.2 ≠ c := (Finset.mem_erase.mp hL₁).1
              exact hne_c (hcol.symm.trans hc₂_eq)
          · have hcol₁ : coordColor e = p₁.2 :=
              coordColor_mem_edgeColorBlock (Finset.mem_sdiff.mp hb₁).1
            have hcol₂ : coordColor e = p₂.2 :=
              coordColor_mem_edgeColorBlock (Finset.mem_sdiff.mp hb₂).1
            exact hne12.2 (hcol₁.symm.trans hcol₂)
      have hcard_le : ∀ ω : LCoord K m C_int → Fin Q,
          ((C₀.filter (fun p => ∃ e ∈ hitCoords K L F c_excl p, (ω e).val = 0)).card : ℝ) ≤
            ∑ e ∈ Out, if (ω e).val = 0 then (1 : ℝ) else 0 := by
        intro ω
        have hnat : (C₀.filter (fun p => ∃ e ∈ hitCoords K L F c_excl p, (ω e).val = 0)).card ≤
            (Out.filter (fun e => (ω e).val = 0)).card := by
          let H := C₀.filter (fun p => ∃ e ∈ hitCoords K L F c_excl p, (ω e).val = 0)
          have hpick : ∀ p ∈ H, ∃ e ∈ Out.filter (fun e => (ω e).val = 0),
              e ∈ hitCoords K L F c_excl p := fun p hp => by
            rcases (Finset.mem_filter.mp hp).2 with ⟨e, he, h0⟩
            exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr
              ⟨p, (Finset.mem_filter.mp hp).1, he⟩, h0⟩, he⟩
          let g : ↥K × Fin m → LCoord K m C_int := fun p =>
            if h : p ∈ H then Classical.choose (hpick p h) else Sum.inl p
          have hcard_eq : H.card = (H.image g).card := by
            symm
            refine Finset.card_image_of_injOn fun p₁ hp₁ p₂ hp₂ hEq => ?_
            have hp₁' : p₁ ∈ H := Finset.mem_coe.mp hp₁
            have hp₂' : p₂ ∈ H := Finset.mem_coe.mp hp₂
            have h1 := Classical.choose_spec (hpick p₁ hp₁')
            have h2 := Classical.choose_spec (hpick p₂ hp₂')
            simp only [g, dif_pos hp₁', dif_pos hp₂'] at hEq
            by_contra hne
            have hdisj := hpair_disj p₁ (Finset.mem_filter.mp hp₁').1
              p₂ (Finset.mem_filter.mp hp₂').1 hne
            exact Finset.disjoint_left.mp hdisj h1.2 (hEq ▸ h2.2)
          rw [hcard_eq]
          apply Finset.card_le_card
          intro e he
          rcases Finset.mem_image.mp he with ⟨p, hp, rfl⟩
          simp only [g, dif_pos hp]
          exact (Classical.choose_spec (hpick p hp)).1
        have hreal : ((Out.filter (fun e => (ω e).val = 0)).card : ℝ) =
            ∑ e ∈ Out, if (ω e).val = 0 then (1 : ℝ) else 0 := by
          rw [Finset.card_filter]; simp
        rw [← hreal]; exact_mod_cast hnat
      have hOut_card : (Out.card : ℝ) ≤ (C₀.card : ℝ) * ((r : ℝ) * C_t) := by
        have h1 : Out.card ≤ ∑ p ∈ C₀, (hitCoords K L F c_excl p).card := Finset.card_biUnion_le
        have h2 : ∀ p ∈ C₀, (hitCoords K L F c_excl p).card ≤ r * C_int := fun p hp => by
          have hp2L : p.2 ∈ L p.1.1 := by
            have hLsub := (hC_clean.1 p hp).2
            cases c_excl with
            | none => exact hLsub
            | some c => exact Finset.mem_of_mem_erase hLsub
          have hpart1 : ((L p.1.1 \ listSub L c_excl p.1).image
              (fun c'' => (Sum.inl (p.1, c'') : LCoord K m C_int))).card ≤ 1 := by
            refine Finset.card_image_le.trans ?_
            cases c_excl with
            | none => simp [listSub]
            | some c =>
              have hsub : L p.1.1 \ (L p.1.1).erase c ⊆ {c} := by
                intro c'' hc''
                rcases Finset.mem_sdiff.mp hc'' with ⟨h1, h2⟩
                simp only [Finset.mem_erase, not_and] at h2
                exact Finset.mem_singleton.mpr (by by_contra hne; exact h2 hne h1)
              exact (Finset.card_le_card hsub).trans (by simp)
          have hpart2 : (edgeColorBlock K L (C_int := C_int) p.1 p.2 \ S).card ≤ r * (C_int - 1) := by
            exact (Finset.card_le_card Finset.sdiff_subset).trans
              (card_edgeColorBlock K L hunif hlin hdeg p.1 hp2L).le
          have hun := Finset.card_union_le
            ((L p.1.1 \ listSub L c_excl p.1).image (fun c'' => (Sum.inl (p.1, c'') : LCoord K m C_int)))
            (edgeColorBlock K L p.1 p.2 \ S)
          have hrc : 1 + r * (C_int - 1) ≤ r * C_int := by
            have h1' : r * (C_int - 1) + r = r * C_int := by
              rw [← Nat.mul_add_one, Nat.sub_add_cancel hC_int_pos]
            omega
          exact hun.trans ((Nat.add_le_add hpart1 hpart2).trans hrc)
        have h3 : Out.card ≤ C₀.card * (r * C_int) :=
          h1.trans ((Finset.sum_le_sum h2).trans (by simp))
        have h3' : (Out.card : ℝ) ≤ (C₀.card : ℝ) * ((r : ℝ) * (C_int : ℝ)) := by exact_mod_cast h3
        exact h3'.trans (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hC_int_le (by positivity)) (Nat.cast_nonneg _))
      let μ₀ : ℝ := 2 * (r : ℝ) * ε ^ 2 * B_cap
      have hmean : (∑ _e ∈ Out, (1 : ℝ)) / (Q : ℝ) ≤ μ₀ := by
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
        calc (Out.card : ℝ) / (Q : ℝ) = (Out.card : ℝ) * (1 / (Q : ℝ)) := by ring
          _ ≤ ((C₀.card : ℝ) * ((r : ℝ) * C_t)) * (ε / L_t) :=
              mul_le_mul hOut_card hQp_hi (by positivity) (by positivity)
          _ ≤ ((2 * ε * B_cap) * ((r : ℝ) * C_t)) * (ε / L_t) := by
              refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_card (by positivity))
                (by positivity)
          _ = (C_t / L_t) * μ₀ := by simp only [μ₀]; field_simp
          _ ≤ 1 * μ₀ := mul_le_mul_of_nonneg_right ((div_le_one hL0).mpr hCL) (by positivity)
          _ = μ₀ := one_mul μ₀
      have hch := weighted_chernoff_sub Q hQ Out (fun _ => 1) 1 μ₀ one_pos (by positivity)
        (fun _ _ => zero_le_one) (fun _ _ => le_rfl) hmean
      have hsub_ch : Finset.univ.filter (fun ω : LCoord K m C_int → Fin Q => P C₀ ω) ⊆
          Finset.univ.filter (fun ω : LCoord K m C_int → Fin Q =>
            2 * μ₀ ≤ ∑ e ∈ Out, if (ω e).val = 0 then (1 : ℝ) else 0) := by
        intro ω hω
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, P] at hω ⊢
        have h2μ : 2 * μ₀ = 4 * (r : ℝ) * ε ^ 2 * B_cap := by simp only [μ₀]; ring
        rw [h2μ]
        exact hω.2.2.trans (hcard_le ω)
      have hexp_cmp : η ^ 2 / (32 * (r : ℝ) ^ 3 * ε) * C_t ≤ (1 / (3 * 1)) * μ₀ := by
        have hr2 : (1 : ℝ) ≤ (r : ℝ) ^ 2 := by nlinarith only [hr4]
        have hr3 : (1 : ℝ) ≤ (r : ℝ) ^ 3 := by nlinarith only [hr4, hr2]
        have hη_sq : η ^ 2 ≤ ε ^ 4 := by
          have := mul_le_mul hηε2 hηε2 hη0.le (sq_nonneg ε)
          linarith [show ε ^ 2 * ε ^ 2 = ε ^ 4 by ring]
        have hrat : η ^ 2 / (32 * (r : ℝ) ^ 3 * ε) ≤ 2 / 3 * (r : ℝ) * ε ^ 2 := by
          rw [div_le_iff₀ (by positivity)]
          have h1 : ε ^ 4 ≤ ε ^ 3 := by
            have h2 : ε ^ 3 * ε ≤ ε ^ 3 * 1 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
            linarith [show ε ^ 3 * ε = ε ^ 4 by ring]
          have h2 : 1 ≤ 2 / 3 * (r : ℝ) * (32 * (r : ℝ) ^ 3) := by nlinarith only [hr4, hr3]
          have h3 : ε ^ 3 ≤ (2 / 3 * (r : ℝ) * (32 * (r : ℝ) ^ 3)) * ε ^ 3 := by
            nlinarith only [h2, pow_pos hε0 3]
          linarith [hη_sq, h1, h3, show 2 / 3 * (r : ℝ) * ε ^ 2 * (32 * (r : ℝ) ^ 3 * ε) =
            2 / 3 * (r : ℝ) * (32 * (r : ℝ) ^ 3) * ε ^ 3 by ring]
        calc η ^ 2 / (32 * (r : ℝ) ^ 3 * ε) * C_t
            ≤ (2 / 3 * (r : ℝ) * ε ^ 2) * C_t := mul_le_mul_of_nonneg_right hrat hC0.le
          _ ≤ (2 / 3 * (r : ℝ) * ε ^ 2) * B_cap := mul_le_mul_of_nonneg_left hCB (by positivity)
          _ = (1 / (3 * 1)) * μ₀ := by simp only [μ₀]; ring
      calc ((Finset.univ.filter (fun ω : LCoord K m C_int → Fin Q => P C₀ ω)).card : ℝ)
          ≤ ((Finset.univ.filter (fun ω : LCoord K m C_int → Fin Q =>
              2 * μ₀ ≤ ∑ e ∈ Out, if (ω e).val = 0 then (1 : ℝ) else 0)).card : ℝ) :=
            Nat.cast_le.mpr (Finset.card_le_card hsub_ch)
        _ ≤ Real.exp (-(1 / (3 * 1)) * μ₀) * (Fintype.card (LCoord K m C_int → Fin Q) : ℝ) := hch
        _ ≤ Real.exp (-(η ^ 2 / (32 * (r : ℝ) ^ 3 * ε)) * C_t) *
              (Fintype.card (LCoord K m C_int → Fin Q) : ℝ) := by
            refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
            rw [Real.exp_le_exp]; linarith [hexp_cmp]
    · have hemp : Finset.univ.filter (fun ω : LCoord K m C_int → Fin Q => P C₀ ω) = ∅ := by
        ext ω
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, P]
        intro h; exact hcond ⟨h.1, h.2.1⟩
      rw [hemp, Finset.card_empty, Nat.cast_zero]
      positivity

lemma subset_colored_bad_bound {n m C_int r Q L_int : ℕ}
    (K : Finset (Finset (Fin n))) (L : Finset (Fin n) → Finset (Fin m))
    (hr : 4 ≤ r) (hQ : 0 < Q)
    (hunif : ∀ E ∈ K, E.card = r)
    (hlin : ∀ E ∈ K, ∀ F ∈ K, E ≠ F → (E ∩ F).card ≤ 1)
    (hL_card : ∀ E ∈ K, (L E).card = L_int)
    (hdeg : ∀ x c, (K.filter (fun B => x ∈ B ∧ c ∈ L B)).card ≤ C_int)
    (ε η L_t C_t B_cap : ℝ)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hη0 : 0 < η) (hηε : η ≤ ε) (hηε2 : η ≤ ε ^ 2)
    (hC0 : 0 < C_t) (hCL : C_t ≤ L_t) (hCB : C_t ≤ B_cap)
    (hC_int_le : (C_int : ℝ) ≤ C_t) (hC_int_pos : 1 ≤ C_int)
    (hL_int_lo : L_t - 1 ≤ (L_int : ℝ)) (hL_int_hi : (L_int : ℝ) ≤ L_t)
    (hQp_lo : (ε / L_t) * (1 - ε / L_t) ≤ 1 / (Q : ℝ))
    (hQp_hi : 1 / (Q : ℝ) ≤ ε / L_t) (hQ2 : 1 / (Q : ℝ) ≤ 1 / 2)
    (hL_big : 8 / η ≤ L_t)
    (x : Fin n) (F : Finset ↥K) (hFx : ∀ A ∈ F, x ∈ A.1) (hFB : (F.card : ℝ) ≤ B_cap)
    (c_excl : Option (Fin m)) :
    ((Finset.univ.filter (fun ω : LCoord K m C_int → Fin Q =>
      (F.card : ℝ) * (1 - ε) + (8 * (r : ℝ) * ε ^ 2 + 8 * η) * B_cap <
        ((uncoloredSub K L F c_excl ω).card : ℝ))).card : ℝ) ≤
      7 * Real.exp (-(η ^ 2 / (32 * (r : ℝ) ^ 3 * ε)) * C_t) *
        (Fintype.card (LCoord K m C_int → Fin Q) : ℝ) := by
  have hr4 : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hB0 : 0 < B_cap := lt_of_lt_of_le hC0 hCB
  have hL0 : 0 < L_t := lt_of_lt_of_le hC0 hCL
  let μS : ℝ := ((subTrials K L (C_int := C_int) F c_excl).card : ℝ) / (Q : ℝ)
  have hμS_le_F : μS ≤ (F.card : ℝ) * ε := by
    have h1 : ((subTrials K L (C_int := C_int) F c_excl).card : ℝ) ≤ (F.card : ℝ) * L_t := by
      have h0 : ((subTrials K L (C_int := C_int) F c_excl).card : ℝ) ≤ (F.card : ℝ) * (L_int : ℝ) := by
        exact_mod_cast card_subTrials_le K L hL_card F c_excl
      exact h0.trans (mul_le_mul_of_nonneg_left hL_int_hi (Nat.cast_nonneg _))
    calc μS = ((subTrials K L (C_int := C_int) F c_excl).card : ℝ) * (1 / (Q : ℝ)) := by
          simp only [μS]; ring
      _ ≤ ((F.card : ℝ) * L_t) * (ε / L_t) := mul_le_mul h1 hQp_hi (by positivity) (by positivity)
      _ = (F.card : ℝ) * ε := by field_simp
  have hμS_le_B : μS ≤ ε * B_cap := hμS_le_F.trans (by
    calc (F.card : ℝ) * ε ≤ B_cap * ε := mul_le_mul_of_nonneg_right hFB hε0.le
      _ = ε * B_cap := mul_comm _ _)
  let E1 := Finset.univ.filter (fun ω : LCoord K m C_int → Fin Q =>
    ((rowHit K L F c_excl ω).card : ℝ) < (F.card : ℝ) * ε - (ε ^ 2 + 3 / 2 * η) * B_cap)
  let E2 := Finset.univ.filter (fun ω : LCoord K m C_int → Fin Q =>
    μS + η * B_cap < ((selTrials K L F c_excl ω).card : ℝ))
  let E3 := Finset.univ.filter (fun ω : LCoord K m C_int → Fin Q =>
    ((colHit K L F c_excl ω).card : ℝ) < μS - (ε ^ 2 + η) * B_cap)
  let E4 := Finset.univ.filter (fun ω : LCoord K m C_int → Fin Q =>
    ((cleanPairs K L F c_excl ω).card : ℝ) ≤ 2 * ε * B_cap ∧
    4 * (r : ℝ) * ε ^ 2 * B_cap ≤ ((hitClean K L F c_excl ω).card : ℝ))
  have hcov : Finset.univ.filter (fun ω : LCoord K m C_int → Fin Q =>
      (F.card : ℝ) * (1 - ε) + (8 * (r : ℝ) * ε ^ 2 + 8 * η) * B_cap <
        ((uncoloredSub K L F c_excl ω).card : ℝ)) ⊆ E1 ∪ E2 ∪ E3 ∪ E4 := by
    intro ω hω
    have hbad : (F.card : ℝ) * (1 - ε) + (8 * (r : ℝ) * ε ^ 2 + 8 * η) * B_cap <
        ((uncoloredSub K L F c_excl ω).card : ℝ) := (Finset.mem_filter.mp hω).2
    by_contra hnot
    simp only [Finset.mem_union, not_or, E1, E2, E3, E4, Finset.mem_filter, Finset.mem_univ,
      true_and, not_lt, not_and, not_le] at hnot
    rcases hnot with ⟨⟨⟨hU, hS⟩, hCol⟩, hHit⟩
    have hclean_le_S : (cleanPairs K L F c_excl ω).card ≤ (selTrials K L F c_excl ω).card := by
      have him : (cleanPairs K L F c_excl ω).image (fun p => (Sum.inl p : LCoord K m C_int)) ⊆
          selTrials K L F c_excl ω := by
        intro e he
        rcases Finset.mem_image.mp he with ⟨p, hp, rfl⟩
        rcases Finset.mem_filter.mp hp with ⟨hprod, hLsub, h0, _⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr
          ⟨p.1, (Finset.mem_product.mp hprod).1, Finset.mem_image.mpr ⟨p.2, hLsub, rfl⟩⟩, h0⟩
      rw [← Finset.card_image_of_injective (cleanPairs K L F c_excl ω)
        (fun (p₁ p₂ : ↥K × Fin m) (h : (Sum.inl p₁ : LCoord K m C_int) = Sum.inl p₂) =>
          Sum.inl.inj h)]
      exact Finset.card_le_card him
    have hclean_le : ((cleanPairs K L F c_excl ω).card : ℝ) ≤ 2 * ε * B_cap := by
      have h1 : ((cleanPairs K L F c_excl ω).card : ℝ) ≤ ((selTrials K L F c_excl ω).card : ℝ) :=
        Nat.cast_le.mpr hclean_le_S
      have hηB : η * B_cap ≤ ε * B_cap := mul_le_mul_of_nonneg_right hηε hB0.le
      linarith [h1, hS, hμS_le_B, hηB]
    have hhit_lt := hHit hclean_le
    have hdet := card_uncoloredSub_le K L F c_excl ω
    have hr_slack : (4 * (r : ℝ) + 4) * ε ^ 2 * B_cap ≤ 8 * (r : ℝ) * ε ^ 2 * B_cap := by
      have h1 : 4 * (r : ℝ) + 4 ≤ 8 * (r : ℝ) := by linarith
      have h2 : 0 ≤ ε ^ 2 * B_cap := by positivity
      nlinarith only [h1, h2]
    linarith [hbad, hdet, hU, hS, hCol, hhit_lt, hμS_le_F, hr_slack]
  have hmc := subset_mcdiarmid_bounds K L hr hQ hL_card hdeg ε η L_t C_t B_cap
    hε0 hε1 hη0 hηε hC0 hCL hCB hC_int_le hL_int_lo hL_int_hi hQp_lo hQp_hi hQ2 hL_big
    x F hFx hFB c_excl
  have hch := hitClean_bad_bound K L hr hQ hunif hlin hdeg ε η L_t C_t B_cap
    hε0 hε1 hη0 hηε2 hC0 hCL hCB hC_int_le hC_int_pos hQp_hi F c_excl
  have hcard_u : ((Finset.univ.filter (fun ω : LCoord K m C_int → Fin Q =>
      (F.card : ℝ) * (1 - ε) + (8 * (r : ℝ) * ε ^ 2 + 8 * η) * B_cap <
        ((uncoloredSub K L F c_excl ω).card : ℝ))).card : ℝ) ≤
      (E1.card : ℝ) + (E2.card : ℝ) + (E3.card : ℝ) + (E4.card : ℝ) := by
    have hnat : (Finset.univ.filter (fun ω : LCoord K m C_int → Fin Q =>
        (F.card : ℝ) * (1 - ε) + (8 * (r : ℝ) * ε ^ 2 + 8 * η) * B_cap <
          ((uncoloredSub K L F c_excl ω).card : ℝ))).card ≤
        E1.card + E2.card + E3.card + E4.card := by
      calc _ ≤ (E1 ∪ E2 ∪ E3 ∪ E4).card := Finset.card_le_card hcov
        _ ≤ (E1 ∪ E2 ∪ E3).card + E4.card := Finset.card_union_le _ _
        _ ≤ (E1 ∪ E2).card + E3.card + E4.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
        _ ≤ E1.card + E2.card + E3.card + E4.card :=
            Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _
    exact_mod_cast hnat
  linarith [hcard_u, hmc.1, hmc.2.1, hmc.2.2, hch]

noncomputable def extSurvVC {n m C_int Q : ℕ} (K : Finset (Finset (Fin n)))
    (L : Finset (Fin n) → Finset (Fin m)) (x : Fin n) (c : Fin m)
    (ω : LCoord K m C_int → Fin Q) : Finset ↥K :=
  (incVC K L x c).filter (fun A =>
    ∀ y ∈ A.1.erase x, ∀ e ∈ blockCoordNe K L A y c, (ω e).val ≠ 0)

lemma disjoint_depSubsetExcl_extVC {n m C_int : ℕ} (K : Finset (Finset (Fin n)))
    (L : Finset (Fin n) → Finset (Fin m))
    (hlin : ∀ E ∈ K, ∀ F ∈ K, E ≠ F → (E ∩ F).card ≤ 1)
    (x : Fin n) (c : Fin m) (F : Finset ↥K) (hF : F ⊆ incVC K L x c) :
    Disjoint (depSubsetExcl K L (C_int := C_int) F (some c)) (extVC K L x c) := by
  rw [Finset.disjoint_left]
  intro e he1 he2
  have hcol_c : coordColor e = c := coordColor_mem_extVC he2
  simp only [depSubsetExcl, Finset.mem_biUnion, Finset.mem_union] at he1
  rcases he1 with ⟨A, hAF, hA1 | hA2⟩
  · rcases Finset.mem_image.mp hA1 with ⟨c', _, rfl⟩
    have hc' : c' = c := hcol_c
    subst hc'
    simp only [extVC, Finset.mem_biUnion] at he2
    rcases he2 with ⟨B, hBinc, y, hyB, hyblk⟩
    have hAB : A ≠ B := fun hEq => by
      subst hEq; exact (Finset.mem_erase.mp hyblk).1 rfl
    have hmem_blk := Finset.mem_of_mem_erase hyblk
    simp only [blockCoord, realVC, dummyCoord, Finset.mem_union, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and] at hmem_blk
    rcases hmem_blk with ⟨A', ⟨hyA', _⟩, hEq⟩ | ⟨_, _, hEq⟩
    · have hAA' : A' = A := congrArg Prod.fst (Sum.inl.inj hEq)
      subst hAA'
      have hxA : x ∈ A'.1 := (Finset.mem_filter.mp (hF hAF)).2.1
      have hxB : x ∈ B.1 := (Finset.mem_filter.mp hBinc).2.1
      have hy_ne : y ≠ x := (Finset.mem_erase.mp hyB).1
      have hyB' : y ∈ B.1 := Finset.mem_of_mem_erase hyB
      have hsub : ({x, y} : Finset (Fin n)) ⊆ A'.1 ∩ B.1 := by
        intro v hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨hxA, hxB⟩
        · exact Finset.mem_inter.mpr ⟨hyA', hyB'⟩
      have hcard2 : 2 ≤ (A'.1 ∩ B.1).card := by
        have hp : ({x, y} : Finset (Fin n)).card = 2 := Finset.card_pair hy_ne.symm
        exact hp ▸ Finset.card_le_card hsub
      have hle1 := hlin A'.1 A'.2 B.1 B.2 (fun h => hAB (Subtype.ext h))
      omega
    · exact Sum.inl_ne_inr hEq.symm
  · rcases hA2 with ⟨c', hc'sub, heblk⟩
    have hne : c' ≠ c := (Finset.mem_erase.mp hc'sub).1
    have hcol' : coordColor e = c' := coordColor_mem_edgeColorBlock heblk
    exact hne (hcol'.symm.trans hcol_c)

lemma uncoloredSub_dependsOn {n m C_int Q : ℕ} (K : Finset (Finset (Fin n)))
    (L : Finset (Fin n) → Finset (Fin m)) (F : Finset ↥K) (c_excl : Option (Fin m))
    (ω₁ ω₂ : LCoord K m C_int → Fin Q)
    (hEq : ∀ e ∈ depSubsetExcl K L F c_excl, ω₁ e = ω₂ e) :
    uncoloredSub K L F c_excl ω₁ = uncoloredSub K L F c_excl ω₂ := by
  refine Finset.filter_congr fun A hAF => forall₂_congr fun c' hc' => not_congr ?_
  have hmem_inl : ∀ c'' ∈ L A.1, (Sum.inl (A, c'') : LCoord K m C_int) ∈ depSubsetExcl K L F c_excl :=
    fun c'' hc'' => Finset.mem_biUnion.mpr
      ⟨A, hAF, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨c'', hc'', rfl⟩)⟩
  have hmem_blk : ∀ e ∈ edgeColorBlock K L (C_int := C_int) A c', e ∈ depSubsetExcl K L F c_excl :=
    fun e he => Finset.mem_biUnion.mpr
      ⟨A, hAF, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨c', hc', he⟩)⟩
  have hc'L : c' ∈ L A.1 := by
    cases c_excl with
    | none => exact hc'
    | some c => exact Finset.mem_of_mem_erase hc'
  simp only [isColored, hEq _ (hmem_inl c' hc'L)]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr ?_ ?_
  · refine forall₂_congr fun c'' hc'' => imp_congr_right fun _ => ?_
    rw [hEq _ (hmem_inl c'' hc'')]
  · refine forall₂_congr fun e he => ?_
    rw [hEq _ (hmem_blk e he)]

lemma colF_bad_bound {n m C_int r Q : ℕ}
    (K : Finset (Finset (Fin n))) (L : Finset (Fin n) → Finset (Fin m))
    (hr : 4 ≤ r) (hQ : 0 < Q)
    (hunif : ∀ E ∈ K, E.card = r)
    (hlin : ∀ E ∈ K, ∀ F ∈ K, E ≠ F → (E ∩ F).card ≤ 1)
    (hdeg : ∀ x c, (K.filter (fun B => x ∈ B ∧ c ∈ L B)).card ≤ C_int)
    (ε η L_t C_t : ℝ)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hη0 : 0 < η) (hηε : η ≤ ε) (hrε : (r : ℝ) * ε ≤ 1 / 8)
    (hC0 : 0 < C_t) (hCL : C_t ≤ L_t) (_hC2 : 2 ≤ C_t)
    (hC_int_lo : C_t - 1 ≤ (C_int : ℝ)) (hC_int_le : (C_int : ℝ) ≤ C_t) (hC_int_pos : 1 ≤ C_int)
    (hQp_lo : (ε / L_t) * (1 - ε / L_t) ≤ 1 / (Q : ℝ))
    (hQp_hi : 1 / (Q : ℝ) ≤ ε / L_t) (hQ2 : 1 / (Q : ℝ) ≤ 1 / 2)
    (hL_big : 8 / η ≤ L_t)
    (x : Fin n) (c : Fin m) :
    ((Finset.univ.filter (fun ω : LCoord K m C_int → Fin Q =>
      C_t * Real.exp (-((r - 1 : ℕ) : ℝ) * ε * (C_t / L_t)) + 2 * η * C_t <
        ((extSurvVC K L x c ω).card : ℝ))).card : ℝ) ≤
      2 * Real.exp (-(η ^ 2 / (32 * (r : ℝ) ^ 3 * ε)) * C_t) *
        (Fintype.card (LCoord K m C_int → Fin Q) : ℝ) := by
  have hL0 : 0 < L_t := lt_of_lt_of_le hC0 hCL
  have hr4 : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
  have hQpos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
  have hp0 : 0 ≤ 1 / (Q : ℝ) := by positivity
  let S := extVC K L (C_int := C_int) x c
  let f : (LCoord K m C_int → Fin Q) → ℝ := fun ω => ((extSurvVC K L x c ω).card : ℝ)
  have hinc_le : (incVC K L x c).card ≤ C_int := (card_incVC K L x c).le.trans (hdeg x c)
  have hS_card : (S.card : ℝ) ≤ (r : ℝ) * C_t ^ 2 := by
    have h1 : S.card ≤ ∑ A ∈ incVC K L x c,
        ((A.1.erase x).biUnion (fun y => blockCoordNe K L (C_int := C_int) A y c)).card :=
      Finset.card_biUnion_le
    have h2 : ∑ A ∈ incVC K L x c,
        ((A.1.erase x).biUnion (fun y => blockCoordNe K L (C_int := C_int) A y c)).card =
        (incVC K L x c).card * ((r - 1) * (C_int - 1)) := by
      calc _ = ∑ _A ∈ incVC K L x c, ((r - 1) * (C_int - 1)) :=
            Finset.sum_congr rfl fun A hA => by
              rcases (Finset.mem_filter.mp hA).2 with ⟨hxA, hcA⟩
              exact card_edgeColorBlock_erase K L hunif hlin hdeg A hxA hcA
        _ = (incVC K L x c).card * ((r - 1) * (C_int - 1)) := by simp
    have h3 : S.card ≤ C_int * (r * C_int) :=
      h1.trans (h2.le.trans (Nat.mul_le_mul hinc_le
        (Nat.mul_le_mul (Nat.sub_le r 1) (Nat.sub_le C_int 1))))
    have h3' : (S.card : ℝ) ≤ (C_int : ℝ) * ((r : ℝ) * (C_int : ℝ)) := by exact_mod_cast h3
    have h4 : (C_int : ℝ) * ((r : ℝ) * (C_int : ℝ)) ≤ C_t * ((r : ℝ) * C_t) :=
      mul_le_mul hC_int_le (mul_le_mul_of_nonneg_left hC_int_le hr_pos.le) (by positivity) hC0.le
    linarith [h3', h4]
  have hV_ge : (∑ _e ∈ S, ((r : ℝ)) ^ 2) / (Q : ℝ) ≤ (r : ℝ) ^ 3 * ε * C_t := by
    simp only [Finset.sum_const, nsmul_eq_mul]
    calc ((S.card : ℝ) * (r : ℝ) ^ 2) / (Q : ℝ)
        = (S.card : ℝ) * (r : ℝ) ^ 2 * (1 / (Q : ℝ)) := by ring
      _ ≤ ((r : ℝ) * C_t ^ 2) * (r : ℝ) ^ 2 * (ε / L_t) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hS_card (sq_nonneg _)) hQp_hi hp0 (by positivity)
      _ = (C_t / L_t) * ((r : ℝ) ^ 3 * ε * C_t) := by field_simp
      _ ≤ 1 * ((r : ℝ) ^ 3 * ε * C_t) :=
          mul_le_mul_of_nonneg_right ((div_le_one hL0).mpr hCL) (by positivity)
      _ = (r : ℝ) ^ 3 * ε * C_t := one_mul _
  have hdep : ∀ ω₁ ω₂, (∀ e ∈ S, ω₁ e = ω₂ e) → f ω₁ = f ω₂ := by
    intro ω₁ ω₂ hEq
    simp only [f, extSurvVC]; congr 2
    refine Finset.filter_congr fun A hA => forall₂_congr fun y hy => forall₂_congr fun e he => ?_
    rw [hEq e (Finset.mem_biUnion.mpr ⟨A, hA, Finset.mem_biUnion.mpr ⟨y, hy, he⟩⟩)]
  have hconst : ∀ e ∈ S, ∀ ω (a b : Fin Q), a.val ≠ 0 → b.val ≠ 0 →
      f (Function.update ω e a) = f (Function.update ω e b) := by
    intro e _ ω a b ha hb
    simp only [f, extSurvVC]; congr 2
    refine Finset.filter_congr fun A _ => forall₂_congr fun y _ => forall₂_congr fun e' _ => ?_
    by_cases h : e' = e
    · subst h; simp [ha, hb]
    · simp [Function.update_of_ne h]
  have hlip : ∀ e ∈ S, ∀ ω (a : Fin Q), a.val ≠ 0 →
      |f (Function.update ω e ⟨0, hQ⟩) - f (Function.update ω e a)| ≤ (r : ℝ) := by
    intro e _ ω a ha
    let touch := (incVC K L x c).filter (fun A => ∃ y ∈ A.1.erase x, e ∈ blockCoordNe K L A y c)
    have hsub₁ : extSurvVC K L x c (Function.update ω e ⟨0, hQ⟩) ⊆
        extSurvVC K L x c (Function.update ω e a) := by
      intro A hA
      rcases Finset.mem_filter.mp hA with ⟨hAinc, hall⟩
      refine Finset.mem_filter.mpr ⟨hAinc, fun y hy e' he' => ?_⟩
      by_cases h : e' = e
      · subst h; simpa using ha
      · simpa [Function.update_of_ne h] using hall y hy e' he'
    have hsub₂ : extSurvVC K L x c (Function.update ω e a) ⊆
        extSurvVC K L x c (Function.update ω e ⟨0, hQ⟩) ∪ touch := by
      intro A hA
      rcases Finset.mem_filter.mp hA with ⟨hAinc, hall⟩
      by_cases ht : ∃ y ∈ A.1.erase x, e ∈ blockCoordNe K L A y c
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hAinc, ht⟩)
      · push Not at ht
        apply Finset.mem_union_left
        refine Finset.mem_filter.mpr ⟨hAinc, fun y hy e' he' => ?_⟩
        have hne : e' ≠ e := fun h => ht y hy (h ▸ he')
        simpa [Function.update_of_ne hne] using hall y hy e' he'
    have hlin_pair : ∀ y : Fin n, y ≠ x →
        ((incVC K L x c).filter (fun A => y ∈ A.1)).card ≤ 1 := by
      intro y hyne
      refine Finset.card_le_one.mpr fun A₁ hA₁ A₂ hA₂ => ?_
      by_contra hne
      have hx₁ : x ∈ A₁.1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hA₁).1).2.1
      have hx₂ : x ∈ A₂.1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hA₂).1).2.1
      have hy₁ : y ∈ A₁.1 := (Finset.mem_filter.mp hA₁).2
      have hy₂ : y ∈ A₂.1 := (Finset.mem_filter.mp hA₂).2
      have hsubp : ({x, y} : Finset (Fin n)) ⊆ A₁.1 ∩ A₂.1 := by
        intro v hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨hx₁, hx₂⟩
        · exact Finset.mem_inter.mpr ⟨hy₁, hy₂⟩
      have hc2 : 2 ≤ (A₁.1 ∩ A₂.1).card := by
        have hp : ({x, y} : Finset (Fin n)).card = 2 := Finset.card_pair hyne.symm
        exact hp ▸ Finset.card_le_card hsubp
      have hle1 := hlin A₁.1 A₁.2 A₂.1 A₂.2 (fun h => hne (Subtype.ext h))
      omega
    have htouch_le : touch.card ≤ r := by
      cases e with
      | inr p =>
        rcases p with ⟨y, c', j⟩
        by_cases hyx : y = x
        · have hemp : touch = ∅ := by
            ext A
            simp only [touch, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
            intro _ ⟨y', hy', hmem⟩
            have hmem' := Finset.mem_of_mem_erase hmem
            simp only [blockCoord, realVC, dummyCoord, Finset.mem_union, Finset.mem_image] at hmem'
            rcases hmem' with ⟨_, _, hEq⟩ | ⟨_, _, hEq⟩
            · exact Sum.inl_ne_inr hEq
            · have hy_eq : y' = y := congrArg Prod.fst (Sum.inr.inj hEq)
              exact (Finset.mem_erase.mp hy').1 (hy_eq.trans hyx)
          rw [hemp]; simp
        · have htsub : touch ⊆ (incVC K L x c).filter (fun A => y ∈ A.1) := by
            intro A hA
            rcases Finset.mem_filter.mp hA with ⟨hAinc, y', hy', hmem⟩
            have hmem' := Finset.mem_of_mem_erase hmem
            simp only [blockCoord, realVC, dummyCoord, Finset.mem_union, Finset.mem_image] at hmem'
            rcases hmem' with ⟨_, _, hEq⟩ | ⟨_, _, hEq⟩
            · exact (Sum.inl_ne_inr hEq).elim
            · have hy_eq : y' = y := congrArg Prod.fst (Sum.inr.inj hEq)
              exact Finset.mem_filter.mpr ⟨hAinc, hy_eq ▸ Finset.mem_of_mem_erase hy'⟩
          exact ((Finset.card_le_card htsub).trans (hlin_pair y hyx)).trans (by omega)
      | inl q =>
        rcases q with ⟨B, c'⟩
        have htsub : touch ⊆ (B.1.erase x).biUnion
            (fun y => (incVC K L x c).filter (fun A => y ∈ A.1)) := by
          intro A hA
          rcases Finset.mem_filter.mp hA with ⟨hAinc, y, hyA, hmem⟩
          have hmem' := Finset.mem_of_mem_erase hmem
          simp only [blockCoord, realVC, dummyCoord, Finset.mem_union, Finset.mem_image,
            Finset.mem_filter, Finset.mem_univ, true_and] at hmem'
          rcases hmem' with ⟨B', ⟨hyB', _⟩, hEq⟩ | ⟨_, _, hEq⟩
          · have hBB' : B' = B := congrArg Prod.fst (Sum.inl.inj hEq)
            subst hBB'
            refine Finset.mem_biUnion.mpr ⟨y, Finset.mem_erase.mpr
              ⟨(Finset.mem_erase.mp hyA).1, hyB'⟩,
              Finset.mem_filter.mpr ⟨hAinc, Finset.mem_of_mem_erase hyA⟩⟩
          · exact (Sum.inl_ne_inr hEq.symm).elim
        calc touch.card
            ≤ ((B.1.erase x).biUnion (fun y => (incVC K L x c).filter (fun A => y ∈ A.1))).card :=
              Finset.card_le_card htsub
          _ ≤ ∑ y ∈ B.1.erase x, ((incVC K L x c).filter (fun A => y ∈ A.1)).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ _y ∈ B.1.erase x, 1 :=
              Finset.sum_le_sum fun y hy => hlin_pair y (Finset.mem_erase.mp hy).1
          _ = (B.1.erase x).card := by simp
          _ ≤ B.1.card := Finset.card_erase_le
          _ = r := hunif B.1 B.2
    have habs := abs_card_sub_le hsub₁ hsub₂
    have htr : (touch.card : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr htouch_le
    exact habs.trans htr
  have hμ_eq : (∑ ω : LCoord K m C_int → Fin Q, f ω) /
      (Fintype.card (LCoord K m C_int → Fin Q) : ℝ) =
      ((incVC K L x c).card : ℝ) * (1 - 1 / (Q : ℝ)) ^ ((r - 1) * (C_int - 1)) := by
    have hrew : ∀ ω : LCoord K m C_int → Fin Q,
        extSurvVC K L x c ω = (incVC K L x c).filter (fun A =>
          ∀ e ∈ (A.1.erase x).biUnion (fun y => blockCoordNe K L A y c), (ω e).val ≠ 0) := by
      intro ω
      refine Finset.filter_congr fun A _ => ?_
      constructor
      · intro h e he
        rcases Finset.mem_biUnion.mp he with ⟨y, hy, hye⟩
        exact h y hy e hye
      · intro h y hy e hye
        exact h e (Finset.mem_biUnion.mpr ⟨y, hy, hye⟩)
    have havg := avg_sum_disjoint_filter (X := LCoord K m C_int) Q hQ (incVC K L x c)
      (fun A => (A.1.erase x).biUnion (fun y => blockCoordNe K L A y c))
    have hμ1 : (∑ ω : LCoord K m C_int → Fin Q, f ω) /
        (Fintype.card (LCoord K m C_int → Fin Q) : ℝ) =
        ∑ A ∈ incVC K L x c,
          (1 - 1 / (Q : ℝ)) ^ ((A.1.erase x).biUnion (fun y => blockCoordNe K L (C_int := C_int) A y c)).card := by
      refine (congrArg (· / (Fintype.card (LCoord K m C_int → Fin Q) : ℝ))
        (Finset.sum_congr rfl fun ω _ => ?_)).trans havg
      simp only [f, hrew ω]
      exact congrArg (fun s : Finset ↥K => (s.card : ℝ)) (by ext A; simp only [Finset.mem_filter])
    rw [hμ1]
    calc ∑ A ∈ incVC K L x c,
          (1 - 1 / (Q : ℝ)) ^ ((A.1.erase x).biUnion (fun y => blockCoordNe K L (C_int := C_int) A y c)).card
        = ∑ _A ∈ incVC K L x c, (1 - 1 / (Q : ℝ)) ^ ((r - 1) * (C_int - 1)) :=
          Finset.sum_congr rfl fun A hA => by
            rcases (Finset.mem_filter.mp hA).2 with ⟨hxA, hcA⟩
            rw [card_edgeColorBlock_erase K L hunif hlin hdeg A hxA hcA]
      _ = ((incVC K L x c).card : ℝ) * (1 - 1 / (Q : ℝ)) ^ ((r - 1) * (C_int - 1)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hμ_hi : ((incVC K L x c).card : ℝ) * (1 - 1 / (Q : ℝ)) ^ ((r - 1) * (C_int - 1)) ≤
      C_t * Real.exp (-((r - 1 : ℕ) : ℝ) * ε * (C_t / L_t)) + η * C_t := by
    have hpow : (1 - 1 / (Q : ℝ)) ^ ((r - 1) * (C_int - 1)) ≤
        Real.exp (-(((r - 1) * (C_int - 1) : ℕ) : ℝ) * (1 / (Q : ℝ))) := by
      have h1 : 1 - 1 / (Q : ℝ) ≤ Real.exp (-(1 / (Q : ℝ))) := by
        linarith [Real.add_one_le_exp (-(1 / (Q : ℝ)))]
      calc (1 - 1 / (Q : ℝ)) ^ ((r - 1) * (C_int - 1))
          ≤ (Real.exp (-(1 / (Q : ℝ)))) ^ ((r - 1) * (C_int - 1)) :=
            pow_le_pow_left₀ (by linarith [hQ2]) h1 _
        _ = Real.exp ((((r - 1) * (C_int - 1) : ℕ) : ℝ) * (-(1 / (Q : ℝ)))) :=
            (Real.exp_nat_mul _ _).symm
        _ = Real.exp (-(((r - 1) * (C_int - 1) : ℕ) : ℝ) * (1 / (Q : ℝ))) := by congr 1; ring
    have hCsub : C_t - 2 ≤ ((C_int - 1 : ℕ) : ℝ) := by
      have h1 : ((C_int - 1 : ℕ) : ℝ) = (C_int : ℝ) - 1 := by
        rw [Nat.cast_sub hC_int_pos, Nat.cast_one]
      linarith [h1, hC_int_lo]
    have hL_eta : 8 ≤ η * L_t := by
      have := mul_le_mul_of_nonneg_left hL_big hη0.le
      have hc : η * (8 / η) = 8 := by field_simp
      linarith
    have hεL1 : ε / L_t ≤ 1 := (div_le_one hL0).mpr (by nlinarith only [hL_eta, hηε, hε1, hL0, hη0])
    have hcp : C_t * (ε / L_t) - 3 * ε / L_t ≤ ((C_int - 1 : ℕ) : ℝ) * (1 / (Q : ℝ)) := by
      have h1 : (C_t - 2) * ((ε / L_t) * (1 - ε / L_t)) ≤ ((C_int - 1 : ℕ) : ℝ) * (1 / (Q : ℝ)) :=
        mul_le_mul hCsub hQp_lo (mul_nonneg (by positivity) (by linarith)) (Nat.cast_nonneg _)
      have h2 : (C_t - 2) * ((ε / L_t) * (1 - ε / L_t)) =
          C_t * (ε / L_t) - (C_t / L_t) * (ε ^ 2 / L_t) - 2 * ε / L_t + 2 * ε ^ 2 / L_t ^ 2 := by
        field_simp; ring
      have h3 : (C_t / L_t) * (ε ^ 2 / L_t) ≤ ε / L_t := by
        calc (C_t / L_t) * (ε ^ 2 / L_t) ≤ 1 * (ε ^ 2 / L_t) :=
              mul_le_mul_of_nonneg_right ((div_le_one hL0).mpr hCL) (by positivity)
          _ = ε * (ε / L_t) := by ring
          _ ≤ 1 * (ε / L_t) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = ε / L_t := one_mul _
      have h4 : 0 ≤ 2 * ε ^ 2 / L_t ^ 2 := by positivity
      linarith [h1, h2, h3, h4, show 3 * ε / L_t = ε / L_t + 2 * ε / L_t by ring]
    have harg : ((r - 1 : ℕ) : ℝ) * ε * (C_t / L_t) - 3 * (r : ℝ) * ε / L_t ≤
        (((r - 1) * (C_int - 1) : ℕ) : ℝ) * (1 / (Q : ℝ)) := by
      have hrmul : ((r - 1 : ℕ) : ℝ) * (C_t * (ε / L_t) - 3 * ε / L_t) ≤
          ((r - 1 : ℕ) : ℝ) * (((C_int - 1 : ℕ) : ℝ) * (1 / (Q : ℝ))) :=
        mul_le_mul_of_nonneg_left hcp (Nat.cast_nonneg _)
      have hle_r : ((r - 1 : ℕ) : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr (Nat.sub_le r 1)
      have h3r : ((r - 1 : ℕ) : ℝ) * (3 * ε / L_t) ≤ (r : ℝ) * (3 * ε / L_t) :=
        mul_le_mul_of_nonneg_right hle_r (by positivity)
      rw [Nat.cast_mul]
      linarith [hrmul, h3r,
        show ((r - 1 : ℕ) : ℝ) * (C_t * (ε / L_t) - 3 * ε / L_t) =
          ((r - 1 : ℕ) : ℝ) * ε * (C_t / L_t) - ((r - 1 : ℕ) : ℝ) * (3 * ε / L_t) by ring,
        show (r : ℝ) * (3 * ε / L_t) = 3 * (r : ℝ) * ε / L_t by ring,
        show ((r - 1 : ℕ) : ℝ) * (((C_int - 1 : ℕ) : ℝ) * (1 / (Q : ℝ))) =
          ((r - 1 : ℕ) : ℝ) * ((C_int - 1 : ℕ) : ℝ) * (1 / (Q : ℝ)) by ring]
    have herr_le : 3 * (r : ℝ) * ε / L_t ≤ η / 2 := by
      rw [div_le_iff₀ hL0]
      have h1 : 3 * (r : ℝ) * ε ≤ 4 := by linarith [hrε]
      nlinarith only [h1, hL_eta]
    have hexp_err : Real.exp (3 * (r : ℝ) * ε / L_t) ≤ 1 + η := by
      have hhalf : 3 * (r : ℝ) * ε / L_t ≤ 1 / 2 := by nlinarith only [herr_le, hηε, hε1]
      have h1 := exp_le_one_add_two_mul (by positivity) hhalf
      linarith [h1, herr_le]
    have hpow_hi : (1 - 1 / (Q : ℝ)) ^ ((r - 1) * (C_int - 1)) ≤
        Real.exp (-((r - 1 : ℕ) : ℝ) * ε * (C_t / L_t)) * (1 + η) := by
      calc (1 - 1 / (Q : ℝ)) ^ ((r - 1) * (C_int - 1))
          ≤ Real.exp (-(((r - 1) * (C_int - 1) : ℕ) : ℝ) * (1 / (Q : ℝ))) := hpow
        _ ≤ Real.exp (-((r - 1 : ℕ) : ℝ) * ε * (C_t / L_t) + 3 * (r : ℝ) * ε / L_t) := by
            rw [Real.exp_le_exp]; linarith [harg]
        _ = Real.exp (-((r - 1 : ℕ) : ℝ) * ε * (C_t / L_t)) *
              Real.exp (3 * (r : ℝ) * ε / L_t) := Real.exp_add _ _
        _ ≤ Real.exp (-((r - 1 : ℕ) : ℝ) * ε * (C_t / L_t)) * (1 + η) :=
            mul_le_mul_of_nonneg_left hexp_err (Real.exp_pos _).le
    have hinc_real : ((incVC K L x c).card : ℝ) ≤ C_t :=
      (Nat.cast_le.mpr hinc_le).trans hC_int_le
    have hexp_le1 : Real.exp (-((r - 1 : ℕ) : ℝ) * ε * (C_t / L_t)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : 0 ≤ ((r - 1 : ℕ) : ℝ) * ε * (C_t / L_t) := by positivity
      linarith
    calc ((incVC K L x c).card : ℝ) * (1 - 1 / (Q : ℝ)) ^ ((r - 1) * (C_int - 1))
        ≤ C_t * (Real.exp (-((r - 1 : ℕ) : ℝ) * ε * (C_t / L_t)) * (1 + η)) :=
          mul_le_mul hinc_real hpow_hi (pow_nonneg (by linarith [hQ2]) _) hC0.le
      _ = C_t * Real.exp (-((r - 1 : ℕ) : ℝ) * ε * (C_t / L_t)) +
            η * C_t * Real.exp (-((r - 1 : ℕ) : ℝ) * ε * (C_t / L_t)) := by ring
      _ ≤ C_t * Real.exp (-((r - 1 : ℕ) : ℝ) * ε * (C_t / L_t)) + η * C_t * 1 :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hexp_le1 (by positivity))
      _ = C_t * Real.exp (-((r - 1 : ℕ) : ℝ) * ε * (C_t / L_t)) + η * C_t := by rw [mul_one]
  have hmc := bernoulli_mcdiarmid_sub Q hQ S (fun _ => (r : ℝ)) f (r : ℝ)
    ((r : ℝ) ^ 3 * ε * C_t) (η * C_t) hr_pos (by positivity) (by positivity)
    (fun _ _ => hr_pos.le) (fun _ _ => le_rfl) hV_ge hdep hconst hlip
  have hsub : Finset.univ.filter (fun ω : LCoord K m C_int → Fin Q =>
      C_t * Real.exp (-((r - 1 : ℕ) : ℝ) * ε * (C_t / L_t)) + 2 * η * C_t < f ω) ⊆
      Finset.univ.filter (fun ω : LCoord K m C_int → Fin Q =>
        η * C_t ≤ |f ω - (∑ ω' : LCoord K m C_int → Fin Q, f ω') /
          (Fintype.card (LCoord K m C_int → Fin Q) : ℝ)|) := by
    intro ω hω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
    rw [hμ_eq]
    have h1 : η * C_t ≤ f ω - ((incVC K L x c).card : ℝ) *
        (1 - 1 / (Q : ℝ)) ^ ((r - 1) * (C_int - 1)) := by
      linarith [hω, hμ_hi]
    exact h1.trans (le_abs_self _)
  have hexp_cmp : η ^ 2 / (32 * (r : ℝ) ^ 3 * ε) * C_t ≤
      min ((η * C_t) ^ 2 / (4 * ((r : ℝ) ^ 3 * ε * C_t))) (η * C_t / (2 * (r : ℝ))) := by
    apply le_min
    · have heq : (η * C_t) ^ 2 / (4 * ((r : ℝ) ^ 3 * ε * C_t)) =
          η ^ 2 / (4 * (r : ℝ) ^ 3 * ε) * C_t := by field_simp
      rw [heq]
      have hden : 4 * (r : ℝ) ^ 3 * ε ≤ 32 * (r : ℝ) ^ 3 * ε := by
        have : 0 < (r : ℝ) ^ 3 * ε := by positivity
        linarith
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left (sq_nonneg η) (by positivity) hden) hC0.le
    · have hr2 : (1 : ℝ) ≤ (r : ℝ) ^ 2 := by nlinarith only [hr4]
      have hrat : η ^ 2 / (32 * (r : ℝ) ^ 3 * ε) ≤ η / (2 * (r : ℝ)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h1 : 2 * (r : ℝ) * η ≤ 32 * (r : ℝ) ^ 3 * ε := by
          have : (r : ℝ) ≤ (r : ℝ) ^ 3 := by nlinarith only [hr4, hr2]
          nlinarith only [this, hηε, hr_pos, hε0]
        nlinarith only [h1, hη0]
      calc η ^ 2 / (32 * (r : ℝ) ^ 3 * ε) * C_t
          ≤ η / (2 * (r : ℝ)) * C_t := mul_le_mul_of_nonneg_right hrat hC0.le
        _ = η * C_t / (2 * (r : ℝ)) := by ring
  calc ((Finset.univ.filter (fun ω : LCoord K m C_int → Fin Q =>
          C_t * Real.exp (-((r - 1 : ℕ) : ℝ) * ε * (C_t / L_t)) + 2 * η * C_t < f ω)).card : ℝ)
      ≤ ((Finset.univ.filter (fun ω : LCoord K m C_int → Fin Q =>
          η * C_t ≤ |f ω - (∑ ω' : LCoord K m C_int → Fin Q, f ω') /
            (Fintype.card (LCoord K m C_int → Fin Q) : ℝ)|)).card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card hsub)
    _ ≤ 2 * Real.exp (-min ((η * C_t) ^ 2 / (4 * ((r : ℝ) ^ 3 * ε * C_t)))
          (η * C_t / (2 * (r : ℝ)))) *
          (Fintype.card (LCoord K m C_int → Fin Q) : ℝ) := hmc
    _ ≤ 2 * Real.exp (-(η ^ 2 / (32 * (r : ℝ) ^ 3 * ε)) * C_t) *
          (Fintype.card (LCoord K m C_int → Fin Q) : ℝ) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity))
          (Nat.cast_nonneg _)
        rw [Real.exp_le_exp]; linarith [hexp_cmp]

lemma col_deg_bad_bound {n m C_int r Q L_int : ℕ}
    (K : Finset (Finset (Fin n))) (L : Finset (Fin n) → Finset (Fin m))
    (hr : 4 ≤ r) (hQ : 0 < Q)
    (hunif : ∀ E ∈ K, E.card = r)
    (hlin : ∀ E ∈ K, ∀ F ∈ K, E ≠ F → (E ∩ F).card ≤ 1)
    (hL_card : ∀ E ∈ K, (L E).card = L_int)
    (hdeg : ∀ x c, (K.filter (fun B => x ∈ B ∧ c ∈ L B)).card ≤ C_int)
    (ε η L_t C_t : ℝ)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hη0 : 0 < η) (hηε : η ≤ ε) (hηε2 : η ≤ ε ^ 2)
    (hrε : (r : ℝ) * ε ≤ 1 / 8)
    (hC0 : 0 < C_t) (hCL : C_t ≤ L_t) (hC2 : 2 ≤ C_t)
    (hC_int_lo : C_t - 1 ≤ (C_int : ℝ)) (hC_int_le : (C_int : ℝ) ≤ C_t) (hC_int_pos : 1 ≤ C_int)
    (hL_int_lo : L_t - 1 ≤ (L_int : ℝ)) (hL_int_hi : (L_int : ℝ) ≤ L_t)
    (hQp_lo : (ε / L_t) * (1 - ε / L_t) ≤ 1 / (Q : ℝ))
    (hQp_hi : 1 / (Q : ℝ) ≤ ε / L_t) (hQ2 : 1 / (Q : ℝ) ≤ 1 / 2)
    (hL_big : 8 / η ≤ L_t)
    (x : Fin n) (c : Fin m) :
    ((Finset.univ.filter (fun ω : LCoord K m C_int → Fin Q =>
      C_t * (Real.exp (-((r - 1 : ℕ) : ℝ) * ε * (C_t / L_t)) * (1 - ε) +
        8 * (r : ℝ) * ε ^ 2 + 10 * η) <
        (((survEdges K L ω).filter (fun A =>
          x ∈ A ∧ ∃ hA : A ∈ K, c ∈ nextList K L ω ⟨A, hA⟩)).card : ℝ))).card : ℝ) ≤
      9 * Real.exp (-(η ^ 2 / (32 * (r : ℝ) ^ 3 * ε)) * C_t) *
        (Fintype.card (LCoord K m C_int → Fin Q) : ℝ) := by
  let E_F := Finset.univ.filter (fun ω : LCoord K m C_int → Fin Q =>
    C_t * Real.exp (-((r - 1 : ℕ) : ℝ) * ε * (C_t / L_t)) + 2 * η * C_t <
      ((extSurvVC K L x c ω).card : ℝ))
  let P_G : Finset ↥K → (LCoord K m C_int → Fin Q) → Prop := fun F ω =>
    F ⊆ incVC K L x c ∧
    (F.card : ℝ) * (1 - ε) + (8 * (r : ℝ) * ε ^ 2 + 8 * η) * C_t <
      ((uncoloredSub K L F (some c) ω).card : ℝ)
  let E_G := Finset.univ.filter (fun ω : LCoord K m C_int → Fin Q =>
    P_G (extSurvVC K L x c ω) ω)
  have hcov : Finset.univ.filter (fun ω : LCoord K m C_int → Fin Q =>
      C_t * (Real.exp (-((r - 1 : ℕ) : ℝ) * ε * (C_t / L_t)) * (1 - ε) +
        8 * (r : ℝ) * ε ^ 2 + 10 * η) <
        (((survEdges K L ω).filter (fun A =>
          x ∈ A ∧ ∃ hA : A ∈ K, c ∈ nextList K L ω ⟨A, hA⟩)).card : ℝ)) ⊆ E_F ∪ E_G := by
    intro ω hω
    have hbad := (Finset.mem_filter.mp hω).2
    by_contra hnot
    simp only [Finset.mem_union, not_or, E_F, E_G, P_G, Finset.mem_filter, Finset.mem_univ,
      true_and, not_lt, not_and] at hnot
    rcases hnot with ⟨hF_le, hG_le⟩
    have hG_le' := hG_le (Finset.filter_subset _ _)
    have hcard_surv : ((survEdges K L ω).filter (fun A =>
        x ∈ A ∧ ∃ hA : A ∈ K, c ∈ nextList K L ω ⟨A, hA⟩)).card ≤
        (uncoloredSub K L (extSurvVC K L x c ω) (some c) ω).card := by
      have hsub_im : (survEdges K L ω).filter (fun A =>
          x ∈ A ∧ ∃ hA : A ∈ K, c ∈ nextList K L ω ⟨A, hA⟩) ⊆
          (uncoloredSub K L (extSurvVC K L x c ω) (some c) ω).image Subtype.val := by
        intro A hA
        rcases Finset.mem_filter.mp hA with ⟨hAs, hxA, hAK, hc_nl⟩
        rcases Finset.mem_filter.mp hc_nl with ⟨hcL, hblk⟩
        rcases Finset.mem_filter.mp hAs with ⟨_, hnot⟩
        refine Finset.mem_image.mpr ⟨⟨A, hAK⟩, Finset.mem_filter.mpr ⟨?_, ?_⟩, rfl⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxA, hcL⟩, ?_⟩
          intro y hy e he
          exact hblk e (Finset.mem_biUnion.mpr ⟨y, Finset.mem_of_mem_erase hy, he⟩)
        · intro c' hc'
          exact hnot hAK c' (Finset.mem_of_mem_erase hc')
      exact (Finset.card_le_card hsub_im).trans Finset.card_image_le
    have hcard_surv' : (((survEdges K L ω).filter (fun A =>
        x ∈ A ∧ ∃ hA : A ∈ K, c ∈ nextList K L ω ⟨A, hA⟩)).card : ℝ) ≤
        ((uncoloredSub K L (extSurvVC K L x c ω) (some c) ω).card : ℝ) :=
      Nat.cast_le.mpr hcard_surv
    have h1 : ((extSurvVC K L x c ω).card : ℝ) * (1 - ε) ≤
        (C_t * Real.exp (-((r - 1 : ℕ) : ℝ) * ε * (C_t / L_t)) + 2 * η * C_t) * (1 - ε) :=
      mul_le_mul_of_nonneg_right hF_le (by linarith)
    have h2 : (2 * η * C_t) * (1 - ε) ≤ 2 * η * C_t := by
      have : 0 ≤ 2 * η * C_t * ε := by positivity
      linarith
    linarith [hbad, hcard_surv', hG_le', h1, h2]
  have hEF := colF_bad_bound K L hr hQ hunif hlin hdeg ε η L_t C_t
    hε0 hε1 hη0 hηε hrε hC0 hCL hC2 hC_int_lo hC_int_le hC_int_pos hQp_lo hQp_hi hQ2 hL_big x c
  have hEG : (E_G.card : ℝ) ≤ 7 * Real.exp (-(η ^ 2 / (32 * (r : ℝ) ^ 3 * ε)) * C_t) *
      (Fintype.card (LCoord K m C_int → Fin Q) : ℝ) := by
    refine (le_of_eq (congrArg (fun s : Finset _ => (s.card : ℝ))
      (by ext ω; simp only [E_G, Finset.mem_filter, Finset.mem_univ, true_and]))).trans
      (card_filter_cond_split hQ (extVC K L x c) (extSurvVC K L x c) ?_ P_G ?_
        (7 * Real.exp (-(η ^ 2 / (32 * (r : ℝ) ^ 3 * ε)) * C_t)) ?_)
    · intro ω₁ ω₂ hEq
      refine Finset.filter_congr fun A hA => forall₂_congr fun y hy => forall₂_congr fun e he => ?_
      rw [hEq e (Finset.mem_biUnion.mpr ⟨A, hA, Finset.mem_biUnion.mpr ⟨y, hy, he⟩⟩)]
    · intro F ω₁ ω₂ hEq
      by_cases hFsub : F ⊆ incVC K L x c
      · have hdisj := disjoint_depSubsetExcl_extVC (C_int := C_int) K L hlin x c F hFsub
        have hunc := uncoloredSub_dependsOn K L F (some c) ω₁ ω₂ fun e he =>
          hEq e (Finset.disjoint_left.mp hdisj he)
        simp only [P_G, hunc]
      · simp only [P_G, hFsub, false_and]
    · intro F
      by_cases hFsub : F ⊆ incVC K L x c
      · have hFx : ∀ A ∈ F, x ∈ A.1 := fun A hA => (Finset.mem_filter.mp (hFsub hA)).2.1
        have hFB : (F.card : ℝ) ≤ C_t := by
          have h1 : F.card ≤ C_int :=
            (Finset.card_le_card hFsub).trans ((card_incVC K L x c).le.trans (hdeg x c))
          exact (Nat.cast_le.mpr h1).trans hC_int_le
        refine (Nat.cast_le.mpr (Finset.card_le_card ?_)).trans
          (subset_colored_bad_bound K L hr hQ hunif hlin hL_card hdeg ε η L_t C_t C_t
            hε0 hε1 hη0 hηε hηε2 hC0 hCL le_rfl hC_int_le hC_int_pos hL_int_lo hL_int_hi
            hQp_lo hQp_hi hQ2 hL_big x F hFx hFB (some c))
        intro ω hω
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, P_G] at hω ⊢
        exact hω.2
      · refine (le_of_eq (congrArg (fun s : Finset _ => (s.card : ℝ))
          (by ext ω; simp [P_G, hFsub] : _ = (∅ : Finset (LCoord K m C_int → Fin Q))))).trans ?_
        simp only [Finset.card_empty, Nat.cast_zero]
        positivity
  have hcu : ((Finset.univ.filter (fun ω : LCoord K m C_int → Fin Q =>
      C_t * (Real.exp (-((r - 1 : ℕ) : ℝ) * ε * (C_t / L_t)) * (1 - ε) +
        8 * (r : ℝ) * ε ^ 2 + 10 * η) <
        (((survEdges K L ω).filter (fun A =>
          x ∈ A ∧ ∃ hA : A ∈ K, c ∈ nextList K L ω ⟨A, hA⟩)).card : ℝ))).card : ℝ) ≤
      (E_F.card : ℝ) + (E_G.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
  linarith [hcu, hEF, hEG]

def activeVC {n m : ℕ} (K : Finset (Finset (Fin n)))
    (L : Finset (Fin n) → Finset (Fin m)) : Finset (Fin n × Fin m) :=
  Finset.univ.filter (fun p => (incVC K L p.1 p.2).Nonempty)

lemma list_dep_deg_bound {n m C_int r L_int D_int : ℕ}
    (K : Finset (Finset (Fin n))) (L : Finset (Fin n) → Finset (Fin m))
    (hr : 4 ≤ r) (hC_pos : 1 ≤ C_int)
    (hunif : ∀ E ∈ K, E.card = r)
    (hL_card : ∀ E ∈ K, (L E).card = L_int)
    (hD_deg : ∀ x, (K.filter (fun A => x ∈ A)).card ≤ D_int)
    (hC_deg : ∀ x c, (K.filter (fun A => x ∈ A ∧ c ∈ L A)).card ≤ C_int)
    (hCL : C_int ≤ L_int) :
    let I := ↥K ⊕ Fin n ⊕ ↥(activeVC K L)
    let dep : I → Finset (LCoord K m C_int) := fun i =>
      match i with
      | Sum.inl A => depList K L A
      | Sum.inr (Sum.inl x) => depSubset K L (Finset.univ.filter (fun A : ↥K => x ∈ A.1))
      | Sum.inr (Sum.inr p) => depSubset K L (incVC K L p.1.1 p.1.2)
    ∀ i : I, ((Finset.univ : Finset I).filter (fun j => ¬ Disjoint (dep i) (dep j))).card ≤
      8 * r ^ 3 * (D_int + L_int + 1) ^ 5 := by
  intro I dep i
  set M := D_int + L_int + 1
  have hL_le : L_int ≤ M := by omega
  have hC_le : C_int ≤ M := by omega
  have hD_le : D_int ≤ M := by omega
  have h1_le : 1 ≤ M := by omega
  have hblk_le : ∀ (A : ↥K) (y : Fin n) (c : Fin m),
      (blockCoordNe K L (C_int := C_int) A y c).card ≤ C_int := fun A y c =>
    Finset.card_erase_le.trans (card_blockCoord K L y c (hC_deg y c)).le
  have hdepList_le : ∀ A : ↥K, (depList K L (C_int := C_int) A).card ≤ r * L_int * C_int := fun A => by
    calc (depList K L (C_int := C_int) A).card
        ≤ ∑ c ∈ L A.1, (edgeColorBlock K L (C_int := C_int) A c).card := Finset.card_biUnion_le
      _ ≤ ∑ _c ∈ L A.1, (r * C_int) := Finset.sum_le_sum fun c _ => by
          calc (edgeColorBlock K L (C_int := C_int) A c).card
              ≤ ∑ y ∈ A.1, (blockCoordNe K L (C_int := C_int) A y c).card := Finset.card_biUnion_le
            _ ≤ ∑ _y ∈ A.1, C_int := Finset.sum_le_sum fun y _ => hblk_le A y c
            _ = A.1.card * C_int := by simp
            _ = r * C_int := by rw [hunif A.1 A.2]
      _ = (L A.1).card * (r * C_int) := by simp
      _ = r * L_int * C_int := by rw [hL_card A.1 A.2]; ring
  have hdepEdge_le : ∀ A : ↥K, (depEdge K L (C_int := C_int) A).card ≤ 2 * r * L_int * C_int := fun A => by
    have h1 : (((L A.1).image (fun c => (Sum.inl (A, c) : LCoord K m C_int))).card) ≤ L_int :=
      Finset.card_image_le.trans (hL_card A.1 A.2).le
    have h2 : L_int ≤ r * L_int * C_int := by
      calc L_int = 1 * L_int * 1 := by ring
        _ ≤ r * L_int * C_int := Nat.mul_le_mul (Nat.mul_le_mul (by omega) le_rfl) hC_pos
    exact (Finset.card_union_le _ _).trans
      ((Nat.add_le_add h1 (hdepList_le A)).trans (by nlinarith [h2]))
  have hdep_i : (dep i).card ≤ 2 * r * M ^ 3 := by
    rcases i with A | x | p
    · have h1 := hdepList_le A
      have h2 : r * L_int * C_int ≤ r * M * M :=
        Nat.mul_le_mul (Nat.mul_le_mul le_rfl hL_le) hC_le
      have h3 : r * M * M ≤ 2 * r * M ^ 3 := by
        have hM1 : M ^ 2 ≤ M ^ 3 := Nat.pow_le_pow_right h1_le (by decide)
        nlinarith [hM1]
      exact h1.trans (h2.trans h3)
    · have hFx : (Finset.univ.filter (fun A : ↥K => x ∈ A.1)).card ≤ D_int := by
        have hbij : (Finset.univ.filter (fun A : ↥K => x ∈ A.1)).card =
            (K.filter (fun A => x ∈ A)).card := by
          refine Finset.card_bij (fun A _ => A.1) ?_ ?_ ?_
          · intro A hA; exact Finset.mem_filter.mpr ⟨A.2, (Finset.mem_filter.mp hA).2⟩
          · intro _ _ _ _ h; exact Subtype.ext h
          · intro A hA
            rcases Finset.mem_filter.mp hA with ⟨hAK, hx⟩
            exact ⟨⟨A, hAK⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
        rw [hbij]; exact hD_deg x
      calc (depSubset K L (C_int := C_int) (Finset.univ.filter (fun A : ↥K => x ∈ A.1))).card
          ≤ ∑ A ∈ Finset.univ.filter (fun A : ↥K => x ∈ A.1),
              (depEdge K L (C_int := C_int) A).card := Finset.card_biUnion_le
        _ ≤ ∑ _A ∈ Finset.univ.filter (fun A : ↥K => x ∈ A.1), (2 * r * L_int * C_int) :=
            Finset.sum_le_sum fun A _ => hdepEdge_le A
        _ = (Finset.univ.filter (fun A : ↥K => x ∈ A.1)).card * (2 * r * L_int * C_int) := by simp
        _ ≤ D_int * (2 * r * L_int * C_int) := Nat.mul_le_mul_right _ hFx
        _ ≤ M * (2 * r * M * M) :=
            Nat.mul_le_mul hD_le (Nat.mul_le_mul (Nat.mul_le_mul le_rfl hL_le) hC_le)
        _ = 2 * r * M ^ 3 := by ring
    · have hFvc : (incVC K L p.1.1 p.1.2).card ≤ C_int :=
        (card_incVC K L p.1.1 p.1.2).le.trans (hC_deg p.1.1 p.1.2)
      calc (depSubset K L (C_int := C_int) (incVC K L p.1.1 p.1.2)).card
          ≤ ∑ A ∈ incVC K L p.1.1 p.1.2, (depEdge K L (C_int := C_int) A).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _A ∈ incVC K L p.1.1 p.1.2, (2 * r * L_int * C_int) :=
            Finset.sum_le_sum fun A _ => hdepEdge_le A
        _ = (incVC K L p.1.1 p.1.2).card * (2 * r * L_int * C_int) := by simp
        _ ≤ C_int * (2 * r * L_int * C_int) := Nat.mul_le_mul_right _ hFvc
        _ ≤ M * (2 * r * M * M) :=
            Nat.mul_le_mul hC_le (Nat.mul_le_mul (Nat.mul_le_mul le_rfl hL_le) hC_le)
        _ = 2 * r * M ^ 3 := by ring
  have howner : ∀ e : LCoord K m C_int,
      ((Finset.univ : Finset ↥K).filter (fun A => e ∈ depEdge K L A)).card ≤ 2 * r * C_int := by
    intro e
    cases e with
    | inl q =>
      rcases q with ⟨B, c⟩
      have hsub : (Finset.univ : Finset ↥K).filter (fun A => Sum.inl (B, c) ∈ depEdge K L (C_int := C_int) A) ⊆
          insert B (B.1.biUnion (fun y => incVC K L y c)) := by
        intro A hA
        have hmem := (Finset.mem_filter.mp hA).2
        rcases Finset.mem_union.mp hmem with h1 | h2
        · rcases Finset.mem_image.mp h1 with ⟨_, _, hEq⟩
          exact Finset.mem_insert.mpr (Or.inl (congrArg Prod.fst (Sum.inl.inj hEq)))
        · simp only [depList, edgeColorBlock, Finset.mem_biUnion] at h2
          rcases h2 with ⟨c', hc'L, y, hyA, hblk⟩
          have hc' : c' = c := (coordColor_mem_blockCoordNe hblk).symm
          subst hc'
          have hblk' := Finset.mem_of_mem_erase hblk
          simp only [blockCoord, realVC, dummyCoord, Finset.mem_union, Finset.mem_image,
            Finset.mem_filter, Finset.mem_univ, true_and] at hblk'
          rcases hblk' with ⟨B', ⟨hyB', _⟩, hEq⟩ | ⟨_, _, hEq⟩
          · have hBB' : B' = B := congrArg Prod.fst (Sum.inl.inj hEq)
            subst hBB'
            exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
              ⟨y, hyB', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyA, hc'L⟩⟩)
          · exact (Sum.inl_ne_inr hEq.symm).elim
      calc ((Finset.univ : Finset ↥K).filter (fun A => Sum.inl (B, c) ∈ depEdge K L (C_int := C_int) A)).card
          ≤ (insert B (B.1.biUnion (fun y => incVC K L y c))).card := Finset.card_le_card hsub
        _ ≤ (B.1.biUnion (fun y => incVC K L y c)).card + 1 := Finset.card_insert_le _ _
        _ ≤ (∑ y ∈ B.1, (incVC K L y c).card) + 1 := Nat.add_le_add_right Finset.card_biUnion_le 1
        _ ≤ (∑ _y ∈ B.1, C_int) + 1 :=
            Nat.add_le_add_right (Finset.sum_le_sum fun y _ =>
              (card_incVC K L y c).le.trans (hC_deg y c)) 1
        _ = r * C_int + 1 := by simp [hunif B.1 B.2]
        _ ≤ 2 * r * C_int := by nlinarith [hr, hC_pos]
    | inr q =>
      rcases q with ⟨y, c, j⟩
      have hsub : (Finset.univ : Finset ↥K).filter
          (fun A => Sum.inr (y, c, j) ∈ depEdge K L (C_int := C_int) A) ⊆ incVC K L y c := by
        intro A hA
        have hmem := (Finset.mem_filter.mp hA).2
        rcases Finset.mem_union.mp hmem with h1 | h2
        · rcases Finset.mem_image.mp h1 with ⟨_, _, hEq⟩
          exact (Sum.inl_ne_inr hEq).elim
        · simp only [depList, edgeColorBlock, Finset.mem_biUnion] at h2
          rcases h2 with ⟨c', hc'L, y', hy'A, hblk⟩
          have hblk' := Finset.mem_of_mem_erase hblk
          simp only [blockCoord, realVC, dummyCoord, Finset.mem_union, Finset.mem_image] at hblk'
          rcases hblk' with ⟨_, _, hEq⟩ | ⟨_, _, hEq⟩
          · exact (Sum.inl_ne_inr hEq).elim
          · have hy_eq : y' = y := congrArg Prod.fst (Sum.inr.inj hEq)
            have hc_eq : c' = c := congrArg (fun p : Fin n × Fin m × Fin C_int => p.2.1) (Sum.inr.inj hEq)
            subst hy_eq; subst hc_eq
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy'A, hc'L⟩
      exact ((Finset.card_le_card hsub).trans ((card_incVC K L y c).le.trans (hC_deg y c))).trans
        (by nlinarith [hr])
  have hhit_e : ∀ e : LCoord K m C_int,
      ((Finset.univ : Finset I).filter (fun j => e ∈ dep j)).card ≤ 4 * r ^ 2 * M ^ 2 := by
    intro e
    let own := (Finset.univ : Finset ↥K).filter (fun A => e ∈ depEdge K L A)
    have hown_card : own.card ≤ 2 * r * C_int := howner e
    let S1 : Finset I := own.image Sum.inl
    let S2 : Finset I := (own.biUnion (fun A => A.1)).image (fun x => Sum.inr (Sum.inl x))
    let S3 : Finset I := (Finset.univ : Finset ↥(activeVC K L)).filter
      (fun p => ∃ A ∈ own, p.1.1 ∈ A.1 ∧ p.1.2 ∈ L A.1) |>.image (fun p => Sum.inr (Sum.inr p))
    have hcov : (Finset.univ : Finset I).filter (fun j => e ∈ dep j) ⊆ S1 ∪ S2 ∪ S3 := by
      intro j hj
      have hmem := (Finset.mem_filter.mp hj).2
      rcases j with A | x | p
      · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨A, ?_, rfl⟩))
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_union_right _ hmem⟩
      · simp only [dep, depSubset, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
          true_and] at hmem
        rcases hmem with ⟨A, hxA, hAe⟩
        refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, ?_, rfl⟩))
        exact Finset.mem_biUnion.mpr ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAe⟩, hxA⟩
      · simp only [dep, depSubset, incVC, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
          true_and] at hmem
        rcases hmem with ⟨A, ⟨hxA, hcA⟩, hAe⟩
        refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, ?_, rfl⟩)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, A,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAe⟩, hxA, hcA⟩
    have hS1 : S1.card ≤ 2 * r * C_int := Finset.card_image_le.trans hown_card
    have hS2 : S2.card ≤ 2 * r ^ 2 * C_int := by
      calc S2.card ≤ (own.biUnion (fun A => A.1)).card := Finset.card_image_le
        _ ≤ ∑ A ∈ own, A.1.card := Finset.card_biUnion_le
        _ = own.card * r := by
            rw [Finset.sum_congr rfl fun A _ => hunif A.1 A.2]; simp
        _ ≤ (2 * r * C_int) * r := Nat.mul_le_mul_right r hown_card
        _ = 2 * r ^ 2 * C_int := by ring
    have hS3 : S3.card ≤ 2 * r ^ 2 * L_int * C_int := by
      have hsub3 : ((Finset.univ : Finset ↥(activeVC K L)).filter
          (fun p => ∃ A ∈ own, p.1.1 ∈ A.1 ∧ p.1.2 ∈ L A.1)).image Subtype.val ⊆
          own.biUnion (fun A => A.1 ×ˢ L A.1) := by
        intro q hq
        rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
        rcases (Finset.mem_filter.mp hp).2 with ⟨A, hAown, hxA, hcA⟩
        exact Finset.mem_biUnion.mpr ⟨A, hAown, Finset.mem_product.mpr ⟨hxA, hcA⟩⟩
      have hcard3 : ((Finset.univ : Finset ↥(activeVC K L)).filter
          (fun p => ∃ A ∈ own, p.1.1 ∈ A.1 ∧ p.1.2 ∈ L A.1)).card ≤
          (own.biUnion (fun A => A.1 ×ˢ L A.1)).card := by
        rw [← Finset.card_image_of_injective _ Subtype.val_injective]
        exact Finset.card_le_card hsub3
      calc S3.card
          ≤ ((Finset.univ : Finset ↥(activeVC K L)).filter
              (fun p => ∃ A ∈ own, p.1.1 ∈ A.1 ∧ p.1.2 ∈ L A.1)).card := Finset.card_image_le
        _ ≤ (own.biUnion (fun A => A.1 ×ˢ L A.1)).card := hcard3
        _ ≤ ∑ A ∈ own, (A.1 ×ˢ L A.1).card := Finset.card_biUnion_le
        _ = own.card * (r * L_int) := by
            rw [Finset.sum_congr rfl fun A _ => by
              rw [Finset.card_product, hunif A.1 A.2, hL_card A.1 A.2]]
            simp
        _ ≤ (2 * r * C_int) * (r * L_int) := Nat.mul_le_mul_right _ hown_card
        _ = 2 * r ^ 2 * L_int * C_int := by ring
    have htot : ((Finset.univ : Finset I).filter (fun j => e ∈ dep j)).card ≤
        2 * r * C_int + 2 * r ^ 2 * C_int + 2 * r ^ 2 * L_int * C_int := by
      calc _ ≤ (S1 ∪ S2 ∪ S3).card := Finset.card_le_card hcov
        _ ≤ (S1 ∪ S2).card + S3.card := Finset.card_union_le _ _
        _ ≤ S1.card + S2.card + S3.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
        _ ≤ _ := Nat.add_le_add (Nat.add_le_add hS1 hS2) hS3
    have h1 : 2 * r * C_int ≤ r ^ 2 * M ^ 2 := by
      have hC_M2 : C_int ≤ M ^ 2 := hC_le.trans (by nlinarith [h1_le])
      have h2r : 2 * r ≤ r ^ 2 := by nlinarith [hr]
      exact Nat.mul_le_mul h2r hC_M2
    have h2 : 2 * r ^ 2 * C_int ≤ r ^ 2 * M ^ 2 := by
      have hCM : C_int + 1 ≤ M := by omega
      have : 2 * C_int ≤ M ^ 2 := by nlinarith [hCM]
      nlinarith [this]
    have h3 : 2 * r ^ 2 * L_int * C_int ≤ 2 * r ^ 2 * M ^ 2 := by
      have : L_int * C_int ≤ M ^ 2 := by
        calc L_int * C_int ≤ M * M := Nat.mul_le_mul hL_le hC_le
          _ = M ^ 2 := by ring
      nlinarith [this]
    linarith [htot, h1, h2, h3,
      show r ^ 2 * M ^ 2 + r ^ 2 * M ^ 2 + 2 * r ^ 2 * M ^ 2 = 4 * r ^ 2 * M ^ 2 by ring]
  have hnd_sub : (Finset.univ : Finset I).filter (fun j => ¬ Disjoint (dep i) (dep j)) ⊆
      (dep i).biUnion (fun e => (Finset.univ : Finset I).filter (fun j => e ∈ dep j)) := by
    intro j hj
    have hnd := (Finset.mem_filter.mp hj).2
    rw [Finset.not_disjoint_iff] at hnd
    rcases hnd with ⟨e, hei, hej⟩
    exact Finset.mem_biUnion.mpr ⟨e, hei, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hej⟩⟩
  calc ((Finset.univ : Finset I).filter (fun j => ¬ Disjoint (dep i) (dep j))).card
      ≤ ((dep i).biUnion (fun e => (Finset.univ : Finset I).filter (fun j => e ∈ dep j))).card :=
        Finset.card_le_card hnd_sub
    _ ≤ ∑ e ∈ dep i, ((Finset.univ : Finset I).filter (fun j => e ∈ dep j)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _e ∈ dep i, (4 * r ^ 2 * M ^ 2) := Finset.sum_le_sum fun e _ => hhit_e e
    _ = (dep i).card * (4 * r ^ 2 * M ^ 2) := by simp
    _ ≤ (2 * r * M ^ 3) * (4 * r ^ 2 * M ^ 2) := Nat.mul_le_mul_right _ hdep_i
    _ = 8 * r ^ 3 * M ^ 5 := by ring

theorem list_nibble_round {n m r : ℕ} (hr : 4 ≤ r) (hm : 0 < m)
    (K : Finset (Finset (Fin n))) (L : Finset (Fin n) → Finset (Fin m))
    (hunif : ∀ E ∈ K, E.card = r)
    (hlin : ∀ E ∈ K, ∀ F ∈ K, E ≠ F → (E ∩ F).card ≤ 1)
    (ε η D_t L_t C_t : ℝ)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hη0 : 0 < η) (hηε : η ≤ ε) (hηε2 : η ≤ ε ^ 2)
    (hrε : (r : ℝ) * ε ≤ 1 / 8)
    (hC0 : 0 < C_t) (hCD : C_t ≤ D_t) (hCL : C_t ≤ L_t) (hC2 : 2 ≤ C_t)
    (hL_big : 8 / η ≤ L_t)
    (hD_deg : ∀ x, ((K.filter (fun A => x ∈ A)).card : ℝ) ≤ D_t)
    (hL_ge : ∀ A ∈ K, L_t ≤ ((L A).card : ℝ))
    (hC_deg : ∀ x c, ((K.filter (fun A => x ∈ A ∧ c ∈ L A)).card : ℝ) ≤ C_t)
    (hLLL : 36 * Real.exp (-(η ^ 2 / (32 * (r : ℝ) ^ 3 * ε)) * C_t) *
      ((8 * r ^ 3 * (Nat.floor D_t + Nat.floor L_t + 1) ^ 5 : ℕ) + 1 : ℝ) ≤ 1) :
    ∃ (K' : Finset (Finset (Fin n))) (L' : Finset (Fin n) → Finset (Fin m))
      (col : Finset (Fin n) → Fin m),
      K' ⊆ K ∧
      (∀ A ∈ K \ K', col A ∈ L A) ∧
      (∀ A ∈ K \ K', ∀ B ∈ K \ K', A ≠ B → (A ∩ B).Nonempty → col A ≠ col B) ∧
      (∀ A ∈ K', L' A ⊆ L A) ∧
      (∀ A ∈ K', ∀ B ∈ K \ K', (A ∩ B).Nonempty → col B ∉ L' A) ∧
      (∀ x, ((K'.filter (fun A => x ∈ A)).card : ℝ) ≤
        D_t * (1 - ε + 8 * (r : ℝ) * ε ^ 2 + 8 * η)) ∧
      (∀ A ∈ K', L_t * (Real.exp (-(r : ℝ) * ε * (C_t / L_t)) - 2 * η) ≤ ((L' A).card : ℝ)) ∧
      (∀ x c, ((K'.filter (fun A => x ∈ A ∧ c ∈ L' A)).card : ℝ) ≤
        C_t * (Real.exp (-((r - 1 : ℕ) : ℝ) * ε * (C_t / L_t)) * (1 - ε) +
          8 * (r : ℝ) * ε ^ 2 + 10 * η)) := by
  have hL0 : 0 < L_t := lt_of_lt_of_le hC0 hCL
  have hD0 : 0 < D_t := lt_of_lt_of_le hC0 hCD
  let L_int : ℕ := Nat.floor L_t
  let C_int : ℕ := Nat.floor C_t
  let D_int : ℕ := Nat.floor D_t
  have hL_int_hi : (L_int : ℝ) ≤ L_t := Nat.floor_le hL0.le
  have hL_int_lo : L_t - 1 ≤ (L_int : ℝ) := by linarith [Nat.lt_floor_add_one L_t]
  have hC_int_le : (C_int : ℝ) ≤ C_t := Nat.floor_le hC0.le
  have hC_int_lo : C_t - 1 ≤ (C_int : ℝ) := by linarith [Nat.lt_floor_add_one C_t]
  have hC_int_pos : 1 ≤ C_int := Nat.le_floor (by norm_num; linarith [hC2])
  have hCL_int : C_int ≤ L_int := Nat.floor_mono hCL
  have hD_deg_nat : ∀ x, (K.filter (fun A => x ∈ A)).card ≤ D_int :=
    fun x => Nat.le_floor (hD_deg x)
  
  have htrim_ex : ∀ A ∈ K, ∃ S ⊆ L A, S.card = L_int := fun A hA =>
    Finset.exists_subset_card_eq (by
      have h1 : (L_int : ℝ) ≤ ((L A).card : ℝ) := hL_int_hi.trans (hL_ge A hA)
      exact_mod_cast h1)
  let L0 : Finset (Fin n) → Finset (Fin m) := fun A =>
    if hA : A ∈ K then Classical.choose (htrim_ex A hA) else ∅
  have hL0_sub : ∀ A ∈ K, L0 A ⊆ L A := fun A hA => by
    simp only [L0, dif_pos hA]; exact (Classical.choose_spec (htrim_ex A hA)).1
  have hL0_card : ∀ A ∈ K, (L0 A).card = L_int := fun A hA => by
    simp only [L0, dif_pos hA]; exact (Classical.choose_spec (htrim_ex A hA)).2
  have hC_deg0 : ∀ x c, (K.filter (fun A => x ∈ A ∧ c ∈ L0 A)).card ≤ C_int := fun x c => by
    have hsub : K.filter (fun A => x ∈ A ∧ c ∈ L0 A) ⊆ K.filter (fun A => x ∈ A ∧ c ∈ L A) := by
      intro A hA
      rcases Finset.mem_filter.mp hA with ⟨hAK, hx, hc⟩
      exact Finset.mem_filter.mpr ⟨hAK, hx, hL0_sub A hAK hc⟩
    exact (Finset.card_le_card hsub).trans (Nat.le_floor (hC_deg x c))
  let Q : ℕ := Nat.floor (L_t / ε) + 1
  have hQ : 0 < Q := Nat.succ_pos _
  have hQ_gt : L_t / ε < (Q : ℝ) := by
    simp only [Q, Nat.cast_add, Nat.cast_one]; exact Nat.lt_floor_add_one (L_t / ε)
  have hQ_le : (Q : ℝ) ≤ L_t / ε + 1 := by
    simp only [Q, Nat.cast_add, Nat.cast_one]
    linarith [Nat.floor_le (div_nonneg hL0.le hε0.le)]
  have hQp_hi : 1 / (Q : ℝ) ≤ ε / L_t := by
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr hQ) hL0, one_mul]
    have := (div_lt_iff₀ hε0).mp hQ_gt
    linarith
  have hQp_lo : (ε / L_t) * (1 - ε / L_t) ≤ 1 / (Q : ℝ) := by
    have hQpos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
    rw [le_div_iff₀ hQpos]
    calc (ε / L_t) * (1 - ε / L_t) * (Q : ℝ)
        ≤ (ε / L_t) * (1 - ε / L_t) * (L_t / ε + 1) := by
          have hL_eta : 8 ≤ η * L_t := by
            have := mul_le_mul_of_nonneg_left hL_big hη0.le
            have hc : η * (8 / η) = 8 := by field_simp
            linarith
          have hεL : ε / L_t ≤ 1 := (div_le_one hL0).mpr (by nlinarith only [hL_eta, hηε, hε1, hL0, hη0])
          exact mul_le_mul_of_nonneg_left hQ_le (mul_nonneg (by positivity) (by linarith))
      _ = 1 - (ε / L_t) ^ 2 := by field_simp; ring
      _ ≤ 1 := by linarith [sq_nonneg (ε / L_t)]
  have hQ2 : 1 / (Q : ℝ) ≤ 1 / 2 := by
    have hL_eta : 8 ≤ η * L_t := by
      have := mul_le_mul_of_nonneg_left hL_big hη0.le
      have hc : η * (8 / η) = 8 := by field_simp
      linarith
    have hεL : ε / L_t ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hL0 two_pos]; nlinarith only [hL_eta, hηε, hε1, hL0, hη0]
    exact hQp_hi.trans hεL
  have hrε2 : (r : ℝ) * ε ^ 2 ≤ 1 := by
    have : (r : ℝ) * ε * ε ≤ (1 / 8) * (1 / 2) := mul_le_mul hrε hε1 hε0.le (by positivity)
    linarith [show (r : ℝ) * ε * ε = (r : ℝ) * ε ^ 2 by ring]
  let I := ↥K ⊕ Fin n ⊕ ↥(activeVC K L0)
  let dep : I → Finset (LCoord K m C_int) := fun i =>
    match i with
    | Sum.inl A => depList K L0 A
    | Sum.inr (Sum.inl x) => depSubset K L0 (Finset.univ.filter (fun A : ↥K => x ∈ A.1))
    | Sum.inr (Sum.inr p) => depSubset K L0 (incVC K L0 p.1.1 p.1.2)
  let Bad : I → Finset (LCoord K m C_int → Fin Q) := fun i =>
    match i with
    | Sum.inl A => Finset.univ.filter (fun ω =>
        ((nextList K L0 ω A).card : ℝ) <
          L_t * (Real.exp (-(r : ℝ) * ε * (C_t / L_t)) - 2 * η))
    | Sum.inr (Sum.inl x) => Finset.univ.filter (fun ω =>
        (((Finset.univ.filter (fun A : ↥K => x ∈ A.1)).card : ℝ) * (1 - ε) +
          (8 * (r : ℝ) * ε ^ 2 + 8 * η) * D_t) <
          ((uncoloredSub K L0 (Finset.univ.filter (fun A : ↥K => x ∈ A.1)) none ω).card : ℝ))
    | Sum.inr (Sum.inr p) => Finset.univ.filter (fun ω =>
        C_t * (Real.exp (-((r - 1 : ℕ) : ℝ) * ε * (C_t / L_t)) * (1 - ε) +
          8 * (r : ℝ) * ε ^ 2 + 10 * η) <
          (((survEdges K L0 ω).filter (fun A =>
            p.1.1 ∈ A ∧ ∃ hA : A ∈ K, p.1.2 ∈ nextList K L0 ω ⟨A, hA⟩)).card : ℝ))
  have hDep : ∀ i : I, DependsOn (dep i) (Bad i) := by
    intro i ω₁ ω₂ hEq
    rcases i with A | x | p
    · have hnl : nextList K L0 ω₁ A = nextList K L0 ω₂ A := by
        refine Finset.filter_congr fun c hc => forall₂_congr fun e he => ?_
        rw [hEq e (Finset.mem_biUnion.mpr ⟨c, hc, he⟩)]
      simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and, hnl]
    · have hsub : depSubsetExcl K L0 (C_int := C_int)
          (Finset.univ.filter (fun A : ↥K => x ∈ A.1)) none ⊆
          dep (Sum.inr (Sum.inl x)) := by
        intro e he
        simp only [depSubsetExcl, dep, depSubset, depEdge, depList, listSub,
          Finset.mem_biUnion, Finset.mem_union] at he ⊢
        exact he
      have hunc := uncoloredSub_dependsOn K L0 (Finset.univ.filter (fun A : ↥K => x ∈ A.1))
        none ω₁ ω₂ (fun e he => hEq e (hsub he))
      simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and, hunc]
    · have hfilt : (survEdges K L0 ω₁).filter (fun A =>
          p.1.1 ∈ A ∧ ∃ hA : A ∈ K, p.1.2 ∈ nextList K L0 ω₁ ⟨A, hA⟩) =
        (survEdges K L0 ω₂).filter (fun A =>
          p.1.1 ∈ A ∧ ∃ hA : A ∈ K, p.1.2 ∈ nextList K L0 ω₂ ⟨A, hA⟩) := by
        ext A
        simp only [survEdges, nextList, Finset.mem_filter]
        constructor <;> rintro ⟨⟨hAK, hnot⟩, hxA, _, hcL, hblk⟩
        · have hAinc : (⟨A, hAK⟩ : ↥K) ∈ incVC K L0 p.1.1 p.1.2 :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxA, hcL⟩
          have hmem_edge : ∀ e ∈ depEdge K L0 (C_int := C_int) ⟨A, hAK⟩, ω₁ e = ω₂ e :=
            fun e he => hEq e (Finset.mem_biUnion.mpr ⟨⟨A, hAK⟩, hAinc, he⟩)
          refine ⟨⟨hAK, fun hAK' c hc hcol => hnot hAK' c hc ?_⟩, hxA, hAK, hcL, fun e he => ?_⟩
          · refine ⟨hcol.1, ?_, ?_, ?_⟩
            · rw [hmem_edge _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨c, hcol.1, rfl⟩))]
              exact hcol.2.1
            · intro c' hc' hne
              rw [hmem_edge _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨c', hc', rfl⟩))]
              exact hcol.2.2.1 c' hc' hne
            · intro e he
              rw [hmem_edge _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨c, hcol.1, he⟩))]
              exact hcol.2.2.2 e he
          · rw [← hmem_edge _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p.1.2, hcL, he⟩))]
            exact hblk e he
        · have hAinc : (⟨A, hAK⟩ : ↥K) ∈ incVC K L0 p.1.1 p.1.2 :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxA, hcL⟩
          have hmem_edge : ∀ e ∈ depEdge K L0 (C_int := C_int) ⟨A, hAK⟩, ω₁ e = ω₂ e :=
            fun e he => hEq e (Finset.mem_biUnion.mpr ⟨⟨A, hAK⟩, hAinc, he⟩)
          refine ⟨⟨hAK, fun hAK' c hc hcol => hnot hAK' c hc ?_⟩, hxA, hAK, hcL, fun e he => ?_⟩
          · refine ⟨hcol.1, ?_, ?_, ?_⟩
            · rw [← hmem_edge _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨c, hcol.1, rfl⟩))]
              exact hcol.2.1
            · intro c' hc' hne
              rw [← hmem_edge _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨c', hc', rfl⟩))]
              exact hcol.2.2.1 c' hc' hne
            · intro e he
              rw [← hmem_edge _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨c, hcol.1, he⟩))]
              exact hcol.2.2.2 e he
          · rw [hmem_edge _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p.1.2, hcL, he⟩))]
            exact hblk e he
      simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and, hfilt]
  let p_bad : ℝ := 9 * Real.exp (-(η ^ 2 / (32 * (r : ℝ) ^ 3 * ε)) * C_t)
  have hProb : ∀ i : I, ((Bad i).card : ℝ) ≤ p_bad * (Fintype.card (LCoord K m C_int → Fin Q) : ℝ) := by
    intro i
    rcases i with A | x | p
    · have hb := list_bad_bound K L0 hr hQ hunif hlin hL0_card hC_deg0 ε η L_t C_t
        hε0 hη0 hηε hrε2 hC0 hCL hC_int_le hL_int_lo hL_int_hi hQp_hi hQ2
        (by linarith [hL_big, show 2 / η ≤ 8 / η by exact div_le_div_of_nonneg_right (by norm_num) hη0.le]) A
      have h29 : (2 : ℝ) * Real.exp (-(η ^ 2 / (32 * (r : ℝ) ^ 3 * ε)) * C_t) ≤ p_bad := by
        simp only [p_bad]; linarith [Real.exp_pos (-(η ^ 2 / (32 * (r : ℝ) ^ 3 * ε)) * C_t)]
      exact hb.trans (mul_le_mul_of_nonneg_right h29 (Nat.cast_nonneg _))
    · have hFx : ∀ A ∈ Finset.univ.filter (fun A : ↥K => x ∈ A.1), x ∈ A.1 :=
        fun _ hA => (Finset.mem_filter.mp hA).2
      have hFB : ((Finset.univ.filter (fun A : ↥K => x ∈ A.1)).card : ℝ) ≤ D_t := by
        have hbij : (Finset.univ.filter (fun A : ↥K => x ∈ A.1)).card =
            (K.filter (fun A => x ∈ A)).card := by
          refine Finset.card_bij (fun A _ => A.1) ?_ ?_ ?_
          · intro A hA; exact Finset.mem_filter.mpr ⟨A.2, (Finset.mem_filter.mp hA).2⟩
          · intro _ _ _ _ h; exact Subtype.ext h
          · intro A hA
            rcases Finset.mem_filter.mp hA with ⟨hAK, hx⟩
            exact ⟨⟨A, hAK⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
        rw [hbij]; exact hD_deg x
      have hb := subset_colored_bad_bound K L0 hr hQ hunif hlin hL0_card hC_deg0 ε η L_t C_t D_t
        hε0 hε1 hη0 hηε hηε2 hC0 hCL hCD hC_int_le hC_int_pos hL_int_lo hL_int_hi
        hQp_lo hQp_hi hQ2 hL_big x _ hFx hFB none
      have h79 : (7 : ℝ) * Real.exp (-(η ^ 2 / (32 * (r : ℝ) ^ 3 * ε)) * C_t) ≤ p_bad := by
        simp only [p_bad]; linarith [Real.exp_pos (-(η ^ 2 / (32 * (r : ℝ) ^ 3 * ε)) * C_t)]
      exact hb.trans (mul_le_mul_of_nonneg_right h79 (Nat.cast_nonneg _))
    · exact col_deg_bad_bound K L0 hr hQ hunif hlin hL0_card hC_deg0 ε η L_t C_t
        hε0 hε1 hη0 hηε hηε2 hrε hC0 hCL hC2 hC_int_lo hC_int_le hC_int_pos hL_int_lo hL_int_hi
        hQp_lo hQp_hi hQ2 hL_big p.1.1 p.1.2
  have hDeg := list_dep_deg_bound K L0 hr hC_int_pos hunif hL0_card hD_deg_nat hC_deg0 hCL_int
  have hLLL' : 4 * p_bad * ((8 * r ^ 3 * (D_int + L_int + 1) ^ 5 : ℕ) + 1 : ℝ) ≤ 1 := by
    simpa only [p_bad, D_int, L_int, show 4 * (9 * Real.exp (-(η ^ 2 / (32 * (r : ℝ) ^ 3 * ε)) * C_t)) =
      36 * Real.exp (-(η ^ 2 / (32 * (r : ℝ) ^ 3 * ε)) * C_t) by ring] using hLLL
  have : Nonempty (Fin Q) := ⟨⟨0, hQ⟩⟩
  obtain ⟨ω, hω⟩ := lll_of_dependsOn Bad dep p_bad (8 * r ^ 3 * (D_int + L_int + 1) ^ 5)
    (by positivity) hLLL' hDep hProb (fun i => by
      refine (Finset.card_le_card ?_).trans (hDeg i)
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact hj.2)
  refine ⟨survEdges K L0 ω,
    fun A => if hA : A ∈ K then nextList K L0 ω ⟨A, hA⟩ else ∅,
    roundColoring K L0 hm ω,
    Finset.filter_subset _ _, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro A hA
    rcases roundColoring_isColored K L0 hm ω hA with ⟨hAK, hcol⟩
    exact hL0_sub A hAK hcol.1
  · intro A hA B hB hAB hinter
    rcases roundColoring_isColored K L0 hm ω hA with ⟨hAK, hcolA⟩
    rcases roundColoring_isColored K L0 hm ω hB with ⟨hBK, hcolB⟩
    exact isColored_proper K L0 ω (fun h => hAB (congrArg Subtype.val h)) hinter hcolA hcolB
  · intro A hA
    have hAK : A ∈ K := Finset.filter_subset _ _ hA
    simp only [dif_pos hAK]
    exact (Finset.filter_subset _ _).trans (hL0_sub A hAK)
  · intro A hA B hB hinter
    have hAK : A ∈ K := Finset.filter_subset _ _ hA
    rcases roundColoring_isColored K L0 hm ω hB with ⟨hBK, hcolB⟩
    have hAB : (⟨A, hAK⟩ : ↥K) ≠ ⟨B, hBK⟩ := fun h => by
      have hEq : A = B := congrArg Subtype.val h
      exact (Finset.mem_sdiff.mp hB).2 (hEq ▸ hA)
    simp only [dif_pos hAK]
    exact isColored_disjoint_nextList K L0 ω hAB hinter hcolB
  · intro x
    have hgood := hω (Sum.inr (Sum.inl x))
    simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hgood
    have hsub_eq : ((survEdges K L0 ω).filter (fun A => x ∈ A)).card =
        (uncoloredSub K L0 (Finset.univ.filter (fun A : ↥K => x ∈ A.1)) none ω).card := by
      refine Finset.card_bij (fun A hA => ⟨A, (Finset.mem_filter.mp (Finset.mem_filter.mp hA).1).1⟩)
        ?_ ?_ ?_
      · intro A hA
        rcases Finset.mem_filter.mp hA with ⟨hAs, hxA⟩
        rcases Finset.mem_filter.mp hAs with ⟨hAK, hnot⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxA⟩,
          fun c' hc' => hnot hAK c' hc'⟩
      · intro A₁ _ A₂ _ h; exact congrArg Subtype.val h
      · intro A hA
        rcases Finset.mem_filter.mp hA with ⟨hAx, hnot⟩
        exact ⟨A.1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨A.2, fun _ c' hc' => hnot c' hc'⟩, (Finset.mem_filter.mp hAx).2⟩, Subtype.ext rfl⟩
    have hFx_le : ((Finset.univ.filter (fun A : ↥K => x ∈ A.1)).card : ℝ) ≤ D_t := by
      have hbij : (Finset.univ.filter (fun A : ↥K => x ∈ A.1)).card =
          (K.filter (fun A => x ∈ A)).card := by
        refine Finset.card_bij (fun A _ => A.1) ?_ ?_ ?_
        · intro A hA; exact Finset.mem_filter.mpr ⟨A.2, (Finset.mem_filter.mp hA).2⟩
        · intro _ _ _ _ h; exact Subtype.ext h
        · intro A hA
          rcases Finset.mem_filter.mp hA with ⟨hAK, hx⟩
          exact ⟨⟨A, hAK⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
      rw [hbij]; exact hD_deg x
    rw [hsub_eq]
    have h1 : ((Finset.univ.filter (fun A : ↥K => x ∈ A.1)).card : ℝ) * (1 - ε) ≤ D_t * (1 - ε) :=
      mul_le_mul_of_nonneg_right hFx_le (by linarith)
    linarith [hgood, h1]
  · intro A hA
    have hAK : A ∈ K := Finset.filter_subset _ _ hA
    have hgood := hω (Sum.inl ⟨A, hAK⟩)
    simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hgood
    simpa only [dif_pos hAK] using hgood
  · intro x c
    by_cases hact : (x, c) ∈ activeVC K L0
    · have hgood := hω (Sum.inr (Sum.inr ⟨(x, c), hact⟩))
      simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hgood
      have hfeq : (survEdges K L0 ω).filter (fun A => x ∈ A ∧
          c ∈ (if hA : A ∈ K then nextList K L0 ω ⟨A, hA⟩ else ∅)) =
          (survEdges K L0 ω).filter (fun A => x ∈ A ∧ ∃ hA : A ∈ K, c ∈ nextList K L0 ω ⟨A, hA⟩) := by
        refine Finset.filter_congr fun A hA => and_congr_right fun _ => ?_
        have hAK : A ∈ K := Finset.filter_subset _ _ hA
        simp only [dif_pos hAK]
        exact ⟨fun hc => ⟨hAK, hc⟩, fun ⟨_, hc⟩ => hc⟩
      rw [hfeq]
      exact hgood
    · have hemp : (survEdges K L0 ω).filter (fun A => x ∈ A ∧
          c ∈ (if hA : A ∈ K then nextList K L0 ω ⟨A, hA⟩ else ∅)) = ∅ := by
        ext A
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro hAs hxA hc
        have hAK : A ∈ K := Finset.filter_subset _ _ hAs
        simp only [dif_pos hAK] at hc
        have hcL0 : c ∈ L0 A := (Finset.mem_filter.mp hc).1
        exact hact (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          ⟨⟨A, hAK⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxA, hcL0⟩⟩⟩)
      rw [hemp, Finset.card_empty, Nat.cast_zero]
      have h1 : 0 ≤ Real.exp (-((r - 1 : ℕ) : ℝ) * ε * (C_t / L_t)) * (1 - ε) :=
        mul_nonneg (Real.exp_pos _).le (by linarith)
      have h2 : 0 ≤ 8 * (r : ℝ) * ε ^ 2 + 10 * η := by positivity
      nlinarith only [hC0, h1, h2]

end ListNibbleRound

section UniformListColoring

lemma meet_le {n : ℕ} (H : Finset (Finset (Fin n))) (A : Finset (Fin n))
    (d : ℕ) (hd : ∀ i ∈ A, (H.filter (fun B => i ∈ B)).card ≤ d) :
    (H.filter (fun B => (A ∩ B).Nonempty)).card ≤ A.card * d := by
  have heq : H.filter (fun B => (A ∩ B).Nonempty) =
      A.biUnion (fun i => H.filter (fun B => i ∈ B)) := by
    ext B
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.Nonempty, Finset.mem_inter]
    constructor
    · rintro ⟨hB, i, hiA, hiB⟩; exact ⟨i, hiA, hB, hiB⟩
    · rintro ⟨i, hiA, hB, hiB⟩; exact ⟨hB, i, hiA, hiB⟩
  rw [heq]
  calc (A.biUnion (fun i => H.filter (fun B => i ∈ B))).card
      ≤ ∑ i ∈ A, (H.filter (fun B => i ∈ B)).card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ A, d := Finset.sum_le_sum hd
    _ = A.card * d := by simp

lemma greedy {n m : ℕ} (H : Finset (Finset (Fin n))) (L : Finset (Fin n) → Finset (Fin m))
    (hm : 0 < m)
    (hL : ∀ A ∈ H, ((H.erase A).filter (fun B => (A ∩ B).Nonempty)).card < (L A).card) :
    ∃ c : Finset (Fin n) → Fin m,
      (∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).Nonempty → c A ≠ c B) ∧ ∀ A ∈ H, c A ∈ L A := by
  induction H using Finset.strongInductionOn with
  | _ H ih =>
    by_cases hH : H.Nonempty
    · obtain ⟨A, hA⟩ := hH
      let K := H.erase A
      have hKH : K ⊆ H := Finset.erase_subset _ _
      obtain ⟨c, hc, hcL⟩ := ih K (Finset.erase_ssubset hA) (by
        intro B hB
        refine lt_of_le_of_lt ?_ (hL B (hKH hB))
        exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset_erase _ hKH)))
      let blocked := (K.filter (fun B => (A ∩ B).Nonempty)).image c
      have hblocked : blocked.card < (L A).card :=
        lt_of_le_of_lt Finset.card_image_le (hL A hA)
      have hfree : (L A \ blocked).Nonempty := by
        apply Finset.card_pos.mp
        have := Finset.le_card_sdiff blocked (L A)
        omega
      obtain ⟨w, hw⟩ := hfree
      have hne : ∀ B ∈ K, (A ∩ B).Nonempty → w ≠ c B := by
        intro B hB hi he
        exact (Finset.mem_sdiff.mp hw).2
          (he ▸ Finset.mem_image_of_mem c (Finset.mem_filter.mpr ⟨hB, hi⟩))
      refine ⟨fun B => if B = A then w else c B, ?_, ?_⟩
      · intro B hB D hD hBD hi
        by_cases hBA : B = A
        · subst B
          have hDA := Ne.symm hBD
          simpa only [if_pos rfl, if_true, if_neg hDA] using
            hne D (Finset.mem_erase.mpr ⟨hDA, hD⟩) hi
        by_cases hDA : D = A
        · subst D
          have hi' : (A ∩ B).Nonempty := by simpa only [Finset.inter_comm] using hi
          simpa only [if_pos rfl, if_true, if_neg hBA] using
            (hne B (Finset.mem_erase.mpr ⟨hBA, hB⟩) hi').symm
        simpa only [if_neg hBA, if_neg hDA] using
          hc B (Finset.mem_erase.mpr ⟨hBA, hB⟩) D (Finset.mem_erase.mpr ⟨hDA, hD⟩) hBD hi
      · intro B hB
        by_cases hBA : B = A
        · subst B; simpa using (Finset.mem_sdiff.mp hw).1
        · simpa only [if_neg hBA] using hcL B (Finset.mem_erase.mpr ⟨hBA, hB⟩)
    · exact ⟨fun _ => ⟨0, hm⟩, fun A hA => (hH ⟨A, hA⟩).elim, fun A hA => (hH ⟨A, hA⟩).elim⟩

lemma nbhd_le {n : ℕ} (H : Finset (Finset (Fin n))) (D : ℕ) (A : Finset (Fin n)) (hA : A ∈ H)
    (hdeg : ∀ i, (H.filter (fun B => i ∈ B)).card ≤ D) :
    ((H.erase A).filter (fun B => (A ∩ B).Nonempty)).card ≤ A.card * (D - 1) := by
  apply meet_le
  intro i hi
  have heq : (H.erase A).filter (fun B => i ∈ B) = (H.filter (fun B => i ∈ B)).erase A := by
    ext B
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨⟨hne, hBH⟩, hiB⟩; exact ⟨hne, hBH, hiB⟩
    · rintro ⟨hne, hBH, hiB⟩; exact ⟨⟨hne, hBH⟩, hiB⟩
  rw [heq, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hA, hi⟩)]
  have := hdeg i
  omega

lemma finish_with_reserve {n m r d : ℕ} (hm : 0 < m) (H K : Finset (Finset (Fin n)))
    (L R : Finset (Fin n) → Finset (Fin m)) (c : Finset (Fin n) → Fin m)
    (hproper : ∀ A ∈ H \ K, ∀ B ∈ H \ K, A ≠ B → (A ∩ B).Nonempty → c A ≠ c B)
    (hc : ∀ A ∈ H \ K, c A ∈ L A)
    (hsize : ∀ A ∈ K, A.card ≤ r)
    (hdeg : ∀ v, (K.filter (fun A => v ∈ A)).card ≤ d)
    (hR : ∀ A ∈ K, r * (d - 1) < (R A).card ∧ R A ⊆ L A)
    (hfree : ∀ A ∈ K, ∀ B ∈ H \ K, (A ∩ B).Nonempty → c B ∉ R A) :
    ∃ f : Finset (Fin n) → Fin m,
      (∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).Nonempty → f A ≠ f B) ∧ ∀ A ∈ H, f A ∈ L A := by
  obtain ⟨g, hg, hgR⟩ := greedy K R hm (fun A hA =>
    ((nbhd_le K d A hA hdeg).trans (Nat.mul_le_mul_right _ (hsize A hA))).trans_lt (hR A hA).1)
  refine ⟨fun A => if A ∈ K then g A else c A, ?_, ?_⟩
  · intro A hA B hB hAB hi
    by_cases hAK : A ∈ K <;> by_cases hBK : B ∈ K <;> simp only [hAK, hBK, if_true, if_false]
    · exact hg A hAK B hBK hAB hi
    · exact fun he => hfree A hAK B (Finset.mem_sdiff.mpr ⟨hB, hBK⟩) hi (he ▸ hgR A hAK)
    · have hi' : (B ∩ A).Nonempty := by simpa only [Finset.inter_comm] using hi
      exact fun he => hfree B hBK A (Finset.mem_sdiff.mpr ⟨hA, hAK⟩) hi' (he.symm ▸ hgR B hBK)
    · exact hproper A (Finset.mem_sdiff.mpr ⟨hA, hAK⟩) B (Finset.mem_sdiff.mpr ⟨hB, hBK⟩) hAB hi
  · intro A hA
    by_cases hAK : A ∈ K
    · simpa only [if_pos hAK] using (hR A hAK).2 (hgR A hAK)
    · simpa only [if_neg hAK] using hc A (Finset.mem_sdiff.mpr ⟨hA, hAK⟩)

def M_param (r : ℕ) : ℕ := 200 * r ^ 2
noncomputable def ε_val (r : ℕ) : ℝ := 1 / (M_param r : ℝ)
def R_rounds (r : ℕ) : ℕ := 16 * r ^ 2 * M_param r
noncomputable def η_val (r : ℕ) : ℝ := 1 / (8 * (R_rounds r : ℝ) * (M_param r : ℝ) ^ 2)
noncomputable def δ_val (r : ℕ) : ℝ := 1 / ((r : ℝ) + 1)

noncomputable def odeState (r : ℕ) (D : ℝ) : ℕ → ℝ × ℝ × ℝ
  | 0 => (D, (1 + 1 / (r : ℝ)) * D, D)
  | t + 1 =>
    let st := odeState r D t
    let D_t := st.1
    let L_t := st.2.1
    let C_t := st.2.2
    let ε := ε_val r
    let η := η_val r
    let ρ := C_t / L_t
    (D_t * Real.exp (-ε / 2),
     L_t * (Real.exp (-(r : ℝ) * ε * ρ) - 2 * η),
     C_t * (Real.exp (-((r - 1 : ℕ) : ℝ) * ε * ρ) * (1 - ε) +
       8 * (r : ℝ) * ε ^ 2 + 10 * η))

lemma params_basic {r : ℕ} (hr : 4 ≤ r) :
    0 < ε_val r ∧ ε_val r ≤ 1 / 2 ∧
    0 < η_val r ∧ η_val r ≤ ε_val r ∧ η_val r ≤ (ε_val r) ^ 2 ∧
    (r : ℝ) * ε_val r ≤ 1 / 8 ∧
    (R_rounds r : ℝ) * ε_val r = 16 * (r : ℝ) ^ 2 ∧
    8 * (R_rounds r : ℝ) * η_val r ≤ 1 ∧
    8 * (r : ℝ) * (ε_val r) ^ 2 + 10 * η_val r ≤ ε_val r / 2 := by
  have hr4 : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr2 : (16 : ℝ) ≤ (r : ℝ) ^ 2 := by nlinarith only [hr4]
  have hM_eq : (M_param r : ℝ) = 200 * (r : ℝ) ^ 2 := by simp [M_param]
  have hR_eq : (R_rounds r : ℝ) = 16 * (r : ℝ) ^ 2 * (M_param r : ℝ) := by simp [R_rounds]
  have hM_ge : (3200 : ℝ) ≤ (M_param r : ℝ) := by linarith [hM_eq, hr2]
  have hM_pos : (0 : ℝ) < (M_param r : ℝ) := by linarith
  have hR_ge : (1 : ℝ) ≤ (R_rounds r : ℝ) := by nlinarith only [hR_eq, hr2, hM_ge]
  have hR_pos : (0 : ℝ) < (R_rounds r : ℝ) := by linarith
  have hε0 : 0 < ε_val r := by simp only [ε_val]; positivity
  have hε1 : ε_val r ≤ 1 / 2 := by
    simp only [ε_val]
    rw [div_le_div_iff₀ hM_pos two_pos]; linarith
  have hη0 : 0 < η_val r := by simp only [η_val]; positivity
  have hηε2 : η_val r ≤ (ε_val r) ^ 2 := by
    simp only [η_val, ε_val, one_div, inv_pow]
    rw [inv_le_inv₀ (by positivity) (by positivity)]
    nlinarith only [hR_ge, sq_nonneg (M_param r : ℝ)]
  have hηε : η_val r ≤ ε_val r := hηε2.trans (by
    rw [sq]; exact mul_le_of_le_one_right hε0.le (by linarith))
  have hrε : (r : ℝ) * ε_val r ≤ 1 / 8 := by
    simp only [ε_val, hM_eq]
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [hr4, hr2]
  have hRε : (R_rounds r : ℝ) * ε_val r = 16 * (r : ℝ) ^ 2 := by
    simp only [ε_val, hR_eq]; field_simp
  have h8Rη : 8 * (R_rounds r : ℝ) * η_val r ≤ 1 := by
    simp only [η_val]
    have heq : 8 * (R_rounds r : ℝ) * (1 / (8 * (R_rounds r : ℝ) * (M_param r : ℝ) ^ 2)) =
        1 / (M_param r : ℝ) ^ 2 := by field_simp
    rw [heq]
    rw [div_le_one (by positivity)]
    nlinarith only [hM_ge]
  have hdrift : 8 * (r : ℝ) * (ε_val r) ^ 2 + 10 * η_val r ≤ ε_val r / 2 := by
    have h1 : 8 * (r : ℝ) * (ε_val r) ^ 2 + 10 * η_val r ≤
        (8 * (r : ℝ) + 10) * (ε_val r) ^ 2 := by linarith [hηε2]
    have h2 : (8 * (r : ℝ) + 10) * ε_val r ≤ 1 / 2 := by
      simp only [ε_val, hM_eq]
      rw [mul_one_div, div_le_div_iff₀ (by positivity) two_pos]
      nlinarith only [hr4, hr2]
    have h3 : (8 * (r : ℝ) + 10) * (ε_val r) ^ 2 ≤ (1 / 2) * ε_val r := by
      calc (8 * (r : ℝ) + 10) * (ε_val r) ^ 2 = ((8 * (r : ℝ) + 10) * ε_val r) * ε_val r := by ring
        _ ≤ (1 / 2) * ε_val r := mul_le_mul_of_nonneg_right h2 hε0.le
    linarith [h1, h3]
  exact ⟨hε0, hε1, hη0, hηε, hηε2, hrε, hRε, h8Rη, hdrift⟩

lemma ode_D_eq (r : ℕ) (D : ℝ) :
    ∀ t : ℕ, (odeState r D t).1 = D * Real.exp (-(t : ℝ) * ε_val r / 2)
  | 0 => by simp [odeState]
  | t + 1 => by
    simp only [odeState, ode_D_eq r D t, Nat.cast_add, Nat.cast_one]
    rw [mul_assoc, ← Real.exp_add]
    congr 2; ring

lemma ode_pos_and_ratio {r : ℕ} (hr : 4 ≤ r) {D : ℝ} (hD : 0 < D) :
    ∀ t : ℕ,
      0 < (odeState r D t).1 ∧
      0 < (odeState r D t).2.1 ∧
      (odeState r D t).2.1 ≤ (1 + 1 / (r : ℝ)) * D ∧
      0 < (odeState r D t).2.2 ∧
      (odeState r D t).2.2 ≤ (odeState r D t).1 ∧
      (odeState r D t).2.2 / (odeState r D t).2.1 ≤
        (1 - δ_val r) * Real.exp (-(δ_val r / 2) * (t : ℝ) * ε_val r) := by
  have hr4 : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
  have hpb := params_basic hr
  rcases hpb with ⟨hε0, hε1, hη0, hηε, hηε2, hrε, _, _, hdrift⟩
  have hδ0 : 0 < δ_val r := by simp only [δ_val]; positivity
  have hδ1 : δ_val r ≤ 1 / 5 := by
    simp only [δ_val]; rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  intro t
  induction t with
  | zero =>
    simp only [odeState, Nat.cast_zero, mul_zero, zero_mul, Real.exp_zero, mul_one]
    have hL0_pos : 0 < (1 + 1 / (r : ℝ)) * D := by positivity
    refine ⟨hD, hL0_pos, le_rfl, hD, le_rfl, ?_⟩
    simp only [δ_val]
    have heq : D / ((1 + 1 / (r : ℝ)) * D) = 1 - 1 / ((r : ℝ) + 1) := by
      field_simp; ring
    linarith [heq]
  | succ t ih =>
    rcases ih with ⟨hDt, hLt, hLt_hi, hCt, hCD, hρ⟩
    set D_t := (odeState r D t).1
    set L_t := (odeState r D t).2.1
    set C_t := (odeState r D t).2.2
    set ε := ε_val r
    set η := η_val r
    set δ := δ_val r
    set ρ := C_t / L_t
    have hρ_pos : 0 < ρ := div_pos hCt hLt
    have hρ_le_sub : ρ ≤ 1 - δ := by
      have hexp1 : Real.exp (-(δ / 2) * (t : ℝ) * ε) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have : 0 ≤ (δ / 2) * (t : ℝ) * ε := by positivity
        linarith
      calc ρ ≤ (1 - δ) * Real.exp (-(δ / 2) * (t : ℝ) * ε) := hρ
        _ ≤ (1 - δ) * 1 := mul_le_mul_of_nonneg_left hexp1 (by linarith)
        _ = 1 - δ := mul_one _
    have hρ1 : ρ ≤ 1 := by linarith
    have hrερ : (r : ℝ) * ε * ρ ≤ 1 / 8 := by
      calc (r : ℝ) * ε * ρ ≤ (r : ℝ) * ε * 1 := mul_le_mul_of_nonneg_left hρ1 (by positivity)
        _ ≤ 1 / 8 := by linarith
    have hexp_ge_half : 1 / 2 ≤ Real.exp (-(r : ℝ) * ε * ρ) := by
      have h1 : 1 - (r : ℝ) * ε * ρ ≤ Real.exp (-(r : ℝ) * ε * ρ) := by
        linarith [Real.add_one_le_exp (-(r : ℝ) * ε * ρ)]
      linarith
    have hLfac_pos : 0 < Real.exp (-(r : ℝ) * ε * ρ) - 2 * η := by
      have hε_small : ε ≤ 1 / 32 := by nlinarith only [hr4, hrε, hε0]
      have h2η : 2 * η ≤ 1 / 4 := by nlinarith only [hηε2, hε0, hε_small]
      linarith
    have hLfac_le1 : Real.exp (-(r : ℝ) * ε * ρ) - 2 * η ≤ 1 := by
      have h1 : Real.exp (-(r : ℝ) * ε * ρ) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have : 0 ≤ (r : ℝ) * ε * ρ := by positivity
        linarith
      linarith
    have hCfac_pos : 0 < Real.exp (-((r - 1 : ℕ) : ℝ) * ε * ρ) * (1 - ε) +
        8 * (r : ℝ) * ε ^ 2 + 10 * η := by
      have h1 : 0 < Real.exp (-((r - 1 : ℕ) : ℝ) * ε * ρ) * (1 - ε) :=
        mul_pos (Real.exp_pos _) (by linarith)
      positivity
    have hD1 : 0 < D_t * Real.exp (-ε / 2) := mul_pos hDt (Real.exp_pos _)
    have hL1 : 0 < L_t * (Real.exp (-(r : ℝ) * ε * ρ) - 2 * η) := mul_pos hLt hLfac_pos
    have hL1_hi : L_t * (Real.exp (-(r : ℝ) * ε * ρ) - 2 * η) ≤ (1 + 1 / (r : ℝ)) * D := by
      calc L_t * (Real.exp (-(r : ℝ) * ε * ρ) - 2 * η) ≤ L_t * 1 :=
            mul_le_mul_of_nonneg_left hLfac_le1 hLt.le
        _ = L_t := mul_one _
        _ ≤ (1 + 1 / (r : ℝ)) * D := hLt_hi
    have hC1 : 0 < C_t * (Real.exp (-((r - 1 : ℕ) : ℝ) * ε * ρ) * (1 - ε) +
        8 * (r : ℝ) * ε ^ 2 + 10 * η) := mul_pos hCt hCfac_pos
    have hCD1 : C_t * (Real.exp (-((r - 1 : ℕ) : ℝ) * ε * ρ) * (1 - ε) +
        8 * (r : ℝ) * ε ^ 2 + 10 * η) ≤ D_t * Real.exp (-ε / 2) := by
      have hexp1 : Real.exp (-((r - 1 : ℕ) : ℝ) * ε * ρ) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have : 0 ≤ ((r - 1 : ℕ) : ℝ) * ε * ρ := by positivity
        linarith
      have hfac : Real.exp (-((r - 1 : ℕ) : ℝ) * ε * ρ) * (1 - ε) +
          8 * (r : ℝ) * ε ^ 2 + 10 * η ≤ Real.exp (-ε / 2) := by
        have h1 : Real.exp (-((r - 1 : ℕ) : ℝ) * ε * ρ) * (1 - ε) ≤ 1 - ε := by
          calc _ ≤ 1 * (1 - ε) := mul_le_mul_of_nonneg_right hexp1 (by linarith)
            _ = 1 - ε := one_mul _
        have h2 : 1 - ε / 2 ≤ Real.exp (-ε / 2) := by
          linarith [Real.add_one_le_exp (-ε / 2)]
        linarith [h1, hdrift, h2]
      exact mul_le_mul hCD hfac hCfac_pos.le hDt.le
    have hρ_step : (C_t * (Real.exp (-((r - 1 : ℕ) : ℝ) * ε * ρ) * (1 - ε) +
        8 * (r : ℝ) * ε ^ 2 + 10 * η)) / (L_t * (Real.exp (-(r : ℝ) * ε * ρ) - 2 * η)) ≤
        ρ * Real.exp (-(δ / 2) * ε) := by
      have hrew : (C_t * (Real.exp (-((r - 1 : ℕ) : ℝ) * ε * ρ) * (1 - ε) +
          8 * (r : ℝ) * ε ^ 2 + 10 * η)) / (L_t * (Real.exp (-(r : ℝ) * ε * ρ) - 2 * η)) =
          ρ * ((Real.exp (-((r - 1 : ℕ) : ℝ) * ε * ρ) * (1 - ε) +
            8 * (r : ℝ) * ε ^ 2 + 10 * η) / (Real.exp (-(r : ℝ) * ε * ρ) - 2 * η)) := by
        simp only [ρ]
        rw [mul_div_mul_comm]
      rw [hrew]
      apply mul_le_mul_of_nonneg_left _ hρ_pos.le
      rw [div_le_iff₀ hLfac_pos]
      have hexp_pos : 0 < Real.exp ((r : ℝ) * ε * ρ) := Real.exp_pos _
      suffices hmul :
          (Real.exp (-((r - 1 : ℕ) : ℝ) * ε * ρ) * (1 - ε) + 8 * (r : ℝ) * ε ^ 2 + 10 * η) *
            Real.exp ((r : ℝ) * ε * ρ) ≤
          (Real.exp (-(r : ℝ) * ε * ρ) - 2 * η) * Real.exp (-(δ / 2) * ε) *
            Real.exp ((r : ℝ) * ε * ρ) by
        rw [mul_comm (Real.exp (-(δ / 2) * ε))]
        exact le_of_mul_le_mul_right hmul hexp_pos
      have hr1_cast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
      have hcancel1 : Real.exp (-((r - 1 : ℕ) : ℝ) * ε * ρ) * Real.exp ((r : ℝ) * ε * ρ) =
          Real.exp (ε * ρ) := by
        rw [← Real.exp_add, hr1_cast]; congr 1; ring
      have hcancel2 : Real.exp (-(r : ℝ) * ε * ρ) * Real.exp ((r : ℝ) * ε * ρ) = 1 := by
        rw [← Real.exp_add]; simp
      have hexp_r_le2 : Real.exp ((r : ℝ) * ε * ρ) ≤ 2 := by
        have h1 := exp_le_one_add_two_mul (by positivity : 0 ≤ (r : ℝ) * ε * ρ) (by linarith)
        linarith
      have hexp_ερ : Real.exp (ε * ρ) ≤ 1 + ε * ρ + 2 * ε ^ 2 := by
        have hερ_le : ε * ρ ≤ 1 / 2 := by nlinarith only [hε0, hε1, hρ_pos, hρ1]
        have h1 := exp_le_one_add_add_two_sq (by positivity : 0 ≤ ε * ρ) hερ_le
        have hsq : (ε * ρ) ^ 2 ≤ ε ^ 2 := by
          have : ε * ρ ≤ ε := by nlinarith only [hε0, hρ1]
          exact pow_le_pow_left₀ (by positivity) this 2
        linarith
      have hLHS : (Real.exp (-((r - 1 : ℕ) : ℝ) * ε * ρ) * (1 - ε) +
            8 * (r : ℝ) * ε ^ 2 + 10 * η) * Real.exp ((r : ℝ) * ε * ρ) ≤
          1 - δ * ε + (16 * (r : ℝ) + 2) * ε ^ 2 + 20 * η := by
        have heq1 : (Real.exp (-((r - 1 : ℕ) : ℝ) * ε * ρ) * (1 - ε) +
              8 * (r : ℝ) * ε ^ 2 + 10 * η) * Real.exp ((r : ℝ) * ε * ρ) =
            Real.exp (ε * ρ) * (1 - ε) +
              (8 * (r : ℝ) * ε ^ 2 + 10 * η) * Real.exp ((r : ℝ) * ε * ρ) := by
          rw [add_mul, add_mul, mul_right_comm, hcancel1]; ring
        rw [heq1]
        have hA : Real.exp (ε * ρ) * (1 - ε) ≤ (1 + ε * ρ + 2 * ε ^ 2) * (1 - ε) :=
          mul_le_mul_of_nonneg_right hexp_ερ (by linarith)
        have hB : (8 * (r : ℝ) * ε ^ 2 + 10 * η) * Real.exp ((r : ℝ) * ε * ρ) ≤
            (8 * (r : ℝ) * ε ^ 2 + 10 * η) * 2 :=
          mul_le_mul_of_nonneg_left hexp_r_le2 (by positivity)
        have hC : (1 + ε * ρ + 2 * ε ^ 2) * (1 - ε) ≤ 1 - δ * ε + 2 * ε ^ 2 := by
          have h1 : ε * δ ≤ ε * (1 - ρ) := mul_le_mul_of_nonneg_left (by linarith) hε0.le
          have h2 : 0 ≤ ε ^ 2 * ρ + 2 * ε ^ 3 := by positivity
          nlinarith only [h1, h2]
        linarith [hA, hB, hC]
      have hRHS : 1 - (δ / 2) * ε - 4 * η ≤
          (Real.exp (-(r : ℝ) * ε * ρ) - 2 * η) * Real.exp (-(δ / 2) * ε) *
            Real.exp ((r : ℝ) * ε * ρ) := by
        have heq2 : (Real.exp (-(r : ℝ) * ε * ρ) - 2 * η) * Real.exp (-(δ / 2) * ε) *
              Real.exp ((r : ℝ) * ε * ρ) =
            (1 - 2 * η * Real.exp ((r : ℝ) * ε * ρ)) * Real.exp (-(δ / 2) * ε) := by
          rw [mul_right_comm, sub_mul, hcancel2]
        rw [heq2]
        have h1 : 1 - 4 * η ≤ 1 - 2 * η * Real.exp ((r : ℝ) * ε * ρ) := by
          have : 2 * η * Real.exp ((r : ℝ) * ε * ρ) ≤ 2 * η * 2 :=
            mul_le_mul_of_nonneg_left hexp_r_le2 (by positivity)
          linarith
        have h2 : 1 - (δ / 2) * ε ≤ Real.exp (-(δ / 2) * ε) := by
          linarith [Real.add_one_le_exp (-(δ / 2) * ε)]
        have h1_nn : 0 ≤ 1 - 4 * η := by nlinarith only [hηε2, hε0, hε1]
        have h2_nn : 0 ≤ 1 - (δ / 2) * ε := by nlinarith only [hδ0, hδ1, hε0, hε1]
        have hprod : (1 - 4 * η) * (1 - (δ / 2) * ε) ≤
            (1 - 2 * η * Real.exp ((r : ℝ) * ε * ρ)) * Real.exp (-(δ / 2) * ε) :=
          mul_le_mul h1 h2 h2_nn (by linarith)
        have hcross : 0 ≤ 4 * η * ((δ / 2) * ε) := by positivity
        linarith [hprod, hcross]
      have hgap : (16 * (r : ℝ) + 2) * ε ^ 2 + 24 * η ≤ (δ / 2) * ε := by
        have h1 : (16 * (r : ℝ) + 2) * ε ^ 2 + 24 * η ≤ (16 * (r : ℝ) + 26) * ε ^ 2 := by
          linarith [hηε2]
        have h2 : (16 * (r : ℝ) + 26) * ε ≤ δ / 2 := by
          have hM_eq : (M_param r : ℝ) = 200 * (r : ℝ) ^ 2 := by simp [M_param]
          simp only [ε, ε_val, δ, δ_val, hM_eq]
          rw [mul_one_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
          have hr2 : (16 : ℝ) ≤ (r : ℝ) ^ 2 := by nlinarith only [hr4]
          nlinarith only [hr4, hr2]
        have h3 : (16 * (r : ℝ) + 26) * ε ^ 2 ≤ (δ / 2) * ε := by
          calc (16 * (r : ℝ) + 26) * ε ^ 2 = ((16 * (r : ℝ) + 26) * ε) * ε := by ring
            _ ≤ (δ / 2) * ε := mul_le_mul_of_nonneg_right h2 hε0.le
        linarith [h1, h3]
      linarith [hLHS, hRHS, hgap]
    have hρ_next : (C_t * (Real.exp (-((r - 1 : ℕ) : ℝ) * ε * ρ) * (1 - ε) +
        8 * (r : ℝ) * ε ^ 2 + 10 * η)) / (L_t * (Real.exp (-(r : ℝ) * ε * ρ) - 2 * η)) ≤
        (1 - δ) * Real.exp (-(δ / 2) * ((t + 1 : ℕ) : ℝ) * ε) := by
      calc _ ≤ ρ * Real.exp (-(δ / 2) * ε) := hρ_step
        _ ≤ ((1 - δ) * Real.exp (-(δ / 2) * (t : ℝ) * ε)) * Real.exp (-(δ / 2) * ε) :=
            mul_le_mul_of_nonneg_right hρ (Real.exp_pos _).le
        _ = (1 - δ) * Real.exp (-(δ / 2) * ((t + 1 : ℕ) : ℝ) * ε) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring
    exact ⟨hD1, hL1, hL1_hi, hC1, hCD1, hρ_next⟩

lemma geom_sum_mul_one_sub (q : ℝ) :
    ∀ t : ℕ, (1 - q) * ∑ j ∈ Finset.range t, q ^ j = 1 - q ^ t
  | 0 => by simp
  | t + 1 => by
    rw [Finset.sum_range_succ, mul_add, geom_sum_mul_one_sub q t, pow_succ]
    ring

lemma ode_L_C_lower {r : ℕ} (hr : 4 ≤ r) {D : ℝ} (hD : 0 < D) :
    ∀ t ≤ R_rounds r,
      D * Real.exp (-6 * (r : ℝ) ^ 2) ≤ (odeState r D t).2.1 ∧
      D * Real.exp (-24 * (r : ℝ) ^ 3) ≤ (odeState r D t).2.2 := by
  have hr4 : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr2 : (16 : ℝ) ≤ (r : ℝ) ^ 2 := by nlinarith only [hr4]
  have hpb := params_basic hr
  rcases hpb with ⟨hε0, hε1, hη0, hηε, hηε2, hrε, hRε, h8Rη, _⟩
  have hδ0 : 0 < δ_val r := by simp only [δ_val]; positivity
  have hδ1 : δ_val r ≤ 1 / 5 := by
    simp only [δ_val]; rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hL_prod : ∀ t : ℕ,
      (1 + 1 / (r : ℝ)) * D *
        Real.exp (-(r : ℝ) * ε_val r *
          (∑ j ∈ Finset.range t, (odeState r D j).2.2 / (odeState r D j).2.1) -
          8 * (t : ℝ) * η_val r) ≤ (odeState r D t).2.1 := by
    intro t
    induction t with
    | zero => simp [odeState]
    | succ t ih =>
      have hst := ode_pos_and_ratio hr hD t
      set L_t := (odeState r D t).2.1
      set C_t := (odeState r D t).2.2
      set ρ_t := C_t / L_t
      have hρ_le1 : ρ_t ≤ 1 := by
        have hexp1 : Real.exp (-(δ_val r / 2) * (t : ℝ) * ε_val r) ≤ 1 := by
          rw [Real.exp_le_one_iff]
          have : 0 ≤ (δ_val r / 2) * (t : ℝ) * ε_val r := by positivity
          linarith
        have h1 : ρ_t ≤ (1 - δ_val r) * 1 := hst.2.2.2.2.2.trans
          (mul_le_mul_of_nonneg_left hexp1 (by linarith))
        linarith
      have hρ_nn : 0 ≤ ρ_t := div_nonneg hst.2.2.2.1.le hst.2.1.le
      have hstep : Real.exp (-(r : ℝ) * ε_val r * ρ_t - 8 * η_val r) ≤
          Real.exp (-(r : ℝ) * ε_val r * ρ_t) - 2 * η_val r := by
        rw [sub_eq_add_neg, Real.exp_add]
        have hexp_half : 1 / 2 ≤ Real.exp (-(r : ℝ) * ε_val r * ρ_t) := by
          have h1 : 1 - (r : ℝ) * ε_val r * ρ_t ≤ Real.exp (-(r : ℝ) * ε_val r * ρ_t) := by
            linarith [Real.add_one_le_exp (-(r : ℝ) * ε_val r * ρ_t)]
          have h2 : (r : ℝ) * ε_val r * ρ_t ≤ 1 / 8 := by
            calc _ ≤ (r : ℝ) * ε_val r * 1 := mul_le_mul_of_nonneg_left hρ_le1 (by positivity)
              _ ≤ 1 / 8 := by linarith
          linarith
        have h8η_le : 8 * η_val r ≤ 1 / 2 := by
          have hM_ge : (3200 : ℝ) ≤ (M_param r : ℝ) := by
            have : (M_param r : ℝ) = 200 * (r : ℝ) ^ 2 := by simp [M_param]
            linarith
          have hε_small : ε_val r ≤ 1 / 3200 := by
            simp only [ε_val]; rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
          nlinarith only [hηε2, hε0, hε_small]
        have hneg := exp_neg_le_one_sub_add_sq (by positivity : 0 ≤ 8 * η_val r)
        have hdiff : 4 * η_val r ≤ 1 - Real.exp (-(8 * η_val r)) := by
          nlinarith only [hneg, h8η_le, hη0]
        have hprod : 2 * η_val r ≤
            Real.exp (-(r : ℝ) * ε_val r * ρ_t) * (1 - Real.exp (-(8 * η_val r))) := by
          calc 2 * η_val r = (1 / 2) * (4 * η_val r) := by ring
            _ ≤ Real.exp (-(r : ℝ) * ε_val r * ρ_t) * (1 - Real.exp (-(8 * η_val r))) :=
                mul_le_mul hexp_half hdiff (by positivity) (Real.exp_pos _).le
        linarith
      simp only [odeState]
      calc (1 + 1 / (r : ℝ)) * D *
            Real.exp (-(r : ℝ) * ε_val r *
              (∑ j ∈ Finset.range (t + 1), (odeState r D j).2.2 / (odeState r D j).2.1) -
              8 * ((t + 1 : ℕ) : ℝ) * η_val r)
          = ((1 + 1 / (r : ℝ)) * D *
              Real.exp (-(r : ℝ) * ε_val r *
                (∑ j ∈ Finset.range t, (odeState r D j).2.2 / (odeState r D j).2.1) -
                8 * (t : ℝ) * η_val r)) *
            Real.exp (-(r : ℝ) * ε_val r * ρ_t - 8 * η_val r) := by
              symm
              rw [mul_assoc ((1 + 1 / (r : ℝ)) * D), ← Real.exp_add, Finset.sum_range_succ]
              congr 2; push_cast; ring
        _ ≤ L_t * (Real.exp (-(r : ℝ) * ε_val r * ρ_t) - 2 * η_val r) :=
            mul_le_mul ih hstep (Real.exp_pos _).le hst.2.1.le
  have hC_prod : ∀ t : ℕ,
      D * Real.exp (-(t : ℝ) * ((r : ℝ) + 2) * ε_val r) ≤ (odeState r D t).2.2 := by
    intro t
    induction t with
    | zero => simp [odeState]
    | succ t ih =>
      have hst := ode_pos_and_ratio hr hD t
      set L_t := (odeState r D t).2.1
      set C_t := (odeState r D t).2.2
      set ρ_t := C_t / L_t
      have hρ_le1 : ρ_t ≤ 1 := by
        have hexp1 : Real.exp (-(δ_val r / 2) * (t : ℝ) * ε_val r) ≤ 1 := by
          rw [Real.exp_le_one_iff]
          have : 0 ≤ (δ_val r / 2) * (t : ℝ) * ε_val r := by positivity
          linarith
        have h1 : ρ_t ≤ (1 - δ_val r) * 1 := hst.2.2.2.2.2.trans
          (mul_le_mul_of_nonneg_left hexp1 (by linarith))
        linarith
      have hstep : Real.exp (-((r : ℝ) + 2) * ε_val r) ≤
          Real.exp (-((r - 1 : ℕ) : ℝ) * ε_val r * ρ_t) * (1 - ε_val r) +
            8 * (r : ℝ) * (ε_val r) ^ 2 + 10 * η_val r := by
        have h1 : Real.exp (-(r : ℝ) * ε_val r) ≤ Real.exp (-((r - 1 : ℕ) : ℝ) * ε_val r * ρ_t) := by
          rw [Real.exp_le_exp]
          have hrm : ((r - 1 : ℕ) : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr (Nat.sub_le r 1)
          have hprod : ((r - 1 : ℕ) : ℝ) * ε_val r * ρ_t ≤ (r : ℝ) * ε_val r := by
            calc _ ≤ ((r - 1 : ℕ) : ℝ) * ε_val r * 1 :=
                  mul_le_mul_of_nonneg_left hρ_le1 (by positivity)
              _ = ((r - 1 : ℕ) : ℝ) * ε_val r := mul_one _
              _ ≤ (r : ℝ) * ε_val r := mul_le_mul_of_nonneg_right hrm hε0.le
          linarith
        have h2 : Real.exp (-2 * ε_val r) ≤ 1 - ε_val r := by
          have ha : 1 + 2 * ε_val r ≤ Real.exp (2 * ε_val r) := by
            linarith [Real.add_one_le_exp (2 * ε_val r)]
          have hb : 1 ≤ (1 + 2 * ε_val r) * (1 - ε_val r) := by nlinarith only [hε0, hε1]
          have hc : 1 ≤ Real.exp (2 * ε_val r) * (1 - ε_val r) :=
            hb.trans (mul_le_mul_of_nonneg_right ha (by linarith))
          have hd := mul_le_mul_of_nonneg_left hc (Real.exp_pos (-2 * ε_val r)).le
          rw [mul_one, ← mul_assoc, ← Real.exp_add] at hd
          have hz : -2 * ε_val r + 2 * ε_val r = 0 := by ring
          rw [hz, Real.exp_zero, one_mul] at hd
          exact hd
        have h3 : Real.exp (-((r : ℝ) + 2) * ε_val r) ≤
            Real.exp (-((r - 1 : ℕ) : ℝ) * ε_val r * ρ_t) * (1 - ε_val r) := by
          have heq : Real.exp (-((r : ℝ) + 2) * ε_val r) =
              Real.exp (-(r : ℝ) * ε_val r) * Real.exp (-2 * ε_val r) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [heq]
          exact mul_le_mul h1 h2 (Real.exp_pos _).le (Real.exp_pos _).le
        have hpos_add : 0 ≤ 8 * (r : ℝ) * (ε_val r) ^ 2 + 10 * η_val r := by positivity
        linarith [h3, hpos_add]
      simp only [odeState]
      calc D * Real.exp (-((t + 1 : ℕ) : ℝ) * ((r : ℝ) + 2) * ε_val r)
          = (D * Real.exp (-(t : ℝ) * ((r : ℝ) + 2) * ε_val r)) *
              Real.exp (-((r : ℝ) + 2) * ε_val r) := by
            symm
            rw [mul_assoc D, ← Real.exp_add]; congr 2; push_cast; ring
        _ ≤ C_t * (Real.exp (-((r - 1 : ℕ) : ℝ) * ε_val r * ρ_t) * (1 - ε_val r) +
              8 * (r : ℝ) * (ε_val r) ^ 2 + 10 * η_val r) :=
            mul_le_mul ih hstep (Real.exp_pos _).le hst.2.2.2.1.le
  intro t htR
  constructor
  · let α : ℝ := (δ_val r / 2) * ε_val r
    have hα0 : 0 < α := by positivity
    have hα_half : α ≤ 1 / 2 := by dsimp only [α]; nlinarith only [hδ0, hδ1, hε0, hε1]
    have hsum_ρ : ∑ j ∈ Finset.range t, (odeState r D j).2.2 / (odeState r D j).2.1 ≤
        2 / α := by
      have hterm : ∀ j ∈ Finset.range t,
          (odeState r D j).2.2 / (odeState r D j).2.1 ≤ (Real.exp (-α)) ^ j := fun j _ => by
        have h1 := (ode_pos_and_ratio hr hD j).2.2.2.2.2
        have heq : Real.exp (-(δ_val r / 2) * (j : ℝ) * ε_val r) = (Real.exp (-α)) ^ j := by
          rw [← Real.exp_nat_mul]; congr 1; simp only [α]; ring
        rw [heq] at h1
        exact h1.trans (mul_le_of_le_one_left (pow_nonneg (Real.exp_pos _).le j) (by linarith))
      have hsum1 : ∑ j ∈ Finset.range t, (odeState r D j).2.2 / (odeState r D j).2.1 ≤
          ∑ j ∈ Finset.range t, (Real.exp (-α)) ^ j := Finset.sum_le_sum hterm
      have h1sub : α / 2 ≤ 1 - Real.exp (-α) := by
        have hneg := exp_neg_le_one_sub_add_sq hα0.le
        nlinarith only [hneg, hα_half, hα0]
      have hgeom := geom_sum_mul_one_sub (Real.exp (-α)) t
      have hle1 : (1 - Real.exp (-α)) * ∑ j ∈ Finset.range t, (Real.exp (-α)) ^ j ≤ 1 := by
        rw [hgeom]; linarith [pow_nonneg (Real.exp_pos (-α)).le t]
      have hsum2 : ∑ j ∈ Finset.range t, (Real.exp (-α)) ^ j ≤ 2 / α := by
        rw [le_div_iff₀ hα0]
        have hnn : 0 ≤ ∑ j ∈ Finset.range t, (Real.exp (-α)) ^ j :=
          Finset.sum_nonneg fun j _ => pow_nonneg (Real.exp_pos _).le j
        have hmul := mul_le_mul_of_nonneg_right h1sub hnn
        linarith [hmul, hle1]
      exact hsum1.trans hsum2
    have hmul_sum : (r : ℝ) * ε_val r *
        (∑ j ∈ Finset.range t, (odeState r D j).2.2 / (odeState r D j).2.1) ≤
        4 * (r : ℝ) * ((r : ℝ) + 1) := by
      have h1 : (r : ℝ) * ε_val r * (2 / α) = 4 * (r : ℝ) * ((r : ℝ) + 1) := by
        simp only [α, δ_val]; field_simp; ring
      calc _ ≤ (r : ℝ) * ε_val r * (2 / α) := mul_le_mul_of_nonneg_left hsum_ρ (by positivity)
        _ = 4 * (r : ℝ) * ((r : ℝ) + 1) := h1
    have h8tη : 8 * (t : ℝ) * η_val r ≤ 1 := by
      have htR' : (t : ℝ) ≤ (R_rounds r : ℝ) := Nat.cast_le.mpr htR
      calc 8 * (t : ℝ) * η_val r ≤ 8 * (R_rounds r : ℝ) * η_val r := by nlinarith only [htR', hη0]
        _ ≤ 1 := h8Rη
    have hexp_le : -6 * (r : ℝ) ^ 2 ≤
        -(r : ℝ) * ε_val r *
          (∑ j ∈ Finset.range t, (odeState r D j).2.2 / (odeState r D j).2.1) -
          8 * (t : ℝ) * η_val r := by
      nlinarith only [hmul_sum, h8tη, hr4, hr2]
    have hD_le_L0 : D ≤ (1 + 1 / (r : ℝ)) * D := by
      have : 0 ≤ 1 / (r : ℝ) * D := by positivity
      linarith
    calc D * Real.exp (-6 * (r : ℝ) ^ 2)
        ≤ ((1 + 1 / (r : ℝ)) * D) *
            Real.exp (-(r : ℝ) * ε_val r *
              (∑ j ∈ Finset.range t, (odeState r D j).2.2 / (odeState r D j).2.1) -
              8 * (t : ℝ) * η_val r) :=
          mul_le_mul hD_le_L0 (Real.exp_le_exp.mpr hexp_le) (Real.exp_pos _).le (by positivity)
      _ ≤ (odeState r D t).2.1 := hL_prod t
  · have htR' : (t : ℝ) ≤ (R_rounds r : ℝ) := Nat.cast_le.mpr htR
    have hexp_le : -24 * (r : ℝ) ^ 3 ≤ -(t : ℝ) * ((r : ℝ) + 2) * ε_val r := by
      have h1 : (t : ℝ) * ((r : ℝ) + 2) * ε_val r ≤ (R_rounds r : ℝ) * ((r : ℝ) + 2) * ε_val r := by
        have : 0 ≤ ((r : ℝ) + 2) * ε_val r := by positivity
        nlinarith only [htR', this]
      have h2 : (R_rounds r : ℝ) * ((r : ℝ) + 2) * ε_val r = 16 * (r : ℝ) ^ 2 * ((r : ℝ) + 2) := by
        calc _ = ((R_rounds r : ℝ) * ε_val r) * ((r : ℝ) + 2) := by ring
          _ = 16 * (r : ℝ) ^ 2 * ((r : ℝ) + 2) := by rw [hRε]
      have h3 : 16 * (r : ℝ) ^ 2 * ((r : ℝ) + 2) ≤ 24 * (r : ℝ) ^ 3 := by
        have : (r : ℝ) + 2 ≤ 3 / 2 * (r : ℝ) := by linarith
        nlinarith only [this, hr2]
      linarith [h1, h2, h3]
    calc D * Real.exp (-24 * (r : ℝ) ^ 3)
        ≤ D * Real.exp (-(t : ℝ) * ((r : ℝ) + 2) * ε_val r) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) hD.le
      _ ≤ (odeState r D t).2.2 := hC_prod t

theorem uniform_list_coloring (r : ℕ) (hr : 4 ≤ r) :
    ∃ D₀ : ℕ, ∀ n D m : ℕ, D₀ ≤ D → 0 < m →
      ∀ (K : Finset (Finset (Fin n))) (L : Finset (Fin n) → Finset (Fin m)),
        (∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1) →
        (∀ A ∈ K, A.card = r) →
        (∀ i, (K.filter (fun A => i ∈ A)).card ≤ D) →
        (∀ A ∈ K, (1 + 1 / (r : ℝ)) * (D : ℝ) ≤ ((L A).card : ℝ)) →
        ∃ c : Finset (Fin n) → Fin m,
          (∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).Nonempty → c A ≠ c B) ∧ ∀ A ∈ K, c A ∈ L A := by
  have hr4 : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr2 : (16 : ℝ) ≤ (r : ℝ) ^ 2 := by nlinarith only [hr4]
  have hr3 : (64 : ℝ) ≤ (r : ℝ) ^ 3 := by nlinarith only [hr4, hr2]
  have hpb := params_basic hr
  rcases hpb with ⟨hε0, hε1, hη0, hηε, hηε2, hrε, hRε, _, hdrift⟩
  let c_exp : ℝ := (η_val r) ^ 2 / (32 * (r : ℝ) ^ 3 * ε_val r)
  let γ_C : ℝ := Real.exp (-24 * (r : ℝ) ^ 3)
  let γ_L : ℝ := Real.exp (-6 * (r : ℝ) ^ 2)
  have hc_pos : 0 < c_exp := by positivity
  have hγC_pos : 0 < γ_C := Real.exp_pos _
  have hγL_pos : 0 < γ_L := Real.exp_pos _
  let B_thresh : ℝ := max (max 2 (max (2 / γ_C) ((8 / η_val r) / γ_L)))
    (36 * 720 * 9000 * (r : ℝ) ^ 3 / (c_exp * γ_C) ^ 6)
  refine ⟨Nat.ceil B_thresh + 1, fun n D m hD hm K L hlin hunif hdeg hL => ?_⟩
  have hD_ge_B : B_thresh ≤ (D : ℝ) := by
    have h1 : (Nat.ceil B_thresh : ℝ) ≤ (D : ℝ) := by
      have : Nat.ceil B_thresh ≤ D := by omega
      exact_mod_cast this
    exact (Nat.le_ceil B_thresh).trans h1
  have hD_ge2 : (2 : ℝ) ≤ (D : ℝ) :=
    (le_trans (le_max_left _ _) (le_max_left _ _)).trans hD_ge_B
  have hD_pos : (0 : ℝ) < (D : ℝ) := by linarith
  have hD_C : 2 / γ_C ≤ (D : ℝ) :=
    (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)).trans hD_ge_B
  have hD_L : (8 / η_val r) / γ_L ≤ (D : ℝ) :=
    (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)).trans hD_ge_B
  have hD_LLL : 36 * 720 * 9000 * (r : ℝ) ^ 3 / (c_exp * γ_C) ^ 6 ≤ (D : ℝ) :=
    (le_max_right _ _).trans hD_ge_B
  have hiter : ∀ t ≤ R_rounds r,
      ∃ (K_t : Finset (Finset (Fin n))) (L_t : Finset (Fin n) → Finset (Fin m))
        (c_t : Finset (Fin n) → Fin m),
        K_t ⊆ K ∧
        (∀ A ∈ K \ K_t, c_t A ∈ L A) ∧
        (∀ A ∈ K \ K_t, ∀ B ∈ K \ K_t, A ≠ B → (A ∩ B).Nonempty → c_t A ≠ c_t B) ∧
        (∀ A ∈ K_t, L_t A ⊆ L A) ∧
        (∀ A ∈ K_t, ∀ B ∈ K \ K_t, (A ∩ B).Nonempty → c_t B ∉ L_t A) ∧
        (∀ x, ((K_t.filter (fun A => x ∈ A)).card : ℝ) ≤ (odeState r (D : ℝ) t).1) ∧
        (∀ A ∈ K_t, (odeState r (D : ℝ) t).2.1 ≤ ((L_t A).card : ℝ)) ∧
        (∀ x c, ((K_t.filter (fun A => x ∈ A ∧ c ∈ L_t A)).card : ℝ) ≤
          (odeState r (D : ℝ) t).2.2) := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨K, L, fun _ => ⟨0, hm⟩, Subset.rfl, ?_, ?_, fun _ _ => Subset.rfl, ?_, ?_, ?_, ?_⟩
      · intro A hA; simp at hA
      · intro A hA; simp at hA
      · intro _ _ B hB; simp at hB
      · intro x; simp only [odeState]; exact_mod_cast hdeg x
      · intro A hA; simp only [odeState]; exact hL A hA
      · intro x c
        simp only [odeState]
        have hsub : K.filter (fun A => x ∈ A ∧ c ∈ L A) ⊆ K.filter (fun A => x ∈ A) :=
          fun A hA => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hA).1, (Finset.mem_filter.mp hA).2.1⟩
        exact_mod_cast (Finset.card_le_card hsub).trans (hdeg x)
    | succ t ih =>
      intro ht1
      have ht : t ≤ R_rounds r := Nat.le_of_succ_le ht1
      obtain ⟨K_t, L_t, c_t, hsubK, hc_L, hc_prop, hL_sub, hfree, hD_inv, hL_inv, hC_inv⟩ := ih ht
      have hst := ode_pos_and_ratio hr hD_pos t
      have hlo := ode_L_C_lower hr hD_pos t ht
      set D_s := (odeState r (D : ℝ) t).1
      set L_s := (odeState r (D : ℝ) t).2.1
      set C_s := (odeState r (D : ℝ) t).2.2
      have hCL_s : C_s ≤ L_s := by
        have hδ0 : 0 < δ_val r := by simp only [δ_val]; positivity
        have hexp1 : Real.exp (-(δ_val r / 2) * (t : ℝ) * ε_val r) ≤ 1 := by
          rw [Real.exp_le_one_iff]
          have : 0 ≤ (δ_val r / 2) * (t : ℝ) * ε_val r := by positivity
          linarith
        have h1 : C_s / L_s ≤ 1 := by
          have h2 := hst.2.2.2.2.2
          have h3 : (1 - δ_val r) * Real.exp (-(δ_val r / 2) * (t : ℝ) * ε_val r) ≤ 1 := by
            calc _ ≤ (1 - δ_val r) * 1 :=
                  mul_le_mul_of_nonneg_left hexp1 (by
                    simp only [δ_val]; rw [sub_nonneg, div_le_one (by linarith)]; linarith)
              _ ≤ 1 := by linarith
          exact h2.trans h3
        exact (div_le_one hst.2.1).mp h1
      have hC_ge2 : 2 ≤ C_s := by
        have h1 : 2 ≤ (D : ℝ) * γ_C := by
          have := mul_le_mul_of_nonneg_right hD_C hγC_pos.le
          have hc : 2 / γ_C * γ_C = 2 := by field_simp
          linarith
        exact h1.trans hlo.2
      have hL_ge_big : 8 / η_val r ≤ L_s := by
        have h1 : 8 / η_val r ≤ (D : ℝ) * γ_L := by
          have := mul_le_mul_of_nonneg_right hD_L hγL_pos.le
          have hc : (8 / η_val r) / γ_L * γ_L = 8 / η_val r := by field_simp
          linarith
        exact h1.trans hlo.1
      have hD_le_D : D_s ≤ (D : ℝ) := by
        rw [show D_s = (D : ℝ) * Real.exp (-(t : ℝ) * ε_val r / 2) from ode_D_eq r (D : ℝ) t]
        have hexp1 : Real.exp (-(t : ℝ) * ε_val r / 2) ≤ 1 := by
          rw [Real.exp_le_one_iff]
          have : 0 ≤ (t : ℝ) * ε_val r / 2 := by positivity
          linarith
        calc (D : ℝ) * Real.exp (-(t : ℝ) * ε_val r / 2) ≤ (D : ℝ) * 1 :=
              mul_le_mul_of_nonneg_left hexp1 hD_pos.le
          _ = (D : ℝ) := mul_one _
      have hL_le_2D : L_s ≤ 2 * (D : ℝ) := by
        have h1 : 1 + 1 / (r : ℝ) ≤ 2 := by
          have : 1 / (r : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
          linarith
        exact hst.2.2.1.trans (mul_le_mul_of_nonneg_right h1 hD_pos.le)
      have hLLL_s : 36 * Real.exp (-(η_val r ^ 2 / (32 * (r : ℝ) ^ 3 * ε_val r)) * C_s) *
          ((8 * r ^ 3 * (Nat.floor D_s + Nat.floor L_s + 1) ^ 5 : ℕ) + 1 : ℝ) ≤ 1 := by
        have hfl_sum : ((Nat.floor D_s + Nat.floor L_s + 1 : ℕ) : ℝ) ≤ 4 * (D : ℝ) := by
          push_cast
          have h1 : (Nat.floor D_s : ℝ) ≤ D_s := Nat.floor_le hst.1.le
          have h2 : (Nat.floor L_s : ℝ) ≤ L_s := Nat.floor_le hst.2.1.le
          linarith [h1, h2, hD_le_D, hL_le_2D, hD_ge2]
        have hdeg_le : ((8 * r ^ 3 * (Nat.floor D_s + Nat.floor L_s + 1) ^ 5 : ℕ) + 1 : ℝ) ≤
            9000 * (r : ℝ) ^ 3 * (D : ℝ) ^ 5 := by
          push_cast
          have hpow5 : ((Nat.floor D_s : ℝ) + (Nat.floor L_s : ℝ) + 1) ^ 5 ≤
              (4 * (D : ℝ)) ^ 5 := by
            have h1 : (Nat.floor D_s : ℝ) + (Nat.floor L_s : ℝ) + 1 ≤ 4 * (D : ℝ) := by
              simpa using hfl_sum
            exact pow_le_pow_left₀ (by positivity) h1 5
          have h1 : 8 * (r : ℝ) ^ 3 * ((Nat.floor D_s : ℝ) + (Nat.floor L_s : ℝ) + 1) ^ 5 ≤
              8 * (r : ℝ) ^ 3 * (4 * (D : ℝ)) ^ 5 :=
            mul_le_mul_of_nonneg_left hpow5 (by positivity)
          have h2 : (1 : ℝ) ≤ (r : ℝ) ^ 3 * (D : ℝ) ^ 5 := by
            have hD5 : (1 : ℝ) ≤ (D : ℝ) ^ 5 := one_le_pow₀ (by linarith)
            nlinarith only [hr3, hD5]
          have h45 : (4 * (D : ℝ)) ^ 5 = 1024 * (D : ℝ) ^ 5 := by ring
          nlinarith only [h1, h2, h45]
        have hexp_inv : Real.exp (-(c_exp * C_s)) ≤
            720 / ((c_exp * γ_C * (D : ℝ)) ^ 6) := by
          have harg : c_exp * γ_C * (D : ℝ) ≤ c_exp * C_s := by
            calc c_exp * γ_C * (D : ℝ) = c_exp * ((D : ℝ) * γ_C) := by ring
              _ ≤ c_exp * C_s := mul_le_mul_of_nonneg_left hlo.2 hc_pos.le
          have hge : (c_exp * γ_C * (D : ℝ)) ^ 6 / 720 ≤ Real.exp (c_exp * C_s) :=
            (exp_ge_pow_six_div (by positivity)).trans (Real.exp_le_exp.mpr harg)
          rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
          linarith [show (c_exp * γ_C * (D : ℝ)) ^ 6 ≤ 720 * Real.exp (c_exp * C_s) by
            have := mul_le_mul_of_nonneg_left hge (by norm_num : (0 : ℝ) ≤ 720)
            linarith]
        have hfinal : 36 * (720 / ((c_exp * γ_C * (D : ℝ)) ^ 6)) *
            (9000 * (r : ℝ) ^ 3 * (D : ℝ) ^ 5) ≤ 1 := by
          have heq : 36 * (720 / ((c_exp * γ_C * (D : ℝ)) ^ 6)) *
              (9000 * (r : ℝ) ^ 3 * (D : ℝ) ^ 5) =
              (36 * 720 * 9000 * (r : ℝ) ^ 3 / (c_exp * γ_C) ^ 6) / (D : ℝ) := by
            field_simp
          rw [heq, div_le_one hD_pos]
          exact hD_LLL
        calc 36 * Real.exp (-(η_val r ^ 2 / (32 * (r : ℝ) ^ 3 * ε_val r)) * C_s) *
              ((8 * r ^ 3 * (Nat.floor D_s + Nat.floor L_s + 1) ^ 5 : ℕ) + 1 : ℝ)
            = 36 * Real.exp (-(c_exp * C_s)) *
                ((8 * r ^ 3 * (Nat.floor D_s + Nat.floor L_s + 1) ^ 5 : ℕ) + 1 : ℝ) := by
              simp only [c_exp]; congr 3; ring
          _ ≤ 36 * (720 / ((c_exp * γ_C * (D : ℝ)) ^ 6)) *
                (9000 * (r : ℝ) ^ 3 * (D : ℝ) ^ 5) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hexp_inv (by positivity)) hdeg_le
                (by positivity) (by positivity)
          _ ≤ 1 := hfinal
      obtain ⟨K_next, L_next, col_step, hsub_t, hcs_L, hcs_prop, hLn_sub, hLn_free,
        hDn_inv, hLn_inv, hCn_inv⟩ := list_nibble_round hr hm K_t L_t
          (fun E hE => hunif E (hsubK hE))
          (fun E hE F hF => hlin E (hsubK hE) F (hsubK hF))
          (ε_val r) (η_val r) D_s L_s C_s
          hε0 hε1 hη0 hηε hηε2 hrε hst.2.2.2.1 hst.2.2.2.2.1 hCL_s hC_ge2 hL_ge_big
          hD_inv hL_inv hC_inv hLLL_s
      refine ⟨K_next, L_next, fun A => if A ∈ K_t then col_step A else c_t A,
        hsub_t.trans hsubK, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro A hA
        rcases Finset.mem_sdiff.mp hA with ⟨hAK, hAnext⟩
        by_cases hAt : A ∈ K_t
        · simpa only [if_pos hAt] using hL_sub A hAt (hcs_L A (Finset.mem_sdiff.mpr ⟨hAt, hAnext⟩))
        · simpa only [if_neg hAt] using hc_L A (Finset.mem_sdiff.mpr ⟨hAK, hAt⟩)
      · intro A hA B hB hAB hinter
        rcases Finset.mem_sdiff.mp hA with ⟨hAK, hAnext⟩
        rcases Finset.mem_sdiff.mp hB with ⟨hBK, hBnext⟩
        by_cases hAt : A ∈ K_t <;> by_cases hBt : B ∈ K_t <;>
          simp only [hAt, hBt, if_true, if_false]
        · exact hcs_prop A (Finset.mem_sdiff.mpr ⟨hAt, hAnext⟩)
            B (Finset.mem_sdiff.mpr ⟨hBt, hBnext⟩) hAB hinter
        · intro heq
          have hmem := hcs_L A (Finset.mem_sdiff.mpr ⟨hAt, hAnext⟩)
          exact hfree A hAt B (Finset.mem_sdiff.mpr ⟨hBK, hBt⟩) hinter (heq ▸ hmem)
        · intro heq
          have hmem := hcs_L B (Finset.mem_sdiff.mpr ⟨hBt, hBnext⟩)
          have hi' : (B ∩ A).Nonempty := by simpa only [Finset.inter_comm] using hinter
          exact hfree B hBt A (Finset.mem_sdiff.mpr ⟨hAK, hAt⟩) hi' (heq.symm ▸ hmem)
        · exact hc_prop A (Finset.mem_sdiff.mpr ⟨hAK, hAt⟩)
            B (Finset.mem_sdiff.mpr ⟨hBK, hBt⟩) hAB hinter
      · intro A hA
        exact (hLn_sub A hA).trans (hL_sub A (hsub_t hA))
      · intro A hA B hB hinter
        rcases Finset.mem_sdiff.mp hB with ⟨hBK, hBnext⟩
        by_cases hBt : B ∈ K_t
        · simpa only [if_pos hBt] using
            hLn_free A hA B (Finset.mem_sdiff.mpr ⟨hBt, hBnext⟩) hinter
        · simpa only [if_neg hBt] using fun hmem =>
            hfree A (hsub_t hA) B (Finset.mem_sdiff.mpr ⟨hBK, hBt⟩) hinter (hLn_sub A hA hmem)
      · intro x
        simp only [odeState]
        have h1 : 1 - ε_val r + 8 * (r : ℝ) * (ε_val r) ^ 2 + 8 * η_val r ≤
            Real.exp (-ε_val r / 2) := by
          have ha : 1 - ε_val r / 2 ≤ Real.exp (-ε_val r / 2) := by
            linarith [Real.add_one_le_exp (-ε_val r / 2)]
          linarith [hdrift, hη0, ha]
        exact (hDn_inv x).trans (mul_le_mul_of_nonneg_left h1 hst.1.le)
      · intro A hA
        simp only [odeState]
        exact hLn_inv A hA
      · intro x c
        simp only [odeState]
        exact hCn_inv x c
  
  obtain ⟨K_R, L_R, c_R, hsubK, hc_L, hc_prop, hL_sub, hfree, hD_inv, hL_inv, _⟩ :=
    hiter (R_rounds r) le_rfl
  let d_R : ℕ := Nat.floor (odeState r (D : ℝ) (R_rounds r)).1
  have hd_deg : ∀ v, (K_R.filter (fun A => v ∈ A)).card ≤ d_R :=
    fun v => Nat.le_floor (hD_inv v)
  have hD_R_eq : (odeState r (D : ℝ) (R_rounds r)).1 = (D : ℝ) * Real.exp (-8 * (r : ℝ) ^ 2) := by
    rw [ode_D_eq, show -(R_rounds r : ℝ) * ε_val r / 2 = -8 * (r : ℝ) ^ 2 by
      have : (R_rounds r : ℝ) * ε_val r = 16 * (r : ℝ) ^ 2 := hRε
      linarith]
  have hL_R_lo : (D : ℝ) * Real.exp (-6 * (r : ℝ) ^ 2) ≤
      (odeState r (D : ℝ) (R_rounds r)).2.1 := (ode_L_C_lower hr hD_pos (R_rounds r) le_rfl).1
  have hr_lt_exp : (r : ℝ) < Real.exp (2 * (r : ℝ) ^ 2) := by
    have h1 : 1 + 2 * (r : ℝ) ^ 2 ≤ Real.exp (2 * (r : ℝ) ^ 2) := by
      linarith [Real.add_one_le_exp (2 * (r : ℝ) ^ 2)]
    nlinarith only [h1, hr4, hr2]
  have hgap_R : (r : ℝ) * (d_R : ℝ) < (odeState r (D : ℝ) (R_rounds r)).2.1 := by
    have hd_le : (d_R : ℝ) ≤ (D : ℝ) * Real.exp (-8 * (r : ℝ) ^ 2) := by
      rw [← hD_R_eq]; exact Nat.floor_le (ode_pos_and_ratio hr hD_pos (R_rounds r)).1.le
    have hmul : (r : ℝ) * ((D : ℝ) * Real.exp (-8 * (r : ℝ) ^ 2)) <
        (D : ℝ) * Real.exp (-6 * (r : ℝ) ^ 2) := by
      have heq : (D : ℝ) * Real.exp (-6 * (r : ℝ) ^ 2) =
          Real.exp (2 * (r : ℝ) ^ 2) * ((D : ℝ) * Real.exp (-8 * (r : ℝ) ^ 2)) := by
        rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
      rw [heq]
      exact mul_lt_mul_of_pos_right hr_lt_exp (mul_pos hD_pos (Real.exp_pos _))
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hd_le (by linarith))
      (lt_of_lt_of_le hmul hL_R_lo)
  exact finish_with_reserve hm K K_R L L_R c_R hc_prop hc_L
    (fun A hA => (hunif A (hsubK hA)).le) hd_deg
    (fun A hA => ⟨by
      have h1 : ((r * (d_R - 1) : ℕ) : ℝ) < ((L_R A).card : ℝ) := by
        have hsub : ((r * (d_R - 1) : ℕ) : ℝ) ≤ (r : ℝ) * (d_R : ℝ) := by
          exact_mod_cast Nat.mul_le_mul_left r (Nat.sub_le d_R 1)
        exact lt_of_le_of_lt hsub (lt_of_lt_of_le hgap_R (hL_inv A hA))
      exact_mod_cast h1, hL_sub A hA⟩)
    hfree

end UniformListColoring

section FinalReduction

lemma case_one : ∃ D₀ : ℕ, ∀ n D m : ℕ, D₀ ≤ D → 0 < m →
    ∀ (H : Finset (Finset (Fin n))) (L : Finset (Fin n) → Finset (Fin m)),
      (∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1) →
      (∀ A ∈ H, 2 ≤ A.card ∧ A.card ≤ 2 * 1) →
      (∀ i, (H.filter (fun A => i ∈ A)).card ≤ D) → (∀ A ∈ H, D + D / 1 ≤ (L A).card) →
      ∃ c : Finset (Fin n) → Fin m,
        (∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).Nonempty → c A ≠ c B) ∧ ∀ A ∈ H, c A ∈ L A := by
  refine ⟨1, fun n D m hD hm H L _ hsize hdeg hL => greedy H L hm ?_⟩
  intro A hA
  have h1 := nbhd_le H D A hA hdeg
  have h2 := hsize A hA
  have h3 := hL A hA
  rw [Nat.div_one] at h3
  have h4 : A.card * (D - 1) ≤ 2 * (D - 1) := Nat.mul_le_mul_right _ h2.2
  omega

lemma padding {V : Type} [Fintype V] [DecidableEq V] (r D : ℕ) (hD : 0 < D)
    (H : Finset (Finset V))
    (hlin : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1)
    (hrank : ∀ A ∈ H, A.card ≤ r)
    (hdeg : ∀ v, (H.filter (fun A => v ∈ A)).card ≤ D) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (f : V ↪ W)
      (g : Finset V ↪ Finset W) (K : Finset (Finset W)),
      K = H.map g ∧
      (∀ A v, f v ∈ g A ↔ v ∈ A) ∧
      (∀ A ∈ K, A.card = r) ∧
      (∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1) ∧
      ∀ v, (K.filter (fun A => v ∈ A)).card ≤ D := by
  let W := V ⊕ (Finset V × Fin r)
  let f : V ↪ W := ⟨Sum.inl, Sum.inl_injective⟩
  let pad (A : Finset V) : Finset W :=
    A.map f ∪ (Finset.univ.filter fun i : Fin r => i.val < r - A.card).image (fun i => Sum.inr (A, i))
  have hin (A : Finset V) (v : V) : f v ∈ pad A ↔ v ∈ A := by simp [pad, f]
  have hout (A B : Finset V) (i : Fin r) :
      Sum.inr (B, i) ∈ pad A ↔ B = A ∧ i.val < r - A.card := by
    simp [pad, f, eq_comm, and_comm]
  let g : Finset V ↪ Finset W := ⟨pad, fun A B h => by
    ext v; rw [← hin A v, ← hin B v, h]⟩
  let K := H.map g
  refine ⟨W, inferInstance, inferInstance, f, g, K, rfl, hin, ?_, ?_, ?_⟩
  · intro A hA
    obtain ⟨B, hB, rfl⟩ := Finset.mem_map.mp hA
    change (pad B).card = r
    have hdis : Disjoint (B.map f)
        ((Finset.univ.filter fun i : Fin r => i.val < r - B.card).image (fun i => Sum.inr (B, i))) := by
      rw [Finset.disjoint_left]
      intro x hx hy
      obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp hx
      simp [f] at hy
    have hcount : (Finset.univ.filter fun i : Fin r => i.val < r - B.card).card = r - B.card := by
      let e : Fin (r - B.card) ↪ Fin r := ⟨fun i => ⟨i.val, i.isLt.trans_le (Nat.sub_le ..)⟩,
        fun _ _ h => Fin.ext (congrArg (fun j : Fin r => j.val) h)⟩
      have he : Finset.univ.filter (fun i : Fin r => i.val < r - B.card) = Finset.univ.map e := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, e]
        constructor
        · intro h; exact ⟨⟨i.val, h⟩, Fin.ext rfl⟩
        · rintro ⟨j, rfl⟩; exact j.isLt
      rw [he, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    unfold pad
    rw [Finset.card_union_of_disjoint hdis, Finset.card_map,
      Finset.card_image_of_injective _ (fun _ _ he => congrArg Prod.snd (Sum.inr.inj he)), hcount]
    have := hrank B hB
    omega
  · intro E hE F hF hAB
    obtain ⟨A, hA, rfl⟩ := Finset.mem_map.mp hE
    obtain ⟨B, hB, rfl⟩ := Finset.mem_map.mp hF
    have hn : A ≠ B := fun h => hAB (congrArg g h)
    apply Finset.card_le_one.mpr
    have old (x : W) (hx : x ∈ g A ∩ g B) : ∃ v ∈ A ∩ B, f v = x := by
      rcases x with x | ⟨C, i⟩
      · exact ⟨x, Finset.mem_inter.mpr ⟨(hin A x).mp (Finset.mem_inter.mp hx).1,
          (hin B x).mp (Finset.mem_inter.mp hx).2⟩, rfl⟩
      · exact (hn (((hout A C i).mp (Finset.mem_inter.mp hx).1).1.symm.trans
          ((hout B C i).mp (Finset.mem_inter.mp hx).2).1)).elim
    intro x hx y hy
    obtain ⟨u, hu, rfl⟩ := old x hx
    obtain ⟨v, hv, rfl⟩ := old y hy
    exact congrArg f (Finset.card_le_one.mp (hlin A hA B hB hn) u hu v hv)
  · intro v
    rcases v with v | ⟨A, i⟩
    · have he : K.filter (fun E => f v ∈ E) = (H.filter (fun E => v ∈ E)).map g := by
        ext E
        simp only [K, Finset.mem_filter, Finset.mem_map]
        constructor
        · rintro ⟨⟨A, hA, rfl⟩, hv⟩; exact ⟨A, ⟨hA, (hin A v).mp hv⟩, rfl⟩
        · rintro ⟨A, ⟨hA, hv⟩, rfl⟩; exact ⟨⟨A, hA, rfl⟩, (hin A v).mpr hv⟩
      change (K.filter (fun E => f v ∈ E)).card ≤ D
      rw [he, Finset.card_map]
      exact hdeg v
    · apply le_trans _ hD
      apply Finset.card_le_one.mpr
      intro E hE F hF
      obtain ⟨hE, hVE⟩ := Finset.mem_filter.mp hE
      obtain ⟨hF, hVF⟩ := Finset.mem_filter.mp hF
      obtain ⟨B, _, rfl⟩ := Finset.mem_map.mp hE
      obtain ⟨C, _, rfl⟩ := Finset.mem_map.mp hF
      exact congrArg g (((hout B A i).mp hVE).1.symm.trans ((hout C A i).mp hVF).1)

end FinalReduction

end Erdos19H1

theorem OMA.closed_R_Erdos19_erdos_19_variants_kahn_R1_H1 : OMA.R_Erdos19_erdos_19_variants_kahn_R1.H1 := by
  intro q hq
  by_cases hq1 : q = 1
  · subst hq1; exact Erdos19H1.case_one
  · have hq2 : 2 ≤ q := by omega
    have hr : 4 ≤ 2 * q := by omega
    obtain ⟨D₀, hD₀⟩ := Erdos19H1.uniform_list_coloring (2 * q) hr
    refine ⟨max D₀ (2 * q), fun n D m hD hm H L hlin hsize hdeg hL => ?_⟩
    have hD_ge_D0 : D₀ ≤ D := (le_max_left _ _).trans hD
    have hD_ge_r : 2 * q ≤ D := (le_max_right _ _).trans hD
    obtain ⟨W, _, _, f, g, K, hKeq, hin, hunif, hKlin, hKdeg⟩ :=
      Erdos19H1.padding (2 * q) D (by omega) H hlin (fun A hA => (hsize A hA).2) hdeg
    let eW : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
    let mapE : Finset W ↪ Finset (Fin (Fintype.card W)) :=
      (Finset.mapEmbedding eW.toEmbedding).toEmbedding
    have hmapE_apply : ∀ s : Finset W, mapE s = s.map eW.toEmbedding := fun _ => rfl
    let emb : Finset (Fin n) ↪ Finset (Fin (Fintype.card W)) := g.trans mapE
    let K' : Finset (Finset (Fin (Fintype.card W))) := K.map mapE
    have hK'_eq : K' = H.map emb := by
      simp only [K', hKeq, emb, Finset.map_map]
    let L' : Finset (Fin (Fintype.card W)) → Finset (Fin m) := fun E =>
      if h : ∃ A ∈ H, emb A = E then L (Classical.choose h) else ∅
    have hL'_emb : ∀ A ∈ H, L' (emb A) = L A := fun A hA => by
      have hex : ∃ B ∈ H, emb B = emb A := ⟨A, hA, rfl⟩
      simp only [L', dif_pos hex]
      have hspec := Classical.choose_spec hex
      rw [emb.injective hspec.2]
    have hK'_unif : ∀ E ∈ K', E.card = 2 * q := by
      intro E hE
      rcases Finset.mem_map.mp hE with ⟨E₀, hE₀, rfl⟩
      simpa only [hmapE_apply, Finset.card_map] using hunif E₀ hE₀
    have hK'_lin : ∀ E ∈ K', ∀ F ∈ K', E ≠ F → (E ∩ F).card ≤ 1 := by
      intro E hE F hF hne
      rcases Finset.mem_map.mp hE with ⟨E₀, hE₀, rfl⟩
      rcases Finset.mem_map.mp hF with ⟨F₀, hF₀, rfl⟩
      have hne0 : E₀ ≠ F₀ := fun h => hne (congrArg mapE h)
      have hinter : mapE E₀ ∩ mapE F₀ = mapE (E₀ ∩ F₀) := by
        ext v
        simp only [hmapE_apply, Finset.mem_inter, Finset.mem_map]
        constructor
        · rintro ⟨⟨w₁, hw₁, rfl⟩, ⟨w₂, hw₂, hEq⟩⟩
          have hw : w₂ = w₁ := eW.injective hEq
          exact ⟨w₁, ⟨hw₁, hw ▸ hw₂⟩, rfl⟩
        · rintro ⟨w, ⟨hw₁, hw₂⟩, rfl⟩
          exact ⟨⟨w, hw₁, rfl⟩, ⟨w, hw₂, rfl⟩⟩
      rw [hinter]
      simpa only [hmapE_apply, Finset.card_map] using hKlin E₀ hE₀ F₀ hF₀ hne0
    have hK'_deg : ∀ i : Fin (Fintype.card W), (K'.filter (fun E => i ∈ E)).card ≤ D := by
      intro i
      have heq : K'.filter (fun E => i ∈ E) = (K.filter (fun E₀ => eW.symm i ∈ E₀)).map mapE := by
        ext E
        simp only [K', Finset.mem_filter, Finset.mem_map]
        constructor
        · rintro ⟨⟨E₀, hE₀, rfl⟩, hi⟩
          rw [hmapE_apply] at hi
          rcases Finset.mem_map.mp hi with ⟨w, hw, hwi⟩
          have hw' : w = eW.symm i := eW.injective (by rw [eW.apply_symm_apply]; exact hwi)
          exact ⟨E₀, ⟨hE₀, hw' ▸ hw⟩, rfl⟩
        · rintro ⟨E₀, ⟨hE₀, hw⟩, rfl⟩
          refine ⟨⟨E₀, hE₀, rfl⟩, ?_⟩
          rw [hmapE_apply]
          exact Finset.mem_map.mpr ⟨eW.symm i, hw, by simp⟩
      rw [heq, Finset.card_map]
      exact hKdeg (eW.symm i)
    have hK'_L : ∀ E ∈ K', (1 + 1 / ((2 * q : ℕ) : ℝ)) * (D : ℝ) ≤ ((L' E).card : ℝ) := by
      intro E hE
      rw [hK'_eq] at hE
      rcases Finset.mem_map.mp hE with ⟨A, hA, rfl⟩
      rw [hL'_emb A hA]
      have hdiv : D ≤ 2 * q * (D / q) := by
        have hmod := Nat.div_add_mod D q
        have hlt := Nat.mod_lt D hq
        have h4 : 2 ≤ D / q := (Nat.le_div_iff_mul_le hq).mpr (by omega)
        have h5 : q ≤ q * (D / q) := by nlinarith
        have h2c : 2 * q * (D / q) = 2 * (q * (D / q)) := by ring
        omega
      have hdivR : (D : ℝ) / ((2 * q : ℕ) : ℝ) ≤ ((D / q : ℕ) : ℝ) := by
        rw [div_le_iff₀ (by positivity)]
        have : (D : ℝ) ≤ ((2 * q : ℕ) : ℝ) * ((D / q : ℕ) : ℝ) := by
          exact_mod_cast hdiv
        linarith
      have hLA : ((D + D / q : ℕ) : ℝ) ≤ ((L A).card : ℝ) := Nat.cast_le.mpr (hL A hA)
      push_cast at hLA
      linarith [hdivR, hLA, show (1 + 1 / ((2 * q : ℕ) : ℝ)) * (D : ℝ) =
        (D : ℝ) + (D : ℝ) / ((2 * q : ℕ) : ℝ) by ring]
    obtain ⟨c', hc'_prop, hc'_L⟩ :=
      hD₀ (Fintype.card W) D m hD_ge_D0 hm K' L' hK'_lin hK'_unif hK'_deg hK'_L
    refine ⟨fun A => c' (emb A), ?_, ?_⟩
    · intro A hA B hB hAB hinter
      have hEA : emb A ∈ K' := by rw [hK'_eq]; exact Finset.mem_map.mpr ⟨A, hA, rfl⟩
      have hEB : emb B ∈ K' := by rw [hK'_eq]; exact Finset.mem_map.mpr ⟨B, hB, rfl⟩
      have hEne : emb A ≠ emb B := fun h => hAB (emb.injective h)
      have hEint : (emb A ∩ emb B).Nonempty := by
        rcases hinter with ⟨v, hv⟩
        rcases Finset.mem_inter.mp hv with ⟨hvA, hvB⟩
        refine ⟨eW (f v), Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
        · change eW (f v) ∈ mapE (g A)
          rw [hmapE_apply]; exact Finset.mem_map.mpr ⟨f v, (hin A v).mpr hvA, rfl⟩
        · change eW (f v) ∈ mapE (g B)
          rw [hmapE_apply]; exact Finset.mem_map.mpr ⟨f v, (hin B v).mpr hvB, rfl⟩
      exact hc'_prop (emb A) hEA (emb B) hEB hEne hEint
    · intro A hA
      have hEA : emb A ∈ K' := by rw [hK'_eq]; exact Finset.mem_map.mpr ⟨A, hA, rfl⟩
      simpa only [hL'_emb A hA] using hc'_L (emb A) hEA
end

section
namespace Erdos19H2

open Finset
open scoped BigOperators Classical

section LLL

noncomputable def good {Ω I : Type*} [Fintype Ω] [DecidableEq Ω]
    (A : I → Finset Ω) (T : Finset I) : Finset Ω :=
  Finset.univ.filter (fun ω => ∀ j ∈ T, ω ∉ A j)

lemma good_empty : type_of% @_root_.Erdos19H1.good_empty := @_root_.Erdos19H1.good_empty

lemma good_insert : type_of% @_root_.Erdos19H1.good_insert := @_root_.Erdos19H1.good_insert

lemma good_card_split : type_of% @_root_.Erdos19H1.good_card_split := @_root_.Erdos19H1.good_card_split

lemma good_antitone : type_of% @_root_.Erdos19H1.good_antitone := @_root_.Erdos19H1.good_antitone

lemma one_sub_mul_le_pow_aux : type_of% @_root_.Erdos19H1.one_sub_mul_le_pow_aux := @_root_.Erdos19H1.one_sub_mul_le_pow_aux

lemma lll_step_chain : type_of% @_root_.Erdos19H1.lll_step_chain := @_root_.Erdos19H1.lll_step_chain

theorem lll_symmetric : type_of% @_root_.Erdos19H1.lll_symmetric := @_root_.Erdos19H1.lll_symmetric

def DependsOn {X α : Type*} (S : Finset X) (E : Finset (X → α)) : Prop :=
  ∀ f g : X → α, (∀ x ∈ S, f x = g x) → (f ∈ E ↔ g ∈ E)

lemma dependsOn_mono : type_of% @_root_.Erdos19H1.dependsOn_mono := @_root_.Erdos19H1.dependsOn_mono

lemma dependsOn_union : type_of% @_root_.Erdos19H1.dependsOn_union := @_root_.Erdos19H1.dependsOn_union

lemma dependsOn_good : type_of% @_root_.Erdos19H1.dependsOn_good := @_root_.Erdos19H1.dependsOn_good

def splitProdEquiv {X α : Type*} (S : Finset X) [DecidablePred (fun x => x ∈ S)] :
    (X → α) ≃ (({x : X // x ∈ S} → α) × ({x : X // x ∉ S} → α)) where
  toFun f := (fun x => f x.1, fun y => f y.1)
  invFun p x := if hx : x ∈ S then p.1 ⟨x, hx⟩ else p.2 ⟨x, hx⟩
  left_inv f := funext fun x => by by_cases hx : x ∈ S <;> simp [hx]
  right_inv p := by ext x <;> simp [x.2]

theorem card_inter_of_dependsOn_disjoint : type_of% @_root_.Erdos19H1.card_inter_of_dependsOn_disjoint := @_root_.Erdos19H1.card_inter_of_dependsOn_disjoint

theorem lll_of_dependsOn : type_of% @_root_.Erdos19H1.lll_of_dependsOn := @_root_.Erdos19H1.lll_of_dependsOn

end LLL

section Concentration

lemma exp_sub_one_sub_le_sq : type_of% @_root_.Erdos19H1.exp_sub_one_sub_le_sq := @_root_.Erdos19H1.exp_sub_one_sub_le_sq

lemma bernoulli_mgf_step : type_of% @_root_.Erdos19H1.bernoulli_mgf_step := @_root_.Erdos19H1.bernoulli_mgf_step

lemma one_sub_ge_exp_neg_sub_sq : type_of% @_root_.Erdos19H1.one_sub_ge_exp_neg_sub_sq := @_root_.Erdos19H1.one_sub_ge_exp_neg_sub_sq

lemma one_sub_pow_le_quad : type_of% @_root_.Erdos19H1.one_sub_pow_le_quad := @_root_.Erdos19H1.one_sub_pow_le_quad

lemma exp_ge_pow_five_div : type_of% @_root_.Erdos19H1.exp_ge_pow_five_div := @_root_.Erdos19H1.exp_ge_pow_five_div

lemma exp_mul_sub_one_le : type_of% @_root_.Erdos19H1.exp_mul_sub_one_le := @_root_.Erdos19H1.exp_mul_sub_one_le

lemma mgf_bernoulli_mcdiarmid : type_of% @_root_.Erdos19H1.mgf_bernoulli_mcdiarmid := @_root_.Erdos19H1.mgf_bernoulli_mcdiarmid

theorem bernoulli_mcdiarmid_sub : type_of% @_root_.Erdos19H1.bernoulli_mcdiarmid_sub := @_root_.Erdos19H1.bernoulli_mcdiarmid_sub

theorem weighted_chernoff_sub : type_of% @_root_.Erdos19H1.weighted_chernoff_sub := @_root_.Erdos19H1.weighted_chernoff_sub

end Concentration

section NibbleRound

def liftH {α : Type*} [DecidableEq α] (H A : Finset (Finset α)) : Finset ↥H :=
  Finset.univ.filter (fun e : ↥H => e.1 ∈ A)

lemma mem_liftH {α : Type*} [DecidableEq α] {H A : Finset (Finset α)} {e : ↥H} :
    e ∈ liftH H A ↔ e.1 ∈ A := by
  simp [liftH]

lemma card_liftH {α : Type*} [DecidableEq α] {H A : Finset (Finset α)} (hA : A ⊆ H) :
    (liftH H A).card = A.card := by
  refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
  · intro e he; exact (Finset.mem_filter.mp he).2
  · intro e₁ _ e₂ _ h; exact Subtype.ext h
  · intro E hE; exact ⟨⟨E, hA hE⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hE⟩, rfl⟩

lemma sum_liftH {α β : Type*} [DecidableEq α] [AddCommMonoid β]
    {H A : Finset (Finset α)} (hA : A ⊆ H) (g : Finset α → β) :
    ∑ e ∈ liftH H A, g e.1 = ∑ E ∈ A, g E := by
  refine Finset.sum_bij (fun e _ => e.1) ?_ ?_ ?_ ?_
  · intro e he; exact (Finset.mem_filter.mp he).2
  · intro e₁ _ e₂ _ h; exact Subtype.ext h
  · intro E hE; exact ⟨⟨E, hA hE⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hE⟩, rfl⟩
  · intro _ _; rfl

lemma liftH_union {α : Type*} [DecidableEq α] (H A B : Finset (Finset α)) :
    liftH H (A ∪ B) = liftH H A ∪ liftH H B := by
  ext e; simp [liftH]

noncomputable def selSet {α : Type*} [DecidableEq α] {H : Finset (Finset α)} {Q : ℕ}
    (ω : ↥H → Fin Q) : Finset (Finset α) :=
  H.filter (fun E => ∃ h : E ∈ H, (ω ⟨E, h⟩).val = 0)

lemma selSet_subset {α : Type*} [DecidableEq α] {H : Finset (Finset α)} {Q : ℕ}
    (ω : ↥H → Fin Q) : selSet ω ⊆ H :=
  Finset.filter_subset _ _

lemma mem_selSet_iff {α : Type*} [DecidableEq α] {H : Finset (Finset α)} {Q : ℕ}
    (ω : ↥H → Fin Q) (e : ↥H) : e.1 ∈ selSet ω ↔ (ω e).val = 0 := by
  simp only [selSet, Finset.mem_filter]
  exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨e.2, e.2, h⟩⟩

lemma selSet_update_of_ne_zero {α : Type*} [DecidableEq α] {H : Finset (Finset α)} {Q : ℕ}
    (ω : ↥H → Fin Q) (e : ↥H) {a b : Fin Q} (ha : a.val ≠ 0) (hb : b.val ≠ 0) :
    selSet (Function.update ω e a) = selSet (Function.update ω e b) := by
  ext E
  simp only [selSet, Finset.mem_filter]
  constructor
  · rintro ⟨hE, _, h0⟩
    refine ⟨hE, hE, ?_⟩
    by_cases he : (⟨E, hE⟩ : ↥H) = e
    · subst he; simp only [Function.update_self] at h0; exact absurd h0 ha
    · simpa only [Function.update_of_ne he] using h0
  · rintro ⟨hE, _, h0⟩
    refine ⟨hE, hE, ?_⟩
    by_cases he : (⟨E, hE⟩ : ↥H) = e
    · subst he; simp only [Function.update_self] at h0; exact absurd h0 hb
    · simpa only [Function.update_of_ne he] using h0

lemma selSet_update_zero {α : Type*} [DecidableEq α] {H : Finset (Finset α)} {Q : ℕ} (hQ : 0 < Q)
    (ω : ↥H → Fin Q) (e : ↥H) {a : Fin Q} (ha : a.val ≠ 0) :
    selSet (Function.update ω e ⟨0, hQ⟩) = insert e.1 (selSet (Function.update ω e a)) := by
  ext E
  simp only [selSet, Finset.mem_filter, Finset.mem_insert]
  constructor
  · rintro ⟨hE, _, h0⟩
    by_cases he : (⟨E, hE⟩ : ↥H) = e
    · left; exact congrArg Subtype.val he
    · right; refine ⟨hE, hE, ?_⟩; simpa only [Function.update_of_ne he] using h0
  · rintro (rfl | ⟨hE, _, h0⟩)
    · exact ⟨e.2, e.2, by simp⟩
    · refine ⟨hE, hE, ?_⟩
      by_cases he : (⟨E, hE⟩ : ↥H) = e
      · subst he; simp only [Function.update_self] at h0; exact absurd h0 ha
      · simpa only [Function.update_of_ne he] using h0

lemma abs_card_sub_le : type_of% @_root_.Erdos19H1.abs_card_sub_le := @_root_.Erdos19H1.abs_card_sub_le

lemma avg_forall_ne_zero : type_of% @_root_.Erdos19H1.avg_forall_ne_zero := @_root_.Erdos19H1.avg_forall_ne_zero

lemma avg_sum_disjoint_filter : type_of% @_root_.Erdos19H1.avg_sum_disjoint_filter := @_root_.Erdos19H1.avg_sum_disjoint_filter

lemma avg_sum_card_filter_zero : type_of% @_root_.Erdos19H1.avg_sum_card_filter_zero := @_root_.Erdos19H1.avg_sum_card_filter_zero

lemma card_touching_erase_eq {α : Type*} [DecidableEq α]
    (H : Finset (Finset α)) (k : ℕ) (hk : 2 ≤ k)
    (hH_unif : ∀ E ∈ H, E.card = k)
    (hH_lin : ∀ E ∈ H, ∀ F ∈ H, E ≠ F → (E ∩ F).card ≤ 1)
    {E : Finset α} (hE : E ∈ H) {v : α} (hv : v ∈ E) :
    ((H.filter (fun F => ((E.erase v) ∩ F).Nonempty)).card : ℝ) =
      1 + ∑ w ∈ E.erase v, (((H.filter (fun F => w ∈ F)).card : ℝ) - 1) := by
  have hEr_ne : (E.erase v).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hv, hH_unif E hE]; omega
  let B : α → Finset (Finset α) := fun w => (H.filter (fun F => w ∈ F)).erase E
  have hEq : H.filter (fun F => ((E.erase v) ∩ F).Nonempty) = insert E ((E.erase v).biUnion B) := by
    ext F
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_biUnion, B]
    constructor
    · rintro ⟨hF, ⟨w, hw⟩⟩
      rw [Finset.mem_inter] at hw
      by_cases hFE : F = E
      · exact Or.inl hFE
      · exact Or.inr ⟨w, hw.1, Finset.mem_erase.mpr ⟨hFE, Finset.mem_filter.mpr ⟨hF, hw.2⟩⟩⟩
    · rintro (rfl | ⟨w, hw, hFB⟩)
      · obtain ⟨w, hw⟩ := hEr_ne
        exact ⟨hE, ⟨w, Finset.mem_inter.mpr ⟨hw, Finset.mem_of_mem_erase hw⟩⟩⟩
      · rcases Finset.mem_erase.mp hFB with ⟨_, hFmem⟩
        rcases Finset.mem_filter.mp hFmem with ⟨hF, hwF⟩
        exact ⟨hF, ⟨w, Finset.mem_inter.mpr ⟨hw, hwF⟩⟩⟩
  have hE_notMem : E ∉ (E.erase v).biUnion B := by
    simp [B]
  have hdisj : ((E.erase v) : Set α).PairwiseDisjoint B := by
    intro w₁ hw₁ w₂ hw₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro F hF₁ hF₂
    simp only [B, Finset.mem_erase, Finset.mem_filter] at hF₁ hF₂
    have hsub : ({w₁, w₂} : Finset α) ⊆ E ∩ F := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx2
      · exact Finset.mem_inter.mpr ⟨Finset.mem_of_mem_erase hw₁, hF₁.2.2⟩
      · rw [Finset.mem_singleton.mp hx2]
        exact Finset.mem_inter.mpr ⟨Finset.mem_of_mem_erase hw₂, hF₂.2.2⟩
    have h2 : 2 ≤ (E ∩ F).card := by
      calc 2 = ({w₁, w₂} : Finset α).card := (Finset.card_pair hne).symm
        _ ≤ (E ∩ F).card := Finset.card_le_card hsub
    have h1 := hH_lin E hE F hF₁.2.1 (Ne.symm hF₁.1)
    omega
  rw [hEq, Finset.card_insert_of_notMem hE_notMem, Finset.card_biUnion hdisj]
  push_cast
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun w hw => ?_
  have hEmem : E ∈ H.filter (fun F => w ∈ F) :=
    Finset.mem_filter.mpr ⟨hE, Finset.mem_of_mem_erase hw⟩
  have hpos : 1 ≤ (H.filter (fun F => w ∈ F)).card := Finset.card_pos.mpr ⟨E, hEmem⟩
  rw [Finset.card_erase_of_mem hEmem, Nat.cast_sub hpos, Nat.cast_one]

lemma card_hv_touching_le {α : Type*} [DecidableEq α]
    (H : Finset (Finset α))
    (hH_lin : ∀ E ∈ H, ∀ F ∈ H, E ≠ F → (E ∩ F).card ≤ 1)
    (v : α) (F : Finset α) :
    ((H.filter (fun E => v ∈ E)).filter (fun E => ((E.erase v) ∩ F).Nonempty)).card ≤ F.card := by
  let S := (H.filter (fun E => v ∈ E)).filter (fun E => ((E.erase v) ∩ F).Nonempty)
  let pick : Finset α → α := fun E =>
    if h : ((E.erase v) ∩ F).Nonempty then h.choose else v
  refine Finset.card_le_card_of_injOn pick ?_ ?_
  · intro E hE
    have hne : ((E.erase v) ∩ F).Nonempty := (Finset.mem_filter.mp hE).2
    simp only [pick, dif_pos hne]
    exact (Finset.mem_inter.mp hne.choose_spec).2
  · intro E₁ hE₁ E₂ hE₂ heq
    have hne₁ : ((E₁.erase v) ∩ F).Nonempty := (Finset.mem_filter.mp hE₁).2
    have hne₂ : ((E₂.erase v) ∩ F).Nonempty := (Finset.mem_filter.mp hE₂).2
    have h1 := Finset.mem_filter.mp (Finset.mem_filter.mp hE₁).1
    have h2 := Finset.mem_filter.mp (Finset.mem_filter.mp hE₂).1
    simp only [pick, dif_pos hne₁, dif_pos hne₂] at heq
    set w := hne₁.choose
    have hw₁ : w ∈ E₁.erase v := (Finset.mem_inter.mp hne₁.choose_spec).1
    have hw₂ : w ∈ E₂.erase v := by rw [heq]; exact (Finset.mem_inter.mp hne₂.choose_spec).1
    have hwv : w ≠ v := (Finset.mem_erase.mp hw₁).1
    by_contra hEne
    have hsub : ({w, v} : Finset α) ⊆ E₁ ∩ E₂ := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx2
      · exact Finset.mem_inter.mpr ⟨Finset.mem_of_mem_erase hw₁, Finset.mem_of_mem_erase hw₂⟩
      · rw [Finset.mem_singleton.mp hx2]; exact Finset.mem_inter.mpr ⟨h1.2, h2.2⟩
    have hle := hH_lin E₁ h1.1 E₂ h2.1 hEne
    have hge : 2 ≤ (E₁ ∩ E₂).card := by
      calc 2 = ({w, v} : Finset α).card := (Finset.card_pair hwv).symm
        _ ≤ (E₁ ∩ E₂).card := Finset.card_le_card hsub
    omega

lemma card_wasted_le {α : Type*} [DecidableEq α]
    (H : Finset (Finset α)) (k : ℕ)
    (hH_unif : ∀ E ∈ H, E.card = k)
    (U_t : Finset α) (S : Finset (Finset α)) (hS_sub : S ⊆ H) :
    let H_U := H.filter (fun E => (E ∩ U_t).Nonempty)
    let M_bite := S.filter (fun E => ∀ F ∈ S, F ≠ E → Disjoint E F)
    let S_U := S ∩ H_U
    let S_out := S \ S_U
    ((U_t ∩ (S.biUnion id \ M_bite.biUnion id)).card : ℝ) ≤
      2 * (k : ℝ) * ((k : ℝ) * (S_U.card : ℝ) - ((S_U.biUnion id).card : ℝ)) +
        (k : ℝ) * ∑ F ∈ S_out, ((F ∩ S_U.biUnion id).card : ℝ) := by
  intro H_U M_bite S_U S_out
  let Over : Finset (Finset α) :=
    S_U.filter (fun E => ∃ E' ∈ S_U, E' ≠ E ∧ (E ∩ E').Nonempty)
  let Isol : Finset (Finset α) := S_U \ Over
  let Hit : Finset (Finset α) :=
    Isol.filter (fun E => ∃ F ∈ S_out, (E ∩ F).Nonempty)
  have hS_U_sub : S_U ⊆ H := Finset.inter_subset_left.trans hS_sub
  have hOver_sub : Over ⊆ H := (Finset.filter_subset _ _).trans hS_U_sub
  have hHit_sub : Hit ⊆ H := ((Finset.filter_subset _ _).trans Finset.sdiff_subset).trans hS_U_sub
  have hcov : U_t ∩ (S.biUnion id \ M_bite.biUnion id) ⊆ Over.biUnion id ∪ Hit.biUnion id := by
    intro u hu
    simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_biUnion, id_eq] at hu
    rcases hu with ⟨huU, ⟨E, hES, huE⟩, huM⟩
    have hE_HU : E ∈ H_U := Finset.mem_filter.mpr ⟨hS_sub hES, ⟨u, Finset.mem_inter.mpr ⟨huE, huU⟩⟩⟩
    have hE_SU : E ∈ S_U := Finset.mem_inter.mpr ⟨hES, hE_HU⟩
    have hE_notM : E ∉ M_bite := fun hEM => huM ⟨E, hEM, huE⟩
    simp only [M_bite, Finset.mem_filter, hES, true_and, not_forall] at hE_notM
    rcases hE_notM with ⟨F, hFS, hFE, hnd⟩
    have hEF_ne : (E ∩ F).Nonempty := Finset.not_disjoint_iff_nonempty_inter.mp hnd
    by_cases hE_over : E ∈ Over
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨E, hE_over, huE⟩)
    · have hF_notSU : F ∉ S_U := fun hFSU =>
        hE_over (Finset.mem_filter.mpr ⟨hE_SU, ⟨F, hFSU, hFE, hEF_ne⟩⟩)
      have hF_out : F ∈ S_out := Finset.mem_sdiff.mpr ⟨hFS, hF_notSU⟩
      have hE_isol : E ∈ Isol := Finset.mem_sdiff.mpr ⟨hE_SU, hE_over⟩
      have hE_hit : E ∈ Hit := Finset.mem_filter.mpr ⟨hE_isol, ⟨F, hF_out, hEF_ne⟩⟩
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨E, hE_hit, huE⟩)
  have hbi_le : ∀ A : Finset (Finset α), A ⊆ H → (A.biUnion id).card ≤ k * A.card := by
    intro A hA
    calc (A.biUnion id).card ≤ ∑ E ∈ A, E.card := Finset.card_biUnion_le
      _ = ∑ _E ∈ A, k := Finset.sum_congr rfl fun E hE => hH_unif E (hA hE)
      _ = k * A.card := by simp [mul_comm]
  have hstep1 : (U_t ∩ (S.biUnion id \ M_bite.biUnion id)).card ≤ k * Over.card + k * Hit.card := by
    calc (U_t ∩ (S.biUnion id \ M_bite.biUnion id)).card
        ≤ (Over.biUnion id ∪ Hit.biUnion id).card := Finset.card_le_card hcov
      _ ≤ (Over.biUnion id).card + (Hit.biUnion id).card := Finset.card_union_le _ _
      _ ≤ k * Over.card + k * Hit.card := Nat.add_le_add (hbi_le Over hOver_sub) (hbi_le Hit hHit_sub)
  have hOver_le : (Over.card : ℝ) ≤ 2 * ((k : ℝ) * (S_U.card : ℝ) - ((S_U.biUnion id).card : ℝ)) := by
    let V_SU := S_U.biUnion id
    let W2 := V_SU.filter (fun w => 2 ≤ (S_U.filter (fun E => w ∈ E)).card)
    have hOver_cov : Over ⊆ W2.biUnion (fun w => S_U.filter (fun E => w ∈ E)) := by
      intro E hE
      rcases Finset.mem_filter.mp hE with ⟨hESU, E', hE'SU, hne, ⟨w, hw⟩⟩
      rcases Finset.mem_inter.mp hw with ⟨hwE, hwE'⟩
      have hwV : w ∈ V_SU := Finset.mem_biUnion.mpr ⟨E, hESU, hwE⟩
      have h2 : 2 ≤ (S_U.filter (fun F => w ∈ F)).card := by
        have hpair : ({E, E'} : Finset (Finset α)) ⊆ S_U.filter (fun F => w ∈ F) := by
          intro F hF
          rcases Finset.mem_insert.mp hF with rfl | hF2
          · exact Finset.mem_filter.mpr ⟨hESU, hwE⟩
          · rw [Finset.mem_singleton.mp hF2]; exact Finset.mem_filter.mpr ⟨hE'SU, hwE'⟩
        calc 2 = ({E, E'} : Finset (Finset α)).card := (Finset.card_pair hne.symm).symm
          _ ≤ (S_U.filter (fun F => w ∈ F)).card := Finset.card_le_card hpair
      exact Finset.mem_biUnion.mpr ⟨w, Finset.mem_filter.mpr ⟨hwV, h2⟩,
        Finset.mem_filter.mpr ⟨hESU, hwE⟩⟩
    have hO_nat : Over.card ≤ 2 * ∑ w ∈ V_SU, ((S_U.filter (fun E => w ∈ E)).card - 1) := by
      calc Over.card
          ≤ (W2.biUnion (fun w => S_U.filter (fun E => w ∈ E))).card := Finset.card_le_card hOver_cov
        _ ≤ ∑ w ∈ W2, (S_U.filter (fun E => w ∈ E)).card := Finset.card_biUnion_le
        _ ≤ ∑ w ∈ W2, 2 * ((S_U.filter (fun E => w ∈ E)).card - 1) := by
            refine Finset.sum_le_sum fun w hw => ?_
            have h2 := (Finset.mem_filter.mp hw).2
            omega
        _ ≤ ∑ w ∈ V_SU, 2 * ((S_U.filter (fun E => w ∈ E)).card - 1) :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        _ = 2 * ∑ w ∈ V_SU, ((S_U.filter (fun E => w ∈ E)).card - 1) := by rw [Finset.mul_sum]
    have hsum_deg : ∑ w ∈ V_SU, (S_U.filter (fun E => w ∈ E)).card = k * S_U.card := by
      calc ∑ w ∈ V_SU, (S_U.filter (fun E => w ∈ E)).card
          = ∑ w ∈ V_SU, ∑ E ∈ S_U, if w ∈ E then 1 else 0 := by
            refine Finset.sum_congr rfl fun w _ => by rw [Finset.card_filter]
        _ = ∑ E ∈ S_U, ∑ w ∈ V_SU, if w ∈ E then 1 else 0 := Finset.sum_comm
        _ = ∑ E ∈ S_U, E.card := by
            refine Finset.sum_congr rfl fun E hE => ?_
            have hEV : E ⊆ V_SU := fun w hw => Finset.mem_biUnion.mpr ⟨E, hE, hw⟩
            rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hEV]
        _ = ∑ _E ∈ S_U, k := Finset.sum_congr rfl fun E hE => hH_unif E (hS_U_sub hE)
        _ = k * S_U.card := by simp [mul_comm]
    have hsum_sub : (∑ w ∈ V_SU, ((S_U.filter (fun E => w ∈ E)).card - 1)) + V_SU.card = k * S_U.card := by
      rw [← hsum_deg]
      have h1 : V_SU.card = ∑ _w ∈ V_SU, 1 := by simp
      rw [h1, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w hw => ?_
      rcases Finset.mem_biUnion.mp hw with ⟨E, hESU, hwE⟩
      have hpos : 1 ≤ (S_U.filter (fun F => w ∈ F)).card :=
        Finset.card_pos.mpr ⟨E, Finset.mem_filter.mpr ⟨hESU, hwE⟩⟩
      omega
    have hO_nat' : Over.card ≤ 2 * (k * S_U.card - V_SU.card) := by omega
    have hV_le : V_SU.card ≤ k * S_U.card := by omega
    have hO_real : (Over.card : ℝ) ≤ (2 * (k * S_U.card - V_SU.card) : ℕ) := Nat.cast_le.mpr hO_nat'
    push_cast [Nat.cast_sub hV_le] at hO_real
    exact hO_real
  have hHit_le : Hit.card ≤ ∑ F ∈ S_out, (F ∩ S_U.biUnion id).card := by
    have hHit_cov : Hit ⊆ S_out.biUnion (fun F => Isol.filter (fun E => (E ∩ F).Nonempty)) := by
      intro E hE
      rcases Finset.mem_filter.mp hE with ⟨hE_isol, F, hF_out, hne⟩
      exact Finset.mem_biUnion.mpr ⟨F, hF_out, Finset.mem_filter.mpr ⟨hE_isol, hne⟩⟩
    calc Hit.card
        ≤ (S_out.biUnion (fun F => Isol.filter (fun E => (E ∩ F).Nonempty))).card :=
          Finset.card_le_card hHit_cov
      _ ≤ ∑ F ∈ S_out, (Isol.filter (fun E => (E ∩ F).Nonempty)).card := Finset.card_biUnion_le
      _ ≤ ∑ F ∈ S_out, (F ∩ S_U.biUnion id).card := by
          refine Finset.sum_le_sum fun F _ => ?_
          set A := Isol.filter (fun E => (E ∩ F).Nonempty)
          by_cases hA : A.Nonempty
          · obtain ⟨E₀, hE₀⟩ := hA
            have hne₀ : (E₀ ∩ F).Nonempty := (Finset.mem_filter.mp hE₀).2
            let w₀ := hne₀.choose
            let pick : Finset α → α := fun E =>
              if h : (E ∩ F).Nonempty then h.choose else w₀
            refine Finset.card_le_card_of_injOn pick ?_ ?_
            · intro E hE
              rcases Finset.mem_filter.mp hE with ⟨hE_isol, hne⟩
              have hE_SU : E ∈ S_U := (Finset.mem_sdiff.mp hE_isol).1
              simp only [pick, dif_pos hne]
              rcases Finset.mem_inter.mp hne.choose_spec with ⟨hwE, hwF⟩
              exact Finset.mem_inter.mpr ⟨hwF, Finset.mem_biUnion.mpr ⟨E, hE_SU, hwE⟩⟩
            · intro E₁ hE₁ E₂ hE₂ heq
              rcases Finset.mem_filter.mp hE₁ with ⟨hE₁_isol, hne₁⟩
              rcases Finset.mem_filter.mp hE₂ with ⟨hE₂_isol, hne₂⟩
              simp only [pick, dif_pos hne₁, dif_pos hne₂] at heq
              by_contra hneE
              have hE₁_notOver : E₁ ∉ Over := (Finset.mem_sdiff.mp hE₁_isol).2
              have hE₁_SU : E₁ ∈ S_U := (Finset.mem_sdiff.mp hE₁_isol).1
              have hE₂_SU : E₂ ∈ S_U := (Finset.mem_sdiff.mp hE₂_isol).1
              have hw1 : hne₁.choose ∈ E₁ := (Finset.mem_inter.mp hne₁.choose_spec).1
              have hw2 : hne₁.choose ∈ E₂ := by rw [heq]; exact (Finset.mem_inter.mp hne₂.choose_spec).1
              exact hE₁_notOver (Finset.mem_filter.mpr
                ⟨hE₁_SU, ⟨E₂, hE₂_SU, Ne.symm hneE, ⟨hne₁.choose, Finset.mem_inter.mpr ⟨hw1, hw2⟩⟩⟩⟩)
          · rw [Finset.not_nonempty_iff_eq_empty.mp hA]; simp
  have hstep1' : ((U_t ∩ (S.biUnion id \ M_bite.biUnion id)).card : ℝ) ≤
      (k : ℝ) * (Over.card : ℝ) + (k : ℝ) * (Hit.card : ℝ) := by exact_mod_cast hstep1
  have hHit_le' : (Hit.card : ℝ) ≤ ∑ F ∈ S_out, ((F ∩ S_U.biUnion id).card : ℝ) := by
    exact_mod_cast hHit_le
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  nlinarith

lemma card_cross_bad_le {α : Type*} [DecidableEq α]
    (H H_U H_U2 : Finset (Finset α)) (Q : ℕ) (hQ : 0 < Q)
    (_hH_U : H_U ⊆ H) (hH_U2 : H_U2 ⊆ H) (hdisj : Disjoint H_U H_U2)
    (k B_size μ₀ : ℝ) (hk : 0 < k) (hμ₀ : 0 ≤ μ₀)
    (hF_card : ∀ F ∈ H_U2, (F.card : ℝ) ≤ k)
    (hmean : ∀ S_U : Finset (Finset α), S_U ⊆ H_U → (S_U.card : ℝ) ≤ B_size →
      (∑ F ∈ H_U2, ((F ∩ S_U.biUnion id).card : ℝ)) / (Q : ℝ) ≤ μ₀) :
    ((Finset.univ.filter (fun ω : ↥H → Fin Q =>
        ((selSet ω ∩ H_U).card : ℝ) ≤ B_size ∧
        2 * μ₀ ≤ ∑ F ∈ selSet ω ∩ H_U2, ((F ∩ (selSet ω ∩ H_U).biUnion id).card : ℝ))).card : ℝ) ≤
      Real.exp (-(1 / (3 * k)) * μ₀) * (Fintype.card (↥H → Fin Q) : ℝ) := by
  have : Nonempty (Fin Q) := ⟨⟨0, hQ⟩⟩
  let a₀ : Fin Q := ⟨0, hQ⟩
  let L₁ : Finset ↥H := liftH H H_U
  let e := splitProdEquiv (α := Fin Q) L₁
  let SU : ({x : ↥H // x ∈ L₁} → Fin Q) → Finset (Finset α) :=
    fun τ => selSet (e.symm (τ, fun _ => a₀)) ∩ H_U
  have hSU_eq : ∀ ω : ↥H → Fin Q, selSet ω ∩ H_U = SU (e ω).1 := by
    intro ω
    ext E
    simp only [SU, Finset.mem_inter, selSet, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hE, _, h0⟩, hEU⟩
      have hx : (⟨E, hE⟩ : ↥H) ∈ L₁ := mem_liftH.mpr hEU
      refine ⟨⟨hE, hE, ?_⟩, hEU⟩
      simpa [e, splitProdEquiv, hx] using h0
    · rintro ⟨⟨hE, _, h0⟩, hEU⟩
      have hx : (⟨E, hE⟩ : ↥H) ∈ L₁ := mem_liftH.mpr hEU
      refine ⟨⟨hE, hE, ?_⟩, hEU⟩
      simpa [e, splitProdEquiv, hx] using h0
  let A₂ : Finset {x : ↥H // x ∉ L₁} := Finset.univ.filter (fun y => y.1.1 ∈ H_U2)
  have hsum_A₂ : ∀ (ω : ↥H → Fin Q) (V : Finset α),
      ∑ F ∈ selSet ω ∩ H_U2, ((F ∩ V).card : ℝ) =
      ∑ y ∈ A₂, if ((e ω).2 y).val = 0 then ((y.1.1 ∩ V).card : ℝ) else 0 := by
    intro ω V
    rw [← Finset.sum_filter]
    refine (Finset.sum_bij (fun y _ => y.1.1) ?_ ?_ ?_ ?_).symm
    · intro y hy
      rcases Finset.mem_filter.mp hy with ⟨hyA, h0⟩
      have hy2 : y.1.1 ∈ H_U2 := (Finset.mem_filter.mp hyA).2
      exact Finset.mem_inter.mpr ⟨(mem_selSet_iff ω y.1).mpr h0, hy2⟩
    · intro y₁ _ y₂ _ h
      exact Subtype.ext (Subtype.ext h)
    · intro F hF
      rcases Finset.mem_inter.mp hF with ⟨hFS, hF2⟩
      have hFH : F ∈ H := hH_U2 hF2
      have hnotL₁ : (⟨F, hFH⟩ : ↥H) ∉ L₁ := by
        rw [mem_liftH]; exact Finset.disjoint_right.mp hdisj hF2
      let y : {x : ↥H // x ∉ L₁} := ⟨⟨F, hFH⟩, hnotL₁⟩
      have hyA : y ∈ A₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hF2⟩
      have h0 : ((e ω).2 y).val = 0 := (mem_selSet_iff ω ⟨F, hFH⟩).mp hFS
      exact ⟨y, Finset.mem_filter.mpr ⟨hyA, h0⟩, rfl⟩
    · intro _ _; rfl
  have hsum_full : ∀ V : Finset α,
      ∑ y ∈ A₂, ((y.1.1 ∩ V).card : ℝ) = ∑ F ∈ H_U2, ((F ∩ V).card : ℝ) := by
    intro V
    refine Finset.sum_bij (fun y _ => y.1.1) ?_ ?_ ?_ ?_
    · intro y hy; exact (Finset.mem_filter.mp hy).2
    · intro y₁ _ y₂ _ h; exact Subtype.ext (Subtype.ext h)
    · intro F hF
      have hFH : F ∈ H := hH_U2 hF
      have hnotL₁ : (⟨F, hFH⟩ : ↥H) ∉ L₁ := by
        rw [mem_liftH]; exact Finset.disjoint_right.mp hdisj hF
      exact ⟨⟨⟨F, hFH⟩, hnotL₁⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hF⟩, rfl⟩
    · intro _ _; rfl
  let E_bad : Finset (↥H → Fin Q) := Finset.univ.filter (fun ω : ↥H → Fin Q =>
    ((selSet ω ∩ H_U).card : ℝ) ≤ B_size ∧
    2 * μ₀ ≤ ∑ F ∈ selSet ω ∩ H_U2, ((F ∩ (selSet ω ∩ H_U).biUnion id).card : ℝ))
  have hcard_split : (E_bad.card : ℝ) =
      ∑ τ : {x : ↥H // x ∈ L₁} → Fin Q,
        ((Finset.univ.filter (fun σ : {x : ↥H // x ∉ L₁} → Fin Q =>
          ((SU τ).card : ℝ) ≤ B_size ∧
          2 * μ₀ ≤ ∑ y ∈ A₂, if (σ y).val = 0 then ((y.1.1 ∩ (SU τ).biUnion id).card : ℝ) else 0)).card : ℝ) := by
    have h1 : (E_bad.card : ℝ) = ∑ ω : ↥H → Fin Q, if ω ∈ E_bad then (1 : ℝ) else 0 := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]; simp
    rw [h1, ← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hiff : e.symm (τ, σ) ∈ E_bad ↔
        ((SU τ).card : ℝ) ≤ B_size ∧
        2 * μ₀ ≤ ∑ y ∈ A₂, if (σ y).val = 0 then ((y.1.1 ∩ (SU τ).biUnion id).card : ℝ) else 0 := by
      simp only [E_bad, Finset.mem_filter, Finset.mem_univ, true_and]
      have hSU' : selSet (e.symm (τ, σ)) ∩ H_U = SU τ := by
        rw [hSU_eq, e.apply_symm_apply]
      rw [hSU', hsum_A₂ (e.symm (τ, σ)) ((SU τ).biUnion id)]
      have h2 : (e (e.symm (τ, σ))).2 = σ := by rw [e.apply_symm_apply]
      rw [h2]
    by_cases h : e.symm (τ, σ) ∈ E_bad
    · simp [h, hiff.mp h]
    · simp [h, mt hiff.mpr h]
  have hslice : ∀ τ : {x : ↥H // x ∈ L₁} → Fin Q,
      ((Finset.univ.filter (fun σ : {x : ↥H // x ∉ L₁} → Fin Q =>
        ((SU τ).card : ℝ) ≤ B_size ∧
        2 * μ₀ ≤ ∑ y ∈ A₂, if (σ y).val = 0 then ((y.1.1 ∩ (SU τ).biUnion id).card : ℝ) else 0)).card : ℝ) ≤
      Real.exp (-(1 / (3 * k)) * μ₀) * (Fintype.card ({x : ↥H // x ∉ L₁} → Fin Q) : ℝ) := by
    intro τ
    by_cases hB : ((SU τ).card : ℝ) ≤ B_size
    · have hfilt : Finset.univ.filter (fun σ : {x : ↥H // x ∉ L₁} → Fin Q =>
          ((SU τ).card : ℝ) ≤ B_size ∧
          2 * μ₀ ≤ ∑ y ∈ A₂, if (σ y).val = 0 then ((y.1.1 ∩ (SU τ).biUnion id).card : ℝ) else 0) =
          Finset.univ.filter (fun σ : {x : ↥H // x ∉ L₁} → Fin Q =>
          2 * μ₀ ≤ ∑ y ∈ A₂, if (σ y).val = 0 then ((y.1.1 ∩ (SU τ).biUnion id).card : ℝ) else 0) := by
        ext σ; simp [hB]
      rw [hfilt]
      refine weighted_chernoff_sub Q hQ A₂
        (fun y => ((y.1.1 ∩ (SU τ).biUnion id).card : ℝ)) k μ₀ hk hμ₀
        (fun _ _ => Nat.cast_nonneg _)
        (fun y hy => by
          have hy2 : y.1.1 ∈ H_U2 := (Finset.mem_filter.mp hy).2
          have hle : ((y.1.1 ∩ (SU τ).biUnion id).card : ℝ) ≤ (y.1.1.card : ℝ) :=
            Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_left)
          exact hle.trans (hF_card y.1.1 hy2))
        (by
          rw [hsum_full]
          exact hmean (SU τ) Finset.inter_subset_right hB)
    · have hempty : Finset.univ.filter (fun σ : {x : ↥H // x ∉ L₁} → Fin Q =>
          ((SU τ).card : ℝ) ≤ B_size ∧
          2 * μ₀ ≤ ∑ y ∈ A₂, if (σ y).val = 0 then ((y.1.1 ∩ (SU τ).biUnion id).card : ℝ) else 0) = ∅ := by
        ext σ; simp [hB]
      rw [hempty]; simp only [Finset.card_empty, Nat.cast_zero]; positivity
  have hcardTot : (Fintype.card (↥H → Fin Q) : ℝ) =
      (Fintype.card ({x : ↥H // x ∈ L₁} → Fin Q) : ℝ) *
      (Fintype.card ({x : ↥H // x ∉ L₁} → Fin Q) : ℝ) := by
    have h1 : Fintype.card (↥H → Fin Q) =
        Fintype.card ({x : ↥H // x ∈ L₁} → Fin Q) * Fintype.card ({x : ↥H // x ∉ L₁} → Fin Q) := by
      rw [Fintype.card_congr e, Fintype.card_prod]
    exact_mod_cast h1
  rw [hcard_split, hcardTot]
  calc ∑ τ : {x : ↥H // x ∈ L₁} → Fin Q,
        ((Finset.univ.filter (fun σ : {x : ↥H // x ∉ L₁} → Fin Q =>
          ((SU τ).card : ℝ) ≤ B_size ∧
          2 * μ₀ ≤ ∑ y ∈ A₂, if (σ y).val = 0 then ((y.1.1 ∩ (SU τ).biUnion id).card : ℝ) else 0)).card : ℝ)
      ≤ ∑ _τ : {x : ↥H // x ∈ L₁} → Fin Q,
          Real.exp (-(1 / (3 * k)) * μ₀) * (Fintype.card ({x : ↥H // x ∉ L₁} → Fin Q) : ℝ) :=
        Finset.sum_le_sum fun τ _ => hslice τ
    _ = Real.exp (-(1 / (3 * k)) * μ₀) *
          ((Fintype.card ({x : ↥H // x ∈ L₁} → Fin Q) : ℝ) *
          (Fintype.card ({x : ↥H // x ∉ L₁} → Fin Q) : ℝ)) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

def depV {α : Type*} [DecidableEq α] (H : Finset (Finset α)) (v : α) : Finset (Finset α) :=
  H.filter (fun F => ∃ E ∈ H.filter (fun E => v ∈ E), ((E.erase v) ∩ F).Nonempty)

lemma depV_subset {α : Type*} [DecidableEq α] (H : Finset (Finset α)) (v : α) :
    depV H v ⊆ H := Finset.filter_subset _ _

def depU {α : Type*} [DecidableEq α] (H : Finset (Finset α)) (W U : Finset α) : Finset (Finset α) :=
  let H_U := H.filter (fun E => (E ∩ (U ∩ W)).Nonempty)
  let H_U2 := (H \ H_U).filter (fun F => ∃ E ∈ H_U, (E ∩ F).Nonempty)
  H_U ∪ H_U2

noncomputable def degBad {α : Type*} [DecidableEq α]
    (H : Finset (Finset α)) (Q : ℕ) (Dt1 η : ℝ) (v : α) : Finset (↥H → Fin Q) :=
  let H_v := H.filter (fun E => v ∈ E)
  let f : (↥H → Fin Q) → ℝ := fun ω =>
    ((H_v.filter (fun E => Disjoint (E.erase v) ((selSet ω).biUnion id))).card : ℝ)
  let μ : ℝ := (∑ ω : ↥H → Fin Q, f ω) / (Fintype.card (↥H → Fin Q) : ℝ)
  Finset.univ.filter (fun ω : ↥H → Fin Q => η * Dt1 ≤ |f ω - μ|)

lemma deg_bad_bound {α : Type*} [DecidableEq α]
    (W : Finset α) (H : Finset (Finset α)) (k Q : ℕ)
    (Dt ε δ η : ℝ)
    (hk : 4 ≤ k) (hQ : 0 < Q)
    (hH_sub : ∀ E ∈ H, E ⊆ W)
    (hH_unif : ∀ E ∈ H, E.card = k)
    (hH_lin : ∀ E ∈ H, ∀ F ∈ H, E ≠ F → (E ∩ F).card ≤ 1)
    (hε0 : 0 < ε) (hε_small : 4 * (k : ℝ) * ε ≤ 1 / 4)
    (hδ0 : 0 ≤ δ) (hδ_small : δ ≤ 1 / 40)
    (hη0 : 0 < η) (hη_small : η ≤ ε ^ 2)
    (hDt_pos : 0 < Dt) (hDt_err : 4 * (k : ℝ) * ε / Dt ≤ η)
    (hp_hi : 1 / (Q : ℝ) ≤ ε / Dt)
    (hp_lo : ε / Dt - ε ^ 2 / Dt ^ 2 ≤ 1 / (Q : ℝ))
    (hdeg_lo : ∀ v ∈ W, (1 - δ) * Dt ≤ ((H.filter (fun E => v ∈ E)).card : ℝ))
    (hdeg_hi : ∀ v ∈ W, ((H.filter (fun E => v ∈ E)).card : ℝ) ≤ (1 + δ) * Dt)
    (v : α) (hv : v ∈ W) :
    let Dt1 := Real.exp (-((k - 1 : ℕ) : ℝ) * ε) * Dt
    DependsOn (liftH H (depV H v)) (degBad H Q Dt1 η v) ∧
    ((degBad H Q Dt1 η v).card : ℝ) ≤
      2 * Real.exp (-(η ^ 2 / (32 * (k : ℝ) ^ 3 * ε)) * Dt) * (Fintype.card (↥H → Fin Q) : ℝ) ∧
    (∀ ω : ↥H → Fin Q, ω ∉ degBad H Q Dt1 η v →
      v ∈ W \ (selSet ω).biUnion id →
      let H' := H.filter (fun E => E ⊆ W \ (selSet ω).biUnion id)
      (1 - (δ * (1 + 3 * (k : ℝ) * ε) + 2 * η)) * Dt1 ≤
        ((H'.filter (fun E => v ∈ E)).card : ℝ) ∧
      ((H'.filter (fun E => v ∈ E)).card : ℝ) ≤
        (1 + (δ * (1 + 3 * (k : ℝ) * ε) + 2 * η)) * Dt1) := by
  intro Dt1
  let H_v := H.filter (fun E => v ∈ E)
  let f : (↥H → Fin Q) → ℝ := fun ω =>
    ((H_v.filter (fun E => Disjoint (E.erase v) ((selSet ω).biUnion id))).card : ℝ)
  let μ : ℝ := (∑ ω : ↥H → Fin Q, f ω) / (Fintype.card (↥H → Fin Q) : ℝ)
  have hk_real : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hk1_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  have hε_le1 : ε ≤ 1 / 16 := by nlinarith
  have hη_leε : η ≤ ε := hη_small.trans (by nlinarith)
  have hp_nn : (0 : ℝ) ≤ 1 / (Q : ℝ) := by positivity
  have hp_half : 1 / (Q : ℝ) ≤ 1 / 2 := by
    have h1 : ε / Dt ≤ η / (4 * (k : ℝ)) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (k : ℝ))]
      calc ε / Dt * (4 * (k : ℝ)) = 4 * (k : ℝ) * ε / Dt := by ring
        _ ≤ η := hDt_err
    have h2 : η / (4 * (k : ℝ)) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (k : ℝ))]; nlinarith
    exact hp_hi.trans (h1.trans h2)
  have hDt1_pos : 0 < Dt1 := mul_pos (Real.exp_pos _) hDt_pos
  have hDt1_half : Dt / 2 ≤ Dt1 := by
    have hexp : (1 / 2 : ℝ) ≤ Real.exp (-((k - 1 : ℕ) : ℝ) * ε) := by
      have h1 := Real.add_one_le_exp (-((k - 1 : ℕ) : ℝ) * ε)
      rw [hk1_cast] at h1 ⊢; nlinarith
    calc Dt / 2 = (1 / 2 : ℝ) * Dt := by ring
      _ ≤ Real.exp (-((k - 1 : ℕ) : ℝ) * ε) * Dt := mul_le_mul_of_nonneg_right hexp hDt_pos.le
  
  have hf_dep : ∀ ω₁ ω₂ : ↥H → Fin Q,
      (∀ e ∈ liftH H (depV H v), ω₁ e = ω₂ e) → f ω₁ = f ω₂ := by
    intro ω₁ ω₂ hagree
    simp only [f]
    congr 2
    ext E
    simp only [Finset.mem_filter, and_congr_right_iff]
    intro hEHv
    have hdisj_iff : ∀ ω : ↥H → Fin Q,
        Disjoint (E.erase v) ((selSet ω).biUnion id) ↔
        ∀ F ∈ H.filter (fun F => ((E.erase v) ∩ F).Nonempty),
          ∀ hF : F ∈ H, (ω ⟨F, hF⟩).val ≠ 0 := by
      intro ω
      rw [Finset.disjoint_biUnion_right]
      constructor
      · intro h F hF hFH h0
        rcases Finset.mem_filter.mp hF with ⟨_, hne⟩
        have hFS : F ∈ selSet ω := (mem_selSet_iff ω ⟨F, hFH⟩).mpr h0
        exact Finset.not_disjoint_iff_nonempty_inter.mpr hne (h F hFS)
      · intro h F hFS
        by_contra hnd
        have hFH : F ∈ H := selSet_subset ω hFS
        have hne : ((E.erase v) ∩ F).Nonempty := Finset.not_disjoint_iff_nonempty_inter.mp hnd
        exact h F (Finset.mem_filter.mpr ⟨hFH, hne⟩) hFH ((mem_selSet_iff ω ⟨F, hFH⟩).mp hFS)
    rw [hdisj_iff ω₁, hdisj_iff ω₂]
    refine forall_congr' fun F => forall_congr' fun hF => forall_congr' fun hFH => ?_
    have hFdep : F ∈ depV H v :=
      Finset.mem_filter.mpr ⟨hFH, ⟨E, hEHv, (Finset.mem_filter.mp hF).2⟩⟩
    rw [hagree ⟨F, hFH⟩ (mem_liftH.mpr hFdep)]
  have hDep : DependsOn (liftH H (depV H v)) (degBad H Q Dt1 η v) := by
    intro ω₁ ω₂ hagree
    simp only [degBad, Finset.mem_filter, Finset.mem_univ, true_and]
    change η * Dt1 ≤ |f ω₁ - μ| ↔ η * Dt1 ≤ |f ω₂ - μ|
    rw [hf_dep ω₁ ω₂ hagree]
  
  have hAE_bounds : ∀ E ∈ H_v,
      ((k - 1 : ℕ) : ℝ) * (1 - δ) * Dt - (k : ℝ) ≤
        ((H.filter (fun F => ((E.erase v) ∩ F).Nonempty)).card : ℝ) ∧
      ((H.filter (fun F => ((E.erase v) ∩ F).Nonempty)).card : ℝ) ≤
        ((k - 1 : ℕ) : ℝ) * (1 + δ) * Dt := by
    intro E hE
    rcases Finset.mem_filter.mp hE with ⟨hEH, hvE⟩
    rw [card_touching_erase_eq H k (by omega) hH_unif hH_lin hEH hvE]
    have hcard_er : ((E.erase v).card : ℝ) = ((k - 1 : ℕ) : ℝ) := by
      rw [Finset.card_erase_of_mem hvE, hH_unif E hEH]
    have hlo : ∑ w ∈ E.erase v, (((H.filter (fun F => w ∈ F)).card : ℝ) - 1) ≥
        ((k - 1 : ℕ) : ℝ) * ((1 - δ) * Dt - 1) := by
      calc ∑ w ∈ E.erase v, (((H.filter (fun F => w ∈ F)).card : ℝ) - 1)
          ≥ ∑ _w ∈ E.erase v, ((1 - δ) * Dt - 1) :=
            Finset.sum_le_sum fun w hw => by
              linarith [hdeg_lo w (hH_sub E hEH (Finset.mem_of_mem_erase hw))]
        _ = ((k - 1 : ℕ) : ℝ) * ((1 - δ) * Dt - 1) := by
            simp [Finset.sum_const, nsmul_eq_mul, hcard_er]; ring
    have hhi : ∑ w ∈ E.erase v, (((H.filter (fun F => w ∈ F)).card : ℝ) - 1) ≤
        ((k - 1 : ℕ) : ℝ) * ((1 + δ) * Dt - 1) := by
      calc ∑ w ∈ E.erase v, (((H.filter (fun F => w ∈ F)).card : ℝ) - 1)
          ≤ ∑ _w ∈ E.erase v, ((1 + δ) * Dt - 1) :=
            Finset.sum_le_sum fun w hw => by
              linarith [hdeg_hi w (hH_sub E hEH (Finset.mem_of_mem_erase hw))]
        _ = ((k - 1 : ℕ) : ℝ) * ((1 + δ) * Dt - 1) := by
            simp [Finset.sum_const, nsmul_eq_mul, hcard_er]; ring
    rw [hk1_cast] at hlo hhi ⊢
    constructor <;> linarith
  have hdepV_card : ((depV H v).card : ℝ) ≤ 2 * (k : ℝ) * Dt ^ 2 := by
    have hsub : depV H v ⊆ H_v.biUnion (fun E => H.filter (fun F => ((E.erase v) ∩ F).Nonempty)) := by
      intro F hF
      rcases Finset.mem_filter.mp hF with ⟨hFH, E, hEHv, hne⟩
      exact Finset.mem_biUnion.mpr ⟨E, hEHv, Finset.mem_filter.mpr ⟨hFH, hne⟩⟩
    have h1 : ((depV H v).card : ℝ) ≤
        ∑ E ∈ H_v, ((H.filter (fun F => ((E.erase v) ∩ F).Nonempty)).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have h2 : ∑ E ∈ H_v, ((H.filter (fun F => ((E.erase v) ∩ F).Nonempty)).card : ℝ) ≤
        (H_v.card : ℝ) * (((k - 1 : ℕ) : ℝ) * (1 + δ) * Dt) := by
      calc ∑ E ∈ H_v, ((H.filter (fun F => ((E.erase v) ∩ F).Nonempty)).card : ℝ)
          ≤ ∑ _E ∈ H_v, (((k - 1 : ℕ) : ℝ) * (1 + δ) * Dt) :=
            Finset.sum_le_sum fun E hE => (hAE_bounds E hE).2
        _ = (H_v.card : ℝ) * (((k - 1 : ℕ) : ℝ) * (1 + δ) * Dt) := by
            simp [Finset.sum_const, nsmul_eq_mul]
    have hHv : (H_v.card : ℝ) ≤ (1 + δ) * Dt := hdeg_hi v hv
    have hk1_le : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by rw [hk1_cast]; linarith
    have hsq : (1 + δ) ^ 2 ≤ 2 := by nlinarith only [hδ0, hδ_small]
    calc ((depV H v).card : ℝ)
        ≤ (H_v.card : ℝ) * (((k - 1 : ℕ) : ℝ) * (1 + δ) * Dt) := h1.trans h2
      _ ≤ ((1 + δ) * Dt) * ((k : ℝ) * (1 + δ) * Dt) := by
          refine mul_le_mul hHv ?_ (by positivity) (by positivity)
          have h3 : ((k - 1 : ℕ) : ℝ) * ((1 + δ) * Dt) ≤ (k : ℝ) * ((1 + δ) * Dt) :=
            mul_le_mul_of_nonneg_right hk1_le (by positivity)
          linarith
      _ = (1 + δ) ^ 2 * ((k : ℝ) * Dt ^ 2) := by ring
      _ ≤ 2 * ((k : ℝ) * Dt ^ 2) := mul_le_mul_of_nonneg_right hsq (by positivity)
      _ = 2 * (k : ℝ) * Dt ^ 2 := by ring
  
  have hProb : ((degBad H Q Dt1 η v).card : ℝ) ≤
      2 * Real.exp (-(η ^ 2 / (32 * (k : ℝ) ^ 3 * ε)) * Dt) * (Fintype.card (↥H → Fin Q) : ℝ) := by
    have hmcd := bernoulli_mcdiarmid_sub Q hQ (liftH H (depV H v))
      (fun _ => (k : ℝ)) f (k : ℝ) (2 * (k : ℝ) ^ 3 * ε * Dt) (η * Dt1)
      hk_pos (by positivity) (mul_pos hη0 hDt1_pos)
      (fun _ _ => hk_pos.le) (fun _ _ => le_rfl)
      (by
        rw [Finset.sum_const, nsmul_eq_mul, card_liftH (depV_subset H v)]
        calc ((depV H v).card : ℝ) * (k : ℝ) ^ 2 / (Q : ℝ)
            = ((depV H v).card : ℝ) * (k : ℝ) ^ 2 * (1 / (Q : ℝ)) := by ring
          _ ≤ (2 * (k : ℝ) * Dt ^ 2) * (k : ℝ) ^ 2 * (ε / Dt) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_right hdepV_card (sq_nonneg _)) hp_hi
                hp_nn (by positivity)
          _ = 2 * (k : ℝ) ^ 3 * ε * Dt := by field_simp)
      hf_dep
      (fun e _ ω a b ha hb => by
        simp only [f, selSet_update_of_ne_zero ω e ha hb])
      (fun e _ ω a ha => by
        simp only [f]
        have hS1 := selSet_update_zero hQ ω e ha
        set S₀ := selSet (Function.update ω e a)
        set A₁ := H_v.filter (fun E => Disjoint (E.erase v) ((insert e.1 S₀).biUnion id))
        set A₀ := H_v.filter (fun E => Disjoint (E.erase v) (S₀.biUnion id))
        set C := H_v.filter (fun E => ((E.erase v) ∩ e.1).Nonempty)
        rw [hS1]
        have hsub1 : A₁ ⊆ A₀ := by
          intro E hE
          rcases Finset.mem_filter.mp hE with ⟨hEHv, hd⟩
          refine Finset.mem_filter.mpr ⟨hEHv, hd.mono_right ?_⟩
          exact Finset.biUnion_subset_biUnion_of_subset_left id (Finset.subset_insert e.1 S₀)
        have hsub2 : A₀ ⊆ A₁ ∪ C := by
          intro E hE
          rcases Finset.mem_filter.mp hE with ⟨hEHv, hd⟩
          by_cases ht : ((E.erase v) ∩ e.1).Nonempty
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hEHv, ht⟩)
          · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hEHv, ?_⟩)
            rw [Finset.biUnion_insert, id_eq, Finset.disjoint_union_right]
            exact ⟨Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp ht), hd⟩
        have hC : (C.card : ℝ) ≤ (k : ℝ) := by
          have h1 : C.card ≤ e.1.card := card_hv_touching_le H hH_lin v e.1
          rw [hH_unif e.1 e.2] at h1
          exact_mod_cast h1
        exact (abs_card_sub_le hsub1 hsub2).trans hC)
    refine hmcd.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)) (Nat.cast_nonneg _))
    rw [neg_mul, neg_le_neg_iff]
    refine le_min ?_ ?_
    · have h1 : (η * (Dt / 2)) ^ 2 ≤ (η * Dt1) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hDt1_half hη0.le) 2
      calc (η ^ 2 / (32 * (k : ℝ) ^ 3 * ε)) * Dt
          = (η * (Dt / 2)) ^ 2 / (4 * (2 * (k : ℝ) ^ 3 * ε * Dt)) := by field_simp; ring
        _ ≤ (η * Dt1) ^ 2 / (4 * (2 * (k : ℝ) ^ 3 * ε * Dt)) :=
            div_le_div_of_nonneg_right h1 (by positivity)
    · have h1 : η * (Dt / 2) ≤ η * Dt1 := mul_le_mul_of_nonneg_left hDt1_half hη0.le
      calc (η ^ 2 / (32 * (k : ℝ) ^ 3 * ε)) * Dt
          ≤ (η / (4 * (k : ℝ))) * Dt := by
            refine mul_le_mul_of_nonneg_right ?_ hDt_pos.le
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            have hk2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith only [hk_real]
            have hk3 : 4 * (k : ℝ) ≤ 32 * (k : ℝ) ^ 3 := by nlinarith only [hk_real, hk2]
            calc η ^ 2 * (4 * (k : ℝ)) = η * (η * (4 * (k : ℝ))) := by ring
              _ ≤ η * (ε * (32 * (k : ℝ) ^ 3)) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul hη_leε hk3 (by positivity) hε0.le) hη0.le
              _ = η * (32 * (k : ℝ) ^ 3 * ε) := by ring
        _ = (η * (Dt / 2)) / (2 * (k : ℝ)) := by ring
        _ ≤ (η * Dt1) / (2 * (k : ℝ)) := div_le_div_of_nonneg_right h1 (by positivity)
  
  have hμ_formula : μ = ∑ E ∈ H_v, (1 - 1 / (Q : ℝ)) ^
      (H.filter (fun F => ((E.erase v) ∩ F).Nonempty)).card := by
    have hf_rew : ∀ ω : ↥H → Fin Q,
        f ω = ((H_v.filter (fun E => ∀ e ∈ liftH H (H.filter (fun F => ((E.erase v) ∩ F).Nonempty)),
          (ω e).val ≠ 0)).card : ℝ) := by
      intro ω
      simp only [f]
      congr 2
      ext E
      simp only [Finset.mem_filter, and_congr_right_iff]
      intro _
      rw [Finset.disjoint_biUnion_right]
      constructor
      · intro h e he h0
        have hF := (Finset.mem_filter.mp (mem_liftH.mp he)).2
        exact Finset.not_disjoint_iff_nonempty_inter.mpr hF (h e.1 ((mem_selSet_iff ω e).mpr h0))
      · intro h F hFS
        by_contra hnd
        have hFH : F ∈ H := selSet_subset ω hFS
        have hne := Finset.not_disjoint_iff_nonempty_inter.mp hnd
        exact h ⟨F, hFH⟩ (mem_liftH.mpr (Finset.mem_filter.mpr ⟨hFH, hne⟩))
          ((mem_selSet_iff ω ⟨F, hFH⟩).mp hFS)
    simp only [μ]
    simp_rw [hf_rew]
    rw [avg_sum_disjoint_filter Q hQ H_v (fun E => liftH H (H.filter (fun F => ((E.erase v) ∩ F).Nonempty)))]
    refine Finset.sum_congr rfl fun E _ => ?_
    rw [card_liftH (Finset.filter_subset _ _)]
  have hμ_hi : μ ≤ (1 + δ * (1 + 3 * (k : ℝ) * ε) + η) * Dt1 := by
    let a : ℝ := ((k - 1 : ℕ) : ℝ) * δ * ε + 2 * (k : ℝ) * ε / Dt
    have ha_nn : 0 ≤ a := by positivity
    have hk1_le : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by rw [hk1_cast]; linarith
    have ha_le : a ≤ 1 / 4 := by
      have h1 : ((k - 1 : ℕ) : ℝ) * δ * ε ≤ (1 / 4) * (1 / 40) := by
        have hkε : ((k - 1 : ℕ) : ℝ) * ε ≤ 1 / 4 := by
          nlinarith only [hk1_le, hε0, hε_small]
        nlinarith only [hkε, hδ0, hδ_small]
      have h2 : 2 * (k : ℝ) * ε / Dt ≤ η / 2 := by
        have : 2 * (k : ℝ) * ε / Dt = (4 * (k : ℝ) * ε / Dt) / 2 := by ring
        linarith only [this, hDt_err]
      linarith only [h1, h2, hη_leε, hε_le1]
    have hterm : ∀ E ∈ H_v, (1 - 1 / (Q : ℝ)) ^
        (H.filter (fun F => ((E.erase v) ∩ F).Nonempty)).card ≤
        Real.exp (-((k - 1 : ℕ) : ℝ) * ε) * Real.exp a := by
      intro E hE
      set m := (H.filter (fun F => ((E.erase v) ∩ F).Nonempty)).card
      have h1 : (1 - 1 / (Q : ℝ)) ^ m ≤ Real.exp (-(1 / (Q : ℝ)) * (m : ℝ)) := by
        calc (1 - 1 / (Q : ℝ)) ^ m
            ≤ (Real.exp (-(1 / (Q : ℝ)))) ^ m :=
              pow_le_pow_left₀ (by linarith only [hp_half])
                (by linarith [Real.add_one_le_exp (-(1 / (Q : ℝ)))]) m
          _ = Real.exp ((m : ℝ) * (-(1 / (Q : ℝ)))) := (Real.exp_nat_mul _ m).symm
          _ = Real.exp (-(1 / (Q : ℝ)) * (m : ℝ)) := by ring_nf
      refine h1.trans ?_
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hm_lo : ((k - 1 : ℕ) : ℝ) * (1 - δ) * Dt - (k : ℝ) ≤ (m : ℝ) := (hAE_bounds E hE).1
      have hpm : ((k - 1 : ℕ) : ℝ) * ε - a ≤ (1 / (Q : ℝ)) * (m : ℝ) := by
        have hA : (1 / (Q : ℝ)) * (((k - 1 : ℕ) : ℝ) * (1 - δ) * Dt - (k : ℝ)) ≤
            (1 / (Q : ℝ)) * (m : ℝ) := mul_le_mul_of_nonneg_left hm_lo hp_nn
        rw [mul_sub] at hA
        have hB : (ε / Dt - ε ^ 2 / Dt ^ 2) * (((k - 1 : ℕ) : ℝ) * (1 - δ) * Dt) ≤
            (1 / (Q : ℝ)) * (((k - 1 : ℕ) : ℝ) * (1 - δ) * Dt) :=
          mul_le_mul_of_nonneg_right hp_lo
            (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith only [hδ_small])) hDt_pos.le)
        have hC : (1 / (Q : ℝ)) * (k : ℝ) ≤ (ε / Dt) * (k : ℝ) :=
          mul_le_mul_of_nonneg_right hp_hi hk_pos.le
        have hsimp : (ε / Dt - ε ^ 2 / Dt ^ 2) * (((k - 1 : ℕ) : ℝ) * (1 - δ) * Dt) =
            ((k - 1 : ℕ) : ℝ) * (1 - δ) * ε - ((k - 1 : ℕ) : ℝ) * (1 - δ) * ε ^ 2 / Dt := by
          field_simp
        have hsq_le : ((k - 1 : ℕ) : ℝ) * (1 - δ) * ε ^ 2 / Dt ≤ (k : ℝ) * ε / Dt := by
          refine div_le_div_of_nonneg_right ?_ hDt_pos.le
          have h1dε : (1 - δ) * ε ≤ 1 := by nlinarith only [hδ0, hδ_small, hε0, hε_le1]
          calc ((k - 1 : ℕ) : ℝ) * (1 - δ) * ε ^ 2
              = (((k - 1 : ℕ) : ℝ) * ((1 - δ) * ε)) * ε := by ring
            _ ≤ ((k : ℝ) * 1) * ε :=
                mul_le_mul_of_nonneg_right (mul_le_mul hk1_le h1dε
                  (mul_nonneg (by linarith only [hδ_small]) hε0.le) hk_pos.le) hε0.le
            _ = (k : ℝ) * ε := by ring
        have hC' : (ε / Dt) * (k : ℝ) = (k : ℝ) * ε / Dt := by ring
        have hexp1 : ((k - 1 : ℕ) : ℝ) * (1 - δ) * ε =
            ((k - 1 : ℕ) : ℝ) * ε - ((k - 1 : ℕ) : ℝ) * δ * ε := by ring
        have h2k : 2 * (k : ℝ) * ε / Dt = (k : ℝ) * ε / Dt + (k : ℝ) * ε / Dt := by ring
        dsimp [a]
        linarith only [hA, hB, hC, hC', hsimp, hexp1, hsq_le, h2k]
      linarith only [hpm]
    have hexp_a : Real.exp a ≤ 1 + (5 / 4 : ℝ) * a := by
      have h1 := exp_sub_one_sub_le_sq (x := a) (by rw [abs_of_nonneg ha_nn]; linarith only [ha_le])
      nlinarith only [h1, ha_nn, ha_le]
    calc μ
        ≤ ∑ _E ∈ H_v, (Real.exp (-((k - 1 : ℕ) : ℝ) * ε) * Real.exp a) := by
          rw [hμ_formula]; exact Finset.sum_le_sum hterm
      _ = (H_v.card : ℝ) * Real.exp (-((k - 1 : ℕ) : ℝ) * ε) * Real.exp a := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ((1 + δ) * Dt) * Real.exp (-((k - 1 : ℕ) : ℝ) * ε) * (1 + (5 / 4 : ℝ) * a) := by
          have hHv := hdeg_hi v hv
          have h1 : (H_v.card : ℝ) * Real.exp (-((k - 1 : ℕ) : ℝ) * ε) ≤
              ((1 + δ) * Dt) * Real.exp (-((k - 1 : ℕ) : ℝ) * ε) :=
            mul_le_mul_of_nonneg_right hHv (Real.exp_pos _).le
          exact mul_le_mul h1 hexp_a (Real.exp_pos _).le (by positivity)
      _ = ((1 + δ) * (1 + (5 / 4 : ℝ) * a)) * Dt1 := by simp only [Dt1]; ring
      _ ≤ (1 + δ * (1 + 3 * (k : ℝ) * ε) + η) * Dt1 := by
          refine mul_le_mul_of_nonneg_right ?_ hDt1_pos.le
          dsimp [a]
          have h1 : (1 + δ) * ((5 / 4 : ℝ) * (((k - 1 : ℕ) : ℝ) * δ * ε)) ≤ 3 * (k : ℝ) * ε * δ := by
            have hc1 : (1 + δ) * (5 / 4 : ℝ) ≤ 3 := by linarith only [hδ_small]
            calc (1 + δ) * ((5 / 4 : ℝ) * (((k - 1 : ℕ) : ℝ) * δ * ε))
                = ((1 + δ) * (5 / 4 : ℝ)) * (((k - 1 : ℕ) : ℝ) * (ε * δ)) := by ring
              _ ≤ 3 * ((k : ℝ) * (ε * δ)) :=
                  mul_le_mul hc1 (mul_le_mul_of_nonneg_right hk1_le (mul_nonneg hε0.le hδ0))
                    (by positivity) (by norm_num)
              _ = 3 * (k : ℝ) * ε * δ := by ring
          have h2 : (1 + δ) * ((5 / 4 : ℝ) * (2 * (k : ℝ) * ε / Dt)) ≤ η := by
            have hc2 : (1 + δ) * (5 / 4 : ℝ) * 2 ≤ 4 := by linarith only [hδ_small]
            calc (1 + δ) * ((5 / 4 : ℝ) * (2 * (k : ℝ) * ε / Dt))
                = ((1 + δ) * (5 / 4 : ℝ) * 2) * ((k : ℝ) * ε / Dt) := by ring
              _ ≤ 4 * ((k : ℝ) * ε / Dt) := mul_le_mul_of_nonneg_right hc2 (by positivity)
              _ = 4 * (k : ℝ) * ε / Dt := by ring
              _ ≤ η := hDt_err
          linarith only [h1, h2]
  have hμ_lo : (1 - δ * (1 + 3 * (k : ℝ) * ε) - η) * Dt1 ≤ μ := by
    let b : ℝ := ((k - 1 : ℕ) : ℝ) * δ * ε + ((k - 1 : ℕ) : ℝ) * (1 + δ) * ε ^ 2 / Dt
    have hb_nn : 0 ≤ b := by positivity
    have hk1_le : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by rw [hk1_cast]; linarith
    have hterm : ∀ E ∈ H_v,
        Real.exp (-((k - 1 : ℕ) : ℝ) * ε) * Real.exp (-b) ≤
        (1 - 1 / (Q : ℝ)) ^ (H.filter (fun F => ((E.erase v) ∩ F).Nonempty)).card := by
      intro E hE
      set m := (H.filter (fun F => ((E.erase v) ∩ F).Nonempty)).card
      have h1 : Real.exp (-(1 / (Q : ℝ) + (1 / (Q : ℝ)) ^ 2) * (m : ℝ)) ≤ (1 - 1 / (Q : ℝ)) ^ m := by
        have hstep := one_sub_ge_exp_neg_sub_sq hp_nn hp_half
        calc Real.exp (-(1 / (Q : ℝ) + (1 / (Q : ℝ)) ^ 2) * (m : ℝ))
            = Real.exp ((m : ℝ) * (-(1 / (Q : ℝ)) - (1 / (Q : ℝ)) ^ 2)) := by congr 1; ring
          _ = (Real.exp (-(1 / (Q : ℝ)) - (1 / (Q : ℝ)) ^ 2)) ^ m := Real.exp_nat_mul _ m
          _ ≤ (1 - 1 / (Q : ℝ)) ^ m := pow_le_pow_left₀ (Real.exp_pos _).le hstep m
      refine le_trans ?_ h1
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hm_hi : (m : ℝ) ≤ ((k - 1 : ℕ) : ℝ) * (1 + δ) * Dt := (hAE_bounds E hE).2
      have hp_sq : (1 / (Q : ℝ)) ^ 2 ≤ (ε / Dt) ^ 2 :=
        pow_le_pow_left₀ hp_nn hp_hi 2
      have hprod : (1 / (Q : ℝ) + (1 / (Q : ℝ)) ^ 2) * (m : ℝ) ≤
          ((k - 1 : ℕ) : ℝ) * ε + b := by
        calc (1 / (Q : ℝ) + (1 / (Q : ℝ)) ^ 2) * (m : ℝ)
            ≤ (ε / Dt + (ε / Dt) ^ 2) * (((k - 1 : ℕ) : ℝ) * (1 + δ) * Dt) :=
              mul_le_mul (by linarith only [hp_hi, hp_sq]) hm_hi (Nat.cast_nonneg _) (by positivity)
          _ = ((k - 1 : ℕ) : ℝ) * ε + b := by dsimp [b]; field_simp; ring
      linarith only [hprod]
    have hexp_b : 1 - b ≤ Real.exp (-b) := by linarith [Real.add_one_le_exp (-b)]
    have hb2 : ((k - 1 : ℕ) : ℝ) * (1 + δ) * ε ^ 2 / Dt ≤ η := by
      have hnum : ((k - 1 : ℕ) : ℝ) * (1 + δ) * ε ^ 2 ≤ 4 * (k : ℝ) * ε := by
        have hc : (1 + δ) * ε ≤ 4 := by nlinarith only [hδ_small, hε0, hε_le1]
        calc ((k - 1 : ℕ) : ℝ) * (1 + δ) * ε ^ 2
            = (((k - 1 : ℕ) : ℝ) * ((1 + δ) * ε)) * ε := by ring
          _ ≤ ((k : ℝ) * 4) * ε :=
              mul_le_mul_of_nonneg_right (mul_le_mul hk1_le hc (by positivity) hk_pos.le) hε0.le
          _ = 4 * (k : ℝ) * ε := by ring
      exact (div_le_div_of_nonneg_right hnum hDt_pos.le).trans hDt_err
    have hcoeff : 1 - δ * (1 + 3 * (k : ℝ) * ε) - η ≤ (1 - δ) * (1 - b) := by
      have h1 : ((k - 1 : ℕ) : ℝ) * δ * ε ≤ 3 * (k : ℝ) * ε * δ := by
        calc ((k - 1 : ℕ) : ℝ) * δ * ε = ((k - 1 : ℕ) : ℝ) * (ε * δ) := by ring
          _ ≤ (3 * (k : ℝ)) * (ε * δ) :=
              mul_le_mul_of_nonneg_right (by linarith only [hk1_le, hk_pos]) (mul_nonneg hε0.le hδ0)
          _ = 3 * (k : ℝ) * ε * δ := by ring
      have hbd : 0 ≤ δ * b := mul_nonneg hδ0 hb_nn
      dsimp [b] at h1 hb2 hbd ⊢
      linarith only [h1, hb2, hbd]
    have h1b_nn : 0 ≤ 1 - b := by
      have h1 : ((k - 1 : ℕ) : ℝ) * δ * ε ≤ 1 / 10 := by
        have hkε : ((k - 1 : ℕ) : ℝ) * ε ≤ 1 / 4 := by nlinarith only [hk1_le, hε0, hε_small]
        nlinarith only [hkε, hδ0, hδ_small]
      dsimp [b]
      linarith only [h1, hb2, hη_leε, hε_le1]
    calc (1 - δ * (1 + 3 * (k : ℝ) * ε) - η) * Dt1
        ≤ ((1 - δ) * (1 - b)) * Dt1 := mul_le_mul_of_nonneg_right hcoeff hDt1_pos.le
      _ = ((1 - δ) * Dt) * Real.exp (-((k - 1 : ℕ) : ℝ) * ε) * (1 - b) := by simp only [Dt1]; ring
      _ ≤ (H_v.card : ℝ) * Real.exp (-((k - 1 : ℕ) : ℝ) * ε) * Real.exp (-b) := by
          have h1 : ((1 - δ) * Dt) * Real.exp (-((k - 1 : ℕ) : ℝ) * ε) ≤
              (H_v.card : ℝ) * Real.exp (-((k - 1 : ℕ) : ℝ) * ε) :=
            mul_le_mul_of_nonneg_right (hdeg_lo v hv) (Real.exp_pos _).le
          exact mul_le_mul h1 hexp_b h1b_nn (by positivity)
      _ = ∑ _E ∈ H_v, (Real.exp (-((k - 1 : ℕ) : ℝ) * ε) * Real.exp (-b)) := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ μ := by rw [hμ_formula]; exact Finset.sum_le_sum hterm
  refine ⟨hDep, hProb, fun ω hgood hv' => ?_⟩
  intro H'
  have hlt : |f ω - μ| < η * Dt1 := by
    simp only [degBad, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hgood
    exact hgood
  have hcard_eq : ((H'.filter (fun E => v ∈ E)).card : ℝ) = f ω := by
    simp only [f]
    congr 2
    ext E
    simp only [H', H_v, Finset.mem_filter]
    have hv_notS : v ∉ (selSet ω).biUnion id := (Finset.mem_sdiff.mp hv').2
    constructor
    · rintro ⟨⟨hEH, hEW'⟩, hvE⟩
      refine ⟨⟨hEH, hvE⟩, Finset.disjoint_left.mpr fun w hw hwS => ?_⟩
      exact (Finset.mem_sdiff.mp (hEW' (Finset.mem_of_mem_erase hw))).2 hwS
    · rintro ⟨⟨hEH, hvE⟩, hdisj⟩
      refine ⟨⟨hEH, fun w hwE => Finset.mem_sdiff.mpr ⟨hH_sub E hEH hwE, ?_⟩⟩, hvE⟩
      by_cases hwv : w = v
      · subst hwv; exact hv_notS
      · exact Finset.disjoint_left.mp hdisj (Finset.mem_erase.mpr ⟨hwv, hwE⟩)
  rw [hcard_eq]
  rcases abs_lt.mp hlt with ⟨hlo, hhi⟩
  constructor <;> linarith

noncomputable def biteMatch {α : Type*} [DecidableEq α] {H : Finset (Finset α)} {Q : ℕ}
    (ω : ↥H → Fin Q) : Finset (Finset α) :=
  (selSet ω).filter (fun E => ∀ F ∈ selSet ω, F ≠ E → Disjoint E F)

noncomputable def survBad {α : Type*} [DecidableEq α]
    (W : Finset α) (H : Finset (Finset α)) (Q D : ℕ) (η : ℝ) (U : Finset α) :
    Finset (↥H → Fin Q) :=
  let U_t := U ∩ W
  let f : (↥H → Fin Q) → ℝ := fun ω => ((U_t \ (selSet ω).biUnion id).card : ℝ)
  let μ : ℝ := (∑ ω : ↥H → Fin Q, f ω) / (Fintype.card (↥H → Fin Q) : ℝ)
  Finset.univ.filter (fun ω : ↥H → Fin Q => η * (D : ℝ) ≤ |f ω - μ|)

noncomputable def sizeBad {α : Type*} [DecidableEq α]
    (W : Finset α) (H : Finset (Finset α)) (Q D : ℕ) (η : ℝ) (U : Finset α) :
    Finset (↥H → Fin Q) :=
  let H_U := H.filter (fun E => (E ∩ (U ∩ W)).Nonempty)
  let f : (↥H → Fin Q) → ℝ := fun ω => ((selSet ω ∩ H_U).card : ℝ)
  let μ : ℝ := (∑ ω : ↥H → Fin Q, f ω) / (Fintype.card (↥H → Fin Q) : ℝ)
  Finset.univ.filter (fun ω : ↥H → Fin Q => η * (D : ℝ) ≤ |f ω - μ|)

noncomputable def spanBad {α : Type*} [DecidableEq α]
    (W : Finset α) (H : Finset (Finset α)) (Q D : ℕ) (η : ℝ) (U : Finset α) :
    Finset (↥H → Fin Q) :=
  let H_U := H.filter (fun E => (E ∩ (U ∩ W)).Nonempty)
  let f : (↥H → Fin Q) → ℝ := fun ω => (((selSet ω ∩ H_U).biUnion id).card : ℝ)
  let μ : ℝ := (∑ ω : ↥H → Fin Q, f ω) / (Fintype.card (↥H → Fin Q) : ℝ)
  Finset.univ.filter (fun ω : ↥H → Fin Q => η * (D : ℝ) ≤ |f ω - μ|)

noncomputable def crossBad {α : Type*} [DecidableEq α]
    (W : Finset α) (H : Finset (Finset α)) (k Q D : ℕ) (ε : ℝ) (U : Finset α) :
    Finset (↥H → Fin Q) :=
  let H_U := H.filter (fun E => (E ∩ (U ∩ W)).Nonempty)
  let H_U2 := (H \ H_U).filter (fun F => ∃ E ∈ H_U, (E ∩ F).Nonempty)
  Finset.univ.filter (fun ω : ↥H → Fin Q =>
    ((selSet ω ∩ H_U).card : ℝ) ≤ 3 * ε * (D : ℝ) ∧
    12 * (k : ℝ) * ε ^ 2 * (D : ℝ) ≤
      ∑ F ∈ selSet ω ∩ H_U2, ((F ∩ (selSet ω ∩ H_U).biUnion id).card : ℝ))

noncomputable def targetBad {α : Type*} [DecidableEq α]
    (W : Finset α) (H : Finset (Finset α)) (k Q D : ℕ) (ε η : ℝ) (U : Finset α) :
    Finset (↥H → Fin Q) :=
  survBad W H Q D η U ∪ sizeBad W H Q D η U ∪ spanBad W H Q D η U ∪ crossBad W H k Q D ε U

lemma selSet_inter_agree {α : Type*} [DecidableEq α] {H A : Finset (Finset α)} {Q : ℕ}
    (ω₁ ω₂ : ↥H → Fin Q) (hag : ∀ e ∈ liftH H A, ω₁ e = ω₂ e) :
    selSet ω₁ ∩ A = selSet ω₂ ∩ A := by
  ext E
  simp only [Finset.mem_inter, selSet, Finset.mem_filter]
  constructor
  · rintro ⟨⟨hEH, _, h0⟩, hEA⟩
    exact ⟨⟨hEH, hEH, by rw [← hag ⟨E, hEH⟩ (mem_liftH.mpr hEA)]; exact h0⟩, hEA⟩
  · rintro ⟨⟨hEH, _, h0⟩, hEA⟩
    exact ⟨⟨hEH, hEH, by rw [hag ⟨E, hEH⟩ (mem_liftH.mpr hEA)]; exact h0⟩, hEA⟩

lemma card_HU_bounds {α : Type*} [DecidableEq α]
    (W : Finset α) (H : Finset (Finset α)) (Q D : ℕ) (Dt ε δ : ℝ)
    (hD : 1 ≤ D) (hε0 : 0 < ε) (hδ0 : 0 ≤ δ) (hδ_small : δ ≤ 1 / 40)
    (hDt_pos : 0 < Dt) (hp_hi : 1 / (Q : ℝ) ≤ ε / Dt)
    (hdeg_hi : ∀ v ∈ W, ((H.filter (fun E => v ∈ E)).card : ℝ) ≤ (1 + δ) * Dt)
    (U : Finset α) (hUt_leD : ((U ∩ W).card : ℝ) ≤ (D : ℝ)) :
    let H_U := H.filter (fun E => (E ∩ (U ∩ W)).Nonempty)
    (H_U.card : ℝ) ≤ (1 + δ) * (D : ℝ) * Dt ∧ (H_U.card : ℝ) / (Q : ℝ) ≤ 2 * ε * (D : ℝ) := by
  intro H_U
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  have hHU_card : (H_U.card : ℝ) ≤ (1 + δ) * (D : ℝ) * Dt := by
    have hsub : H_U ⊆ (U ∩ W).biUnion (fun u => H.filter (fun E => u ∈ E)) := by
      intro E hE
      rcases Finset.mem_filter.mp hE with ⟨hEH, ⟨u, hu⟩⟩
      rcases Finset.mem_inter.mp hu with ⟨huE, huUt⟩
      exact Finset.mem_biUnion.mpr ⟨u, huUt, Finset.mem_filter.mpr ⟨hEH, huE⟩⟩
    have h1 : (H_U.card : ℝ) ≤ ∑ u ∈ U ∩ W, ((H.filter (fun E => u ∈ E)).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    calc (H_U.card : ℝ)
        ≤ ∑ _u ∈ U ∩ W, ((1 + δ) * Dt) :=
          h1.trans (Finset.sum_le_sum fun u hu => hdeg_hi u (Finset.mem_inter.mp hu).2)
      _ = ((U ∩ W).card : ℝ) * ((1 + δ) * Dt) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (D : ℝ) * ((1 + δ) * Dt) := mul_le_mul_of_nonneg_right hUt_leD (by positivity)
      _ = (1 + δ) * (D : ℝ) * Dt := by ring
  refine ⟨hHU_card, ?_⟩
  have hp_nn : (0 : ℝ) ≤ 1 / (Q : ℝ) := by positivity
  calc (H_U.card : ℝ) / (Q : ℝ) = (H_U.card : ℝ) * (1 / (Q : ℝ)) := by ring
    _ ≤ ((1 + δ) * (D : ℝ) * Dt) * (ε / Dt) := mul_le_mul hHU_card hp_hi hp_nn (by positivity)
    _ = (1 + δ) * (ε * (D : ℝ)) := by field_simp
    _ ≤ 2 * (ε * (D : ℝ)) := mul_le_mul_of_nonneg_right (by linarith only [hδ_small]) (by positivity)
    _ = 2 * ε * (D : ℝ) := by ring

lemma c_exp_le_lin {k D : ℕ} {Dt ε η : ℝ}
    (hk : 4 ≤ k) (hD : 1 ≤ D) (hε0 : 0 < ε) (hη0 : 0 < η) (hη_leε : η ≤ ε) (hDt_le : Dt ≤ (D : ℝ)) :
    (η ^ 2 / (32 * (k : ℝ) ^ 3 * ε)) * Dt ≤ η * (D : ℝ) / (2 * (k : ℝ)) := by
  have hk_real : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith only [hk_real]
  have hk3 : 2 * (k : ℝ) ≤ 32 * (k : ℝ) ^ 3 := by nlinarith only [hk_real, hk2]
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  calc (η ^ 2 / (32 * (k : ℝ) ^ 3 * ε)) * Dt
      ≤ (η ^ 2 / (32 * (k : ℝ) ^ 3 * ε)) * (D : ℝ) := mul_le_mul_of_nonneg_left hDt_le (by positivity)
    _ ≤ (η / (2 * (k : ℝ))) * (D : ℝ) := by
        refine mul_le_mul_of_nonneg_right ?_ hD_pos.le
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        calc η ^ 2 * (2 * (k : ℝ)) = η * (η * (2 * (k : ℝ))) := by ring
          _ ≤ η * (ε * (32 * (k : ℝ) ^ 3)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul hη_leε hk3 (by positivity) hε0.le) hη0.le
          _ = η * (32 * (k : ℝ) ^ 3 * ε) := by ring
    _ = η * (D : ℝ) / (2 * (k : ℝ)) := by ring

lemma target_surv_size_prob {α : Type*} [DecidableEq α]
    (W : Finset α) (H : Finset (Finset α)) (k Q D : ℕ) (Dt ε δ η : ℝ)
    (hk : 4 ≤ k) (hQ : 0 < Q) (hD : 1 ≤ D)
    (hH_unif : ∀ E ∈ H, E.card = k)
    (hε0 : 0 < ε) (hδ0 : 0 ≤ δ) (hδ_small : δ ≤ 1 / 40)
    (hη0 : 0 < η) (hη_leε : η ≤ ε)
    (hDt_pos : 0 < Dt) (hDt_le : Dt ≤ (D : ℝ))
    (hp_hi : 1 / (Q : ℝ) ≤ ε / Dt)
    (hdeg_hi : ∀ v ∈ W, ((H.filter (fun E => v ∈ E)).card : ℝ) ≤ (1 + δ) * Dt)
    (U : Finset α) (hUt_leD : ((U ∩ W).card : ℝ) ≤ (D : ℝ)) :
    let c_exp : ℝ := η ^ 2 / (32 * (k : ℝ) ^ 3 * ε)
    DependsOn (liftH H (depU H W U)) (survBad W H Q D η U) ∧
    DependsOn (liftH H (depU H W U)) (sizeBad W H Q D η U) ∧
    ((survBad W H Q D η U).card : ℝ) ≤ 2 * Real.exp (-c_exp * Dt) * (Fintype.card (↥H → Fin Q) : ℝ) ∧
    ((sizeBad W H Q D η U).card : ℝ) ≤ 2 * Real.exp (-c_exp * Dt) * (Fintype.card (↥H → Fin Q) : ℝ) := by
  intro c_exp
  let U_t := U ∩ W
  let H_U := H.filter (fun E => (E ∩ U_t).Nonempty)
  let f_surv : (↥H → Fin Q) → ℝ := fun ω => ((U_t \ (selSet ω).biUnion id).card : ℝ)
  let f_size : (↥H → Fin Q) → ℝ := fun ω => ((selSet ω ∩ H_U).card : ℝ)
  have hk_real : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hk2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith only [hk_real]
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp_nn : (0 : ℝ) ≤ 1 / (Q : ℝ) := by positivity
  have hH_U_sub : H_U ⊆ H := Finset.filter_subset _ _
  have hHU_b := card_HU_bounds W H Q D Dt ε δ hD hε0 hδ0 hδ_small hDt_pos hp_hi hdeg_hi U hUt_leD
  have hc_lin := c_exp_le_lin hk hD hε0 hη0 hη_leε hDt_le
  have hsub1 : liftH H H_U ⊆ liftH H (depU H W U) := by
    rw [depU, liftH_union]; exact Finset.subset_union_left
  have hf_surv_dep : ∀ ω₁ ω₂ : ↥H → Fin Q,
      (∀ e ∈ liftH H H_U, ω₁ e = ω₂ e) → f_surv ω₁ = f_surv ω₂ := by
    intro ω₁ ω₂ hag
    have hEq := selSet_inter_agree ω₁ ω₂ hag
    simp only [f_surv]; congr 2; ext u
    simp only [Finset.mem_sdiff, Finset.mem_biUnion, id_eq, and_congr_right_iff]
    intro hu
    have hrew : ∀ ω : ↥H → Fin Q, (∃ E ∈ selSet ω, u ∈ E) ↔ (∃ E ∈ selSet ω ∩ H_U, u ∈ E) := fun ω =>
      ⟨fun ⟨E, hES, huE⟩ => ⟨E, Finset.mem_inter.mpr ⟨hES, Finset.mem_filter.mpr
        ⟨selSet_subset ω hES, ⟨u, Finset.mem_inter.mpr ⟨huE, hu⟩⟩⟩⟩, huE⟩,
       fun ⟨E, hE, huE⟩ => ⟨E, (Finset.mem_inter.mp hE).1, huE⟩⟩
    rw [hrew ω₁, hrew ω₂, hEq]
  have hf_size_dep : ∀ ω₁ ω₂ : ↥H → Fin Q,
      (∀ e ∈ liftH H H_U, ω₁ e = ω₂ e) → f_size ω₁ = f_size ω₂ := by
    intro ω₁ ω₂ hag; simp only [f_size, selSet_inter_agree ω₁ ω₂ hag]
  have hd1 : DependsOn (liftH H (depU H W U)) (survBad W H Q D η U) :=
    dependsOn_mono hsub1 fun ω₁ ω₂ hag => by
      simp only [survBad, Finset.mem_filter, Finset.mem_univ, true_and]
      change η * (D : ℝ) ≤ |f_surv ω₁ - _| ↔ η * (D : ℝ) ≤ |f_surv ω₂ - _|
      rw [hf_surv_dep ω₁ ω₂ hag]
  have hd2 : DependsOn (liftH H (depU H W U)) (sizeBad W H Q D η U) :=
    dependsOn_mono hsub1 fun ω₁ ω₂ hag => by
      simp only [sizeBad, Finset.mem_filter, Finset.mem_univ, true_and]
      change η * (D : ℝ) ≤ |f_size ω₁ - _| ↔ η * (D : ℝ) ≤ |f_size ω₂ - _|
      rw [hf_size_dep ω₁ ω₂ hag]
  have hP_surv : ((survBad W H Q D η U).card : ℝ) ≤
      2 * Real.exp (-c_exp * Dt) * (Fintype.card (↥H → Fin Q) : ℝ) := by
    have hV : (∑ e ∈ liftH H H_U, ((e.1 ∩ U_t).card : ℝ) ^ 2) / (Q : ℝ) ≤
        2 * (k : ℝ) * ε * (D : ℝ) := by
      rw [sum_liftH hH_U_sub (fun E => ((E ∩ U_t).card : ℝ) ^ 2)]
      have hsum1 : ∑ E ∈ H_U, ((E ∩ U_t).card : ℝ) ^ 2 ≤
          (k : ℝ) * ∑ E ∈ H_U, ((E ∩ U_t).card : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun E hE => ?_
        have hle : ((E ∩ U_t).card : ℝ) ≤ (k : ℝ) := by
          have : (E ∩ U_t).card ≤ E.card := Finset.card_le_card Finset.inter_subset_left
          rw [hH_unif E (hH_U_sub hE)] at this; exact_mod_cast this
        have hnn : (0 : ℝ) ≤ ((E ∩ U_t).card : ℝ) := Nat.cast_nonneg _
        nlinarith only [hle, hnn]
      have hsum2 : ∑ E ∈ H_U, ((E ∩ U_t).card : ℝ) ≤ (1 + δ) * (D : ℝ) * Dt := by
        have hnat : ∑ E ∈ H_U, (E ∩ U_t).card = ∑ u ∈ U_t, (H_U.filter (fun E => u ∈ E)).card := by
          calc ∑ E ∈ H_U, (E ∩ U_t).card
              = ∑ E ∈ H_U, ∑ u ∈ U_t, if u ∈ E then 1 else 0 := by
                refine Finset.sum_congr rfl fun E _ => ?_
                rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.inter_comm]
            _ = ∑ u ∈ U_t, ∑ E ∈ H_U, if u ∈ E then 1 else 0 := Finset.sum_comm
            _ = ∑ u ∈ U_t, (H_U.filter (fun E => u ∈ E)).card := by
                refine Finset.sum_congr rfl fun u _ => by rw [Finset.card_filter]
        have hcast : ∑ E ∈ H_U, ((E ∩ U_t).card : ℝ) =
            ∑ u ∈ U_t, ((H_U.filter (fun E => u ∈ E)).card : ℝ) := by exact_mod_cast hnat
        rw [hcast]
        calc ∑ u ∈ U_t, ((H_U.filter (fun E => u ∈ E)).card : ℝ)
            ≤ ∑ u ∈ U_t, ((H.filter (fun E => u ∈ E)).card : ℝ) :=
              Finset.sum_le_sum fun u _ =>
                Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset_filter _ hH_U_sub))
          _ ≤ ∑ _u ∈ U_t, ((1 + δ) * Dt) :=
              Finset.sum_le_sum fun u hu => hdeg_hi u (Finset.mem_inter.mp hu).2
          _ = (U_t.card : ℝ) * ((1 + δ) * Dt) := by simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (D : ℝ) * ((1 + δ) * Dt) := mul_le_mul_of_nonneg_right hUt_leD (by positivity)
          _ = (1 + δ) * (D : ℝ) * Dt := by ring
      calc (∑ E ∈ H_U, ((E ∩ U_t).card : ℝ) ^ 2) / (Q : ℝ)
          = (∑ E ∈ H_U, ((E ∩ U_t).card : ℝ) ^ 2) * (1 / (Q : ℝ)) := by ring
        _ ≤ ((k : ℝ) * ((1 + δ) * (D : ℝ) * Dt)) * (ε / Dt) :=
            mul_le_mul (hsum1.trans (mul_le_mul_of_nonneg_left hsum2 hk_pos.le)) hp_hi hp_nn (by positivity)
        _ = (1 + δ) * ((k : ℝ) * ε * (D : ℝ)) := by field_simp
        _ ≤ 2 * ((k : ℝ) * ε * (D : ℝ)) :=
            mul_le_mul_of_nonneg_right (by linarith only [hδ_small]) (by positivity)
        _ = 2 * (k : ℝ) * ε * (D : ℝ) := by ring
    have hmcd := bernoulli_mcdiarmid_sub Q hQ (liftH H H_U)
      (fun e => ((e.1 ∩ U_t).card : ℝ)) f_surv (k : ℝ) (2 * (k : ℝ) * ε * (D : ℝ)) (η * (D : ℝ))
      hk_pos (by positivity) (mul_pos hη0 hD_pos)
      (fun _ _ => Nat.cast_nonneg _)
      (fun e _ => by
        have h1 : (e.1 ∩ U_t).card ≤ e.1.card := Finset.card_le_card Finset.inter_subset_left
        rw [hH_unif e.1 e.2] at h1; exact_mod_cast h1)
      hV hf_surv_dep
      (fun e _ ω a b ha hb => by simp only [f_surv, selSet_update_of_ne_zero ω e ha hb])
      (fun e _ ω a ha => by
        simp only [f_surv, selSet_update_zero hQ ω e ha]
        set S₀ := selSet (Function.update ω e a)
        have hsub1' : U_t \ (insert e.1 S₀).biUnion id ⊆ U_t \ S₀.biUnion id :=
          Finset.sdiff_subset_sdiff Subset.rfl
            (Finset.biUnion_subset_biUnion_of_subset_left id (Finset.subset_insert e.1 S₀))
        have hsub2' : U_t \ S₀.biUnion id ⊆ (U_t \ (insert e.1 S₀).biUnion id) ∪ (e.1 ∩ U_t) := by
          intro u hu
          rcases Finset.mem_sdiff.mp hu with ⟨huU, huS₀⟩
          by_cases hue : u ∈ e.1
          · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hue, huU⟩)
          · refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨huU, ?_⟩)
            rw [Finset.biUnion_insert, id_eq, Finset.mem_union]; tauto
        exact abs_card_sub_le hsub1' hsub2')
    refine hmcd.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)) (Nat.cast_nonneg _))
    rw [neg_mul, neg_le_neg_iff]
    refine le_min ?_ hc_lin
    calc c_exp * Dt
        ≤ c_exp * (D : ℝ) := mul_le_mul_of_nonneg_left hDt_le (by positivity)
      _ ≤ (η ^ 2 / (8 * (k : ℝ) * ε)) * (D : ℝ) := by
          refine mul_le_mul_of_nonneg_right ?_ hD_pos.le
          dsimp [c_exp]
          refine div_le_div_of_nonneg_left (sq_nonneg η) (by positivity) ?_
          have hk3 : 8 * (k : ℝ) ≤ 32 * (k : ℝ) ^ 3 := by nlinarith only [hk_real, hk2]
          exact mul_le_mul_of_nonneg_right hk3 hε0.le
      _ = (η * (D : ℝ)) ^ 2 / (4 * (2 * (k : ℝ) * ε * (D : ℝ))) := by field_simp; ring
  have hP_size : ((sizeBad W H Q D η U).card : ℝ) ≤
      2 * Real.exp (-c_exp * Dt) * (Fintype.card (↥H → Fin Q) : ℝ) := by
    have hmcd := bernoulli_mcdiarmid_sub Q hQ (liftH H H_U)
      (fun _ => (1 : ℝ)) f_size (k : ℝ) (2 * ε * (D : ℝ)) (η * (D : ℝ))
      hk_pos (by positivity) (mul_pos hη0 hD_pos)
      (fun _ _ => by norm_num) (fun _ _ => by linarith only [hk_real])
      (by rw [Finset.sum_const, nsmul_eq_mul, card_liftH hH_U_sub]; simpa using hHU_b.2)
      hf_size_dep
      (fun e _ ω a b ha hb => by simp only [f_size, selSet_update_of_ne_zero ω e ha hb])
      (fun e _ ω a ha => by
        simp only [f_size, selSet_update_zero hQ ω e ha]
        set S₀ := selSet (Function.update ω e a)
        have hsub1' : S₀ ∩ H_U ⊆ insert e.1 S₀ ∩ H_U := fun E hE =>
          Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_inter.mp hE).1,
            (Finset.mem_inter.mp hE).2⟩
        have hsub2' : insert e.1 S₀ ∩ H_U ⊆ (S₀ ∩ H_U) ∪ {e.1} := by
          intro E hE
          rcases Finset.mem_inter.mp hE with ⟨hEi, hEHU⟩
          rcases Finset.mem_insert.mp hEi with rfl | hES₀
          · exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
          · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hES₀, hEHU⟩)
        rw [abs_sub_comm]
        simpa using abs_card_sub_le hsub1' hsub2')
    refine hmcd.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)) (Nat.cast_nonneg _))
    rw [neg_mul, neg_le_neg_iff]
    refine le_min ?_ hc_lin
    calc c_exp * Dt
        ≤ c_exp * (D : ℝ) := mul_le_mul_of_nonneg_left hDt_le (by positivity)
      _ ≤ (η ^ 2 / (8 * ε)) * (D : ℝ) := by
          refine mul_le_mul_of_nonneg_right ?_ hD_pos.le
          dsimp [c_exp]
          refine div_le_div_of_nonneg_left (sq_nonneg η) (by positivity) ?_
          have hk3 : (8 : ℝ) ≤ 32 * (k : ℝ) ^ 3 := by nlinarith only [hk_real, hk2]
          exact mul_le_mul_of_nonneg_right hk3 hε0.le
      _ = (η * (D : ℝ)) ^ 2 / (4 * (2 * ε * (D : ℝ))) := by field_simp; ring
  exact ⟨hd1, hd2, hP_surv, hP_size⟩

lemma target_span_cross_prob {α : Type*} [DecidableEq α]
    (W : Finset α) (H : Finset (Finset α)) (k Q D : ℕ) (Dt ε δ η : ℝ)
    (hk : 4 ≤ k) (hQ : 0 < Q) (hD : 1 ≤ D)
    (hH_sub : ∀ E ∈ H, E ⊆ W) (hH_unif : ∀ E ∈ H, E.card = k)
    (hε0 : 0 < ε) (hε_le : ε ≤ 1 / 16) (hδ0 : 0 ≤ δ) (hδ_small : δ ≤ 1 / 40)
    (hη0 : 0 < η) (hη_small : η ≤ ε ^ 2)
    (hDt_pos : 0 < Dt) (hDt_le : Dt ≤ (D : ℝ))
    (hp_hi : 1 / (Q : ℝ) ≤ ε / Dt)
    (hdeg_hi : ∀ v ∈ W, ((H.filter (fun E => v ∈ E)).card : ℝ) ≤ (1 + δ) * Dt)
    (U : Finset α) (hUt_leD : ((U ∩ W).card : ℝ) ≤ (D : ℝ)) :
    let c_exp : ℝ := η ^ 2 / (32 * (k : ℝ) ^ 3 * ε)
    DependsOn (liftH H (depU H W U)) (spanBad W H Q D η U) ∧
    DependsOn (liftH H (depU H W U)) (crossBad W H k Q D ε U) ∧
    ((spanBad W H Q D η U).card : ℝ) ≤ 2 * Real.exp (-c_exp * Dt) * (Fintype.card (↥H → Fin Q) : ℝ) ∧
    ((crossBad W H k Q D ε U).card : ℝ) ≤ Real.exp (-c_exp * Dt) * (Fintype.card (↥H → Fin Q) : ℝ) := by
  intro c_exp
  let U_t := U ∩ W
  let H_U := H.filter (fun E => (E ∩ U_t).Nonempty)
  let H_U2 := (H \ H_U).filter (fun F => ∃ E ∈ H_U, (E ∩ F).Nonempty)
  let f_span : (↥H → Fin Q) → ℝ := fun ω => (((selSet ω ∩ H_U).biUnion id).card : ℝ)
  have hk_real : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hk2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith only [hk_real]
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  have hη_leε : η ≤ ε := hη_small.trans (by nlinarith only [hε0, hε_le])
  have hp_nn : (0 : ℝ) ≤ 1 / (Q : ℝ) := by positivity
  have hH_U_sub : H_U ⊆ H := Finset.filter_subset _ _
  have hH_U2_sub : H_U2 ⊆ H := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hdisj_U : Disjoint H_U H_U2 :=
    disjoint_sdiff_self_right.mono_right (Finset.filter_subset _ _)
  have hHU_b := card_HU_bounds W H Q D Dt ε δ hD hε0 hδ0 hδ_small hDt_pos hp_hi hdeg_hi U hUt_leD
  have hc_lin := c_exp_le_lin hk hD hε0 hη0 hη_leε hDt_le
  have hsub1 : liftH H H_U ⊆ liftH H (depU H W U) := by
    rw [depU, liftH_union]; exact Finset.subset_union_left
  have hsub2 : liftH H H_U2 ⊆ liftH H (depU H W U) := by
    rw [depU, liftH_union]; exact Finset.subset_union_right
  have hf_span_dep : ∀ ω₁ ω₂ : ↥H → Fin Q,
      (∀ e ∈ liftH H H_U, ω₁ e = ω₂ e) → f_span ω₁ = f_span ω₂ := by
    intro ω₁ ω₂ hag; simp only [f_span, selSet_inter_agree ω₁ ω₂ hag]
  have hd3 : DependsOn (liftH H (depU H W U)) (spanBad W H Q D η U) :=
    dependsOn_mono hsub1 fun ω₁ ω₂ hag => by
      simp only [spanBad, Finset.mem_filter, Finset.mem_univ, true_and]
      change η * (D : ℝ) ≤ |f_span ω₁ - _| ↔ η * (D : ℝ) ≤ |f_span ω₂ - _|
      rw [hf_span_dep ω₁ ω₂ hag]
  have hd4 : DependsOn (liftH H (depU H W U)) (crossBad W H k Q D ε U) := by
    intro ω₁ ω₂ hag
    have h1 := selSet_inter_agree (A := H_U) ω₁ ω₂ (fun e he => hag e (hsub1 he))
    have h2 := selSet_inter_agree (A := H_U2) ω₁ ω₂ (fun e he => hag e (hsub2 he))
    have hmem : ∀ ω : ↥H → Fin Q, ω ∈ crossBad W H k Q D ε U ↔
        ((selSet ω ∩ H_U).card : ℝ) ≤ 3 * ε * (D : ℝ) ∧
        12 * (k : ℝ) * ε ^ 2 * (D : ℝ) ≤
          ∑ F ∈ selSet ω ∩ H_U2, ((F ∩ (selSet ω ∩ H_U).biUnion id).card : ℝ) := fun ω => by
      dsimp only [crossBad, H_U, H_U2, U_t]
      exact ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
    rw [hmem ω₁, hmem ω₂, h1, h2]
  have hP_span : ((spanBad W H Q D η U).card : ℝ) ≤
      2 * Real.exp (-c_exp * Dt) * (Fintype.card (↥H → Fin Q) : ℝ) := by
    have hmcd := bernoulli_mcdiarmid_sub Q hQ (liftH H H_U)
      (fun _ => (k : ℝ)) f_span (k : ℝ) (2 * (k : ℝ) ^ 2 * ε * (D : ℝ)) (η * (D : ℝ))
      hk_pos (by positivity) (mul_pos hη0 hD_pos)
      (fun _ _ => hk_pos.le) (fun _ _ => le_rfl)
      (by
        rw [Finset.sum_const, nsmul_eq_mul, card_liftH hH_U_sub]
        calc (H_U.card : ℝ) * (k : ℝ) ^ 2 / (Q : ℝ)
            = (k : ℝ) ^ 2 * ((H_U.card : ℝ) / (Q : ℝ)) := by ring
          _ ≤ (k : ℝ) ^ 2 * (2 * ε * (D : ℝ)) := mul_le_mul_of_nonneg_left hHU_b.2 (sq_nonneg _)
          _ = 2 * (k : ℝ) ^ 2 * ε * (D : ℝ) := by ring)
      hf_span_dep
      (fun e _ ω a b ha hb => by simp only [f_span, selSet_update_of_ne_zero ω e ha hb])
      (fun e _ ω a ha => by
        simp only [f_span, selSet_update_zero hQ ω e ha]
        set S₀ := selSet (Function.update ω e a)
        have hsub1' : (S₀ ∩ H_U).biUnion id ⊆ (insert e.1 S₀ ∩ H_U).biUnion id :=
          Finset.biUnion_subset_biUnion_of_subset_left id fun E hE =>
            Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_inter.mp hE).1,
              (Finset.mem_inter.mp hE).2⟩
        have hsub2' : (insert e.1 S₀ ∩ H_U).biUnion id ⊆ (S₀ ∩ H_U).biUnion id ∪ e.1 := by
          intro w hw
          rcases Finset.mem_biUnion.mp hw with ⟨E, hE, hwE⟩
          rcases Finset.mem_inter.mp hE with ⟨hEi, hEHU⟩
          rcases Finset.mem_insert.mp hEi with rfl | hES₀
          · exact Finset.mem_union_right _ hwE
          · exact Finset.mem_union_left _
              (Finset.mem_biUnion.mpr ⟨E, Finset.mem_inter.mpr ⟨hES₀, hEHU⟩, hwE⟩)
        rw [abs_sub_comm]
        have hle := abs_card_sub_le hsub1' hsub2'
        rw [hH_unif e.1 e.2] at hle
        exact hle)
    refine hmcd.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)) (Nat.cast_nonneg _))
    rw [neg_mul, neg_le_neg_iff]
    refine le_min ?_ hc_lin
    calc c_exp * Dt
        ≤ c_exp * (D : ℝ) := mul_le_mul_of_nonneg_left hDt_le (by positivity)
      _ ≤ (η ^ 2 / (8 * (k : ℝ) ^ 2 * ε)) * (D : ℝ) := by
          refine mul_le_mul_of_nonneg_right ?_ hD_pos.le
          dsimp [c_exp]
          refine div_le_div_of_nonneg_left (sq_nonneg η) (by positivity) ?_
          have hk3 : 8 * (k : ℝ) ^ 2 ≤ 32 * (k : ℝ) ^ 3 := by nlinarith only [hk_real, hk2]
          exact mul_le_mul_of_nonneg_right hk3 hε0.le
      _ = (η * (D : ℝ)) ^ 2 / (4 * (2 * (k : ℝ) ^ 2 * ε * (D : ℝ))) := by field_simp; ring
  have hP_cross : ((crossBad W H k Q D ε U).card : ℝ) ≤
      Real.exp (-c_exp * Dt) * (Fintype.card (↥H → Fin Q) : ℝ) := by
    have hch := card_cross_bad_le H H_U H_U2 Q hQ hH_U_sub hH_U2_sub hdisj_U
      (k : ℝ) (3 * ε * (D : ℝ)) (6 * (k : ℝ) * ε ^ 2 * (D : ℝ)) hk_pos (by positivity)
      (fun F hF => by rw [hH_unif F (hH_U2_sub hF)])
      (fun S_U hSU hSU_le => by
        have hV_sub : S_U.biUnion id ⊆ W := by
          intro w hw
          rcases Finset.mem_biUnion.mp hw with ⟨E, hESU, hwE⟩
          exact hH_sub E (hH_U_sub (hSU hESU)) hwE
        have hV_card : ((S_U.biUnion id).card : ℝ) ≤ 3 * (k : ℝ) * ε * (D : ℝ) := by
          have h1 : (S_U.biUnion id).card ≤ k * S_U.card := by
            calc (S_U.biUnion id).card ≤ ∑ E ∈ S_U, E.card := Finset.card_biUnion_le
              _ = ∑ _E ∈ S_U, k := Finset.sum_congr rfl fun E hE => hH_unif E (hH_U_sub (hSU hE))
              _ = k * S_U.card := by simp [mul_comm]
          have h1' : ((S_U.biUnion id).card : ℝ) ≤ (k : ℝ) * (S_U.card : ℝ) := by exact_mod_cast h1
          nlinarith only [h1', hSU_le, hk_pos]
        have hsum_le : ∑ F ∈ H_U2, ((F ∩ S_U.biUnion id).card : ℝ) ≤
            (1 + δ) * Dt * ((S_U.biUnion id).card : ℝ) := by
          have hnat : ∑ F ∈ H_U2, (F ∩ S_U.biUnion id).card ≤
              ∑ w ∈ S_U.biUnion id, (H.filter (fun F => w ∈ F)).card := by
            calc ∑ F ∈ H_U2, (F ∩ S_U.biUnion id).card
                = ∑ F ∈ H_U2, ∑ w ∈ S_U.biUnion id, if w ∈ F then 1 else 0 := by
                  refine Finset.sum_congr rfl fun F _ => ?_
                  rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.inter_comm]
              _ = ∑ w ∈ S_U.biUnion id, ∑ F ∈ H_U2, if w ∈ F then 1 else 0 := Finset.sum_comm
              _ = ∑ w ∈ S_U.biUnion id, (H_U2.filter (fun F => w ∈ F)).card := by
                  refine Finset.sum_congr rfl fun w _ => by rw [Finset.card_filter]
              _ ≤ ∑ w ∈ S_U.biUnion id, (H.filter (fun F => w ∈ F)).card :=
                  Finset.sum_le_sum fun w _ =>
                    Finset.card_le_card (Finset.filter_subset_filter _ hH_U2_sub)
          have hcast : ∑ F ∈ H_U2, ((F ∩ S_U.biUnion id).card : ℝ) ≤
              ∑ w ∈ S_U.biUnion id, ((H.filter (fun F => w ∈ F)).card : ℝ) := by exact_mod_cast hnat
          calc ∑ F ∈ H_U2, ((F ∩ S_U.biUnion id).card : ℝ)
              ≤ ∑ _w ∈ S_U.biUnion id, ((1 + δ) * Dt) :=
                hcast.trans (Finset.sum_le_sum fun w hw => hdeg_hi w (hV_sub hw))
            _ = (1 + δ) * Dt * ((S_U.biUnion id).card : ℝ) := by
                simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
        calc (∑ F ∈ H_U2, ((F ∩ S_U.biUnion id).card : ℝ)) / (Q : ℝ)
            = (∑ F ∈ H_U2, ((F ∩ S_U.biUnion id).card : ℝ)) * (1 / (Q : ℝ)) := by ring
          _ ≤ ((1 + δ) * Dt * (3 * (k : ℝ) * ε * (D : ℝ))) * (ε / Dt) :=
              mul_le_mul (hsum_le.trans (mul_le_mul_of_nonneg_left hV_card (by positivity)))
                hp_hi hp_nn (by positivity)
          _ = (3 * (1 + δ)) * ((k : ℝ) * ε ^ 2 * (D : ℝ)) := by field_simp
          _ ≤ 6 * ((k : ℝ) * ε ^ 2 * (D : ℝ)) :=
              mul_le_mul_of_nonneg_right (by linarith only [hδ_small]) (by positivity)
          _ = 6 * (k : ℝ) * ε ^ 2 * (D : ℝ) := by ring)
    have hmul12 : 2 * (6 * (k : ℝ) * ε ^ 2 * (D : ℝ)) = 12 * (k : ℝ) * ε ^ 2 * (D : ℝ) := by ring
    rw [hmul12] at hch
    refine hch.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (Nat.cast_nonneg _))
    have hexp_eq : -(1 / (3 * (k : ℝ))) * (6 * (k : ℝ) * ε ^ 2 * (D : ℝ)) = -2 * ε ^ 2 * (D : ℝ) := by
      field_simp; ring
    rw [hexp_eq]
    have hc_le_eps : c_exp ≤ 2 * ε ^ 2 := by
      dsimp [c_exp]
      rw [div_le_iff₀ (by positivity)]
      have hη2 : η ^ 2 ≤ ε ^ 4 := by
        have := pow_le_pow_left₀ hη0.le hη_small 2; linarith only [this]
      have hk3 : (1 : ℝ) ≤ 64 * (k : ℝ) ^ 3 := by nlinarith only [hk_real, hk2]
      have hε3 : ε ^ 4 ≤ ε ^ 3 := by
        calc ε ^ 4 = ε ^ 3 * ε := by ring
          _ ≤ ε ^ 3 * 1 := mul_le_mul_of_nonneg_left (by linarith only [hε_le]) (by positivity)
          _ = ε ^ 3 := mul_one _
      calc η ^ 2 ≤ ε ^ 3 := hη2.trans hε3
        _ = 1 * ε ^ 3 := (one_mul _).symm
        _ ≤ (64 * (k : ℝ) ^ 3) * ε ^ 3 := mul_le_mul_of_nonneg_right hk3 (by positivity)
        _ = 2 * ε ^ 2 * (32 * (k : ℝ) ^ 3 * ε) := by ring
    have h1 : c_exp * Dt ≤ (2 * ε ^ 2) * (D : ℝ) :=
      mul_le_mul hc_le_eps hDt_le hDt_pos.le (by positivity)
    linarith only [h1]
  exact ⟨hd3, hd4, hP_span, hP_cross⟩

lemma target_expect_gap {α : Type*} [DecidableEq α]
    (W : Finset α) (H : Finset (Finset α)) (k Q D : ℕ) (Dt ε δ : ℝ)
    (hk : 4 ≤ k) (hQ : 0 < Q) (hD : 1 ≤ D)
    (hH_sub : ∀ E ∈ H, E ⊆ W) (hH_unif : ∀ E ∈ H, E.card = k)
    (hε0 : 0 < ε) (hδ0 : 0 ≤ δ) (hδ_small : δ ≤ 1 / 40)
    (hDt_pos : 0 < Dt) (hp_hi : 1 / (Q : ℝ) ≤ ε / Dt)
    (hdeg_hi : ∀ v ∈ W, ((H.filter (fun E => v ∈ E)).card : ℝ) ≤ (1 + δ) * Dt)
    (U : Finset α) (hUt_leD : ((U ∩ W).card : ℝ) ≤ (D : ℝ)) :
    let H_U := H.filter (fun E => (E ∩ (U ∩ W)).Nonempty)
    let f_span : (↥H → Fin Q) → ℝ := fun ω => (((selSet ω ∩ H_U).biUnion id).card : ℝ)
    let μ_span : ℝ := (∑ ω : ↥H → Fin Q, f_span ω) / (Fintype.card (↥H → Fin Q) : ℝ)
    (k : ℝ) * ((H_U.card : ℝ) / (Q : ℝ)) - μ_span ≤ (k : ℝ) * ε ^ 2 * (D : ℝ) := by
  intro H_U f_span μ_span
  have : Nonempty (Fin Q) := ⟨⟨0, hQ⟩⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  have hTot_pos : (0 : ℝ) < (Fintype.card (↥H → Fin Q) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hp_nn : (0 : ℝ) ≤ 1 / (Q : ℝ) := by positivity
  have hp_le1 : 1 / (Q : ℝ) ≤ 1 := by
    rw [div_le_one (Nat.cast_pos.mpr hQ)]; exact_mod_cast Nat.succ_le_of_lt hQ
  have hH_U_sub : H_U ⊆ H := Finset.filter_subset _ _
  have hHU_b := card_HU_bounds W H Q D Dt ε δ hD hε0 hδ0 hδ_small hDt_pos hp_hi hdeg_hi U hUt_leD
  have hf_span_rew : ∀ ω : ↥H → Fin Q,
      f_span ω = (W.card : ℝ) -
        ((W.filter (fun w => ∀ e ∈ liftH H (H_U.filter (fun E => w ∈ E)), (ω e).val ≠ 0)).card : ℝ) := by
    intro ω
    have hsubW : (selSet ω ∩ H_U).biUnion id ⊆ W := fun w hw => by
      rcases Finset.mem_biUnion.mp hw with ⟨E, hE, hwE⟩
      exact hH_sub E (hH_U_sub (Finset.mem_inter.mp hE).2) hwE
    have hcomp : W \ (selSet ω ∩ H_U).biUnion id =
        W.filter (fun w => ∀ e ∈ liftH H (H_U.filter (fun E => w ∈ E)), (ω e).val ≠ 0) := by
      ext w; simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_biUnion, id_eq, and_congr_right_iff]
      intro _
      exact ⟨fun h e he h0 => by
          rcases Finset.mem_filter.mp (mem_liftH.mp he) with ⟨hEHU, hwE⟩
          exact h ⟨e.1, Finset.mem_inter.mpr ⟨(mem_selSet_iff ω e).mpr h0, hEHU⟩, hwE⟩,
        fun h ⟨E, hE, hwE⟩ => by
          rcases Finset.mem_inter.mp hE with ⟨hES, hEHU⟩
          exact h ⟨E, selSet_subset ω hES⟩
            (mem_liftH.mpr (Finset.mem_filter.mpr ⟨hEHU, hwE⟩))
            ((mem_selSet_iff ω ⟨E, selSet_subset ω hES⟩).mp hES)⟩
    have hadd' : ((W \ (selSet ω ∩ H_U).biUnion id).card : ℝ) +
        (((selSet ω ∩ H_U).biUnion id).card : ℝ) = (W.card : ℝ) := by
      exact_mod_cast Finset.card_sdiff_add_card_eq_card hsubW
    rw [← hcomp]; dsimp [f_span]; linarith only [hadd']
  have hμ_span : μ_span = ∑ w ∈ W, (1 - (1 - 1 / (Q : ℝ)) ^ (H_U.filter (fun E => w ∈ E)).card) := by
    simp only [μ_span]; simp_rw [hf_span_rew]
    rw [Finset.sum_sub_distrib, sub_div,
      avg_sum_disjoint_filter Q hQ W (fun w => liftH H (H_U.filter (fun E => w ∈ E)))]
    have hcW : (∑ _ω : ↥H → Fin Q, (W.card : ℝ)) / (Fintype.card (↥H → Fin Q) : ℝ) = (W.card : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hTot_pos.ne']
    rw [hcW, Finset.sum_sub_distrib]
    have hcW' : ∑ _w ∈ W, (1 : ℝ) = (W.card : ℝ) := by simp
    rw [hcW']; congr 1
    exact Finset.sum_congr rfl fun w _ => by rw [card_liftH ((Finset.filter_subset _ _).trans hH_U_sub)]
  have hHU_sum : (k : ℝ) * (H_U.card : ℝ) = ∑ w ∈ W, ((H_U.filter (fun E => w ∈ E)).card : ℝ) := by
    have hnat : k * H_U.card = ∑ w ∈ W, (H_U.filter (fun E => w ∈ E)).card := by
      calc k * H_U.card = ∑ E ∈ H_U, E.card := by
            rw [Finset.sum_congr rfl fun E hE => hH_unif E (hH_U_sub hE)]; simp [mul_comm]
        _ = ∑ E ∈ H_U, ∑ w ∈ W, if w ∈ E then 1 else 0 := by
            refine Finset.sum_congr rfl fun E hE => ?_
            rw [← Finset.card_filter, Finset.filter_mem_eq_inter,
              Finset.inter_eq_right.mpr (hH_sub E (hH_U_sub hE))]
        _ = ∑ w ∈ W, ∑ E ∈ H_U, if w ∈ E then 1 else 0 := Finset.sum_comm
        _ = ∑ w ∈ W, (H_U.filter (fun E => w ∈ E)).card := by
            exact Finset.sum_congr rfl fun w _ => by rw [Finset.card_filter]
    exact_mod_cast hnat
  have hgap_eq : (k : ℝ) * ((H_U.card : ℝ) / (Q : ℝ)) - μ_span =
      ∑ w ∈ W, (((H_U.filter (fun E => w ∈ E)).card : ℝ) * (1 / (Q : ℝ)) -
        (1 - (1 - 1 / (Q : ℝ)) ^ (H_U.filter (fun E => w ∈ E)).card)) := by
    have h1 : (k : ℝ) * ((H_U.card : ℝ) / (Q : ℝ)) =
        ∑ w ∈ W, ((H_U.filter (fun E => w ∈ E)).card : ℝ) * (1 / (Q : ℝ)) := by
      rw [← Finset.sum_mul, ← hHU_sum]; ring
    rw [hμ_span, h1, ← Finset.sum_sub_distrib]
  have hsum_sq : ∑ w ∈ W, ((H_U.filter (fun E => w ∈ E)).card : ℝ) ^ 2 ≤
      (1 + δ) ^ 2 * (k : ℝ) * (D : ℝ) * Dt ^ 2 := by
    calc ∑ w ∈ W, ((H_U.filter (fun E => w ∈ E)).card : ℝ) ^ 2
        ≤ ∑ w ∈ W, ((1 + δ) * Dt) * ((H_U.filter (fun E => w ∈ E)).card : ℝ) := by
          refine Finset.sum_le_sum fun w hw => ?_
          have hdw : ((H_U.filter (fun E => w ∈ E)).card : ℝ) ≤ (1 + δ) * Dt :=
            (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset_filter _ hH_U_sub))).trans
              (hdeg_hi w hw)
          have hnn : (0 : ℝ) ≤ ((H_U.filter (fun E => w ∈ E)).card : ℝ) := Nat.cast_nonneg _
          nlinarith only [hdw, hnn]
      _ = ((1 + δ) * Dt) * ((k : ℝ) * (H_U.card : ℝ)) := by rw [← Finset.mul_sum, hHU_sum]
      _ ≤ ((1 + δ) * Dt) * ((k : ℝ) * ((1 + δ) * (D : ℝ) * Dt)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hHU_b.1 hk_pos.le) (by positivity)
      _ = (1 + δ) ^ 2 * (k : ℝ) * (D : ℝ) * Dt ^ 2 := by ring
  calc (k : ℝ) * ((H_U.card : ℝ) / (Q : ℝ)) - μ_span
      = ∑ w ∈ W, (((H_U.filter (fun E => w ∈ E)).card : ℝ) * (1 / (Q : ℝ)) -
          (1 - (1 - 1 / (Q : ℝ)) ^ (H_U.filter (fun E => w ∈ E)).card)) := hgap_eq
    _ ≤ ∑ w ∈ W, (((H_U.filter (fun E => w ∈ E)).card : ℝ) ^ 2 / 2) * (1 / (Q : ℝ)) ^ 2 := by
        refine Finset.sum_le_sum fun w _ => ?_
        set n := (H_U.filter (fun E => w ∈ E)).card
        have hq := one_sub_pow_le_quad hp_nn hp_le1 n
        have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        have hn2 : (n : ℝ) * ((n : ℝ) - 1) ≤ (n : ℝ) ^ 2 := by nlinarith only [hnn]
        have hq2 : (n : ℝ) * ((n : ℝ) - 1) / 2 * (1 / (Q : ℝ)) ^ 2 ≤
            (n : ℝ) ^ 2 / 2 * (1 / (Q : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith only [hn2]) (sq_nonneg _)
        linarith only [hq, hq2]
    _ = (∑ w ∈ W, ((H_U.filter (fun E => w ∈ E)).card : ℝ) ^ 2) * ((1 / (Q : ℝ)) ^ 2 / 2) := by
        rw [← Finset.sum_mul, ← Finset.sum_div]; ring
    _ ≤ ((1 + δ) ^ 2 * (k : ℝ) * (D : ℝ) * Dt ^ 2) * ((ε / Dt) ^ 2 / 2) :=
        mul_le_mul hsum_sq (div_le_div_of_nonneg_right (pow_le_pow_left₀ hp_nn hp_hi 2) (by norm_num))
          (by positivity) (by positivity)
    _ = ((1 + δ) ^ 2 / 2) * ((k : ℝ) * ε ^ 2 * (D : ℝ)) := by field_simp
    _ ≤ 1 * ((k : ℝ) * ε ^ 2 * (D : ℝ)) :=
        mul_le_mul_of_nonneg_right (by nlinarith only [hδ0, hδ_small]) (by positivity)
    _ = (k : ℝ) * ε ^ 2 * (D : ℝ) := one_mul _

lemma target_bad_expect {α : Type*} [DecidableEq α]
    (W : Finset α) (H : Finset (Finset α)) (k Q D : ℕ)
    (Dt ε δ η ut : ℝ)
    (hk : 4 ≤ k) (hQ : 0 < Q) (hD : 1 ≤ D)
    (hH_sub : ∀ E ∈ H, E ⊆ W) (hH_unif : ∀ E ∈ H, E.card = k)
    (hε0 : 0 < ε) (hε_le : ε ≤ 1 / 16)
    (hδ0 : 0 ≤ δ) (hδ_small : δ ≤ 1 / 40)
    (hη0 : 0 < η) (hη_leε : η ≤ ε)
    (_hut0 : 0 ≤ ut) (hut1 : ut ≤ 1)
    (hDt_pos : 0 < Dt) (hDt_err : 4 * (k : ℝ) * ε / Dt ≤ η)
    (hp_hi : 1 / (Q : ℝ) ≤ ε / Dt) (hp_lo : ε / Dt - ε ^ 2 / Dt ^ 2 ≤ 1 / (Q : ℝ))
    (hdeg_lo : ∀ v ∈ W, (1 - δ) * Dt ≤ ((H.filter (fun E => v ∈ E)).card : ℝ))
    (hdeg_hi : ∀ v ∈ W, ((H.filter (fun E => v ∈ E)).card : ℝ) ≤ (1 + δ) * Dt)
    (U : Finset α) (hU_hi : ((U ∩ W).card : ℝ) ≤ ut * (D : ℝ)) :
    ∀ ω : ↥H → Fin Q, ω ∉ targetBad W H k Q D ε η U →
      ((U ∩ (W \ (selSet ω).biUnion id)).card : ℝ) ≤
        (ut * Real.exp (-(3 / 4 : ℝ) * ε) + η) * (D : ℝ) ∧
      (((U ∩ (W \ (W \ (selSet ω).biUnion id))) \ (biteMatch ω).biUnion id).card : ℝ) ≤
        (14 * (k : ℝ) ^ 2 * ε ^ 2 + 4 * (k : ℝ) ^ 2 * η) * (D : ℝ) := by
  let U_t := U ∩ W
  let H_U := H.filter (fun E => (E ∩ U_t).Nonempty)
  let H_U2 := (H \ H_U).filter (fun F => ∃ E ∈ H_U, (E ∩ F).Nonempty)
  let f_surv : (↥H → Fin Q) → ℝ := fun ω => ((U_t \ (selSet ω).biUnion id).card : ℝ)
  let μ_surv : ℝ := (∑ ω : ↥H → Fin Q, f_surv ω) / (Fintype.card (↥H → Fin Q) : ℝ)
  let f_size : (↥H → Fin Q) → ℝ := fun ω => ((selSet ω ∩ H_U).card : ℝ)
  let μ_size : ℝ := (∑ ω : ↥H → Fin Q, f_size ω) / (Fintype.card (↥H → Fin Q) : ℝ)
  let f_span : (↥H → Fin Q) → ℝ := fun ω => (((selSet ω ∩ H_U).biUnion id).card : ℝ)
  let μ_span : ℝ := (∑ ω : ↥H → Fin Q, f_span ω) / (Fintype.card (↥H → Fin Q) : ℝ)
  have hk_real : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp_nn : (0 : ℝ) ≤ 1 / (Q : ℝ) := by positivity
  have hp_le1 : 1 / (Q : ℝ) ≤ 1 := by
    rw [div_le_one (Nat.cast_pos.mpr hQ)]; exact_mod_cast Nat.succ_le_of_lt hQ
  have hH_U_sub : H_U ⊆ H := Finset.filter_subset _ _
  have hdisj_U : Disjoint H_U H_U2 :=
    disjoint_sdiff_self_right.mono_right (Finset.filter_subset _ _)
  have hUt_leD : (U_t.card : ℝ) ≤ (D : ℝ) := hU_hi.trans (by nlinarith only [hut1, hD_pos])
  have hHU_b := card_HU_bounds W H Q D Dt ε δ hD hε0 hδ0 hδ_small hDt_pos hp_hi hdeg_hi U hUt_leD
  have hμ_surv : μ_surv ≤ ut * Real.exp (-(3 / 4 : ℝ) * ε) * (D : ℝ) := by
    have hrew : ∀ ω : ↥H → Fin Q,
        f_surv ω = ((U_t.filter (fun u => ∀ e ∈ liftH H (H.filter (fun E => u ∈ E)),
          (ω e).val ≠ 0)).card : ℝ) := by
      intro ω; simp only [f_surv]; congr 2; ext u
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_biUnion, id_eq, and_congr_right_iff]
      intro _
      exact ⟨fun h e he h0 => h ⟨e.1, (mem_selSet_iff ω e).mpr h0,
        (Finset.mem_filter.mp (mem_liftH.mp he)).2⟩,
        fun h ⟨E, hES, huE⟩ => h ⟨E, selSet_subset ω hES⟩
          (mem_liftH.mpr (Finset.mem_filter.mpr ⟨selSet_subset ω hES, huE⟩))
          ((mem_selSet_iff ω ⟨E, selSet_subset ω hES⟩).mp hES)⟩
    have havg : μ_surv = ∑ u ∈ U_t, (1 - 1 / (Q : ℝ)) ^ (H.filter (fun E => u ∈ E)).card := by
      simp only [μ_surv]; simp_rw [hrew]
      rw [avg_sum_disjoint_filter Q hQ U_t (fun u => liftH H (H.filter (fun E => u ∈ E)))]
      exact Finset.sum_congr rfl fun u _ => by rw [card_liftH (Finset.filter_subset _ _)]
    have hterm : ∀ u ∈ U_t, (1 - 1 / (Q : ℝ)) ^ (H.filter (fun E => u ∈ E)).card ≤
        Real.exp (-(3 / 4 : ℝ) * ε) := by
      intro u hu
      set d := (H.filter (fun E => u ∈ E)).card
      have hd : (1 - δ) * Dt ≤ (d : ℝ) := hdeg_lo u (Finset.mem_inter.mp hu).2
      have h1 : (1 - 1 / (Q : ℝ)) ^ d ≤ Real.exp (-(1 / (Q : ℝ)) * (d : ℝ)) := by
        calc (1 - 1 / (Q : ℝ)) ^ d
            ≤ (Real.exp (-(1 / (Q : ℝ)))) ^ d :=
              pow_le_pow_left₀ (by linarith only [hp_le1])
                (by linarith [Real.add_one_le_exp (-(1 / (Q : ℝ)))]) d
          _ = Real.exp ((d : ℝ) * (-(1 / (Q : ℝ)))) := (Real.exp_nat_mul _ d).symm
          _ = Real.exp (-(1 / (Q : ℝ)) * (d : ℝ)) := by ring_nf
      refine h1.trans (Real.exp_le_exp.mpr ?_)
      have hεDt : ε / Dt ≤ 1 / 40 := by
        have h1' : ε / Dt ≤ η / (4 * (k : ℝ)) := by
          rw [le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (k : ℝ))]
          calc ε / Dt * (4 * (k : ℝ)) = 4 * (k : ℝ) * ε / Dt := by ring
            _ ≤ η := hDt_err
        have h2' : η / (4 * (k : ℝ)) ≤ 1 / 40 := by
          rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (k : ℝ))]
          nlinarith only [hk_real, hη_leε, hε_le]
        exact h1'.trans h2'
      have hprod : (3 / 4 : ℝ) * ε ≤ (1 / (Q : ℝ)) * (d : ℝ) := by
        have hfac : (3 / 4 : ℝ) ≤ (1 - δ) * (1 - ε / Dt) := by
          nlinarith only [hδ0, hδ_small, hεDt]
        calc (3 / 4 : ℝ) * ε
            ≤ ((1 - δ) * (1 - ε / Dt)) * ε := mul_le_mul_of_nonneg_right hfac hε0.le
          _ = (ε / Dt - ε ^ 2 / Dt ^ 2) * ((1 - δ) * Dt) := by field_simp
          _ ≤ (1 / (Q : ℝ)) * (d : ℝ) :=
              mul_le_mul hp_lo hd (mul_nonneg (by linarith only [hδ_small]) hDt_pos.le) hp_nn
      linarith only [hprod]
    calc μ_surv
        ≤ ∑ _u ∈ U_t, Real.exp (-(3 / 4 : ℝ) * ε) := by rw [havg]; exact Finset.sum_le_sum hterm
      _ = (U_t.card : ℝ) * Real.exp (-(3 / 4 : ℝ) * ε) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (ut * (D : ℝ)) * Real.exp (-(3 / 4 : ℝ) * ε) :=
          mul_le_mul_of_nonneg_right hU_hi (Real.exp_pos _).le
      _ = ut * Real.exp (-(3 / 4 : ℝ) * ε) * (D : ℝ) := by ring
  have hμ_size : μ_size = (H_U.card : ℝ) / (Q : ℝ) := by
    have hrew : ∀ ω : ↥H → Fin Q,
        f_size ω = (((liftH H H_U).filter (fun e => (ω e).val = 0)).card : ℝ) := by
      intro ω; simp only [f_size]; congr 1; symm
      refine Finset.card_bij (fun e _ => e.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
      · intro e he; rcases Finset.mem_filter.mp he with ⟨heL, h0⟩
        exact Finset.mem_inter.mpr ⟨(mem_selSet_iff ω e).mpr h0, mem_liftH.mp heL⟩
      · intro E hE; rcases Finset.mem_inter.mp hE with ⟨hES, hEHU⟩
        exact ⟨⟨E, selSet_subset ω hES⟩, Finset.mem_filter.mpr
          ⟨mem_liftH.mpr hEHU, (mem_selSet_iff ω ⟨E, selSet_subset ω hES⟩).mp hES⟩, rfl⟩
    simp only [μ_size]; simp_rw [hrew]
    rw [avg_sum_card_filter_zero Q hQ (liftH H H_U), card_liftH hH_U_sub]
  have hμ_gap : (k : ℝ) * μ_size - μ_span ≤ (k : ℝ) * ε ^ 2 * (D : ℝ) := by
    rw [hμ_size]
    exact target_expect_gap W H k Q D Dt ε δ hk hQ hD hH_sub hH_unif hε0 hδ0 hδ_small
      hDt_pos hp_hi hdeg_hi U hUt_leD
  intro ω hgood
  simp only [targetBad, Finset.mem_union, not_or] at hgood
  rcases hgood with ⟨⟨⟨hnsurv, hnsize⟩, hnspan⟩, hncross⟩
  have hsurv_lt : |f_surv ω - μ_surv| < η * (D : ℝ) :=
    lt_of_not_ge fun h => hnsurv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  have hsize_lt : |f_size ω - μ_size| < η * (D : ℝ) :=
    lt_of_not_ge fun h => hnsize (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  have hspan_lt : |f_span ω - μ_span| < η * (D : ℝ) :=
    lt_of_not_ge fun h => hnspan (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  constructor
  · have hset : U ∩ (W \ (selSet ω).biUnion id) = U_t \ (selSet ω).biUnion id := by
      ext u; simp only [U_t, Finset.mem_inter, Finset.mem_sdiff]; tauto
    rw [hset]; change f_surv ω ≤ _
    linarith only [(abs_lt.mp hsurv_lt).2, hμ_surv]
  · have hset : (U ∩ (W \ (W \ (selSet ω).biUnion id))) \ (biteMatch ω).biUnion id =
        U_t ∩ ((selSet ω).biUnion id \ (biteMatch ω).biUnion id) := by
      ext u
      simp only [U_t, Finset.mem_inter, Finset.mem_sdiff]
      constructor
      · rintro ⟨⟨huU, huW, hnot⟩, huM⟩
        refine ⟨⟨huU, huW⟩, ?_, huM⟩
        by_contra huS; exact hnot ⟨huW, huS⟩
      · rintro ⟨⟨huU, huW⟩, huS, huM⟩
        exact ⟨⟨huU, huW, fun h => h.2 huS⟩, huM⟩
    rw [hset]
    have hwaste := card_wasted_le H k hH_unif U_t (selSet ω) (selSet_subset ω)
    have hsz_le : ((selSet ω ∩ H_U).card : ℝ) ≤ 3 * ε * (D : ℝ) := by
      change f_size ω ≤ _
      have h1 : f_size ω < μ_size + η * (D : ℝ) := by linarith only [(abs_lt.mp hsize_lt).2]
      rw [hμ_size] at h1
      nlinarith only [h1, hHU_b.2, hη_leε, hD_pos]
    have hcross_lt : ∑ F ∈ selSet ω ∩ H_U2, ((F ∩ (selSet ω ∩ H_U).biUnion id).card : ℝ) <
        12 * (k : ℝ) * ε ^ 2 * (D : ℝ) :=
      lt_of_not_ge fun h => hncross (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsz_le, h⟩)
    have hsum_out : ∑ F ∈ selSet ω \ (selSet ω ∩ H_U), ((F ∩ (selSet ω ∩ H_U).biUnion id).card : ℝ) =
        ∑ F ∈ selSet ω ∩ H_U2, ((F ∩ (selSet ω ∩ H_U).biUnion id).card : ℝ) := by
      refine (Finset.sum_subset (fun F hF => by
        rcases Finset.mem_inter.mp hF with ⟨hFS, hF2⟩
        exact Finset.mem_sdiff.mpr ⟨hFS, fun h => Finset.disjoint_left.mp hdisj_U (Finset.mem_inter.mp h).2 hF2⟩)
        (fun F hF hnot => ?_)).symm
      rcases Finset.mem_sdiff.mp hF with ⟨hFS, hnotI⟩
      have hFH : F ∈ H := selSet_subset ω hFS
      have hFnotHU : F ∉ H_U := fun h => hnotI (Finset.mem_inter.mpr ⟨hFS, h⟩)
      have hFnot2 : F ∉ H_U2 := fun h => hnot (Finset.mem_inter.mpr ⟨hFS, h⟩)
      have hdisjF : F ∩ (selSet ω ∩ H_U).biUnion id = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro w hw
        rcases Finset.mem_inter.mp hw with ⟨hwF, hwbi⟩
        rcases Finset.mem_biUnion.mp hwbi with ⟨E, hESU, hwE⟩
        exact hFnot2 (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hFH, hFnotHU⟩,
          ⟨E, (Finset.mem_inter.mp hESU).2, ⟨w, Finset.mem_inter.mpr ⟨hwE, hwF⟩⟩⟩⟩)
      rw [hdisjF]; simp
    have hgap_ω : (k : ℝ) * ((selSet ω ∩ H_U).card : ℝ) - (((selSet ω ∩ H_U).biUnion id).card : ℝ) ≤
        (k : ℝ) * ε ^ 2 * (D : ℝ) + 2 * (k : ℝ) * η * (D : ℝ) := by
      change (k : ℝ) * f_size ω - f_span ω ≤ _
      have h1 : f_size ω < μ_size + η * (D : ℝ) := by linarith only [(abs_lt.mp hsize_lt).2]
      have h2 : μ_span - η * (D : ℝ) < f_span ω := by linarith only [(abs_lt.mp hspan_lt).1]
      have h3 : (k : ℝ) * f_size ω ≤ (k : ℝ) * (μ_size + η * (D : ℝ)) :=
        mul_le_mul_of_nonneg_left h1.le hk_pos.le
      have h4 : η * (D : ℝ) ≤ (k : ℝ) * (η * (D : ℝ)) := by
        calc η * (D : ℝ) = 1 * (η * (D : ℝ)) := (one_mul _).symm
          _ ≤ (k : ℝ) * (η * (D : ℝ)) :=
              mul_le_mul_of_nonneg_right (by linarith only [hk_real]) (by positivity)
      linarith only [h3, h2, hμ_gap, h4]
    dsimp only at hwaste
    rw [hsum_out] at hwaste
    have ha : 2 * (k : ℝ) * ((k : ℝ) * ((selSet ω ∩ H_U).card : ℝ) -
          (((selSet ω ∩ H_U).biUnion id).card : ℝ)) ≤
        2 * (k : ℝ) * ((k : ℝ) * ε ^ 2 * (D : ℝ) + 2 * (k : ℝ) * η * (D : ℝ)) :=
      mul_le_mul_of_nonneg_left hgap_ω (by positivity)
    have hb : (k : ℝ) * ∑ F ∈ selSet ω ∩ H_U2, ((F ∩ (selSet ω ∩ H_U).biUnion id).card : ℝ) ≤
        (k : ℝ) * (12 * (k : ℝ) * ε ^ 2 * (D : ℝ)) :=
      mul_le_mul_of_nonneg_left hcross_lt.le hk_pos.le
    exact hwaste.trans (by linarith only [ha, hb])

lemma target_bad_bound {α : Type*} [DecidableEq α]
    (W : Finset α) (H : Finset (Finset α)) (k Q D : ℕ)
    (Dt ε δ η ut : ℝ)
    (hk : 4 ≤ k) (hQ : 0 < Q) (hD : 1 ≤ D)
    (hH_sub : ∀ E ∈ H, E ⊆ W)
    (hH_unif : ∀ E ∈ H, E.card = k)
    (hε0 : 0 < ε) (hε_small : 4 * (k : ℝ) * ε ≤ 1 / 4)
    (hδ0 : 0 ≤ δ) (hδ_small : δ ≤ 1 / 40)
    (hη0 : 0 < η) (hη_small : η ≤ ε ^ 2)
    (hut0 : 0 ≤ ut) (hut1 : ut ≤ 1)
    (hDt_pos : 0 < Dt) (hDt_le : Dt ≤ (D : ℝ))
    (hDt_err : 4 * (k : ℝ) * ε / Dt ≤ η)
    (hp_hi : 1 / (Q : ℝ) ≤ ε / Dt)
    (hp_lo : ε / Dt - ε ^ 2 / Dt ^ 2 ≤ 1 / (Q : ℝ))
    (hdeg_lo : ∀ v ∈ W, (1 - δ) * Dt ≤ ((H.filter (fun E => v ∈ E)).card : ℝ))
    (hdeg_hi : ∀ v ∈ W, ((H.filter (fun E => v ∈ E)).card : ℝ) ≤ (1 + δ) * Dt)
    (U : Finset α) (hU_hi : ((U ∩ W).card : ℝ) ≤ ut * (D : ℝ)) :
    DependsOn (liftH H (depU H W U)) (targetBad W H k Q D ε η U) ∧
    ((targetBad W H k Q D ε η U).card : ℝ) ≤
      7 * Real.exp (-(η ^ 2 / (32 * (k : ℝ) ^ 3 * ε)) * Dt) * (Fintype.card (↥H → Fin Q) : ℝ) ∧
    (∀ ω : ↥H → Fin Q, ω ∉ targetBad W H k Q D ε η U →
      ((U ∩ (W \ (selSet ω).biUnion id)).card : ℝ) ≤
        (ut * Real.exp (-(3 / 4 : ℝ) * ε) + η) * (D : ℝ) ∧
      (((U ∩ (W \ (W \ (selSet ω).biUnion id))) \ (biteMatch ω).biUnion id).card : ℝ) ≤
        (14 * (k : ℝ) ^ 2 * ε ^ 2 + 4 * (k : ℝ) ^ 2 * η) * (D : ℝ)) := by
  have hk_real : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  have hε_le : ε ≤ 1 / 16 := by nlinarith only [hk_real, hε0, hε_small]
  have hη_leε : η ≤ ε := hη_small.trans (by nlinarith only [hε0, hε_le])
  have hUt_leD : ((U ∩ W).card : ℝ) ≤ (D : ℝ) := hU_hi.trans (by nlinarith only [hut1, hD_pos])
  obtain ⟨hd1, hd2, hP1, hP2⟩ := target_surv_size_prob W H k Q D Dt ε δ η hk hQ hD hH_unif
    hε0 hδ0 hδ_small hη0 hη_leε hDt_pos hDt_le hp_hi hdeg_hi U hUt_leD
  obtain ⟨hd3, hd4, hP3, hP4⟩ := target_span_cross_prob W H k Q D Dt ε δ η hk hQ hD hH_sub hH_unif
    hε0 hε_le hδ0 hδ_small hη0 hη_small hDt_pos hDt_le hp_hi hdeg_hi U hUt_leD
  have hDep : DependsOn (liftH H (depU H W U)) (targetBad W H k Q D ε η U) :=
    dependsOn_union (dependsOn_union (dependsOn_union hd1 hd2) hd3) hd4
  have hProb : ((targetBad W H k Q D ε η U).card : ℝ) ≤
      7 * Real.exp (-(η ^ 2 / (32 * (k : ℝ) ^ 3 * ε)) * Dt) * (Fintype.card (↥H → Fin Q) : ℝ) := by
    have hu : ((targetBad W H k Q D ε η U).card : ℝ) ≤
        ((survBad W H Q D η U).card : ℝ) + ((sizeBad W H Q D η U).card : ℝ) +
        ((spanBad W H Q D η U).card : ℝ) + ((crossBad W H k Q D ε U).card : ℝ) := by
      have h1 := Finset.card_union_le (survBad W H Q D η U ∪ sizeBad W H Q D η U ∪ spanBad W H Q D η U)
        (crossBad W H k Q D ε U)
      have h2 := Finset.card_union_le (survBad W H Q D η U ∪ sizeBad W H Q D η U)
        (spanBad W H Q D η U)
      have h3 := Finset.card_union_le (survBad W H Q D η U) (sizeBad W H Q D η U)
      change ((survBad W H Q D η U ∪ sizeBad W H Q D η U ∪ spanBad W H Q D η U ∪
        crossBad W H k Q D ε U).card : ℝ) ≤ _
      exact_mod_cast (show (survBad W H Q D η U ∪ sizeBad W H Q D η U ∪ spanBad W H Q D η U ∪
        crossBad W H k Q D ε U).card ≤
        (survBad W H Q D η U).card + (sizeBad W H Q D η U).card +
        (spanBad W H Q D η U).card + (crossBad W H k Q D ε U).card by omega)
    linarith only [hu, hP1, hP2, hP3, hP4]
  exact ⟨hDep, hProb, target_bad_expect W H k Q D Dt ε δ η ut hk hQ hD hH_sub hH_unif
    hε0 hε_le hδ0 hδ_small hη0 hη_leε hut0 hut1 hDt_pos hDt_err hp_hi hp_lo hdeg_lo hdeg_hi U hU_hi⟩

lemma dep_deg_bound {α : Type*} [DecidableEq α]
    (W : Finset α) (H : Finset (Finset α)) (T : Finset (Finset α))
    (k D : ℕ) (Dt δ : ℝ)
    (hk : 4 ≤ k) (hD : 1 ≤ D)
    (hH_sub : ∀ E ∈ H, E ⊆ W)
    (hH_unif : ∀ E ∈ H, E.card = k)
    (hT_deg : ∀ v : α, (T.filter (fun U => v ∈ U)).card ≤ k)
    (hδ0 : 0 ≤ δ) (hδ_small : δ ≤ 1 / 40)
    (hDt_pos : 0 < Dt) (hDt_le : Dt ≤ (D : ℝ))
    (hdeg_hi : ∀ v ∈ W, ((H.filter (fun E => v ∈ E)).card : ℝ) ≤ (1 + δ) * Dt)
    (hU_hi : ∀ U ∈ T, ((U ∩ W).card : ℝ) ≤ (D : ℝ)) :
    let Dep : ↥W ⊕ ↥T → Finset ↥H := fun i =>
      Sum.elim (fun v => liftH H (depV H v.1)) (fun U => liftH H (depU H W U.1)) i
    ∀ i : ↥W ⊕ ↥T,
      (Finset.univ.filter (fun j : ↥W ⊕ ↥T => j ≠ i ∧ ¬ Disjoint (Dep i) (Dep j))).card ≤
        20 * k ^ 4 * D ^ 4 := by
  intro Dep i
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_real : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hdeg_2D : ∀ v ∈ W, (H.filter (fun E => v ∈ E)).card ≤ 2 * D := by
    intro v hv
    have h1 : ((H.filter (fun E => v ∈ E)).card : ℝ) ≤ 2 * (D : ℝ) := by
      have := hdeg_hi v hv; nlinarith
    exact_mod_cast h1
  
  have hDep_card : (Dep i).card ≤ 5 * k * D ^ 3 := by
    rcases i with v | U
    · simp only [Dep, Sum.elim_inl]
      rw [card_liftH (depV_subset H v.1)]
      have hsub : depV H v.1 ⊆
          (H.filter (fun E => v.1 ∈ E)).biUnion (fun E => E.biUnion (fun w => H.filter (fun F => w ∈ F))) := by
        intro F hF
        rcases Finset.mem_filter.mp hF with ⟨hFH, E, hEv, ⟨w, hw⟩⟩
        rcases Finset.mem_inter.mp hw with ⟨hwEr, hwF⟩
        exact Finset.mem_biUnion.mpr ⟨E, hEv, Finset.mem_biUnion.mpr
          ⟨w, Finset.mem_of_mem_erase hwEr, Finset.mem_filter.mpr ⟨hFH, hwF⟩⟩⟩
      have hle : (depV H v.1).card ≤ 4 * k * D ^ 2 := by
        calc (depV H v.1).card
            ≤ ∑ E ∈ H.filter (fun E => v.1 ∈ E), ∑ w ∈ E, (H.filter (fun F => w ∈ F)).card :=
              (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans
                (Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le))
          _ ≤ ∑ E ∈ H.filter (fun E => v.1 ∈ E), ∑ _w ∈ E, (2 * D) :=
              Finset.sum_le_sum fun E hE => Finset.sum_le_sum fun w hw =>
                hdeg_2D w (hH_sub E (Finset.mem_filter.mp hE).1 hw)
          _ = ∑ E ∈ H.filter (fun E => v.1 ∈ E), (k * (2 * D)) := by
              refine Finset.sum_congr rfl fun E hE => ?_
              rw [Finset.sum_const, smul_eq_mul, hH_unif E (Finset.mem_filter.mp hE).1]
          _ ≤ (2 * D) * (k * (2 * D)) := by
              rw [Finset.sum_const, smul_eq_mul]
              exact Nat.mul_le_mul_right _ (hdeg_2D v.1 v.2)
          _ = 4 * k * D ^ 2 := by ring
      have hD3 : D ^ 2 ≤ D ^ 3 := by
        calc D ^ 2 = D ^ 2 * 1 := (mul_one _).symm
          _ ≤ D ^ 2 * D := Nat.mul_le_mul_left _ hD
          _ = D ^ 3 := by ring
      calc (depV H v.1).card ≤ 4 * k * D ^ 2 := hle
        _ ≤ 4 * k * D ^ 3 := Nat.mul_le_mul_left _ hD3
        _ ≤ 5 * k * D ^ 3 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    · simp only [Dep, Sum.elim_inr]
      let H_U := H.filter (fun E => (E ∩ (U.1 ∩ W)).Nonempty)
      let H_U2 := (H \ H_U).filter (fun F => ∃ E ∈ H_U, (E ∩ F).Nonempty)
      have hsub_H : depU H W U.1 ⊆ H :=
        Finset.union_subset (Finset.filter_subset _ _) ((Finset.filter_subset _ _).trans Finset.sdiff_subset)
      rw [card_liftH hsub_H]
      have hU_nat : (U.1 ∩ W).card ≤ D := by exact_mod_cast hU_hi U.1 U.2
      have hHU_le : H_U.card ≤ 2 * D ^ 2 := by
        have hsub : H_U ⊆ (U.1 ∩ W).biUnion (fun u => H.filter (fun E => u ∈ E)) := by
          intro E hE
          rcases Finset.mem_filter.mp hE with ⟨hEH, ⟨u, hu⟩⟩
          rcases Finset.mem_inter.mp hu with ⟨huE, huUW⟩
          exact Finset.mem_biUnion.mpr ⟨u, huUW, Finset.mem_filter.mpr ⟨hEH, huE⟩⟩
        calc H_U.card
            ≤ ∑ u ∈ U.1 ∩ W, (H.filter (fun E => u ∈ E)).card :=
              (Finset.card_le_card hsub).trans Finset.card_biUnion_le
          _ ≤ ∑ _u ∈ U.1 ∩ W, (2 * D) :=
              Finset.sum_le_sum fun u hu => hdeg_2D u (Finset.mem_inter.mp hu).2
          _ = (U.1 ∩ W).card * (2 * D) := by simp
          _ ≤ D * (2 * D) := Nat.mul_le_mul_right _ hU_nat
          _ = 2 * D ^ 2 := by ring
      have hHU2_le : H_U2.card ≤ 4 * k * D ^ 3 := by
        have hsub : H_U2 ⊆ H_U.biUnion (fun E => E.biUnion (fun w => H.filter (fun F => w ∈ F))) := by
          intro F hF
          rcases Finset.mem_filter.mp hF with ⟨hFdiff, E, hEHU, ⟨w, hw⟩⟩
          rcases Finset.mem_inter.mp hw with ⟨hwE, hwF⟩
          exact Finset.mem_biUnion.mpr ⟨E, hEHU, Finset.mem_biUnion.mpr
            ⟨w, hwE, Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hFdiff).1, hwF⟩⟩⟩
        calc H_U2.card
            ≤ ∑ E ∈ H_U, ∑ w ∈ E, (H.filter (fun F => w ∈ F)).card :=
              (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans
                (Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le))
          _ ≤ ∑ E ∈ H_U, ∑ _w ∈ E, (2 * D) :=
              Finset.sum_le_sum fun E hE => Finset.sum_le_sum fun w hw =>
                hdeg_2D w (hH_sub E (Finset.mem_filter.mp hE).1 hw)
          _ = ∑ E ∈ H_U, (k * (2 * D)) := by
              refine Finset.sum_congr rfl fun E hE => ?_
              rw [Finset.sum_const, smul_eq_mul, hH_unif E (Finset.mem_filter.mp hE).1]
          _ = H_U.card * (k * (2 * D)) := by simp
          _ ≤ (2 * D ^ 2) * (k * (2 * D)) := Nat.mul_le_mul_right _ hHU_le
          _ = 4 * k * D ^ 3 := by ring
      have hD23 : 2 * D ^ 2 ≤ k * D ^ 3 := by
        have h1 : 2 ≤ k := by omega
        have h2 : D ^ 2 ≤ D ^ 3 := by
          calc D ^ 2 = D ^ 2 * 1 := (mul_one _).symm
            _ ≤ D ^ 2 * D := Nat.mul_le_mul_left _ hD
            _ = D ^ 3 := by ring
        calc 2 * D ^ 2 ≤ k * D ^ 2 := Nat.mul_le_mul_right _ h1
          _ ≤ k * D ^ 3 := Nat.mul_le_mul_left _ h2
      change (H_U ∪ H_U2).card ≤ 5 * k * D ^ 3
      calc (H_U ∪ H_U2).card ≤ H_U.card + H_U2.card := Finset.card_union_le _ _
        _ ≤ 2 * D ^ 2 + 4 * k * D ^ 3 := Nat.add_le_add hHU_le hHU2_le
        _ ≤ k * D ^ 3 + 4 * k * D ^ 3 := Nat.add_le_add_right hD23 _
        _ = 5 * k * D ^ 3 := by ring
  
  have hEdge_deg : ∀ e : ↥H,
      (Finset.univ.filter (fun j : ↥W ⊕ ↥T => e ∈ Dep j)).card ≤ 4 * k ^ 3 * D := by
    intro e
    set F := e.1
    have hFH : F ∈ H := e.2
    have hF_card : F.card = k := hH_unif F hFH
    let S_v : Finset ↥W := Finset.univ.filter (fun v : ↥W => F ∈ depV H v.1)
    let S_U : Finset ↥T := Finset.univ.filter (fun U : ↥T => F ∈ depU H W U.1)
    have hsplit : (Finset.univ.filter (fun j : ↥W ⊕ ↥T => e ∈ Dep j)).card ≤ S_v.card + S_U.card := by
      have hsub : Finset.univ.filter (fun j : ↥W ⊕ ↥T => e ∈ Dep j) ⊆
          S_v.image Sum.inl ∪ S_U.image Sum.inr := by
        intro j hj
        have hmem : e ∈ Dep j := (Finset.mem_filter.mp hj).2
        rcases j with v | U
        · exact Finset.mem_union_left _ (Finset.mem_image.mpr
            ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_liftH.mp hmem⟩, rfl⟩)
        · exact Finset.mem_union_right _ (Finset.mem_image.mpr
            ⟨U, Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_liftH.mp hmem⟩, rfl⟩)
      exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add Finset.card_image_le Finset.card_image_le))
    have hSv : S_v.card ≤ 2 * k ^ 2 * D := by
      have hinj : S_v.card ≤ (F.biUnion (fun w => (H.filter (fun E => w ∈ E)).biUnion id)).card := by
        refine Finset.card_le_card_of_injOn (fun v : ↥W => v.1) ?_ ?_
        · intro v hv
          rcases Finset.mem_filter.mp (Finset.mem_filter.mp hv).2 with ⟨_, E, hEv, ⟨w, hw⟩⟩
          rcases Finset.mem_filter.mp hEv with ⟨hEH, hvE⟩
          rcases Finset.mem_inter.mp hw with ⟨hwEr, hwF⟩
          exact Finset.mem_biUnion.mpr ⟨w, hwF, Finset.mem_biUnion.mpr
            ⟨E, Finset.mem_filter.mpr ⟨hEH, Finset.mem_of_mem_erase hwEr⟩, hvE⟩⟩
        · intro v₁ _ v₂ _ h; exact Subtype.ext h
      calc S_v.card
          ≤ ∑ w ∈ F, ∑ E ∈ H.filter (fun E => w ∈ E), E.card :=
            hinj.trans (Finset.card_biUnion_le.trans
              (Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le))
        _ = ∑ w ∈ F, ∑ _E ∈ H.filter (fun E => w ∈ E), k :=
            Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun E hE =>
              hH_unif E (Finset.mem_filter.mp hE).1
        _ ≤ ∑ _w ∈ F, ((2 * D) * k) :=
            Finset.sum_le_sum fun w hw => by
              rw [Finset.sum_const, smul_eq_mul]
              exact Nat.mul_le_mul_right k (hdeg_2D w (hH_sub F hFH hw))
        _ = k * ((2 * D) * k) := by rw [Finset.sum_const, smul_eq_mul, hF_card]
        _ = 2 * k ^ 2 * D := by ring
    have hSU : S_U.card ≤ 3 * k ^ 3 * D := by
      let B1 : Finset (Finset α) := F.biUnion (fun u => T.filter (fun U => u ∈ U))
      let B2 : Finset (Finset α) :=
        F.biUnion (fun w => (H.filter (fun E => w ∈ E)).biUnion
          (fun E => E.biUnion (fun u => T.filter (fun U => u ∈ U))))
      have hinj : S_U.card ≤ (B1 ∪ B2).card := by
        refine Finset.card_le_card_of_injOn (fun U : ↥T => U.1) ?_ ?_
        · intro U hU
          have hmem := (Finset.mem_filter.mp hU).2
          rcases Finset.mem_union.mp hmem with h1 | h2
          · rcases Finset.mem_filter.mp h1 with ⟨_, ⟨u, hu⟩⟩
            rcases Finset.mem_inter.mp hu with ⟨huF, huUW⟩
            exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
              ⟨u, huF, Finset.mem_filter.mpr ⟨U.2, (Finset.mem_inter.mp huUW).1⟩⟩)
          · rcases Finset.mem_filter.mp h2 with ⟨_, E, hEHU, ⟨w, hw⟩⟩
            rcases Finset.mem_filter.mp hEHU with ⟨hEH, ⟨u, hu⟩⟩
            rcases Finset.mem_inter.mp hw with ⟨hwE, hwF⟩
            rcases Finset.mem_inter.mp hu with ⟨huE, huUW⟩
            exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
              ⟨w, hwF, Finset.mem_biUnion.mpr ⟨E, Finset.mem_filter.mpr ⟨hEH, hwE⟩,
                Finset.mem_biUnion.mpr ⟨u, huE, Finset.mem_filter.mpr
                  ⟨U.2, (Finset.mem_inter.mp huUW).1⟩⟩⟩⟩)
        · intro U₁ _ U₂ _ h; exact Subtype.ext h
      have hB1 : B1.card ≤ k ^ 2 := by
        calc B1.card ≤ ∑ u ∈ F, (T.filter (fun U => u ∈ U)).card := Finset.card_biUnion_le
          _ ≤ ∑ _u ∈ F, k := Finset.sum_le_sum fun u _ => hT_deg u
          _ = k ^ 2 := by rw [Finset.sum_const, smul_eq_mul, hF_card]; ring
      have hB2 : B2.card ≤ 2 * k ^ 3 * D := by
        calc B2.card
            ≤ ∑ w ∈ F, ∑ E ∈ H.filter (fun E => w ∈ E), ∑ u ∈ E, (T.filter (fun U => u ∈ U)).card :=
              Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ =>
                Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le))
          _ ≤ ∑ w ∈ F, ∑ E ∈ H.filter (fun E => w ∈ E), ∑ _u ∈ E, k :=
              Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
                Finset.sum_le_sum fun u _ => hT_deg u
          _ = ∑ w ∈ F, ∑ _E ∈ H.filter (fun E => w ∈ E), k ^ 2 :=
              Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun E hE => by
                rw [Finset.sum_const, smul_eq_mul, hH_unif E (Finset.mem_filter.mp hE).1]; ring
          _ ≤ ∑ _w ∈ F, ((2 * D) * k ^ 2) :=
              Finset.sum_le_sum fun w hw => by
                rw [Finset.sum_const, smul_eq_mul]
                exact Nat.mul_le_mul_right (k ^ 2) (hdeg_2D w (hH_sub F hFH hw))
          _ = k * ((2 * D) * k ^ 2) := by rw [Finset.sum_const, smul_eq_mul, hF_card]
          _ = 2 * k ^ 3 * D := by ring
      have hk2_le : k ^ 2 ≤ k ^ 3 * D := by
        have h1 : k ^ 2 ≤ k ^ 3 := by
          calc k ^ 2 = k ^ 2 * 1 := (mul_one _).symm
            _ ≤ k ^ 2 * k := Nat.mul_le_mul_left _ (by omega)
            _ = k ^ 3 := by ring
        calc k ^ 2 ≤ k ^ 3 := h1
          _ = k ^ 3 * 1 := (mul_one _).symm
          _ ≤ k ^ 3 * D := Nat.mul_le_mul_left _ hD
      calc S_U.card ≤ (B1 ∪ B2).card := hinj
        _ ≤ B1.card + B2.card := Finset.card_union_le _ _
        _ ≤ k ^ 2 + 2 * k ^ 3 * D := Nat.add_le_add hB1 hB2
        _ ≤ k ^ 3 * D + 2 * k ^ 3 * D := Nat.add_le_add_right hk2_le _
        _ = 3 * k ^ 3 * D := by ring
    have h2k2 : 2 * k ^ 2 * D ≤ k ^ 3 * D := by
      have h1 : 2 * k ^ 2 ≤ k ^ 3 := by
        calc 2 * k ^ 2 ≤ k * k ^ 2 := Nat.mul_le_mul_right _ (by omega)
          _ = k ^ 3 := by ring
      exact Nat.mul_le_mul_right D h1
    calc (Finset.univ.filter (fun j : ↥W ⊕ ↥T => e ∈ Dep j)).card
        ≤ S_v.card + S_U.card := hsplit
      _ ≤ 2 * k ^ 2 * D + 3 * k ^ 3 * D := Nat.add_le_add hSv hSU
      _ ≤ k ^ 3 * D + 3 * k ^ 3 * D := Nat.add_le_add_right h2k2 _
      _ = 4 * k ^ 3 * D := by ring
  
  have hcov : Finset.univ.filter (fun j : ↥W ⊕ ↥T => j ≠ i ∧ ¬ Disjoint (Dep i) (Dep j)) ⊆
      (Dep i).biUnion (fun e => Finset.univ.filter (fun j : ↥W ⊕ ↥T => e ∈ Dep j)) := by
    intro j hj
    rcases (Finset.mem_filter.mp hj).2 with ⟨_, hnd⟩
    rcases Finset.not_disjoint_iff.mp hnd with ⟨e, he1, he2⟩
    exact Finset.mem_biUnion.mpr ⟨e, he1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he2⟩⟩
  calc (Finset.univ.filter (fun j : ↥W ⊕ ↥T => j ≠ i ∧ ¬ Disjoint (Dep i) (Dep j))).card
      ≤ ∑ e ∈ Dep i, (Finset.univ.filter (fun j : ↥W ⊕ ↥T => e ∈ Dep j)).card :=
        (Finset.card_le_card hcov).trans Finset.card_biUnion_le
    _ ≤ ∑ _e ∈ Dep i, (4 * k ^ 3 * D) := Finset.sum_le_sum fun e _ => hEdge_deg e
    _ = (Dep i).card * (4 * k ^ 3 * D) := by simp
    _ ≤ (5 * k * D ^ 3) * (4 * k ^ 3 * D) := Nat.mul_le_mul_right _ hDep_card
    _ = 20 * k ^ 4 * D ^ 4 := by ring

theorem nibble_round {α : Type*} [DecidableEq α]
    (W : Finset α) (H : Finset (Finset α)) (T : Finset (Finset α))
    (k D : ℕ) (Dt ε δ η ut : ℝ)
    (hk : 4 ≤ k) (hD : 1 ≤ D)
    (hH_sub : ∀ E ∈ H, E ⊆ W)
    (hH_unif : ∀ E ∈ H, E.card = k)
    (hH_lin : ∀ E ∈ H, ∀ F ∈ H, E ≠ F → (E ∩ F).card ≤ 1)
    (hT_deg : ∀ v : α, (T.filter (fun U => v ∈ U)).card ≤ k)
    (hε0 : 0 < ε) (hε_small : 4 * (k : ℝ) * ε ≤ 1 / 4)
    (hδ0 : 0 ≤ δ) (hδ_small : δ ≤ 1 / 40)
    (hη0 : 0 < η) (hη_small : η ≤ ε ^ 2)
    (hut0 : 0 ≤ ut) (hut1 : ut ≤ 1)
    (hDt_pos : 0 < Dt) (hDt_le : Dt ≤ (D : ℝ))
    (hDt_err : 4 * (k : ℝ) * ε / Dt ≤ η)
    (hdeg_lo : ∀ v ∈ W, (1 - δ) * Dt ≤ ((H.filter (fun E => v ∈ E)).card : ℝ))
    (hdeg_hi : ∀ v ∈ W, ((H.filter (fun E => v ∈ E)).card : ℝ) ≤ (1 + δ) * Dt)
    (hU_hi : ∀ U ∈ T, ((U ∩ W).card : ℝ) ≤ ut * (D : ℝ))
    (hLLL : 28 * Real.exp (-(η ^ 2 / (32 * (k : ℝ) ^ 3 * ε)) * Dt) *
      (((20 * k ^ 4 * D ^ 4 : ℕ) : ℝ) + 1) ≤ 1) :
    ∃ (M_bite : Finset (Finset α)) (W' : Finset α) (H' : Finset (Finset α)),
      M_bite ⊆ H ∧
      (∀ E ∈ M_bite, ∀ F ∈ M_bite, E ≠ F → Disjoint E F) ∧
      W' ⊆ W ∧
      M_bite.biUnion id ⊆ W \ W' ∧
      H' ⊆ H ∧
      (∀ E ∈ H', E ⊆ W') ∧
      (∀ v ∈ W',
        (1 - (δ * (1 + 3 * (k : ℝ) * ε) + 2 * η)) * (Real.exp (-((k - 1 : ℕ) : ℝ) * ε) * Dt) ≤
          ((H'.filter (fun E => v ∈ E)).card : ℝ) ∧
        ((H'.filter (fun E => v ∈ E)).card : ℝ) ≤
          (1 + (δ * (1 + 3 * (k : ℝ) * ε) + 2 * η)) * (Real.exp (-((k - 1 : ℕ) : ℝ) * ε) * Dt)) ∧
      (∀ U ∈ T, ((U ∩ W').card : ℝ) ≤ (ut * Real.exp (-(3 / 4 : ℝ) * ε) + η) * (D : ℝ)) ∧
      (∀ U ∈ T, (((U ∩ (W \ W')) \ M_bite.biUnion id).card : ℝ) ≤
        (14 * (k : ℝ) ^ 2 * ε ^ 2 + 4 * (k : ℝ) ^ 2 * η) * (D : ℝ)) := by
  let Q : ℕ := Nat.floor (Dt / ε) + 1
  have hQ : 0 < Q := Nat.succ_pos _
  have : Nonempty (Fin Q) := ⟨⟨0, hQ⟩⟩
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
  have hp_hi : 1 / (Q : ℝ) ≤ ε / Dt := by
    have hlt : Dt / ε < (Q : ℝ) := by
      simp only [Q, Nat.cast_add, Nat.cast_one]; exact Nat.lt_floor_add_one (Dt / ε)
    rw [div_le_div_iff₀ hQ_pos hDt_pos]
    have h1 := (div_lt_iff₀ hε0).mp hlt
    linarith
  have hp_lo : ε / Dt - ε ^ 2 / Dt ^ 2 ≤ 1 / (Q : ℝ) := by
    have hle : (Q : ℝ) ≤ Dt / ε + 1 := by
      simp only [Q, Nat.cast_add, Nat.cast_one]
      linarith [Nat.floor_le (div_nonneg hDt_pos.le hε0.le)]
    have hDtε : 0 < Dt + ε := by linarith
    have h1 : ε / (Dt + ε) ≤ 1 / (Q : ℝ) := by
      rw [div_le_div_iff₀ hDtε hQ_pos]
      have h2 := mul_le_mul_of_nonneg_left hle hε0.le
      have h3 : ε * (Dt / ε + 1) = Dt + ε := by field_simp
      linarith
    have h2 : ε / Dt - ε ^ 2 / Dt ^ 2 ≤ ε / (Dt + ε) := by
      rw [show ε / Dt - ε ^ 2 / Dt ^ 2 = ε * (Dt - ε) / Dt ^ 2 by field_simp]
      rw [div_le_div_iff₀ (sq_pos_of_pos hDt_pos) hDtε]
      nlinarith only [sq_nonneg ε, hε0]
    exact h2.trans h1
  let Dt1 : ℝ := Real.exp (-((k - 1 : ℕ) : ℝ) * ε) * Dt
  let Bad : ↥W ⊕ ↥T → Finset (↥H → Fin Q) :=
    Sum.elim (fun v => degBad H Q Dt1 η v.1) (fun U => targetBad W H k Q D ε η U.1)
  let Dep : ↥W ⊕ ↥T → Finset ↥H :=
    Sum.elim (fun v => liftH H (depV H v.1)) (fun U => liftH H (depU H W U.1))
  let p_bad : ℝ := 7 * Real.exp (-(η ^ 2 / (32 * (k : ℝ) ^ 3 * ε)) * Dt)
  have hdeg_all : ∀ v : ↥W,
      DependsOn (Dep (Sum.inl v)) (Bad (Sum.inl v)) ∧
      ((Bad (Sum.inl v)).card : ℝ) ≤ p_bad * (Fintype.card (↥H → Fin Q) : ℝ) := by
    intro v
    have h := deg_bad_bound W H k Q Dt ε δ η hk hQ hH_sub hH_unif hH_lin hε0 hε_small
      hδ0 hδ_small hη0 hη_small hDt_pos hDt_err hp_hi hp_lo hdeg_lo hdeg_hi v.1 v.2
    refine ⟨h.1, h.2.1.trans ?_⟩
    have hexp_nn : 0 ≤ Real.exp (-(η ^ 2 / (32 * (k : ℝ) ^ 3 * ε)) * Dt) := (Real.exp_pos _).le
    have hcard_nn : (0 : ℝ) ≤ (Fintype.card (↥H → Fin Q) : ℝ) := Nat.cast_nonneg _
    dsimp [p_bad]; nlinarith
  have hU_leD : ∀ U ∈ T, ((U ∩ W).card : ℝ) ≤ (D : ℝ) := fun U hU =>
    (hU_hi U hU).trans (by nlinarith [Nat.cast_nonneg (α := ℝ) D])
  have htgt_all : ∀ U : ↥T,
      DependsOn (Dep (Sum.inr U)) (Bad (Sum.inr U)) ∧
      ((Bad (Sum.inr U)).card : ℝ) ≤ p_bad * (Fintype.card (↥H → Fin Q) : ℝ) := by
    intro U
    have h := target_bad_bound W H k Q D Dt ε δ η ut hk hQ hD hH_sub hH_unif hε0 hε_small
      hδ0 hδ_small hη0 hη_small hut0 hut1 hDt_pos hDt_le hDt_err hp_hi hp_lo hdeg_lo hdeg_hi
      U.1 (hU_hi U.1 U.2)
    exact ⟨h.1, h.2.1⟩
  have hlll := lll_of_dependsOn Bad Dep p_bad (20 * k ^ 4 * D ^ 4)
    (by dsimp [p_bad]; positivity)
    (by dsimp [p_bad]; linarith)
    (fun i => by rcases i with v | U; exact (hdeg_all v).1; exact (htgt_all U).1)
    (fun i => by rcases i with v | U; exact (hdeg_all v).2; exact (htgt_all U).2)
    (dep_deg_bound W H T k D Dt δ hk hD hH_sub hH_unif hT_deg hδ0 hδ_small hDt_pos hDt_le
      hdeg_hi hU_leD)
  obtain ⟨ω, hω⟩ := hlll
  refine ⟨biteMatch ω, W \ (selSet ω).biUnion id,
    H.filter (fun E => E ⊆ W \ (selSet ω).biUnion id), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (Finset.filter_subset _ _).trans (selSet_subset ω)
  · intro E hE F hF hne
    exact (Finset.mem_filter.mp hE).2 F (Finset.mem_filter.mp hF).1 hne.symm
  · exact Finset.sdiff_subset
  · intro w hw
    rcases Finset.mem_biUnion.mp hw with ⟨E, hEM, hwE⟩
    have hES : E ∈ selSet ω := (Finset.mem_filter.mp hEM).1
    exact Finset.mem_sdiff.mpr ⟨hH_sub E (selSet_subset ω hES) hwE,
      fun hw' => (Finset.mem_sdiff.mp hw').2 (Finset.mem_biUnion.mpr ⟨E, hES, hwE⟩)⟩
  · exact Finset.filter_subset _ _
  · intro E hE; exact (Finset.mem_filter.mp hE).2
  · intro v hv'
    have hvW : v ∈ W := (Finset.mem_sdiff.mp hv').1
    have h := deg_bad_bound W H k Q Dt ε δ η hk hQ hH_sub hH_unif hH_lin hε0 hε_small
      hδ0 hδ_small hη0 hη_small hDt_pos hDt_err hp_hi hp_lo hdeg_lo hdeg_hi v hvW
    exact h.2.2 ω (hω (Sum.inl ⟨v, hvW⟩)) hv'
  · intro U hU
    have h := target_bad_bound W H k Q D Dt ε δ η ut hk hQ hD hH_sub hH_unif hε0 hε_small
      hδ0 hδ_small hη0 hη_small hut0 hut1 hDt_pos hDt_le hDt_err hp_hi hp_lo hdeg_lo hdeg_hi
      U (hU_hi U hU)
    exact (h.2.2 ω (hω (Sum.inr ⟨U, hU⟩))).1
  · intro U hU
    have h := target_bad_bound W H k Q D Dt ε δ η ut hk hQ hD hH_sub hH_unif hε0 hε_small
      hδ0 hδ_small hη0 hη_small hut0 hut1 hDt_pos hDt_le hDt_err hp_hi hp_lo hdeg_lo hdeg_hi
      U (hU_hi U hU)
    exact (h.2.2 ω (hω (Sum.inr ⟨U, hU⟩))).2

end NibbleRound

section MatchingTheorem

noncomputable def deltaSeq (k : ℕ) (ε η : ℝ) : ℕ → ℝ
  | 0 => 0
  | t + 1 => deltaSeq k ε η t * (1 + 3 * (k : ℝ) * ε) + 2 * η

noncomputable def uSeq (ε η : ℝ) : ℕ → ℝ
  | 0 => 1
  | t + 1 => uSeq ε η t * Real.exp (-(3 / 4 : ℝ) * ε) + η

lemma deltaSeq_bounds (k : ℕ) (ε η : ℝ) (hε0 : 0 ≤ ε) (hη0 : 0 ≤ η) :
    ∀ t : ℕ, 0 ≤ deltaSeq k ε η t ∧
      deltaSeq k ε η t ≤ 2 * η * (t : ℝ) * (1 + 3 * (k : ℝ) * ε) ^ t
  | 0 => by simp [deltaSeq]
  | t + 1 => by
    obtain ⟨h0, hle⟩ := deltaSeq_bounds k ε η hε0 hη0 t
    have hfac1 : (1 : ℝ) ≤ 1 + 3 * (k : ℝ) * ε := by
      have : (0 : ℝ) ≤ 3 * (k : ℝ) * ε := by positivity
      linarith
    have hpow1 : (1 : ℝ) ≤ (1 + 3 * (k : ℝ) * ε) ^ (t + 1) := one_le_pow₀ hfac1
    refine ⟨by simp only [deltaSeq]; positivity, ?_⟩
    simp only [deltaSeq, Nat.cast_add, Nat.cast_one]
    calc deltaSeq k ε η t * (1 + 3 * (k : ℝ) * ε) + 2 * η
        ≤ (2 * η * (t : ℝ) * (1 + 3 * (k : ℝ) * ε) ^ t) * (1 + 3 * (k : ℝ) * ε) +
            2 * η * (1 + 3 * (k : ℝ) * ε) ^ (t + 1) := by
          refine add_le_add (mul_le_mul_of_nonneg_right hle (by linarith)) ?_
          calc 2 * η = 2 * η * 1 := (mul_one _).symm
            _ ≤ 2 * η * (1 + 3 * (k : ℝ) * ε) ^ (t + 1) :=
                mul_le_mul_of_nonneg_left hpow1 (by positivity)
      _ = 2 * η * ((t : ℝ) + 1) * (1 + 3 * (k : ℝ) * ε) ^ (t + 1) := by
          rw [pow_succ]; ring

lemma uSeq_bounds (ε η : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 16) (hη0 : 0 ≤ η) (hη_sq : η ≤ ε ^ 2) :
    ∀ t : ℕ, 0 ≤ uSeq ε η t ∧ uSeq ε η t ≤ 1 ∧
      uSeq ε η t ≤ Real.exp (-(3 / 4 : ℝ) * (t : ℝ) * ε) + (t : ℝ) * η
  | 0 => by simp [uSeq]
  | t + 1 => by
    obtain ⟨h0, h1, hle⟩ := uSeq_bounds ε η hε0 hε1 hη0 hη_sq t
    have hexp_le1 : Real.exp (-(3 / 4 : ℝ) * ε) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith)
    have hstep1 : Real.exp (-(3 / 4 : ℝ) * ε) + η ≤ 1 := by
      have hpos : (0 : ℝ) < 1 + (3 / 4 : ℝ) * ε := by linarith
      have hinv : Real.exp (-(3 / 4 : ℝ) * ε) ≤ (1 + (3 / 4 : ℝ) * ε)⁻¹ := by
        rw [show -(3 / 4 : ℝ) * ε = -((3 / 4 : ℝ) * ε) by ring, Real.exp_neg]
        exact inv_anti₀ hpos (by linarith [Real.add_one_le_exp ((3 / 4 : ℝ) * ε)])
      have hη_le : η ≤ (3 / 8 : ℝ) * ε := hη_sq.trans (by nlinarith only [hε0, hε1])
      have hgap : (3 / 8 : ℝ) * ε ≤ 1 - (1 + (3 / 4 : ℝ) * ε)⁻¹ := by
        rw [show 1 - (1 + (3 / 4 : ℝ) * ε)⁻¹ = (3 / 4 : ℝ) * ε / (1 + (3 / 4 : ℝ) * ε) by
          field_simp; ring]
        rw [le_div_iff₀ hpos]
        nlinarith only [hε0, hε1]
      linarith only [hinv, hη_le, hgap]
    refine ⟨by simp only [uSeq]; positivity, ?_, ?_⟩
    · simp only [uSeq]
      calc uSeq ε η t * Real.exp (-(3 / 4 : ℝ) * ε) + η
          ≤ 1 * Real.exp (-(3 / 4 : ℝ) * ε) + η :=
            add_le_add (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le) le_rfl
        _ ≤ 1 := by linarith only [hstep1]
    · simp only [uSeq, Nat.cast_add, Nat.cast_one]
      calc uSeq ε η t * Real.exp (-(3 / 4 : ℝ) * ε) + η
          ≤ (Real.exp (-(3 / 4 : ℝ) * (t : ℝ) * ε) + (t : ℝ) * η) * Real.exp (-(3 / 4 : ℝ) * ε) + η :=
            add_le_add (mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le) le_rfl
        _ = Real.exp (-(3 / 4 : ℝ) * ((t : ℝ) + 1) * ε) +
              (t : ℝ) * η * Real.exp (-(3 / 4 : ℝ) * ε) + η := by
            rw [add_mul, ← Real.exp_add]; congr 2; ring
        _ ≤ Real.exp (-(3 / 4 : ℝ) * ((t : ℝ) + 1) * ε) + (t : ℝ) * η * 1 + η := by
            have hnn : (0 : ℝ) ≤ (t : ℝ) * η := by positivity
            linarith only [mul_le_mul_of_nonneg_left hexp_le1 hnn]
        _ = Real.exp (-(3 / 4 : ℝ) * ((t : ℝ) + 1) * ε) + ((t : ℝ) + 1) * η := by ring

theorem locally_covering_matching :
    ∀ s : ℕ, 3 ≤ s → ∃ D₀ : ℕ, ∀ (α : Type) [Fintype α] [DecidableEq α] (D : ℕ), D₀ ≤ D →
      ∀ (G T : Finset (Finset α)), (∀ A ∈ G, ∀ B ∈ G, A ≠ B → (A ∩ B).card ≤ 1) →
      (∀ E ∈ G, E.card = s + 1) → (∀ x, (G.filter fun E => x ∈ E).card = D) →
      (∀ U ∈ T, U.card ≤ D) → (∀ x, (T.filter fun U => x ∈ U).card ≤ s + 1) →
      ∃ M : Finset (Finset α), M ⊆ G ∧ (∀ E ∈ M, ∀ F ∈ M, E ≠ F → Disjoint E F) ∧
        ∀ U ∈ T, (U \ M.biUnion id).card ≤ D / s := by
  intro s hs
  let k : ℕ := s + 1
  have hk : 4 ≤ k := by omega
  have hk_real : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hk2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith only [hk_real]
  have hk3 : (1 : ℝ) ≤ (k : ℝ) ^ 3 := by nlinarith only [hk_real, hk2]
  let M_param : ℕ := 400 * k ^ 4
  have hM_pos : (0 : ℝ) < (M_param : ℝ) := by dsimp [M_param]; positivity
  let ε : ℝ := 1 / (M_param : ℝ)
  have hε0 : 0 < ε := one_div_pos.mpr hM_pos
  have hε_small : 4 * (k : ℝ) * ε ≤ 1 / 4 := by
    dsimp [ε, M_param]
    rw [show 4 * (k : ℝ) * (1 / ((400 * k ^ 4 : ℕ) : ℝ)) = 4 * (k : ℝ) / ((400 * k ^ 4 : ℕ) : ℝ) by ring]
    rw [div_le_iff₀ (by positivity)]
    push_cast
    have : (1 : ℝ) ≤ (k : ℝ) ^ 3 := hk3
    nlinarith only [hk_real, this]
  have hε_le16 : ε ≤ 1 / 16 := by nlinarith only [hk_real, hε0, hε_small]
  let R : ℕ := 6 * k * M_param
  have hR_pos : (0 : ℝ) < (R : ℝ) := by dsimp [R]; positivity
  have hR_eps : (R : ℝ) * ε = 6 * (k : ℝ) := by
    simp only [R, ε, Nat.cast_mul, Nat.cast_ofNat]
    field_simp [hM_pos.ne']
  let η : ℝ := 1 / (1000 * (k : ℝ) ^ 3 * (R : ℝ) * Real.exp (24 * (k : ℝ) ^ 2))
  have hη0 : 0 < η := by dsimp [η]; positivity
  have hη_small : η ≤ ε ^ 2 := by
    simp only [η, ε, one_div, inv_pow]
    rw [inv_le_inv₀ (by positivity) (by positivity)]
    have hexp1 : (1 : ℝ) ≤ Real.exp (24 * (k : ℝ) ^ 2) := Real.one_le_exp (by positivity)
    have h1 : (M_param : ℝ) ^ 2 ≤ 1000 * (k : ℝ) ^ 3 * (R : ℝ) := by
      simp only [M_param, R, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      have h8 : (0 : ℝ) ≤ (k : ℝ) ^ 8 := by positivity
      linarith [show (400 * (k : ℝ) ^ 4) ^ 2 = 160000 * (k : ℝ) ^ 8 by ring,
                show 1000 * (k : ℝ) ^ 3 * (6 * (k : ℝ) * (400 * (k : ℝ) ^ 4)) =
                  2400000 * (k : ℝ) ^ 8 by ring]
    calc (M_param : ℝ) ^ 2 = (M_param : ℝ) ^ 2 * 1 := (mul_one _).symm
      _ ≤ (1000 * (k : ℝ) ^ 3 * (R : ℝ)) * Real.exp (24 * (k : ℝ) ^ 2) :=
          mul_le_mul h1 hexp1 zero_le_one (by positivity)
  let c_D : ℝ := (η ^ 2 / (32 * (k : ℝ) ^ 3 * ε)) * Real.exp (-(6 * (k : ℝ) ^ 2))
  have hcD_pos : 0 < c_D := by dsimp [c_D]; positivity
  let D₁ : ℕ := Nat.ceil (4 * (k : ℝ) * ε * Real.exp (6 * (k : ℝ) ^ 2) / η) + 1
  let D₂ : ℕ := Nat.ceil (120 * 28 * (20 * (k : ℝ) ^ 4 + 1) / c_D ^ 5) + 1
  refine ⟨max 1 (max D₁ D₂), ?_⟩
  intro α _ _ D hD_ge G T hG_lin hG_unif hG_reg hT_card hT_deg
  have hD1 : 1 ≤ D := (le_max_left _ _).trans hD_ge
  have hD_D1 : D₁ ≤ D := ((le_max_left _ _).trans (le_max_right _ _)).trans hD_ge
  have hD_D2 : D₂ ≤ D := ((le_max_right _ _).trans (le_max_right _ _)).trans hD_ge
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  let Dt_seq : ℕ → ℝ := fun t => Real.exp (-((k - 1 : ℕ) : ℝ) * (t : ℝ) * ε) * (D : ℝ)
  have hDt_bounds : ∀ t ≤ R,
      Real.exp (-(6 * (k : ℝ) ^ 2)) * (D : ℝ) ≤ Dt_seq t ∧ Dt_seq t ≤ (D : ℝ) := by
    intro t ht
    constructor
    · refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hD_pos.le
      have htR : (t : ℝ) ≤ (R : ℝ) := Nat.cast_le.mpr ht
      have hk1 : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
      have h1 : ((k - 1 : ℕ) : ℝ) * (t : ℝ) * ε ≤ (k : ℝ) * (R : ℝ) * ε :=
        mul_le_mul_of_nonneg_right (mul_le_mul hk1 htR (Nat.cast_nonneg _) hk_pos.le) hε0.le
      have h2 : (k : ℝ) * (R : ℝ) * ε = 6 * (k : ℝ) ^ 2 := by
        calc (k : ℝ) * (R : ℝ) * ε = (k : ℝ) * ((R : ℝ) * ε) := by ring
          _ = (k : ℝ) * (6 * (k : ℝ)) := by rw [hR_eps]
          _ = 6 * (k : ℝ) ^ 2 := by ring
      linarith only [h1, h2]
    · calc Dt_seq t ≤ 1 * (D : ℝ) :=
            mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (by
              have : (0 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) * (t : ℝ) * ε := by positivity
              linarith)) hD_pos.le
        _ = (D : ℝ) := one_mul _
  have hdelta_le : ∀ t ≤ R, deltaSeq k ε η t ≤ 1 / 40 := by
    intro t ht
    have hb := (deltaSeq_bounds k ε η hε0.le hη0.le t).2
    have hpow_le : (1 + 3 * (k : ℝ) * ε) ^ t ≤ Real.exp (24 * (k : ℝ) ^ 2) := by
      calc (1 + 3 * (k : ℝ) * ε) ^ t
          ≤ (1 + 3 * (k : ℝ) * ε) ^ R :=
            pow_le_pow_right₀ (by linarith [show (0 : ℝ) ≤ 3 * (k : ℝ) * ε by positivity]) ht
        _ ≤ (Real.exp (3 * (k : ℝ) * ε)) ^ R :=
            pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (3 * (k : ℝ) * ε)]) R
        _ = Real.exp ((R : ℝ) * (3 * (k : ℝ) * ε)) := (Real.exp_nat_mul _ R).symm
        _ = Real.exp (18 * (k : ℝ) ^ 2) := by
            congr 1
            calc (R : ℝ) * (3 * (k : ℝ) * ε) = 3 * (k : ℝ) * ((R : ℝ) * ε) := by ring
              _ = 3 * (k : ℝ) * (6 * (k : ℝ)) := by rw [hR_eps]
              _ = 18 * (k : ℝ) ^ 2 := by ring
        _ ≤ Real.exp (24 * (k : ℝ) ^ 2) := Real.exp_le_exp.mpr (by nlinarith only [hk2])
    have htR : (t : ℝ) ≤ (R : ℝ) := Nat.cast_le.mpr ht
    calc deltaSeq k ε η t
        ≤ 2 * η * (t : ℝ) * (1 + 3 * (k : ℝ) * ε) ^ t := hb
      _ ≤ 2 * η * (R : ℝ) * Real.exp (24 * (k : ℝ) ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left htR (by positivity)) hpow_le (by positivity) (by positivity)
      _ = 2 / (1000 * (k : ℝ) ^ 3) := by
          dsimp [η]; field_simp [(Real.exp_pos _).ne', hR_pos.ne', hk_pos.ne']
      _ ≤ 1 / 40 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith only [hk3]
  have hDt_err_all : ∀ t ≤ R, 4 * (k : ℝ) * ε / Dt_seq t ≤ η := by
    intro t ht
    have hDt_lo := (hDt_bounds t ht).1
    have hDt_pos : 0 < Dt_seq t := lt_of_lt_of_le (by positivity) hDt_lo
    have hD_ceil : 4 * (k : ℝ) * ε * Real.exp (6 * (k : ℝ) ^ 2) / η ≤ (D : ℝ) := by
      have h1 : (D₁ : ℝ) ≤ (D : ℝ) := Nat.cast_le.mpr hD_D1
      have h2 : 4 * (k : ℝ) * ε * Real.exp (6 * (k : ℝ) ^ 2) / η ≤ (Nat.ceil _ : ℝ) := Nat.le_ceil _
      dsimp [D₁] at h1; push_cast at h1; linarith only [h1, h2]
    rw [div_le_iff₀ hDt_pos]
    have h3 : 4 * (k : ℝ) * ε * Real.exp (6 * (k : ℝ) ^ 2) ≤ η * (D : ℝ) := by
      have := (div_le_iff₀ hη0).mp hD_ceil; linarith only [this]
    have h4 : 4 * (k : ℝ) * ε ≤ η * (Real.exp (-(6 * (k : ℝ) ^ 2)) * (D : ℝ)) := by
      have := mul_le_mul_of_nonneg_right h3 (Real.exp_pos (-(6 * (k : ℝ) ^ 2))).le
      have heq : Real.exp (6 * (k : ℝ) ^ 2) * Real.exp (-(6 * (k : ℝ) ^ 2)) = 1 := by
        rw [← Real.exp_add]; simp
      calc 4 * (k : ℝ) * ε = 4 * (k : ℝ) * ε * (Real.exp (6 * (k : ℝ) ^ 2) * Real.exp (-(6 * (k : ℝ) ^ 2))) := by
            rw [heq, mul_one]
        _ = 4 * (k : ℝ) * ε * Real.exp (6 * (k : ℝ) ^ 2) * Real.exp (-(6 * (k : ℝ) ^ 2)) := by ring
        _ ≤ η * (D : ℝ) * Real.exp (-(6 * (k : ℝ) ^ 2)) := this
        _ = η * (Real.exp (-(6 * (k : ℝ) ^ 2)) * (D : ℝ)) := by ring
    exact h4.trans (mul_le_mul_of_nonneg_left hDt_lo hη0.le)
  have hLLL_all : ∀ t ≤ R,
      28 * Real.exp (-(η ^ 2 / (32 * (k : ℝ) ^ 3 * ε)) * Dt_seq t) *
        (((20 * k ^ 4 * D ^ 4 : ℕ) : ℝ) + 1) ≤ 1 := by
    intro t ht
    have hDt_lo := (hDt_bounds t ht).1
    let x : ℝ := (η ^ 2 / (32 * (k : ℝ) ^ 3 * ε)) * Dt_seq t
    have hx_ge : c_D * (D : ℝ) ≤ x := by
      dsimp [x, c_D]
      calc (η ^ 2 / (32 * (k : ℝ) ^ 3 * ε)) * Real.exp (-(6 * (k : ℝ) ^ 2)) * (D : ℝ)
          = (η ^ 2 / (32 * (k : ℝ) ^ 3 * ε)) * (Real.exp (-(6 * (k : ℝ) ^ 2)) * (D : ℝ)) := by ring
        _ ≤ (η ^ 2 / (32 * (k : ℝ) ^ 3 * ε)) * Dt_seq t :=
            mul_le_mul_of_nonneg_left hDt_lo (by positivity)
    have hexp_inv : Real.exp (-x) ≤ 120 / (c_D ^ 5 * (D : ℝ) ^ 5) := by
      have h5 : (c_D * (D : ℝ)) ^ 5 / 120 ≤ Real.exp x :=
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hx_ge 5) (by norm_num)).trans
          (exp_ge_pow_five_div (by positivity))
      rw [Real.exp_neg]
      have hpos5 : (0 : ℝ) < (c_D * (D : ℝ)) ^ 5 / 120 := by positivity
      calc (Real.exp x)⁻¹ ≤ ((c_D * (D : ℝ)) ^ 5 / 120)⁻¹ := inv_anti₀ hpos5 h5
        _ = 120 / (c_D ^ 5 * (D : ℝ) ^ 5) := by rw [inv_div, mul_pow]
    have hpoly : (((20 * k ^ 4 * D ^ 4 : ℕ) : ℝ) + 1) ≤ (20 * (k : ℝ) ^ 4 + 1) * (D : ℝ) ^ 4 := by
      push_cast
      have h1D4 : (1 : ℝ) ≤ (D : ℝ) ^ 4 := one_le_pow₀ (by exact_mod_cast hD1)
      linarith only [h1D4]
    have hD_ceil : 120 * 28 * (20 * (k : ℝ) ^ 4 + 1) / c_D ^ 5 ≤ (D : ℝ) := by
      have h1 : (D₂ : ℝ) ≤ (D : ℝ) := Nat.cast_le.mpr hD_D2
      have h2 : 120 * 28 * (20 * (k : ℝ) ^ 4 + 1) / c_D ^ 5 ≤ (Nat.ceil _ : ℝ) := Nat.le_ceil _
      dsimp [D₂] at h1; push_cast at h1; linarith only [h1, h2]
    have hneg : -(η ^ 2 / (32 * (k : ℝ) ^ 3 * ε)) * Dt_seq t = -x := by dsimp [x]; ring
    rw [hneg]
    calc 28 * Real.exp (-x) * (((20 * k ^ 4 * D ^ 4 : ℕ) : ℝ) + 1)
        ≤ 28 * (120 / (c_D ^ 5 * (D : ℝ) ^ 5)) * ((20 * (k : ℝ) ^ 4 + 1) * (D : ℝ) ^ 4) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hexp_inv (by norm_num)) hpoly (by positivity) (by positivity)
      _ = (120 * 28 * (20 * (k : ℝ) ^ 4 + 1) / c_D ^ 5) / (D : ℝ) := by
          field_simp [hcD_pos.ne', hD_pos.ne']
      _ ≤ 1 := (div_le_one hD_pos).mpr hD_ceil
  
  have hiter : ∀ t : ℕ, t ≤ R →
      ∃ (M : Finset (Finset α)) (W : Finset α) (H : Finset (Finset α)),
        M ⊆ G ∧
        (∀ E ∈ M, ∀ F ∈ M, E ≠ F → Disjoint E F) ∧
        M.biUnion id ⊆ Finset.univ \ W ∧
        H ⊆ G ∧
        (∀ E ∈ H, E ⊆ W) ∧
        (∀ v ∈ W,
          (1 - deltaSeq k ε η t) * Dt_seq t ≤ ((H.filter (fun E => v ∈ E)).card : ℝ) ∧
          ((H.filter (fun E => v ∈ E)).card : ℝ) ≤ (1 + deltaSeq k ε η t) * Dt_seq t) ∧
        (∀ U ∈ T, ((U ∩ W).card : ℝ) ≤ uSeq ε η t * (D : ℝ)) ∧
        (∀ U ∈ T, (((U \ W) \ M.biUnion id).card : ℝ) ≤
          (t : ℝ) * (14 * (k : ℝ) ^ 2 * ε ^ 2 + 4 * (k : ℝ) ^ 2 * η) * (D : ℝ)) := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨∅, Finset.univ, G, Finset.empty_subset G, by simp, by simp, Subset.rfl,
        fun _ _ _ _ => Finset.mem_univ _, ?_, ?_, ?_⟩
      · intro v _
        simp only [deltaSeq, Dt_seq, Nat.cast_zero, mul_zero, zero_mul, Real.exp_zero, one_mul,
          sub_zero, add_zero, hG_reg v, le_refl, and_self]
      · intro U hU
        simp only [uSeq, Finset.inter_univ, one_mul]
        exact_mod_cast hT_card U hU
      · intro U _
        simp
    | succ t ih =>
      intro ht1
      have ht : t ≤ R := Nat.le_of_succ_le ht1
      obtain ⟨M_t, W_t, H_t, hM_sub, hM_disj, hM_W, hH_subG, hH_W, hdeg, hU_hi, hwaste_t⟩ := ih ht
      have hDt_lo := (hDt_bounds t ht).1
      have hDt_pos : 0 < Dt_seq t := lt_of_lt_of_le (by positivity) hDt_lo
      have hu_b := uSeq_bounds ε η hε0 hε_le16 hη0.le hη_small t
      obtain ⟨M_bite, W', H', hMb_H, hMb_disj, hW'_sub, hMb_diff, hH'_sub, hH'_W', hdeg', hU', hwaste'⟩ :=
        nibble_round W_t H_t T k D (Dt_seq t) ε (deltaSeq k ε η t) η (uSeq ε η t)
          hk hD1 hH_W
          (fun E hE => hG_unif E (hH_subG hE))
          (fun E hE F hF hne => hG_lin E (hH_subG hE) F (hH_subG hF) hne)
          hT_deg hε0 hε_small
          (deltaSeq_bounds k ε η hε0.le hη0.le t).1 (hdelta_le t ht)
          hη0 hη_small hu_b.1 hu_b.2.1 hDt_pos (hDt_bounds t ht).2 (hDt_err_all t ht)
          (fun v hv => (hdeg v hv).1) (fun v hv => (hdeg v hv).2) hU_hi (hLLL_all t ht)
      have hDt_step : Real.exp (-((k - 1 : ℕ) : ℝ) * ε) * Dt_seq t = Dt_seq (t + 1) := by
        simp only [Dt_seq, Nat.cast_add, Nat.cast_one]
        rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
      refine ⟨M_t ∪ M_bite, W', H',
        Finset.union_subset hM_sub (hMb_H.trans hH_subG), ?_, ?_,
        hH'_sub.trans hH_subG, hH'_W', ?_, ?_, ?_⟩
      · intro E hE F hF hne
        have hcross : ∀ A ∈ M_t, ∀ B ∈ M_bite, Disjoint A B := fun A hA B hB =>
          Finset.disjoint_left.mpr fun w hwA hwB =>
            (Finset.mem_sdiff.mp (hM_W (Finset.mem_biUnion.mpr ⟨A, hA, hwA⟩))).2
              (hH_W B (hMb_H hB) hwB)
        rcases Finset.mem_union.mp hE with hEt | hEb <;> rcases Finset.mem_union.mp hF with hFt | hFb
        · exact hM_disj E hEt F hFt hne
        · exact hcross E hEt F hFb
        · exact (hcross F hFt E hEb).symm
        · exact hMb_disj E hEb F hFb hne
      · intro w hw
        rw [Finset.union_biUnion] at hw
        rcases Finset.mem_union.mp hw with hwt | hwb
        · have h1 := hM_W hwt
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, fun hw' => (Finset.mem_sdiff.mp h1).2 (hW'_sub hw')⟩
        · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, (Finset.mem_sdiff.mp (hMb_diff hwb)).2⟩
      · intro v hv'
        have hv := hdeg' v hv'
        rw [hDt_step] at hv
        exact hv
      · intro U hU
        simpa only [uSeq] using hU' U hU
      · intro U hU
        have hcov : (U \ W') \ (M_t ∪ M_bite).biUnion id ⊆
            ((U \ W_t) \ M_t.biUnion id) ∪ ((U ∩ (W_t \ W')) \ M_bite.biUnion id) := by
          intro u hu
          rcases Finset.mem_sdiff.mp hu with ⟨huUW', huM⟩
          rcases Finset.mem_sdiff.mp huUW' with ⟨huU, huW'⟩
          rw [Finset.union_biUnion, Finset.mem_union, not_or] at huM
          by_cases huWt : u ∈ W_t
          · exact Finset.mem_union_right _
              (Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨huU, Finset.mem_sdiff.mpr ⟨huWt, huW'⟩⟩, huM.2⟩)
          · exact Finset.mem_union_left _
              (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨huU, huWt⟩, huM.1⟩)
        have hcard : (((U \ W') \ (M_t ∪ M_bite).biUnion id).card : ℝ) ≤
            (((U \ W_t) \ M_t.biUnion id).card : ℝ) +
            (((U ∩ (W_t \ W')) \ M_bite.biUnion id).card : ℝ) := by
          exact_mod_cast (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
        push_cast
        linarith only [hcard, hwaste_t U hU, hwaste' U hU]
  
  obtain ⟨M, W_R, _, hM_sub, hM_disj, _, _, _, _, hUR, hwaste_R⟩ := hiter R le_rfl
  refine ⟨M, hM_sub, hM_disj, fun U hU => ?_⟩
  have hcov : U \ M.biUnion id ⊆ (U ∩ W_R) ∪ ((U \ W_R) \ M.biUnion id) := by
    intro u hu
    rcases Finset.mem_sdiff.mp hu with ⟨huU, huM⟩
    by_cases huW : u ∈ W_R
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨huU, huW⟩)
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨huU, huW⟩, huM⟩)
  have hcard : ((U \ M.biUnion id).card : ℝ) ≤
      ((U ∩ W_R).card : ℝ) + (((U \ W_R) \ M.biUnion id).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
  have huR_le : uSeq ε η R ≤ 1 / (4 * (k : ℝ)) + 1 / (4 * (k : ℝ)) := by
    have h1 := (uSeq_bounds ε η hε0 hε_le16 hη0.le hη_small R).2.2
    have hexp_R : Real.exp (-(3 / 4 : ℝ) * (R : ℝ) * ε) ≤ 1 / (4 * (k : ℝ)) := by
      have harg : -(3 / 4 : ℝ) * (R : ℝ) * ε = -((9 / 2 : ℝ) * (k : ℝ)) := by
        calc -(3 / 4 : ℝ) * (R : ℝ) * ε = -(3 / 4 : ℝ) * ((R : ℝ) * ε) := by ring
          _ = -(3 / 4 : ℝ) * (6 * (k : ℝ)) := by rw [hR_eps]
          _ = -((9 / 2 : ℝ) * (k : ℝ)) := by ring
      rw [harg, Real.exp_neg, one_div]
      refine inv_anti₀ (by positivity) ?_
      linarith [Real.add_one_le_exp ((9 / 2 : ℝ) * (k : ℝ))]
    have hRη : (R : ℝ) * η ≤ 1 / (4 * (k : ℝ)) := by
      have hexp1 : (1 : ℝ) ≤ Real.exp (24 * (k : ℝ) ^ 2) := Real.one_le_exp (by positivity)
      calc (R : ℝ) * η = 1 / (1000 * (k : ℝ) ^ 3 * Real.exp (24 * (k : ℝ) ^ 2)) := by
            dsimp [η]; field_simp [hR_pos.ne', hk_pos.ne', (Real.exp_pos _).ne']
        _ ≤ 1 / (4 * (k : ℝ)) := by
            rw [one_div_le_one_div (by positivity) (by positivity)]
            have h4 : 4 * (k : ℝ) ≤ 1000 * (k : ℝ) ^ 3 := by nlinarith only [hk_real, hk2]
            calc 4 * (k : ℝ) = 4 * (k : ℝ) * 1 := (mul_one _).symm
              _ ≤ (1000 * (k : ℝ) ^ 3) * Real.exp (24 * (k : ℝ) ^ 2) :=
                  mul_le_mul h4 hexp1 zero_le_one (by positivity)
    linarith only [h1, hexp_R, hRη]
  have hwaste_coef : (R : ℝ) * (14 * (k : ℝ) ^ 2 * ε ^ 2 + 4 * (k : ℝ) ^ 2 * η) ≤
      1 / (4 * (k : ℝ)) + 1 / (4 * (k : ℝ)) := by
    have h1 : (R : ℝ) * (14 * (k : ℝ) ^ 2 * ε ^ 2) ≤ 1 / (4 * (k : ℝ)) := by
      have heq : (R : ℝ) * (14 * (k : ℝ) ^ 2 * ε ^ 2) = 84 / (400 * (k : ℝ)) := by
        calc (R : ℝ) * (14 * (k : ℝ) ^ 2 * ε ^ 2)
            = 14 * (k : ℝ) ^ 2 * ((R : ℝ) * ε) * ε := by ring
          _ = 14 * (k : ℝ) ^ 2 * (6 * (k : ℝ)) * (1 / ((400 * k ^ 4 : ℕ) : ℝ)) := by
              rw [hR_eps]
          _ = 84 / (400 * (k : ℝ)) := by push_cast; field_simp [hk_pos.ne']; ring
      rw [heq, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [hk_pos]
    have h2 : (R : ℝ) * (4 * (k : ℝ) ^ 2 * η) ≤ 1 / (4 * (k : ℝ)) := by
      have hexp1 : (1 : ℝ) ≤ Real.exp (24 * (k : ℝ) ^ 2) := Real.one_le_exp (by positivity)
      calc (R : ℝ) * (4 * (k : ℝ) ^ 2 * η)
          = 4 / (1000 * (k : ℝ) * Real.exp (24 * (k : ℝ) ^ 2)) := by
            dsimp [η]; field_simp [hR_pos.ne', hk_pos.ne', (Real.exp_pos _).ne']
        _ ≤ 1 / (4 * (k : ℝ)) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            have h16 : 16 * (k : ℝ) ≤ 1000 * (k : ℝ) := by linarith only [hk_pos]
            calc 4 * (4 * (k : ℝ)) = 16 * (k : ℝ) * 1 := by ring
              _ ≤ (1000 * (k : ℝ)) * Real.exp (24 * (k : ℝ) ^ 2) :=
                  mul_le_mul h16 hexp1 zero_le_one (by positivity)
              _ = 1 * (1000 * (k : ℝ) * Real.exp (24 * (k : ℝ) ^ 2)) := by ring
    linarith only [h1, h2]
  have hreal_le : ((U \ M.biUnion id).card : ℝ) * (k : ℝ) ≤ (D : ℝ) := by
    have hsum_le : ((U \ M.biUnion id).card : ℝ) ≤ (1 / (k : ℝ)) * (D : ℝ) := by
      have htot : uSeq ε η R + (R : ℝ) * (14 * (k : ℝ) ^ 2 * ε ^ 2 + 4 * (k : ℝ) ^ 2 * η) ≤
          1 / (k : ℝ) := by
        have hsum4 : 1 / (4 * (k : ℝ)) + 1 / (4 * (k : ℝ)) +
            (1 / (4 * (k : ℝ)) + 1 / (4 * (k : ℝ))) = 1 / (k : ℝ) := by field_simp; ring
        linarith only [huR_le, hwaste_coef, hsum4]
      calc ((U \ M.biUnion id).card : ℝ)
          ≤ uSeq ε η R * (D : ℝ) +
              (R : ℝ) * (14 * (k : ℝ) ^ 2 * ε ^ 2 + 4 * (k : ℝ) ^ 2 * η) * (D : ℝ) :=
            by linarith only [hcard, hUR U hU, hwaste_R U hU]
        _ = (uSeq ε η R + (R : ℝ) * (14 * (k : ℝ) ^ 2 * ε ^ 2 + 4 * (k : ℝ) ^ 2 * η)) * (D : ℝ) := by
            ring
        _ ≤ (1 / (k : ℝ)) * (D : ℝ) := mul_le_mul_of_nonneg_right htot hD_pos.le
    calc ((U \ M.biUnion id).card : ℝ) * (k : ℝ)
        ≤ ((1 / (k : ℝ)) * (D : ℝ)) * (k : ℝ) := mul_le_mul_of_nonneg_right hsum_le hk_pos.le
      _ = (D : ℝ) := by field_simp [hk_pos.ne']
  have hnat_k : (U \ M.biUnion id).card * k ≤ D := by exact_mod_cast hreal_le
  have hnat_s : (U \ M.biUnion id).card * s ≤ D :=
    (Nat.mul_le_mul_left _ (Nat.le_succ s)).trans hnat_k
  exact (Nat.le_div_iff_mul_le (by omega : 0 < s)).mpr hnat_s

end MatchingTheorem

section Reduction

theorem greedy_color {α : Type*} [DecidableEq α] (R : α → α → Prop) [DecidableRel R]
    (hsymm : ∀ a b, R a b → R b a) (m k : ℕ) (hk : k < m) :
    ∀ H : Finset α, (∀ A ∈ H, (H.filter (fun B => B ≠ A ∧ R A B)).card ≤ k) →
    ∃ c : α → Fin m, ∀ A ∈ H, ∀ B ∈ H, A ≠ B → R A B → c A ≠ c B := by
  intro H
  induction H using Finset.induction_on with
  | empty =>
    intro _
    exact ⟨fun _ => ⟨0, by omega⟩, by simp⟩
  | insert a s ha ih =>
    intro hdeg
    obtain ⟨c, hc⟩ := ih (fun A hA => by
      refine le_trans (Finset.card_le_card ?_) (hdeg A (Finset.mem_insert_of_mem hA))
      intro x hx
      simp only [Finset.mem_filter] at hx ⊢
      exact ⟨Finset.mem_insert_of_mem hx.1, hx.2⟩)
    let N := (s.filter (fun B => R a B)).image c
    have hN : N.card < m := by
      have h1 : N.card ≤ (s.filter (fun B => R a B)).card := Finset.card_image_le
      have h2 : (s.filter (fun B => R a B)).card ≤ k := by
        refine le_trans (Finset.card_le_card ?_) (hdeg a (Finset.mem_insert_self a s))
        intro x hx
        simp only [Finset.mem_filter] at hx ⊢
        exact ⟨Finset.mem_insert_of_mem hx.1, fun h => ha (h ▸ hx.1), hx.2⟩
      omega
    have hex : ∃ x : Fin m, x ∉ N := by
      by_contra hcon
      push Not at hcon
      have hsub : (Finset.univ : Finset (Fin m)) ⊆ N := fun x _ => hcon x
      have hcard := Finset.card_le_card hsub
      simp at hcard
      omega
    obtain ⟨x, hx⟩ := hex
    refine ⟨Function.update c a x, ?_⟩
    intro A hA B hB hAB hR
    have hne : ∀ y ∈ s, y ≠ a := fun y hy h => ha (h ▸ hy)
    rcases Finset.mem_insert.1 hA with hAa | hA'
    · subst hAa
      rcases Finset.mem_insert.1 hB with hBa | hB'
      · exact absurd hBa.symm hAB
      · rw [Function.update_self, Function.update_of_ne (hne B hB')]
        intro h
        exact hx (Finset.mem_image.2 ⟨B, Finset.mem_filter.2 ⟨hB', hR⟩, h.symm⟩)
    · rcases Finset.mem_insert.1 hB with hBa | hB'
      · subst hBa
        rw [Function.update_self, Function.update_of_ne (hne A hA')]
        intro h
        exact hx (Finset.mem_image.2 ⟨A, Finset.mem_filter.2 ⟨hA', hsymm _ _ hR⟩, h⟩)
      · rw [Function.update_of_ne (hne A hA'), Function.update_of_ne (hne B hB')]
        exact hc A hA' B hB' hAB hR

theorem nbr_card_le {n D : ℕ} (H : Finset (Finset (Fin n)))
    (hdeg : ∀ i, (H.filter (fun A => i ∈ A)).card ≤ D) (A : Finset (Fin n)) (hA : A ∈ H) :
    (H.filter (fun B => B ≠ A ∧ (A ∩ B).Nonempty)).card ≤ A.card * (D - 1) := by
  have hsub : H.filter (fun B => B ≠ A ∧ (A ∩ B).Nonempty) ⊆
      A.biUnion (fun i => (H.filter (fun B => i ∈ B)).erase A) := by
    intro B hB
    simp only [Finset.mem_filter] at hB
    obtain ⟨hBH, hBA, ⟨i, hi⟩⟩ := hB
    rw [Finset.mem_inter] at hi
    exact Finset.mem_biUnion.2 ⟨i, hi.1, Finset.mem_erase.2 ⟨hBA, Finset.mem_filter.2 ⟨hBH, hi.2⟩⟩⟩
  refine le_trans (Finset.card_le_card hsub) (le_trans Finset.card_biUnion_le ?_)
  have h1 : ∀ i ∈ A, ((H.filter (fun B => i ∈ B)).erase A).card ≤ D - 1 := by
    intro i hi
    rw [Finset.card_erase_of_mem (Finset.mem_filter.2 ⟨hA, hi⟩)]
    have := hdeg i
    omega
  simpa using Finset.sum_le_sum h1

theorem color_small_rank {n D r : ℕ} (H : Finset (Finset (Fin n)))
    (hrank : ∀ A ∈ H, 2 ≤ A.card ∧ A.card ≤ r)
    (hdeg : ∀ i, (H.filter (fun A => i ∈ A)).card ≤ D) (m : ℕ) (hm : r * (D - 1) < m) :
    ∃ c : Finset (Fin n) → Fin m,
      ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).Nonempty → c A ≠ c B := by
  refine greedy_color (fun A B : Finset (Fin n) => (A ∩ B).Nonempty)
    (fun _ _ h => by rwa [Finset.inter_comm]) m (r * (D - 1)) hm H ?_
  intro A hA
  exact le_trans (nbr_card_le H hdeg A hA) (Nat.mul_le_mul_right _ (hrank A hA).2)

def copyEdge {α : Type*} {r : ℕ} (i : Fin r) (A : Finset α) : Finset (Fin r × α) :=
  A.map ⟨Prod.mk i, fun _ _ h => congrArg Prod.snd h⟩

def fillEdge {α : Type*} (r : ℕ) (x : α) : Finset (Fin r × α) :=
  (Finset.univ : Finset (Fin r)).map ⟨fun i => (i, x), fun _ _ h => congrArg Prod.fst h⟩

lemma mem_copyEdge {α : Type*} {r : ℕ} {i j : Fin r} {A : Finset α} {x : α} :
    (j, x) ∈ copyEdge i A ↔ i = j ∧ x ∈ A := by
  rw [copyEdge, Finset.mem_map]
  change (∃ a ∈ A, (i, a) = (j, x)) ↔ _
  simp [and_left_comm]

lemma mem_fillEdge {α : Type*} {r : ℕ} {i : Fin r} {x y : α} :
    (i, y) ∈ fillEdge r x ↔ x = y := by
  rw [fillEdge, Finset.mem_map]
  change (∃ a ∈ (Finset.univ : Finset (Fin r)), (a, x) = (i, y)) ↔ _
  simp

lemma card_copyEdge {α : Type*} {r : ℕ} (i : Fin r) (A : Finset α) :
    (copyEdge i A).card = A.card := Finset.card_map _

lemma card_fillEdge {α : Type*} (r : ℕ) (x : α) :
    (fillEdge r x).card = r := by simp [fillEdge]

lemma copyEdge_injective {α : Type*} {r : ℕ} (i : Fin r) :
    Function.Injective (copyEdge (α := α) i) := fun _ _ h => Finset.map_injective _ h

def layers {α : Type*} [DecidableEq α] (r : ℕ) (H : Finset (Finset α)) :
    Finset (Finset (Fin r × α)) :=
  (Finset.univ : Finset (Fin r)).biUnion fun i => H.image (copyEdge i)

def fills {α : Type*} [Fintype α] [DecidableEq α] (r D : ℕ) (H : Finset (Finset α)) :
    Finset (Finset (Fin r × α)) :=
  (Finset.univ.filter fun x : α => (H.filter fun A => x ∈ A).card < D).image (fillEdge r)

lemma mem_layers {α : Type*} [DecidableEq α] {r : ℕ} {H : Finset (Finset α)}
    {A : Finset (Fin r × α)} :
    A ∈ layers r H ↔ ∃ i B, B ∈ H ∧ copyEdge i B = A := by
  simp [layers]

lemma mem_fills {α : Type*} [Fintype α] [DecidableEq α] {r D : ℕ} {H : Finset (Finset α)}
    {A : Finset (Fin r × α)} :
    A ∈ fills r D H ↔ ∃ x, (H.filter fun A => x ∈ A).card < D ∧ fillEdge r x = A := by
  simp [fills]

lemma disjoint_layers_fills {α : Type*} [Fintype α] [DecidableEq α] {r : ℕ} (hr : 2 ≤ r)
    (D : ℕ) (H : Finset (Finset α)) : Disjoint (layers r H) (fills r D H) := by
  rw [Finset.disjoint_left]
  intro A hA hA'
  obtain ⟨i, B, _, rfl⟩ := mem_layers.mp hA
  obtain ⟨x, _, hEq⟩ := mem_fills.mp hA'
  let z : Fin r := ⟨0, by omega⟩
  let o : Fin r := ⟨1, by omega⟩
  have hz : (z, x) ∈ copyEdge i B := hEq ▸ mem_fillEdge.mpr rfl
  have ho : (o, x) ∈ copyEdge i B := hEq ▸ mem_fillEdge.mpr rfl
  have he := congrArg Fin.val ((mem_copyEdge.mp hz).1.symm.trans (mem_copyEdge.mp ho).1)
  simp [z, o] at he

lemma linear_layers_fills {α : Type*} [Fintype α] [DecidableEq α] {r D : ℕ}
    {H : Finset (Finset α)} (hH : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1) :
    ∀ A ∈ layers r H ∪ fills r D H, ∀ B ∈ layers r H ∪ fills r D H, A ≠ B → (A ∩ B).card ≤ 1 := by
  have cross : ∀ (i : Fin r) (A : Finset α) (x : α), (copyEdge i A ∩ fillEdge r x).card ≤ 1 := by
    intro i A x
    apply Finset.card_le_one.mpr
    rintro ⟨j, y⟩ hp ⟨k, z⟩ hq
    simp only [Finset.mem_inter, mem_copyEdge, mem_fillEdge] at hp hq
    exact Prod.ext (hp.1.1.symm.trans hq.1.1) (hp.2.symm.trans hq.2)
  intro A hA B hB hne
  rcases Finset.mem_union.mp hA with hA | hA <;> rcases Finset.mem_union.mp hB with hB | hB
  · obtain ⟨i, A, hA0, rfl⟩ := mem_layers.mp hA
    obtain ⟨j, B, hB0, rfl⟩ := mem_layers.mp hB
    apply Finset.card_le_one.mpr
    rintro ⟨k, x⟩ hp ⟨l, y⟩ hq
    simp only [Finset.mem_inter, mem_copyEdge] at hp hq
    have hij : i = j := hp.1.1.trans hp.2.1.symm
    subst j
    have hAB : A ≠ B := fun he => hne (congrArg (copyEdge i) he)
    exact Prod.ext (hp.1.1.symm.trans hq.1.1)
      (Finset.card_le_one.mp (hH A hA0 B hB0 hAB) x
        (Finset.mem_inter.mpr ⟨hp.1.2, hp.2.2⟩) y
        (Finset.mem_inter.mpr ⟨hq.1.2, hq.2.2⟩))
  · obtain ⟨i, A, _, rfl⟩ := mem_layers.mp hA
    obtain ⟨x, _, rfl⟩ := mem_fills.mp hB
    exact cross i A x
  · obtain ⟨x, _, rfl⟩ := mem_fills.mp hA
    obtain ⟨i, B, _, rfl⟩ := mem_layers.mp hB
    rw [Finset.inter_comm]
    exact cross i B x
  · obtain ⟨x, _, rfl⟩ := mem_fills.mp hA
    obtain ⟨y, _, rfl⟩ := mem_fills.mp hB
    apply Finset.card_le_one.mpr
    rintro ⟨i, z⟩ hp _ _
    simp only [Finset.mem_inter, mem_fillEdge] at hp
    exact False.elim (hne (congrArg (fillEdge r) (hp.1.trans hp.2.symm)))

lemma deg_layers {α : Type*} [DecidableEq α] {r : ℕ} (H : Finset (Finset α)) (i : Fin r) (x : α) :
    ((layers r H).filter fun A => (i, x) ∈ A).card = (H.filter fun A => x ∈ A).card := by
  have heq : (layers r H).filter (fun A => (i, x) ∈ A) =
      (H.filter fun A => x ∈ A).image (copyEdge i) := by
    ext A
    simp only [Finset.mem_filter, mem_layers, Finset.mem_image]
    constructor
    · rintro ⟨⟨j, B, hB, rfl⟩, hmem⟩
      obtain ⟨rfl, hx⟩ := mem_copyEdge.mp hmem
      exact ⟨B, ⟨hB, hx⟩, rfl⟩
    · rintro ⟨B, ⟨hB, hx⟩, rfl⟩
      exact ⟨⟨i, B, hB, rfl⟩, mem_copyEdge.mpr ⟨rfl, hx⟩⟩
  rw [heq, Finset.card_image_of_injective _ (copyEdge_injective i)]

lemma deg_fills {α : Type*} [Fintype α] [DecidableEq α] {r D : ℕ} (H : Finset (Finset α))
    (i : Fin r) (x : α) :
    ((fills r D H).filter fun A => (i, x) ∈ A).card =
      if (H.filter fun A => x ∈ A).card < D then 1 else 0 := by
  have hm : ∀ A : Finset (Fin r × α),
      A ∈ (fills r D H).filter (fun A => (i, x) ∈ A) ↔
        (H.filter fun A => x ∈ A).card < D ∧ A = fillEdge r x := by
    intro A
    simp only [Finset.mem_filter, mem_fills]
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, him⟩
      simpa only [mem_fillEdge.mp him, and_true] using hy
    · rintro ⟨hx, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, mem_fillEdge.mpr rfl⟩
  split_ifs with hx
  · have heq : (fills r D H).filter (fun A => (i, x) ∈ A) = {fillEdge r x} := by
      ext A; simp [hm, hx]
    simp [heq]
  · have heq : (fills r D H).filter (fun A => (i, x) ∈ A) = ∅ := by
      ext A; simp [hm, hx]
    simp [heq]

lemma deg_regular_step {α : Type*} [Fintype α] [DecidableEq α] {r : ℕ} (hr : 2 ≤ r)
    (D : ℕ) (H : Finset (Finset α)) (i : Fin r) (x : α) :
    ((layers r H ∪ fills r D H).filter fun A => (i, x) ∈ A).card =
      (H.filter fun A => x ∈ A).card + if (H.filter fun A => x ∈ A).card < D then 1 else 0 := by
  have hd := disjoint_layers_fills hr D H
  rw [Finset.filter_union, Finset.card_union_of_disjoint]
  · exact congrArg₂ (· + ·) (deg_layers H i x) (deg_fills H i x)
  · exact hd.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)

lemma uniform_layers_fills {α : Type*} [Fintype α] [DecidableEq α] {r D : ℕ}
    {H : Finset (Finset α)} (hH : ∀ A ∈ H, A.card = r) :
    ∀ A ∈ layers r H ∪ fills r D H, A.card = r := by
  intro A hA
  rcases Finset.mem_union.mp hA with hA | hA
  · obtain ⟨i, B, hB, rfl⟩ := mem_layers.mp hA
    rw [card_copyEdge]; exact hH B hB
  · obtain ⟨x, _, rfl⟩ := mem_fills.mp hA
    exact card_fillEdge r x

lemma linear_mapFamily {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α ↪ β) {H : Finset (Finset α)} (hH : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1) :
    ∀ A ∈ H.image (Finset.map f), ∀ B ∈ H.image (Finset.map f), A ≠ B → (A ∩ B).card ≤ 1 := by
  intro A hA B hB hAB
  obtain ⟨A₀, hA₀, rfl⟩ := Finset.mem_image.mp hA
  obtain ⟨B₀, hB₀, rfl⟩ := Finset.mem_image.mp hB
  rw [← Finset.map_inter, Finset.card_map]
  exact hH A₀ hA₀ B₀ hB₀ (fun he => hAB (congrArg (Finset.map f) he))

lemma deg_mapFamily {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α ↪ β) (H : Finset (Finset α)) (x : α) :
    ((H.image (Finset.map f)).filter fun A => f x ∈ A).card = (H.filter fun A => x ∈ A).card := by
  rw [Finset.filter_image, Finset.card_image_of_injective _ (Finset.map_injective f)]
  simp [Finset.mem_map']

theorem regularize (r D k : ℕ) (hr : 2 ≤ r) :
    ∀ {α : Type} [Fintype α] [DecidableEq α] (H : Finset (Finset α)),
    (∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1) → (∀ A ∈ H, A.card = r) →
    (∀ x, (H.filter fun A => x ∈ A).card ≤ D ∧ D ≤ (H.filter fun A => x ∈ A).card + k) →
    ∃ (N : ℕ) (f : α ↪ Fin N) (K : Finset (Finset (Fin N))),
      (∀ A ∈ H, A.map f ∈ K) ∧ (∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1) ∧
      (∀ A ∈ K, A.card = r) ∧ (∀ x, (K.filter fun A => x ∈ A).card = D) := by
  induction k with
  | zero =>
    intro α _ _ H hlin hu hd
    let e := Fintype.equivFin α
    let K := H.image (Finset.map e.toEmbedding)
    refine ⟨Fintype.card α, e.toEmbedding, K, ?_, linear_mapFamily _ hlin, ?_, ?_⟩
    · intro A hA; exact Finset.mem_image_of_mem _ hA
    · intro A hA
      obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hA
      simpa using hu B hB
    · intro x
      obtain ⟨x, rfl⟩ := e.surjective x
      change (K.filter fun A => e.toEmbedding x ∈ A).card = D
      rw [deg_mapFamily]
      have := hd x; omega
  | succ k ih =>
    intro α _ _ H hlin hu hd
    let L := layers r H ∪ fills r D H
    have hd' : ∀ v, (L.filter fun A => v ∈ A).card ≤ D ∧ D ≤ (L.filter fun A => v ∈ A).card + k := by
      rintro ⟨i, x⟩
      rw [deg_regular_step hr]
      have := hd x
      split_ifs <;> omega
    obtain ⟨N, f, K, hf, hlin', hu', hd''⟩ :=
      ih L (linear_layers_fills hlin) (uniform_layers_fills hu) hd'
    let i : Fin r := ⟨0, by omega⟩
    let g : α ↪ Fin r × α := ⟨Prod.mk i, fun _ _ h => congrArg Prod.snd h⟩
    refine ⟨N, g.trans f, K, ?_, hlin', hu', hd''⟩
    intro A hA
    rw [← Finset.map_map]
    apply hf
    exact Finset.mem_union_left _ (mem_layers.mpr ⟨i, A, hA, rfl⟩)

def padEdge {α : Type*} [DecidableEq α] (r : ℕ) (A : Finset α) :
    Finset (α ⊕ (Finset α × Fin r)) :=
  A.map Function.Embedding.inl ∪
    (Finset.univ : Finset (Fin (r - A.card))).map
      ⟨fun i => Sum.inr (A, Fin.castLE (Nat.sub_le r A.card) i),
       fun _ _ h => Fin.ext (congrArg (fun p : Finset α × Fin r => p.2.val) (Sum.inr.inj h))⟩

lemma inl_mem_padEdge {α : Type*} [DecidableEq α] {r : ℕ} {A : Finset α} {x : α} :
    Sum.inl x ∈ padEdge r A ↔ x ∈ A := by
  simp [padEdge]

lemma eq_of_inr_mem_padEdge {α : Type*} [DecidableEq α] {r : ℕ} {A B : Finset α} {j : Fin r}
    (h : Sum.inr (B, j) ∈ padEdge r A) : A = B := by
  rcases Finset.mem_union.mp h with h | h
  · obtain ⟨a, _, ha⟩ := Finset.mem_map.mp h
    exact (Sum.inl_ne_inr ha).elim
  · obtain ⟨i, _, hi⟩ := Finset.mem_map.mp h
    exact congrArg Prod.fst (Sum.inr.inj hi)

lemma card_padEdge {α : Type*} [DecidableEq α] {r : ℕ} {A : Finset α} (hA : A.card ≤ r) :
    (padEdge r A).card = r := by
  have hd : Disjoint (A.map (Function.Embedding.inl (β := Finset α × Fin r)))
      ((Finset.univ : Finset (Fin (r - A.card))).map
        ⟨fun i => Sum.inr (A, Fin.castLE (Nat.sub_le r A.card) i),
         fun _ _ h => Fin.ext (congrArg (fun p : Finset α × Fin r => p.2.val) (Sum.inr.inj h))⟩) := by
    rw [Finset.disjoint_left]
    rintro (x | ⟨B, j⟩) hx hy
    · obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hy; exact Sum.inr_ne_inl hi
    · obtain ⟨a, _, ha⟩ := Finset.mem_map.mp hx; exact Sum.inl_ne_inr ha
  rw [padEdge, Finset.card_union_of_disjoint hd]
  simp [Nat.add_sub_of_le hA]

lemma padEdge_injective {α : Type*} [DecidableEq α] (r : ℕ) :
    Function.Injective (padEdge (α := α) r) := by
  intro A B h
  ext x
  have hm : Sum.inl x ∈ padEdge r A ↔ Sum.inl x ∈ padEdge r B := by rw [h]
  simpa only [inl_mem_padEdge] using hm

lemma linear_padded {α : Type*} [DecidableEq α] {r : ℕ} {H : Finset (Finset α)}
    (hH : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1) :
    ∀ A ∈ H.image (padEdge r), ∀ B ∈ H.image (padEdge r), A ≠ B → (A ∩ B).card ≤ 1 := by
  intro A hA B hB hne
  obtain ⟨A₀, hA₀, rfl⟩ := Finset.mem_image.mp hA
  obtain ⟨B₀, hB₀, rfl⟩ := Finset.mem_image.mp hB
  have hne₀ : A₀ ≠ B₀ := fun he => hne (congrArg (padEdge r) he)
  have hshared : ∀ {v : α ⊕ (Finset α × Fin r)}, v ∈ padEdge r A₀ ∩ padEdge r B₀ →
      ∃ x ∈ A₀ ∩ B₀, v = Sum.inl x := by
    intro v hv
    obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hv
    rcases v with x | ⟨C, j⟩
    · exact ⟨x, Finset.mem_inter.mpr ⟨inl_mem_padEdge.mp h1, inl_mem_padEdge.mp h2⟩, rfl⟩
    · exact (hne₀ ((eq_of_inr_mem_padEdge h1).trans (eq_of_inr_mem_padEdge h2).symm)).elim
  apply Finset.card_le_one.mpr
  intro v hv w hw
  obtain ⟨x, hx, rfl⟩ := hshared hv
  obtain ⟨y, hy, rfl⟩ := hshared hw
  exact congrArg Sum.inl (Finset.card_le_one.mp (hH A₀ hA₀ B₀ hB₀ hne₀) x hx y hy)

lemma deg_padded_inl {α : Type*} [DecidableEq α] (r : ℕ) (H : Finset (Finset α)) (x : α) :
    ((H.image (padEdge r)).filter fun A => Sum.inl x ∈ A).card =
      (H.filter fun A => x ∈ A).card := by
  rw [Finset.filter_image, Finset.card_image_of_injective _ (padEdge_injective r)]
  simp only [inl_mem_padEdge]

lemma deg_padded_inr_le_one {α : Type*} [DecidableEq α] {r : ℕ} (H : Finset (Finset α))
    (B : Finset α) (j : Fin r) :
    ((H.image (padEdge r)).filter fun A => Sum.inr (B, j) ∈ A).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  have heq : ∀ A ∈ (H.image (padEdge r)).filter (fun A => Sum.inr (B, j) ∈ A), A = padEdge r B := by
    intro A hA
    obtain ⟨hA, hm⟩ := Finset.mem_filter.mp hA
    obtain ⟨A₀, _, rfl⟩ := Finset.mem_image.mp hA
    rw [eq_of_inr_mem_padEdge hm]
  exact fun A hA C hC => (heq A hA).trans (heq C hC).symm

theorem color_from_uniform_regular {r D m : ℕ} (hr : 2 ≤ r) (hD : 1 ≤ D)
    (hcolor : ∀ N (K : Finset (Finset (Fin N))),
      (∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1) →
      (∀ A ∈ K, A.card = r) → (∀ x, (K.filter fun A => x ∈ A).card = D) →
      ∃ c : Finset (Fin N) → Fin m,
        ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).Nonempty → c A ≠ c B)
    {n : ℕ} (H : Finset (Finset (Fin n))) (hlin : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1)
    (hrank : ∀ A ∈ H, A.card ≤ r) (hdeg : ∀ x, (H.filter fun A => x ∈ A).card ≤ D) :
    ∃ c : Finset (Fin n) → Fin m,
      ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).Nonempty → c A ≠ c B := by
  let J := H.image (padEdge r)
  have hu : ∀ A ∈ J, A.card = r := by
    intro A hA
    obtain ⟨A₀, hA₀, rfl⟩ := Finset.mem_image.mp hA
    exact card_padEdge (hrank A₀ hA₀)
  have hd : ∀ x, (J.filter fun A => x ∈ A).card ≤ D ∧ D ≤ (J.filter fun A => x ∈ A).card + D := by
    intro x
    refine ⟨?_, by omega⟩
    rcases x with x | ⟨B, j⟩
    · rw [deg_padded_inl]; exact hdeg x
    · exact (deg_padded_inr_le_one H B j).trans hD
  obtain ⟨N, f, K, hf, hlin', hu', hd'⟩ :=
    regularize r D D hr J (linear_padded hlin) hu hd
  obtain ⟨c, hc⟩ := hcolor N K hlin' hu' hd'
  refine ⟨fun A => c ((padEdge r A).map f), ?_⟩
  intro A hA B hB hne hmeet
  apply hc _ (hf _ (Finset.mem_image_of_mem _ hA)) _ (hf _ (Finset.mem_image_of_mem _ hB))
  · exact fun he => hne (padEdge_injective r (Finset.map_injective f he))
  · obtain ⟨x, hx⟩ := hmeet
    obtain ⟨hxA, hxB⟩ := Finset.mem_inter.mp hx
    exact ⟨f (Sum.inl x), Finset.mem_inter.mpr
      ⟨Finset.mem_map_of_mem f (inl_mem_padEdge.mpr hxA),
        Finset.mem_map_of_mem f (inl_mem_padEdge.mpr hxB)⟩⟩

def assignmentEdge {α : Type*} [DecidableEq α] {H : Finset (Finset α)} {D : ℕ}
    (A : ↥H) (j : Fin D) : Finset (↥H ⊕ (α × Fin D)) :=
  insert (Sum.inl A)
    (A.1.map ⟨fun x => Sum.inr (x, j), fun _ _ h => congrArg Prod.fst (Sum.inr.inj h)⟩)

lemma inl_mem_assignmentEdge {α : Type*} [DecidableEq α] {H : Finset (Finset α)} {D : ℕ}
    {A B : ↥H} {j : Fin D} :
    Sum.inl B ∈ assignmentEdge A j ↔ B = A := by
  simp [assignmentEdge]

lemma inr_mem_assignmentEdge {α : Type*} [DecidableEq α] {H : Finset (Finset α)} {D : ℕ}
    {A : ↥H} {j k : Fin D} {x : α} :
    Sum.inr (x, k) ∈ assignmentEdge A j ↔ k = j ∧ x ∈ A.1 := by
  rw [assignmentEdge, Finset.mem_insert, Finset.mem_map]
  change Sum.inr (x, k) = Sum.inl A ∨ (∃ y ∈ A.1, Sum.inr (y, j) = Sum.inr (x, k)) ↔ _
  simp only [Sum.inr_ne_inl, false_or, Sum.inr.injEq, Prod.mk.injEq]
  constructor
  · rintro ⟨y, hy, rfl, hjk⟩; exact ⟨hjk.symm, hy⟩
  · rintro ⟨rfl, hx⟩; exact ⟨x, hx, rfl, rfl⟩

lemma card_assignmentEdge {α : Type*} [DecidableEq α] {H : Finset (Finset α)} {D : ℕ}
    (A : ↥H) (j : Fin D) : (assignmentEdge A j).card = A.1.card + 1 := by
  rw [assignmentEdge, Finset.card_insert_of_notMem, Finset.card_map]
  intro h
  obtain ⟨_, _, hx⟩ := Finset.mem_map.mp h
  exact Sum.inr_ne_inl hx

lemma assignmentEdge_injective {α : Type*} [DecidableEq α] {H : Finset (Finset α)} {D : ℕ}
    (hH : ∀ A ∈ H, A.Nonempty) :
    Function.Injective (fun p : ↥H × Fin D => assignmentEdge p.1 p.2) := by
  rintro ⟨A, j⟩ ⟨B, k⟩ h
  dsimp only at h
  have hA : Sum.inl A ∈ assignmentEdge B k := h ▸ inl_mem_assignmentEdge.mpr rfl
  have hAB := inl_mem_assignmentEdge.mp hA
  subst B
  obtain ⟨x, hx⟩ := hH A.1 A.2
  have hj : Sum.inr (x, j) ∈ assignmentEdge A k := h ▸ inr_mem_assignmentEdge.mpr ⟨rfl, hx⟩
  exact Prod.ext rfl (inr_mem_assignmentEdge.mp hj).1

def assignments {α : Type*} [DecidableEq α] (H : Finset (Finset α)) (D : ℕ) :
    Finset (Finset (↥H ⊕ (α × Fin D))) :=
  (Finset.univ : Finset (↥H × Fin D)).image (fun p => assignmentEdge p.1 p.2)

lemma mem_assignments {α : Type*} [DecidableEq α] {H : Finset (Finset α)} {D : ℕ}
    {E : Finset (↥H ⊕ (α × Fin D))} :
    E ∈ assignments H D ↔ ∃ (A : ↥H) (j : Fin D), assignmentEdge A j = E := by
  simp [assignments, Prod.exists]

lemma linear_assignments {α : Type*} [DecidableEq α] {H : Finset (Finset α)}
    (hH : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1) (D : ℕ) :
    ∀ E ∈ assignments H D, ∀ F ∈ assignments H D, E ≠ F → (E ∩ F).card ≤ 1 := by
  intro E hE F hF hne
  obtain ⟨A, j, rfl⟩ := mem_assignments.mp hE
  obtain ⟨B, k, rfl⟩ := mem_assignments.mp hF
  apply Finset.card_le_one.mpr
  rintro (C | ⟨x, l⟩) hp (C' | ⟨y, m⟩) hq
  · simp only [Finset.mem_inter, inl_mem_assignmentEdge] at hp hq
    exact congrArg Sum.inl (hp.1.trans hq.1.symm)
  · simp only [Finset.mem_inter, inl_mem_assignmentEdge] at hp
    simp only [Finset.mem_inter, inr_mem_assignmentEdge] at hq
    exact (hne (congrArg₂ assignmentEdge (hp.1.symm.trans hp.2) (hq.1.1.symm.trans hq.2.1))).elim
  · simp only [Finset.mem_inter, inr_mem_assignmentEdge] at hp
    simp only [Finset.mem_inter, inl_mem_assignmentEdge] at hq
    exact (hne (congrArg₂ assignmentEdge (hq.1.symm.trans hq.2) (hp.1.1.symm.trans hp.2.1))).elim
  · simp only [Finset.mem_inter, inr_mem_assignmentEdge] at hp hq
    have hjk : j = k := hp.1.1.symm.trans hp.2.1
    have hAB : A.1 ≠ B.1 := fun h => hne (congrArg₂ assignmentEdge (Subtype.ext h) hjk)
    have hxy := Finset.card_le_one.mp (hH A.1 A.2 B.1 B.2 hAB) x
      (Finset.mem_inter.mpr ⟨hp.1.2, hp.2.2⟩) y
      (Finset.mem_inter.mpr ⟨hq.1.2, hq.2.2⟩)
    exact congrArg Sum.inr (Prod.ext hxy (hp.1.1.trans hq.1.1.symm))

lemma deg_assignments_inl {α : Type*} [DecidableEq α] {H : Finset (Finset α)} {D : ℕ}
    (hH : ∀ A ∈ H, A.Nonempty) (A : ↥H) :
    ((assignments H D).filter fun E => Sum.inl A ∈ E).card = D := by
  have heq : (assignments H D).filter (fun E => Sum.inl A ∈ E) =
      (Finset.univ : Finset (Fin D)).image (assignmentEdge A) := by
    ext E
    simp only [Finset.mem_filter, mem_assignments, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨B, j, rfl⟩, h⟩
      obtain rfl := inl_mem_assignmentEdge.mp h
      exact ⟨j, rfl⟩
    · rintro ⟨j, rfl⟩
      exact ⟨⟨A, j, rfl⟩, inl_mem_assignmentEdge.mpr rfl⟩
  rw [heq, Finset.card_image_of_injective]
  · simp
  · intro j k h
    exact congrArg Prod.snd (assignmentEdge_injective hH (a₁ := (A, j)) (a₂ := (A, k)) h)

lemma card_incident {α : Type*} [DecidableEq α] (H : Finset (Finset α)) (x : α) :
    ((Finset.univ : Finset ↥H).filter (fun A => x ∈ A.1)).card =
      (H.filter fun A => x ∈ A).card := by
  have heq : ((Finset.univ : Finset ↥H).filter (fun A => x ∈ A.1)).image Subtype.val =
      H.filter (fun A => x ∈ A) := by
    ext A
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨B, hx, rfl⟩; exact ⟨B.2, hx⟩
    · rintro ⟨hA, hx⟩; exact ⟨⟨A, hA⟩, hx, rfl⟩
  rw [← heq, Finset.card_image_of_injective _ Subtype.val_injective]

lemma deg_assignments_inr {α : Type*} [DecidableEq α] {H : Finset (Finset α)} {D : ℕ}
    (hH : ∀ A ∈ H, A.Nonempty) (x : α) (j : Fin D) :
    ((assignments H D).filter fun E => Sum.inr (x, j) ∈ E).card =
      (H.filter fun A => x ∈ A).card := by
  have heq : (assignments H D).filter (fun E => Sum.inr (x, j) ∈ E) =
      ((Finset.univ : Finset ↥H).filter (fun A => x ∈ A.1)).image (fun A => assignmentEdge A j) := by
    ext E
    simp only [Finset.mem_filter, mem_assignments, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨A, k, rfl⟩, h⟩
      obtain ⟨rfl, hx⟩ := inr_mem_assignmentEdge.mp h
      exact ⟨A, hx, rfl⟩
    · rintro ⟨A, hx, rfl⟩
      exact ⟨⟨A, j, rfl⟩, inr_mem_assignmentEdge.mpr ⟨rfl, hx⟩⟩
  rw [heq, Finset.card_image_of_injective]
  · exact card_incident H x
  · intro A B h
    exact congrArg Prod.fst (assignmentEdge_injective hH (a₁ := (A, j)) (a₂ := (B, j)) h)

def targetSet {α : Type*} [DecidableEq α] (H : Finset (Finset α)) (D : ℕ) (x : α) :
    Finset (↥H ⊕ (α × Fin D)) :=
  ((Finset.univ : Finset ↥H).filter (fun A => x ∈ A.1)).map Function.Embedding.inl

lemma inl_mem_target {α : Type*} [DecidableEq α] {H : Finset (Finset α)} {D : ℕ}
    {A : ↥H} {x : α} :
    (Sum.inl A : ↥H ⊕ (α × Fin D)) ∈ targetSet H D x ↔ x ∈ A.1 := by
  change Function.Embedding.inl A ∈ _ ↔ _
  simp [targetSet]

lemma inr_not_mem_target {α : Type*} [DecidableEq α] {H : Finset (Finset α)} {D : ℕ}
    {x y : α} {j : Fin D} :
    Sum.inr (y, j) ∉ targetSet H D x := by
  intro h
  obtain ⟨_, _, hA⟩ := Finset.mem_map.mp h
  exact Sum.inl_ne_inr hA

lemma card_target {α : Type*} [DecidableEq α] (H : Finset (Finset α)) (D : ℕ) (x : α) :
    (targetSet H D x).card = (H.filter fun A => x ∈ A).card := by
  rw [targetSet, Finset.card_map, card_incident]

lemma deg_targets_le {α : Type*} [Fintype α] [DecidableEq α] {H : Finset (Finset α)} {D r : ℕ}
    (hr : ∀ A ∈ H, A.card ≤ r) (x : ↥H ⊕ (α × Fin D)) :
    (((Finset.univ : Finset α).image (targetSet H D)).filter fun U => x ∈ U).card ≤ r := by
  rw [Finset.filter_image]
  refine Finset.card_image_le.trans ?_
  rcases x with A | ⟨x, j⟩
  · simpa only [inl_mem_target, Finset.filter_mem_eq_inter, Finset.univ_inter] using hr A.1 A.2
  · simp [inr_not_mem_target]

lemma mem_cover_iff {α : Type*} [DecidableEq α] {H : Finset (Finset α)} {D : ℕ}
    {M : Finset (Finset (↥H ⊕ (α × Fin D)))} (hM : M ⊆ assignments H D) (a : ↥H) :
    Sum.inl a ∈ M.biUnion id ↔ ∃ j : Fin D, ∃ b : ↥H, b.1 = a.1 ∧ assignmentEdge b j ∈ M := by
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨E, hE, hm⟩
    obtain ⟨b, j, rfl⟩ := mem_assignments.mp (hM hE)
    obtain rfl := inl_mem_assignmentEdge.mp hm
    exact ⟨j, a, rfl, hE⟩
  · rintro ⟨j, b, hb, hm⟩
    exact ⟨assignmentEdge b j, hm, inl_mem_assignmentEdge.mpr (Subtype.ext hb.symm)⟩

lemma deg_unassigned {α : Type*} [DecidableEq α] {H : Finset (Finset α)} {D : ℕ}
    {M : Finset (Finset (↥H ⊕ (α × Fin D)))} (hM : M ⊆ assignments H D) (x : α) :
    ((H.filter fun A => ¬ ∃ j : Fin D, ∃ a : ↥H, a.1 = A ∧ assignmentEdge a j ∈ M).filter
      fun A => x ∈ A).card = (targetSet H D x \ M.biUnion id).card := by
  let t := (Finset.univ : Finset ↥H).filter
    (fun a => x ∈ a.1 ∧ ¬ ∃ j : Fin D, ∃ b : ↥H, b.1 = a.1 ∧ assignmentEdge b j ∈ M)
  have hleft : t.image Subtype.val =
      (H.filter fun A => ¬ ∃ j : Fin D, ∃ a : ↥H, a.1 = A ∧ assignmentEdge a j ∈ M).filter
        (fun A => x ∈ A) := by
    ext A
    simp only [t, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨a, ⟨hx, hna⟩, rfl⟩; exact ⟨⟨a.2, hna⟩, hx⟩
    · rintro ⟨⟨hA, hnA⟩, hx⟩; exact ⟨⟨A, hA⟩, ⟨hx, hnA⟩, rfl⟩
  have hright : t.map Function.Embedding.inl = targetSet H D x \ M.biUnion id := by
    ext v
    rcases v with a | ⟨y, j⟩
    · change Function.Embedding.inl a ∈ t.map Function.Embedding.inl ↔ _
      simp [t, inl_mem_target, mem_cover_iff hM]
    · simp only [Finset.mem_sdiff, inr_not_mem_target, false_and, iff_false]
      intro h
      obtain ⟨_, _, hA⟩ := Finset.mem_map.mp h
      exact Sum.inl_ne_inr hA
  rw [← hleft, ← hright, Finset.card_map, Finset.card_image_of_injective _ Subtype.val_injective]

theorem color_from_assignment_matching {n r D : ℕ} (hr : 0 < r) (hD : 0 < D)
    (H : Finset (Finset (Fin n))) (hrank : ∀ A ∈ H, 2 ≤ A.card ∧ A.card ≤ r)
    (M : Finset (Finset (↥H ⊕ (Fin n × Fin D)))) (hsub : M ⊆ assignments H D)
    (hM : ∀ E ∈ M, ∀ F ∈ M, E ≠ F → Disjoint E F)
    (hcover : ∀ x, (targetSet H D x \ M.biUnion id).card ≤ D / r) :
    ∃ c : Finset (Fin n) → Fin (2 * D),
      ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).Nonempty → c A ≠ c B := by
  let R := H.filter fun A => ¬ ∃ j : Fin D, ∃ a : ↥H, a.1 = A ∧ assignmentEdge a j ∈ M
  have hm : r * (D / r - 1) < D := by
    by_cases hq : D / r = 0
    · simp [hq, hD]
    · calc r * (D / r - 1)
          < r * (D / r) := Nat.mul_lt_mul_of_pos_left (Nat.sub_lt (Nat.pos_of_ne_zero hq) Nat.zero_lt_one) hr
        _ ≤ D := by simpa [Nat.mul_comm] using Nat.div_mul_le_self D r
  obtain ⟨d, hd⟩ := color_small_rank R
    (fun A hA => hrank A (Finset.mem_filter.mp hA).1)
    (fun x => (deg_unassigned hsub x).trans_le (hcover x)) D hm
  let c : Finset (Fin n) → Fin (D + D) := fun A =>
    if h : ∃ j : Fin D, ∃ a : ↥H, a.1 = A ∧ assignmentEdge a j ∈ M
    then Fin.castAdd D (Classical.choose h) else Fin.natAdd D (d A)
  have hcast : D + D = 2 * D := by omega
  refine ⟨fun A => Fin.cast hcast (c A), ?_⟩
  intro A hA B hB hAB hmeet heq
  have hc := Fin.cast_injective hcast heq
  by_cases hMA : ∃ j : Fin D, ∃ a : ↥H, a.1 = A ∧ assignmentEdge a j ∈ M <;>
  by_cases hMB : ∃ j : Fin D, ∃ a : ↥H, a.1 = B ∧ assignmentEdge a j ∈ M
  · simp only [c, dif_pos hMA, dif_pos hMB] at hc
    have hj : Classical.choose hMA = Classical.choose hMB := Fin.castAdd_injective D D hc
    obtain ⟨a, ha, hma⟩ := Classical.choose_spec hMA
    obtain ⟨b, hb, hmb⟩ := Classical.choose_spec hMB
    rw [← hj] at hmb
    let j := Classical.choose hMA
    have hne : assignmentEdge a j ≠ assignmentEdge b j := by
      intro h
      have hleft : Sum.inl a ∈ assignmentEdge b j := h ▸ inl_mem_assignmentEdge.mpr rfl
      exact hAB (ha.symm.trans ((congrArg Subtype.val (inl_mem_assignmentEdge.mp hleft)).trans hb))
    obtain ⟨x, hx⟩ := hmeet
    obtain ⟨hxA, hxB⟩ := Finset.mem_inter.mp hx
    exact (Finset.disjoint_left.mp (hM _ hma _ hmb hne))
      (inr_mem_assignmentEdge.mpr ⟨rfl, ha.symm ▸ hxA⟩)
      (inr_mem_assignmentEdge.mpr ⟨rfl, hb.symm ▸ hxB⟩)
  · simp only [c, dif_pos hMA, dif_neg hMB] at hc
    have he := congrArg Fin.val hc; simp at he; omega
  · simp only [c, dif_neg hMA, dif_pos hMB] at hc
    have he := congrArg Fin.val hc; simp at he; omega
  · simp only [c, dif_neg hMA, dif_neg hMB] at hc
    exact hd A (Finset.mem_filter.mpr ⟨hA, hMA⟩) B (Finset.mem_filter.mpr ⟨hB, hMB⟩)
      hAB hmeet (Fin.natAdd_injective D D hc)

theorem core_uniform_regular_of (r : ℕ) (hr : 3 ≤ r)
    (hc0 : ∃ D₀ : ℕ, ∀ (α : Type) [Fintype α] [DecidableEq α] (D : ℕ), D₀ ≤ D →
      ∀ (G T : Finset (Finset α)), (∀ A ∈ G, ∀ B ∈ G, A ≠ B → (A ∩ B).card ≤ 1) →
      (∀ E ∈ G, E.card = r + 1) → (∀ x, (G.filter fun E => x ∈ E).card = D) →
      (∀ U ∈ T, U.card ≤ D) → (∀ x, (T.filter fun U => x ∈ U).card ≤ r + 1) →
      ∃ M : Finset (Finset α), M ⊆ G ∧ (∀ E ∈ M, ∀ F ∈ M, E ≠ F → Disjoint E F) ∧
        ∀ U ∈ T, (U \ M.biUnion id).card ≤ D / r) :
    ∃ D₀ : ℕ, ∀ n D : ℕ, D₀ ≤ D → ∀ H : Finset (Finset (Fin n)),
      (∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1) → (∀ A ∈ H, A.card = r) →
      (∀ x, (H.filter fun A => x ∈ A).card = D) →
      ∃ c : Finset (Fin n) → Fin (2 * D),
        ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).Nonempty → c A ≠ c B := by
  obtain ⟨D₀, hc⟩ := hc0
  refine ⟨max 1 D₀, ?_⟩
  intro n D hD H hlin hu hd
  have hne : ∀ A ∈ H, A.Nonempty := fun A hA => by rw [← Finset.card_pos, hu A hA]; omega
  let G := assignments H D
  let T := (Finset.univ : Finset (Fin n)).image (targetSet H D)
  have hdeg : ∀ x : ↥H ⊕ (Fin n × Fin D), (G.filter fun E => x ∈ E).card = D := by
    rintro (A | ⟨x, j⟩)
    · exact deg_assignments_inl hne A
    · rw [deg_assignments_inr hne, hd]
  have huG : ∀ E ∈ G, E.card = r + 1 := fun E hE => by
    obtain ⟨A, j, rfl⟩ := mem_assignments.mp hE
    rw [card_assignmentEdge, hu A.1 A.2]
  have hTU : ∀ U ∈ T, U.card ≤ D := fun U hU => by
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hU
    rw [card_target, hd]
  have hTd : ∀ x, (T.filter fun U => x ∈ U).card ≤ r + 1 := fun x =>
    (deg_targets_le (fun A hA => (hu A hA).le) x).trans (Nat.le_succ r)
  obtain ⟨M, hsub, hM, hcover⟩ :=
    hc (↥H ⊕ (Fin n × Fin D)) D (by omega) G T (linear_assignments hlin D) huG hdeg hTU hTd
  exact color_from_assignment_matching (r := r) (by omega) (by omega) H
    (fun A hA => by rw [hu A hA]; omega) M hsub hM
    (fun x => hcover _ (Finset.mem_image_of_mem _ (Finset.mem_univ x)))

theorem rank_ge3_of
    (hcore : ∀ s : ℕ, 3 ≤ s → ∃ D₀ : ℕ, ∀ (α : Type) [Fintype α] [DecidableEq α] (D : ℕ), D₀ ≤ D →
      ∀ (G T : Finset (Finset α)), (∀ A ∈ G, ∀ B ∈ G, A ≠ B → (A ∩ B).card ≤ 1) →
      (∀ E ∈ G, E.card = s + 1) → (∀ x, (G.filter fun E => x ∈ E).card = D) →
      (∀ U ∈ T, U.card ≤ D) → (∀ x, (T.filter fun U => x ∈ U).card ≤ s + 1) →
      ∃ M : Finset (Finset α), M ⊆ G ∧ (∀ E ∈ M, ∀ F ∈ M, E ≠ F → Disjoint E F) ∧
        ∀ U ∈ T, (U \ M.biUnion id).card ≤ D / s)
    (r : ℕ) (hr : 3 ≤ r) :
    ∃ D₀ : ℕ, ∀ n D : ℕ, D₀ ≤ D →
      ∀ H : Finset (Finset (Fin n)),
      (∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1) →
      (∀ A ∈ H, 2 ≤ A.card ∧ A.card ≤ r) →
      (∀ i, (H.filter (fun A => i ∈ A)).card ≤ D) →
      ∃ c : Finset (Fin n) → Fin (2 * D),
        ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).Nonempty → c A ≠ c B := by
  obtain ⟨D₀, h⟩ := core_uniform_regular_of r hr (hcore r hr)
  refine ⟨max 1 D₀, ?_⟩
  intro n D hD H hlin hrank hdeg
  exact color_from_uniform_regular (by omega) (by omega : 1 ≤ D)
    (fun N K => h N D (by omega) K) H hlin (fun A hA => (hrank A hA).2) hdeg

end Reduction

end Erdos19H2

theorem OMA.closed_R_Erdos19_erdos_19_variants_kahn_R1_H2 : OMA.R_Erdos19_erdos_19_variants_kahn_R1.H2 := by
  intro r
  by_cases hr : r ≤ 2
  · refine ⟨1, fun n D hD H _ hrank hdeg => ?_⟩
    refine Erdos19H2.color_small_rank H hrank hdeg (2 * D) ?_
    have : r * (D - 1) ≤ 2 * (D - 1) := Nat.mul_le_mul_right _ hr
    omega
  · exact Erdos19H2.rank_ge3_of Erdos19H2.locally_covering_matching r (by omega)
end

theorem OMA.solution : type_of% @Erdos19.erdos_19.variants.kahn :=
  OMA.R_Erdos19_erdos_19_variants_kahn_R1.main OMA.closed_R_Erdos19_erdos_19_variants_kahn_R1_H1 OMA.closed_R_Erdos19_erdos_19_variants_kahn_R1_H2