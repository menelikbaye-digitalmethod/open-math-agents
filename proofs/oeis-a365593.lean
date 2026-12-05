import OMAStatements.S_oeis_a365593
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Fintype.Card
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Instances.Nat

/-!
# Proof of OEIS A365593 Conjecture

We prove Geoffrey Critzer's conjecture on OEIS A365593:
  `lim_{n → ∞} a(n) / (dagCount(n) * 2^n) = 1`,
where `a(n)` counts `n × n` Boolean relation matrices whose Frobenius normal form blocks are
all `0`-blocks or `1`-blocks (`IsFrobeniusBlockConst`), and `dagCount(n) = A003024(n)` counts
labeled acyclic digraphs on `n` vertices (`IsDAG`).

Proof outline:
1. Partition the `a(n)` valid relations into `singletonSCC n` (all SCCs are singletons) and
   `nonSingletonSCC n` (at least one SCC of size `≥ 2`, so `< n` SCCs).
2. Biject `(IsDAG G, diag : Fin n → Bool) ↔ singletonSCC n`, giving
   `(singletonSCC n).card = dagCount n * 2^n`.
3. Adding a source vertex `Fin.last n` with arbitrary outgoing edges into an `n`-vertex DAG gives
   `2^n * dagCount n ≤ dagCount (n + 1)`, hence by induction
   `2 ^ ((n - k) * ((n - 1) / 2)) * dagCount k ≤ dagCount n` for all `k ≤ n`.
4. Each `R ∈ nonSingletonSCC n` with `k < n` SCCs is uniquely determined by its set `S = reps R`
   of `k` minimum-vertex SCC representatives (`C(n, k)` choices), the assignment of the `n - k`
   non-representatives to `S` (`k^(n - k)` choices), diagonal values on `S` (`2^k` choices), and
   an induced DAG on `S` (`dagCount k` choices). Thus
   `F_k.card ≤ (n^2)^(n - k) * 2^n * dagCount k`.
5. For `n ≥ 50`, `n^4 ≤ 2^((n - 1) / 2)`, so `n^2 * F_k.card ≤ dagCount n * 2^n` for every
   `k < n`. Summing over `k < n` gives `n * (nonSingletonSCC n).card ≤ dagCount n * 2^n`, hence
   `1 ≤ a(n) / (dagCount(n) * 2^n) ≤ 1 + 1 / n` for all `n ≥ 50`, which tends to `1`.
-/

namespace A365593Proof

open Finset Filter Topology OMA.S_oeis_a365593
open scoped Classical

/-! ### Part 1: Basic `Reachable`, `SameSCC`, and `IsDAG` lemmas -/

lemma transGen_head {α : Type*} {r : α → α → Prop} {a b : α} (h : Relation.TransGen r a b) :
    ∃ c, r a c ∧ Relation.ReflTransGen r c b := by
  induction h with
  | single h => exact ⟨_, h, Relation.ReflTransGen.refl⟩
  | tail _ hcb ih =>
    obtain ⟨c, hac, hcb'⟩ := ih
    exact ⟨c, hac, hcb'.tail hcb⟩

lemma sameSCC_refl {n : ℕ} (R : Fin n → Fin n → Bool) (u : Fin n) : SameSCC R u u :=
  ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩

lemma sameSCC_symm {n : ℕ} (R : Fin n → Fin n → Bool) {u v : Fin n} (h : SameSCC R u v) :
    SameSCC R v u :=
  ⟨h.2, h.1⟩

lemma sameSCC_trans {n : ℕ} (R : Fin n → Fin n → Bool) {u v w : Fin n}
    (h1 : SameSCC R u v) (h2 : SameSCC R v w) : SameSCC R u w :=
  ⟨h1.1.trans h2.1, h2.2.trans h1.2⟩

lemma dag_irrefl {n : ℕ} {G : Fin n → Fin n → Bool} (hG : IsDAG G) (u : Fin n) :
    G u u = false := by
  cases h : G u u with
  | false => rfl
  | true => exact (hG u (Relation.TransGen.single h)).elim

lemma dagCount_pos (n : ℕ) : 0 < dagCount n := by
  unfold dagCount
  refine Finset.card_pos.2 ⟨fun _ _ => false, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
  intro u h
  obtain ⟨v, huv, _⟩ := transGen_head h
  exact Bool.false_ne_true huv

/-! ### Part 2: Exact count of singleton-SCC valid relations = `dagCount n * 2^n` -/

noncomputable def singletonSCC (n : ℕ) : Finset (Fin n → Fin n → Bool) := by
  classical
  exact Finset.univ.filter (fun R => IsFrobeniusBlockConst R ∧ ∀ u v : Fin n, SameSCC R u v → u = v)

noncomputable def nonSingletonSCC (n : ℕ) : Finset (Fin n → Fin n → Bool) := by
  classical
  exact Finset.univ.filter (fun R => IsFrobeniusBlockConst R ∧ ¬ (∀ u v : Fin n, SameSCC R u v → u = v))

lemma a_eq_singleton_add_nonSingleton (n : ℕ) :
    a n = (singletonSCC n).card + (nonSingletonSCC n).card := by
  classical
  unfold a singletonSCC nonSingletonSCC
  have h1 :
      Finset.univ.filter (fun R : Fin n → Fin n → Bool =>
          IsFrobeniusBlockConst R ∧ ∀ u v : Fin n, SameSCC R u v → u = v) =
        (Finset.univ.filter (IsFrobeniusBlockConst (n := n))).filter
          (fun R => ∀ u v : Fin n, SameSCC R u v → u = v) := by
    ext R; simp
  have h2 :
      Finset.univ.filter (fun R : Fin n → Fin n → Bool =>
          IsFrobeniusBlockConst R ∧ ¬ ∀ u v : Fin n, SameSCC R u v → u = v) =
        (Finset.univ.filter (IsFrobeniusBlockConst (n := n))).filter
          (fun R => ¬ ∀ u v : Fin n, SameSCC R u v → u = v) := by
    ext R; simp
  rw [h1, h2]
  exact (Finset.card_filter_add_card_filter_not _).symm

def combine {n : ℕ} (G : Fin n → Fin n → Bool) (f : Fin n → Bool) : Fin n → Fin n → Bool :=
  fun u v => if u = v then f u else G u v

lemma reach_combine_ne {n : ℕ} {G : Fin n → Fin n → Bool} {f : Fin n → Bool}
    {u v : Fin n} (h : Reachable (combine G f) u v) (hne : u ≠ v) :
    Relation.TransGen (fun x y => G x y = true) u v := by
  induction h with
  | refl => exact (hne rfl).elim
  | @tail y z hxy hyz ih =>
    by_cases hyz_eq : y = z
    · subst hyz_eq
      exact ih hne
    · have hGyz : G y z = true := by simpa [combine, hyz_eq] using hyz
      by_cases huy : u = y
      · subst huy
        exact Relation.TransGen.single hGyz
      · exact (ih huy).tail hGyz

lemma card_singletonSCC (n : ℕ) : (singletonSCC n).card = dagCount n * 2 ^ n := by
  classical
  unfold singletonSCC dagCount
  have h2n : (Finset.univ : Finset (Fin n → Bool)).card = 2 ^ n := by
    simp [Fintype.card_pi, Fintype.card_bool]
  rw [← h2n, ← Finset.card_product]
  symm
  refine Finset.card_bij (fun p _ => combine p.1 p.2) ?_ ?_ ?_
  · rintro ⟨G, f⟩ hp
    obtain ⟨hG, _⟩ := Finset.mem_product.1 hp
    have hGdag : IsDAG G := (Finset.mem_filter.1 hG).2
    have hscc : ∀ u v : Fin n, SameSCC (combine G f) u v → u = v := by
      intro u v huv
      by_contra hne
      have hne' : u ≠ v := hne
      have h1 := reach_combine_ne huv.1 hne'
      have h2 := reach_combine_ne huv.2 hne'.symm
      exact hGdag u (h1.trans h2)
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, hscc⟩
    intro u₁ u₂ v₁ v₂ hu hv
    rw [hscc u₁ u₂ hu, hscc v₁ v₂ hv]
  · rintro ⟨G₁, f₁⟩ hp₁ ⟨G₂, f₂⟩ hp₂ heq
    have hG₁ : IsDAG G₁ := (Finset.mem_filter.1 (Finset.mem_product.1 hp₁).1).2
    have hG₂ : IsDAG G₂ := (Finset.mem_filter.1 (Finset.mem_product.1 hp₂).1).2
    have hf : f₁ = f₂ := by
      funext u
      have h := congrFun (congrFun heq u) u
      simpa [combine] using h
    have hG : G₁ = G₂ := by
      funext u v
      by_cases huv : u = v
      · subst huv
        rw [dag_irrefl hG₁ u, dag_irrefl hG₂ u]
      · have h := congrFun (congrFun heq u) v
        simpa [combine, huv] using h
    exact Prod.ext hG hf
  · intro R hR
    have hRscc : ∀ u v : Fin n, SameSCC R u v → u = v := (Finset.mem_filter.1 hR).2.2
    let G : Fin n → Fin n → Bool := fun u v => if u = v then false else R u v
    let f : Fin n → Bool := fun u => R u u
    have hGdag : IsDAG G := by
      intro u hu
      obtain ⟨w, huw, hwu⟩ := transGen_head hu
      have hne : u ≠ w := by
        intro heq
        subst heq
        simp [G] at huw
      have hRuw : R u w = true := by simpa [G, hne] using huw
      have hRwu : Reachable R w u := by
        clear hu huw hne hRuw
        induction hwu with
        | refl => exact Relation.ReflTransGen.refl
        | @tail x y _ hxy ih =>
          by_cases hxe : x = y
          · subst hxe; simp [G] at hxy
          · exact ih.tail (by simpa [G, hxe] using hxy)
      exact hne (hRscc u w ⟨Relation.ReflTransGen.single hRuw, hRwu⟩)
    refine ⟨(G, f), Finset.mem_product.2
      ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hGdag⟩, Finset.mem_univ _⟩, ?_⟩
    funext u v
    dsimp only [combine, G, f]
    split_ifs with huv
    · subst huv; rfl
    · rfl

/-! ### Part 3: DAG growth lower bound `2^n * dagCount n ≤ dagCount (n + 1)` -/

def extendDAG {n : ℕ} (G : Fin n → Fin n → Bool) (out : Fin n → Bool)
    (x y : Fin (n + 1)) : Bool :=
  if hy : y.val < n then
    if hx : x.val < n then G ⟨x.val, hx⟩ ⟨y.val, hy⟩ else out ⟨y.val, hy⟩
  else false

lemma transGen_extendDAG_of_lt {n : ℕ} {G : Fin n → Fin n → Bool} {out : Fin n → Bool}
    {x y : Fin (n + 1)} (h : Relation.TransGen (fun a b => extendDAG G out a b = true) x y)
    (hx : x.val < n) :
    ∃ hy : y.val < n, Relation.TransGen (fun a b => G a b = true) ⟨x.val, hx⟩ ⟨y.val, hy⟩ := by
  induction h with
  | @single b hxy =>
    by_cases hb : b.val < n
    · refine ⟨hb, Relation.TransGen.single ?_⟩
      simpa [extendDAG, hb, hx] using hxy
    · simp [extendDAG, hb] at hxy
  | @tail z w hxz hzw ih =>
    obtain ⟨hz, hGxz⟩ := ih
    by_cases hw : w.val < n
    · refine ⟨hw, hGxz.tail ?_⟩
      simpa [extendDAG, hw, hz] using hzw
    · simp [extendDAG, hw] at hzw

lemma isDAG_extendDAG {n : ℕ} {G : Fin n → Fin n → Bool} (hG : IsDAG G) (out : Fin n → Bool) :
    IsDAG (extendDAG G out) := by
  intro u hu
  by_cases hlt : u.val < n
  · obtain ⟨_, hcy⟩ := transGen_extendDAG_of_lt hu hlt
    exact hG ⟨u.val, hlt⟩ hcy
  · cases hu with
    | single h => simp [extendDAG, hlt] at h
    | tail _ hzu => simp [extendDAG, hlt] at hzu

lemma two_pow_mul_dagCount_le_succ (n : ℕ) : 2 ^ n * dagCount n ≤ dagCount (n + 1) := by
  classical
  unfold dagCount
  have h2n : (Finset.univ : Finset (Fin n → Bool)).card = 2 ^ n := by
    simp [Fintype.card_pi, Fintype.card_bool]
  rw [mul_comm, ← h2n, ← Finset.card_product]
  refine Finset.card_le_card_of_injOn (fun p => extendDAG p.1 p.2) ?_ ?_
  · rintro ⟨G, out⟩ hp
    have hG : IsDAG G := (Finset.mem_filter.1 (Finset.mem_product.1 hp).1).2
    exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, isDAG_extendDAG hG out⟩)
  · rintro ⟨G₁, out₁⟩ _ ⟨G₂, out₂⟩ _ heq
    have hG : G₁ = G₂ := by
      funext i j
      have h := congrFun (congrFun heq (Fin.castSucc i)) (Fin.castSucc j)
      simpa [extendDAG, i.isLt, j.isLt] using h
    have hout : out₁ = out₂ := by
      funext j
      have h := congrFun (congrFun heq (Fin.last n)) (Fin.castSucc j)
      simpa [extendDAG, j.isLt] using h
    exact Prod.ext hG hout

lemma two_pow_sum_Ico_mul_dagCount_le {k n : ℕ} (hkn : k ≤ n) :
    2 ^ (∑ j ∈ Finset.Ico k n, j) * dagCount k ≤ dagCount n := by
  induction n with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0
    simp
  | succ m ih =>
    rcases eq_or_lt_of_le hkn with rfl | hlt
    · simp
    · have hkm : k ≤ m := by omega
      have hsplit : Finset.Ico k (m + 1) = insert m (Finset.Ico k m) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hnotmem : m ∉ Finset.Ico k m := by simp
      rw [hsplit, Finset.sum_insert hnotmem, pow_add, mul_assoc]
      exact (Nat.mul_le_mul_left (2 ^ m) (ih hkm)).trans (two_pow_mul_dagCount_le_succ m)

lemma two_mul_sum_Ico {k n : ℕ} (hkn : k ≤ n) :
    2 * ∑ j ∈ Finset.Ico k n, j = (n - k) * (n + k - 1) := by
  induction n with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0
    simp
  | succ m ih =>
    rcases eq_or_lt_of_le hkn with rfl | hlt
    · simp
    · have hkm : k ≤ m := by omega
      have hsplit : Finset.Ico k (m + 1) = insert m (Finset.Ico k m) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hnotmem : m ∉ Finset.Ico k m := by simp
      rw [hsplit, Finset.sum_insert hnotmem, mul_add, ih hkm]
      have h1 : m + 1 - k = (m - k) + 1 := by omega
      have h2 : m + 1 + k - 1 = m + k := by omega
      rw [h1, h2]
      rcases eq_or_lt_of_le hkm with rfl | hklt
      · simp; omega
      · have hmk : 1 ≤ m + k := by omega
        zify [hkm, hmk]
        ring

lemma mul_half_le_sum_Ico {k n : ℕ} (hkn : k ≤ n) :
    (n - k) * ((n - 1) / 2) ≤ ∑ j ∈ Finset.Ico k n, j := by
  have h2 := two_mul_sum_Ico hkn
  rcases eq_or_lt_of_le hkn with rfl | hlt
  · simp
  · have h1 : 2 * ((n - 1) / 2) ≤ n + k - 1 := by omega
    have hmul : (n - k) * (2 * ((n - 1) / 2)) ≤ (n - k) * (n + k - 1) :=
      Nat.mul_le_mul_left (n - k) h1
    have hassoc : 2 * ((n - k) * ((n - 1) / 2)) = (n - k) * (2 * ((n - 1) / 2)) := by ring
    omega

/-! ### Part 4: SCC-representative injection and fiber cardinality bound -/

noncomputable def scc {n : ℕ} (R : Fin n → Fin n → Bool) (u : Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun v => SameSCC R u v)

lemma mem_scc_self {n : ℕ} (R : Fin n → Fin n → Bool) (u : Fin n) : u ∈ scc R u := by
  classical
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, sameSCC_refl R u⟩

noncomputable def rep {n : ℕ} (R : Fin n → Fin n → Bool) (u : Fin n) : Fin n :=
  (scc R u).min' ⟨u, mem_scc_self R u⟩

lemma sameSCC_rep {n : ℕ} (R : Fin n → Fin n → Bool) (u : Fin n) : SameSCC R u (rep R u) := by
  classical
  have hmem : rep R u ∈ scc R u := Finset.min'_mem _ _
  exact (Finset.mem_filter.1 hmem).2

lemma rep_eq_of_sameSCC {n : ℕ} (R : Fin n → Fin n → Bool) {u v : Fin n} (h : SameSCC R u v) :
    rep R u = rep R v := by
  classical
  have hscc : scc R u = scc R v := by
    ext w
    simp only [scc, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun huw => sameSCC_trans R (sameSCC_symm R h) huw, fun hvw => sameSCC_trans R h hvw⟩
  unfold rep
  congr 1

lemma rep_rep {n : ℕ} (R : Fin n → Fin n → Bool) (u : Fin n) : rep R (rep R u) = rep R u :=
  (rep_eq_of_sameSCC R (sameSCC_rep R u)).symm

noncomputable def reps {n : ℕ} (R : Fin n → Fin n → Bool) : Finset (Fin n) := by
  classical
  exact Finset.univ.image (rep R)

lemma mem_reps_iff {n : ℕ} (R : Fin n → Fin n → Bool) (x : Fin n) :
    x ∈ reps R ↔ rep R x = x := by
  classical
  constructor
  · intro hx
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.1 hx
    exact rep_rep R u
  · intro hx
    exact Finset.mem_image.2 ⟨x, Finset.mem_univ _, hx⟩

lemma card_reps_lt_of_mem_nonSingletonSCC {n : ℕ} {R : Fin n → Fin n → Bool}
    (hR : R ∈ nonSingletonSCC n) : (reps R).card < n := by
  classical
  have hnot : ¬ ∀ u v : Fin n, SameSCC R u v → u = v := (Finset.mem_filter.1 hR).2.2
  push Not at hnot
  obtain ⟨u, v, huv, hne⟩ := hnot
  have hreq : rep R u = rep R v := rep_eq_of_sameSCC R huv
  have hex : ∃ w : Fin n, w ∉ reps R := by
    by_cases hu : rep R u = u
    · refine ⟨v, ?_⟩
      rw [mem_reps_iff]
      intro hv
      exact hne (by rw [← hu, hreq, hv])
    · refine ⟨u, ?_⟩
      rw [mem_reps_iff]
      exact hu
  obtain ⟨w, hw⟩ := hex
  have hss : reps R ⊂ Finset.univ :=
    Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_univ _, fun h => hw (h ▸ Finset.mem_univ w)⟩
  simpa using Finset.card_lt_card hss

lemma card_fiber_fixed_reps_le {n k : ℕ} (S : Finset (Fin n)) (hS : S.card = k) :
    (Finset.univ.filter (fun R : Fin n → Fin n → Bool =>
        IsFrobeniusBlockConst R ∧ reps R = S)).card ≤
      k ^ (n - k) * 2 ^ k * dagCount k := by
  classical
  let e : Fin k ≃ S := (Fintype.equivFinOfCardEq (by simp [hS])).symm
  let F := Finset.univ.filter (fun R : Fin n → Fin n → Bool =>
    IsFrobeniusBlockConst R ∧ reps R = S)
  let T1 : Finset ({x : Fin n // x ∉ S} → Fin k) := Finset.univ
  let T2 : Finset (Fin k → Bool) := Finset.univ
  let T3 : Finset (Fin k → Fin k → Bool) := Finset.univ.filter (IsDAG (n := k))
  have hT1 : T1.card = k ^ (n - k) := by
    have hcard_sub : Fintype.card {x : Fin n // x ∉ S} = n - k := by
      have h1 : Fintype.card {x : Fin n // x ∉ S} = (Finset.univ.filter (fun x : Fin n => x ∉ S)).card :=
        Fintype.card_subtype _
      have h2 : Finset.univ.filter (fun x : Fin n => x ∉ S) = Finset.univ \ S := by
        ext x; simp
      rw [h1, h2, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hS]
    simp [T1, Fintype.card_pi, hcard_sub]
  have hT2 : T2.card = 2 ^ k := by
    simp [T2, Fintype.card_pi, Fintype.card_bool]
  have hT3 : T3.card = dagCount k := rfl
  have htarget_card : (T1 ×ˢ T2 ×ˢ T3).card = k ^ (n - k) * 2 ^ k * dagCount k := by
    rw [Finset.card_product, Finset.card_product, hT1, hT2, hT3, mul_assoc]
  rw [← htarget_card]
  change F.card ≤ (T1 ×ˢ T2 ×ˢ T3).card
  -- Define the encoding map from F into T1 × T2 × T3
  let repIdx (R : Fin n → Fin n → Bool) (hR : reps R = S) (x : Fin n) : Fin k :=
    e.symm ⟨rep R x, hR ▸ (Finset.mem_image_of_mem (rep R) (Finset.mem_univ x))⟩
  by_cases hk0 : k = 0
  · subst hk0
    by_cases hn0 : n = 0
    · subst hn0
      have hF_le : F.card ≤ 1 := by
        have hle := Finset.card_le_univ F
        simpa [Fintype.card_pi] using hle
      have hT_eq : (T1 ×ˢ T2 ×ˢ T3).card = 1 := by
        rw [htarget_card]
        have hd0 : dagCount 0 = 1 := by
          unfold dagCount
          have hfilt : Finset.univ.filter (IsDAG (n := 0)) = Finset.univ := by
            rw [Finset.filter_eq_self]
            intro _ _ u
            exact Fin.elim0 u
          rw [hfilt, Finset.card_univ]
          simp
        simp [hd0]
      omega
    · have hF_empty : F = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro R hR
        have hreps : reps R = S := (Finset.mem_filter.1 hR).2.2
        have hne : (reps R).Nonempty :=
          ⟨rep R ⟨0, Nat.pos_of_ne_zero hn0⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
        have hc0 : (reps R).card = 0 := by rw [hreps, hS]
        exact Finset.card_ne_zero.2 hne hc0
      rw [hF_empty, Finset.card_empty]
      exact Nat.zero_le _
  · let defIdx : Fin k := ⟨0, Nat.pos_of_ne_zero hk0⟩
    let enc (R : Fin n → Fin n → Bool) :
        ({x : Fin n // x ∉ S} → Fin k) × (Fin k → Bool) × (Fin k → Fin k → Bool) :=
      if hR : reps R = S then
        (fun x => repIdx R hR x.1,
         fun i => R (e i).1 (e i).1,
         fun i j => if i = j then false else R (e i).1 (e j).1)
      else (fun _ => defIdx, fun _ => false, fun _ _ => false)
    refine Finset.card_le_card_of_injOn enc ?_ ?_
    · intro R hR
      have hRmem := Finset.mem_filter.1 (Finset.mem_coe.1 hR)
      have hRreps : reps R = S := hRmem.2.2
      simp only [Finset.mem_coe, enc, dif_pos hRreps, Finset.mem_product, T1, T2, T3,
        Finset.mem_univ, true_and, Finset.mem_filter]
      intro i hi
      obtain ⟨j, hij, hji⟩ := transGen_head hi
      have hne : i ≠ j := by
        intro heq; subst heq; simp at hij
      have hRij : R (e i).1 (e j).1 = true := by simpa [hne] using hij
      have hRji : Reachable R (e j).1 (e i).1 := by
        clear hi hij hne hRij
        induction hji with
        | refl => exact Relation.ReflTransGen.refl
        | @tail a b _ hab ih =>
          have hne_ab : a ≠ b := by
            intro heq; subst heq; simp at hab
          have hRab : R (e a).1 (e b).1 = true := by simpa [hne_ab] using hab
          exact ih.tail hRab
      have hscc : SameSCC R (e i).1 (e j).1 := ⟨Relation.ReflTransGen.single hRij, hRji⟩
      have hrep_eq : rep R (e i).1 = rep R (e j).1 := rep_eq_of_sameSCC R hscc
      have hei : rep R (e i).1 = (e i).1 := (mem_reps_iff R _).1 (hRreps.symm ▸ (e i).2)
      have hej : rep R (e j).1 = (e j).1 := (mem_reps_iff R _).1 (hRreps.symm ▸ (e j).2)
      rw [hei, hej] at hrep_eq
      exact hne (e.injective (Subtype.ext hrep_eq))
    · intro R₁ hR₁ R₂ hR₂ heq
      have h1 := (Finset.mem_filter.1 (Finset.mem_coe.1 hR₁)).2
      have h2 := (Finset.mem_filter.1 (Finset.mem_coe.1 hR₂)).2
      simp only [enc, dif_pos h1.2, dif_pos h2.2, Prod.mk.injEq] at heq
      obtain ⟨hfun, hdiag, hG⟩ := heq
      have hrep_eq : ∀ x : Fin n, rep R₁ x = rep R₂ x := by
        intro x
        by_cases hx : x ∈ S
        · have hx1 : rep R₁ x = x := (mem_reps_iff R₁ x).1 (h1.2.symm ▸ hx)
          have hx2 : rep R₂ x = x := (mem_reps_iff R₂ x).1 (h2.2.symm ▸ hx)
          rw [hx1, hx2]
        · have hfx := congrFun hfun ⟨x, hx⟩
          dsimp only [repIdx] at hfx
          have he := congrArg (fun t => (e t).1) hfx
          simpa using he
      funext u v
      let i := repIdx R₁ h1.2 u
      let j := repIdx R₁ h1.2 v
      have hei1 : (e i).1 = rep R₁ u := by
        dsimp only [i, repIdx]
        simp
      have hej1 : (e j).1 = rep R₁ v := by
        dsimp only [j, repIdx]
        simp
      have hei2 : (e i).1 = rep R₂ u := by rw [hei1, hrep_eq u]
      have hej2 : (e j).1 = rep R₂ v := by rw [hej1, hrep_eq v]
      have hR1_uv : R₁ u v = R₁ (e i).1 (e j).1 :=
        h1.1 u (e i).1 v (e j).1 (hei1 ▸ sameSCC_rep R₁ u) (hej1 ▸ sameSCC_rep R₁ v)
      have hR2_uv : R₂ u v = R₂ (e i).1 (e j).1 :=
        h2.1 u (e i).1 v (e j).1 (hei2 ▸ sameSCC_rep R₂ u) (hej2 ▸ sameSCC_rep R₂ v)
      rw [hR1_uv, hR2_uv]
      by_cases hij : i = j
      · rw [hij]
        exact congrFun hdiag j
      · have hGij := congrFun (congrFun hG i) j
        simpa [hij] using hGij

lemma card_nonSingletonSCC_k_le {n k : ℕ} (hkn : k < n) :
    (Finset.univ.filter (fun R : Fin n → Fin n → Bool =>
        IsFrobeniusBlockConst R ∧ (reps R).card = k)).card ≤
      (n ^ 2) ^ (n - k) * 2 ^ n * dagCount k := by
  classical
  let Fk := Finset.univ.filter (fun R : Fin n → Fin n → Bool =>
    IsFrobeniusBlockConst R ∧ (reps R).card = k)
  have hmaps : ∀ R ∈ Fk, reps R ∈ (Finset.univ : Finset (Fin n)).powersetCard k := by
    intro R hR
    exact Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, (Finset.mem_filter.1 hR).2.2⟩
  have hsum : Fk.card = ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
      (Fk.filter (fun R => reps R = S)).card :=
    Finset.card_eq_sum_card_fiberwise hmaps
  have hle1 : Fk.card ≤ ∑ _S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
      (k ^ (n - k) * 2 ^ k * dagCount k) := by
    rw [hsum]
    apply Finset.sum_le_sum
    intro S hS
    have hScard : S.card = k := (Finset.mem_powersetCard.1 hS).2
    have hsub : Fk.filter (fun R => reps R = S) ⊆
        Finset.univ.filter (fun R : Fin n → Fin n → Bool =>
          IsFrobeniusBlockConst R ∧ reps R = S) := by
      intro R hR
      simp only [Fk, Finset.mem_filter, Finset.mem_univ, true_and] at hR ⊢
      exact ⟨hR.1.1, hR.2⟩
    exact (Finset.card_le_card hsub).trans (card_fiber_fixed_reps_le S hScard)
  rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at hle1
  have hchoose : n.choose k ≤ n ^ (n - k) := by
    rw [← Nat.choose_symm (le_of_lt hkn)]
    have haux : ∀ m : ℕ, n.choose m ≤ n ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have hmul := Nat.choose_succ_right_eq n m
        have hle1 : n.choose (m + 1) ≤ n.choose (m + 1) * (m + 1) :=
          Nat.le_mul_of_pos_right _ (Nat.succ_pos m)
        have hle2 : n.choose m * (n - m) ≤ n ^ m * n :=
          Nat.mul_le_mul ih (Nat.sub_le n m)
        rw [hmul] at hle1
        exact hle1.trans (by simpa [pow_succ] using hle2)
    exact haux (n - k)
  have hkpow : k ^ (n - k) ≤ n ^ (n - k) := Nat.pow_le_pow_left (le_of_lt hkn) (n - k)
  have h2pow : 2 ^ k ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 0 < 2) (le_of_lt hkn)
  have hcomb : n.choose k * (k ^ (n - k) * 2 ^ k * dagCount k) ≤
      (n ^ 2) ^ (n - k) * 2 ^ n * dagCount k := by
    have hsq : (n ^ 2) ^ (n - k) = n ^ (n - k) * n ^ (n - k) := by
      rw [sq, mul_pow]
    rw [hsq]
    have hA : n.choose k * k ^ (n - k) ≤ n ^ (n - k) * n ^ (n - k) :=
      Nat.mul_le_mul hchoose hkpow
    have hB : n.choose k * k ^ (n - k) * 2 ^ k ≤ n ^ (n - k) * n ^ (n - k) * 2 ^ n :=
      Nat.mul_le_mul hA h2pow
    have hC := Nat.mul_le_mul_right (dagCount k) hB
    simpa [mul_assoc] using hC
  exact hle1.trans hcomb

/-! ### Part 5: Exponential vs quartic bound and squeeze to `1` -/

lemma two_mul_add_two_pow_four_le {k : ℕ} (hk : 24 ≤ k) : (2 * k + 2) ^ 4 ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hstep : (2 * (m + 1) + 2) ^ 4 ≤ 2 * (2 * m + 2) ^ 4 := by
      have hm24 : 24 ≤ m := hm
      have : (2 * (m + 1) + 2) ^ 4 = (2 * m + 4) ^ 4 := by ring
      rw [this]
      have hdiff : (2 * m + 4) ^ 4 ≤ 2 * (2 * m + 2) ^ 4 := by
        zify
        nlinarith [sq_nonneg ((m : ℤ) - 24), sq_nonneg ((m : ℤ) ^ 2)]
      exact hdiff
    calc
      (2 * (m + 1) + 2) ^ 4 ≤ 2 * (2 * m + 2) ^ 4 := hstep
      _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (m + 1) := by rw [pow_succ']

lemma pow_four_le_two_pow_half {n : ℕ} (hn : 50 ≤ n) : n ^ 4 ≤ 2 ^ ((n - 1) / 2) := by
  have hk : 24 ≤ (n - 1) / 2 := by omega
  have hn_le : n ≤ 2 * ((n - 1) / 2) + 2 := by omega
  exact (Nat.pow_le_pow_left hn_le 4).trans (two_mul_add_two_pow_four_le hk)

lemma mul_nonSingletonSCC_le {n : ℕ} (hn : 50 ≤ n) :
    n * (nonSingletonSCC n).card ≤ dagCount n * 2 ^ n := by
  classical
  have hmaps : ∀ R ∈ nonSingletonSCC n, (reps R).card ∈ Finset.range n := fun R hR =>
    Finset.mem_range.2 (card_reps_lt_of_mem_nonSingletonSCC hR)
  have hsum : (nonSingletonSCC n).card =
      ∑ k ∈ Finset.range n, ((nonSingletonSCC n).filter (fun R => (reps R).card = k)).card :=
    Finset.card_eq_sum_card_fiberwise hmaps
  have hbound : n ^ 2 * (nonSingletonSCC n).card ≤ n * (dagCount n * 2 ^ n) := by
    rw [hsum, Finset.mul_sum]
    calc
      ∑ k ∈ Finset.range n, n ^ 2 * ((nonSingletonSCC n).filter (fun R => (reps R).card = k)).card
        ≤ ∑ _k ∈ Finset.range n, (dagCount n * 2 ^ n) := by
          apply Finset.sum_le_sum
          intro k hk
          have hkn : k < n := Finset.mem_range.1 hk
          have hsub : (nonSingletonSCC n).filter (fun R => (reps R).card = k) ⊆
              Finset.univ.filter (fun R : Fin n → Fin n → Bool =>
                IsFrobeniusBlockConst R ∧ (reps R).card = k) := by
            intro R hR
            simp only [nonSingletonSCC, Finset.mem_filter, Finset.mem_univ, true_and] at hR ⊢
            exact ⟨hR.1.1, hR.2⟩
          have hfk := (Finset.card_le_card hsub).trans (card_nonSingletonSCC_k_le hkn)
          have hm1 : 1 ≤ n - k := by omega
          have hpow1 : n ^ 2 * (n ^ 2) ^ (n - k) ≤ (n ^ 4) ^ (n - k) := by
            have h1 : n ^ 2 * (n ^ 2) ^ (n - k) = (n ^ 2) ^ ((n - k) + 1) := by ring
            have h2 : (n ^ 4) ^ (n - k) = (n ^ 2) ^ (2 * (n - k)) := by
              rw [← pow_mul, ← pow_mul]; congr 1; ring
            rw [h1, h2]
            exact Nat.pow_le_pow_right (pow_pos (by omega : 0 < n) 2) (by omega)
          have hpow2 : (n ^ 4) ^ (n - k) ≤ 2 ^ (∑ j ∈ Finset.Ico k n, j) := by
            calc
              (n ^ 4) ^ (n - k) ≤ (2 ^ ((n - 1) / 2)) ^ (n - k) :=
                Nat.pow_le_pow_left (pow_four_le_two_pow_half hn) (n - k)
              _ = 2 ^ ((n - k) * ((n - 1) / 2)) := by rw [← pow_mul, mul_comm]
              _ ≤ 2 ^ (∑ j ∈ Finset.Ico k n, j) :=
                Nat.pow_le_pow_right (by decide : 0 < 2) (mul_half_le_sum_Ico (le_of_lt hkn))
          calc
            n ^ 2 * ((nonSingletonSCC n).filter (fun R => (reps R).card = k)).card
              ≤ n ^ 2 * ((n ^ 2) ^ (n - k) * 2 ^ n * dagCount k) :=
                Nat.mul_le_mul_left (n ^ 2) hfk
            _ = (n ^ 2 * (n ^ 2) ^ (n - k)) * dagCount k * 2 ^ n := by ring
            _ ≤ (2 ^ (∑ j ∈ Finset.Ico k n, j)) * dagCount k * 2 ^ n :=
                Nat.mul_le_mul_right (2 ^ n)
                  (Nat.mul_le_mul_right (dagCount k) (hpow1.trans hpow2))
            _ ≤ dagCount n * 2 ^ n :=
                Nat.mul_le_mul_right (2 ^ n) (two_pow_sum_Ico_mul_dagCount_le (le_of_lt hkn))
      _ = n * (dagCount n * 2 ^ n) := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hn_pos : 0 < n := by omega
  have hsq : n ^ 2 * (nonSingletonSCC n).card = n * (n * (nonSingletonSCC n).card) := by ring
  rw [hsq] at hbound
  exact Nat.le_of_mul_le_mul_left hbound hn_pos

lemma main_proof :
    Filter.Tendsto
      (fun n : ℕ => (a n : ℝ) / ((dagCount n : ℝ) * (2 : ℝ) ^ n))
      Filter.atTop (nhds (1 : ℝ)) := by
  have hlow : ∀ᶠ n : ℕ in Filter.atTop,
      (1 : ℝ) ≤ (a n : ℝ) / ((dagCount n : ℝ) * (2 : ℝ) ^ n) := by
    refine Filter.Eventually.of_forall fun n => ?_
    have hd_pos : (0 : ℝ) < (dagCount n : ℝ) * (2 : ℝ) ^ n := by
      have hdp : 0 < dagCount n := dagCount_pos n
      positivity
    rw [one_le_div hd_pos]
    have hle : dagCount n * 2 ^ n ≤ a n := by
      rw [a_eq_singleton_add_nonSingleton, card_singletonSCC]
      exact Nat.le_add_right _ _
    exact_mod_cast hle
  have hhigh : ∀ᶠ n : ℕ in Filter.atTop,
      (a n : ℝ) / ((dagCount n : ℝ) * (2 : ℝ) ^ n) ≤ 1 + 1 / (n : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 50] with n hn
    have hd_pos : (0 : ℝ) < (dagCount n : ℝ) * (2 : ℝ) ^ n := by
      have hdp : 0 < dagCount n := dagCount_pos n
      positivity
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hns : (n : ℝ) * ((nonSingletonSCC n).card : ℝ) ≤ (dagCount n : ℝ) * (2 : ℝ) ^ n := by
      exact_mod_cast mul_nonSingletonSCC_le hn
    have ha_eq : (a n : ℝ) = (dagCount n : ℝ) * (2 : ℝ) ^ n + ((nonSingletonSCC n).card : ℝ) := by
      have hnat := a_eq_singleton_add_nonSingleton n
      rw [card_singletonSCC] at hnat
      exact_mod_cast hnat
    have hdiv_ns : ((nonSingletonSCC n).card : ℝ) / ((dagCount n : ℝ) * (2 : ℝ) ^ n) ≤
        1 / (n : ℝ) := by
      rw [div_le_div_iff₀ hd_pos hn_pos]
      linarith
    rw [ha_eq, add_div, div_self (ne_of_gt hd_pos)]
    linarith
  have hupper_lim : Filter.Tendsto (fun n : ℕ => (1 : ℝ) + 1 / (n : ℝ)) Filter.atTop (nhds 1) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨max N 1, fun n hn => ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hNn : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_left N 1) hn
    have hdiv : 1 / (n : ℝ) < ε := by
      rw [div_lt_iff₀ hn_pos]
      have h1 := (div_lt_iff₀ hε).1 hN
      nlinarith
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]
    exact hdiv
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_lim hlow hhigh

end A365593Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a365593.main :=
  A365593Proof.main_proof
