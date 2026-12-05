import OMAStatements.S_mo_198423
import Mathlib

/-!
# Ternary vertices for the matrix binomial inequality

Represent a matrix by its bipartite incidence graph. A multiset of blocks lists
the vertices on one side, and a block lists the edge names incident to a vertex.
The two lists of blocks partition the same multiset of edge names. A row and a
column share at most one edge, so these are ordinary matrix supports.

A row with at least four entries can be divided into two rows joined to a new
two-entry column. Let the two groups have total capacities u,v and selected
counts s,t. The new edges have capacities v,u and counts t,s. They enforce the
original margin and their two binomial ratios are reciprocal. The construction
also works on columns. Iteration leaves at most three ports at every vertex.

The remaining questions concern these subcubic networks at a balanced split
(H1) and a strict minority split (H2). Taking entrywise complements covers the other
half of the parameter range. Both network bounds are open assumptions.
-/

namespace OMA.R_mo_198423_R1

open scoped BigOperators
open Multiset

/-- The subcubic network bound when half of each margin is selected. The
finite index type enumerates the feasible assignments. Repetitions are allowed. -/
def H1 : Prop :=
  ∀ (M N : ℕ), 0 < M → M < N → 2 * M = N →
  ∀ (E Ω : Type) [Fintype Ω] (R S : Multiset (Multiset E))
    (b : E → ℕ) (f : Ω → E → ℕ),
    let margin (z : E → ℕ) (m : ℕ) := ∀ t ∈ R + S, (t.map z).sum = m
    let legal (z : E → ℕ) := margin z M ∧ ∀ e ∈ R.sum, z e ≤ b e
    R.sum = S.sum → R.sum.Nodup →
    (∀ r ∈ R, ∀ s ∈ S, Set.Subsingleton {e | e ∈ r ∧ e ∈ s}) → margin b N →
    (∀ t ∈ R + S, t.card ≤ 3) → (∀ i, legal (f i)) →
    (∀ z, legal z → ∃ i, ∀ e ∈ R.sum, f i e = z e) →
    (N.choose M : ℚ) ^ (R.card + S.card) ≤
      ∑ i, (R.sum.map fun e => (N.choose M : ℚ) *
        ((b e).choose (f i e) : ℚ) / ((N - b e).choose (M - f i e) : ℚ)).prod

/-- The subcubic network bound when fewer than half of each margin is selected. -/
def H2 : Prop :=
  ∀ (M N : ℕ), 0 < M → M < N → 2 * M < N →
  ∀ (E Ω : Type) [Fintype Ω] (R S : Multiset (Multiset E))
    (b : E → ℕ) (f : Ω → E → ℕ),
    let margin (z : E → ℕ) (m : ℕ) := ∀ t ∈ R + S, (t.map z).sum = m
    let legal (z : E → ℕ) := margin z M ∧ ∀ e ∈ R.sum, z e ≤ b e
    R.sum = S.sum → R.sum.Nodup →
    (∀ r ∈ R, ∀ s ∈ S, Set.Subsingleton {e | e ∈ r ∧ e ∈ s}) → margin b N →
    (∀ t ∈ R + S, t.card ≤ 3) → (∀ i, legal (f i)) →
    (∀ z, legal z → ∃ i, ∀ e ∈ R.sum, f i e = z e) →
    (N.choose M : ℚ) ^ (R.card + S.card) ≤
      ∑ i, (R.sum.map fun e => (N.choose M : ℚ) *
        ((b e).choose (f i e) : ℚ) / ((N - b e).choose (M - f i e) : ℚ)).prod

/-- Induct on the sum of the excesses above degree three. A split peels
two ports off a vertex and introduces one bivalent vertex on the other side. -/
theorem reduce_arity {E : Type} (P : Multiset (Multiset E) → Multiset (Multiset E) → Prop)
    (base : ∀ R S, (∀ t ∈ R + S, t.card ≤ 3) → P R S)
    (trans : ∀ R S, P S R → P R S)
    (step : ∀ (R S : Multiset (Multiset E)) (a b : E) (v : Multiset E), 2 ≤ v.card →
      (∀ x y : E, P ((x ::ₘ a ::ₘ b ::ₘ 0) ::ₘ (y ::ₘ v) ::ₘ R)
        ((x ::ₘ y ::ₘ 0) ::ₘ S)) →
      P ((a ::ₘ b ::ₘ v) ::ₘ R) S) (R S : Multiset (Multiset E)) : P R S := by
  classical
  let excess (L : Multiset (Multiset E)) := (L.map fun t => t.card - 3).sum
  suffices h : ∀ n R S, excess R + excess S = n → P R S by
    exact h _ R S rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have oneSide (R S : Multiset (Multiset E)) (hn : excess R + excess S = n)
        (v : Multiset E) (hv : v ∈ R) (large : 3 < v.card) : P R S := by
      obtain ⟨R, rfl⟩ := Multiset.exists_cons_of_mem hv
      obtain ⟨a, ha⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < v.card)
      obtain ⟨v, rfl⟩ := Multiset.exists_cons_of_mem ha
      obtain ⟨b, hb⟩ := Multiset.card_pos_iff_exists_mem.mp
        (by simp at large; omega : 0 < v.card)
      obtain ⟨v, rfl⟩ := Multiset.exists_cons_of_mem hb
      simp at large
      apply step R S a b v (by omega)
      intro x y
      apply ih _ _ _ _ rfl
      simp [excess] at hn ⊢
      omega
    intro R S hn
    by_cases hr : ∃ t ∈ R, 3 < t.card
    · obtain ⟨t, ht, h⟩ := hr
      exact oneSide R S hn t ht h
    by_cases hs : ∃ t ∈ S, 3 < t.card
    · obtain ⟨t, ht, h⟩ := hs
      exact trans R S (oneSide S R (by omega) t ht h)
    apply base
    intro t ht
    rcases Multiset.mem_add.mp ht with h | h
    · exact le_of_not_gt fun h' => hr ⟨t,h,h'⟩
    · exact le_of_not_gt fun h' => hs ⟨t,h,h'⟩

private theorem complementary_weights {N M u v s t : ℕ} (hc : u + v = N)
    (ht : s + t = M) (hsu : s ≤ u) (htv : t ≤ v) (C : ℚ) :
    (C * (u.choose s : ℚ) / ((N - u).choose (M - s) : ℚ)) *
    (C * (v.choose t : ℚ) / ((N - v).choose (M - t) : ℚ)) = C ^ 2 := by
  rw [show N-u=v by omega, show N-v=u by omega, show M-s=t by omega,
    show M-t=s by omega]
  have hu : (u.choose s : ℚ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hsu).ne'
  have hv : (v.choose t : ℚ) ≠ 0 := by exact_mod_cast (Nat.choose_pos htv).ne'
  field_simp

/-- Lift each assignment across a row split. The old legs keep their labels.
The two fresh labels carry the opposite partial sums. -/
private theorem subcubic_suffices {E Ω : Type} [Infinite E] [Fintype Ω]
    (M N : ℕ) (C : ℚ) (hC : 0 < C) (w : ℕ → ℕ → ℚ)
    (recip : ∀ u v s t, u + v = N → s + t = M → s ≤ u → t ≤ v →
      w u s * w v t = C ^ 2) :
    let margin (L : Multiset (Multiset E)) (z : E → ℕ) (m : ℕ) :=
      ∀ t ∈ L, (t.map z).sum = m
    let legal (edges : Multiset E) (L : Multiset (Multiset E)) (b z : E → ℕ) :=
      margin L z M ∧ ∀ e ∈ edges, z e ≤ b e
    let bound (R S : Multiset (Multiset E)) :=
      ∀ (b : E → ℕ) (f : Ω → E → ℕ), R.sum = S.sum → R.sum.Nodup →
        (∀ r ∈ R, ∀ s ∈ S, Set.Subsingleton {e | e ∈ r ∧ e ∈ s}) →
        margin (R + S) b N → (∀ i, legal R.sum (R + S) b (f i)) →
        (∀ z, legal R.sum (R + S) b z → ∃ i, ∀ e ∈ R.sum, f i e = z e) →
        C ^ (R.card + S.card) ≤ ∑ i, (R.sum.map fun e => w (b e) (f i e)).prod
    (∀ R S, (∀ t ∈ R + S, t.card ≤ 3) → bound R S) → ∀ R S, bound R S := by
  classical
  intro margin legal bound base
  apply reduce_arity bound base
  · intro R S h b f hRS hnd simple hcap hf hall
    have h' := h b f hRS.symm (hRS ▸ hnd)
    have symmSimple : ∀ s ∈ S, ∀ r ∈ R, Set.Subsingleton {e | e ∈ s ∧ e ∈ r} :=
      fun s hs r hr _ he _ hd => simple _ hr _ hs ⟨he.2,he.1⟩ ⟨hd.2,hd.1⟩
    simpa only [add_comm S R, ← hRS, add_comm S.card R.card] using
      h' symmSimple (by simpa only [add_comm S R] using hcap)
         (by simpa only [add_comm S R, ← hRS] using hf)
         (by simpa only [add_comm S R, ← hRS] using hall)
  · intro R S a d V _ ih b f hRS hnd simple hcap hf hall
    let U : Multiset E := a ::ₘ d ::ₘ 0
    let K := (U + V) ::ₘ R
    have hK : K = (a ::ₘ d ::ₘ V) ::ₘ R := by simp [K, U]
    rw [← hK] at hRS hnd simple hcap hf hall ⊢
    change K.sum = S.sum at hRS
    change K.sum.Nodup at hnd
    change margin (K + S) b N at hcap
    change ∀ i, legal K.sum (K + S) b (f i) at hf
    change ∀ z, legal K.sum (K + S) b z → ∃ i, ∀ e ∈ K.sum, f i e = z e at hall
    change C ^ (K.card + S.card) ≤ ∑ i, (K.sum.map fun e => w (b e) (f i e)).prod
    obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset K.sum.toFinset
    obtain ⟨y, hy⟩ := Infinite.exists_notMem_finset (insert x K.sum.toFinset)
    simp only [mem_toFinset] at hx
    simp only [Finset.mem_insert, mem_toFinset, not_or] at hy
    let L := (x ::ₘ U) ::ₘ (y ::ₘ V) ::ₘ R
    let T := (x ::ₘ y ::ₘ 0) ::ₘ S
    have hL : L.sum = x ::ₘ y ::ₘ K.sum := by simp [L, K, add_assoc, add_left_comm, Multiset.cons_swap]
    have hT : T.sum = L.sum := by simp [T, hL, hRS]
    have hxys : L.sum.Nodup := by
      simpa [hL, Multiset.nodup_cons, Ne.symm hy.1, hx, hy.2] using hnd
    have hleg {t : Multiset E} (ht : t ∈ K + S) {e : E} (he : e ∈ t) : e ∈ K.sum := by
      rcases Multiset.mem_add.mp ht with h | h
      · obtain ⟨q, eq⟩ := Multiset.exists_cons_of_mem h
        simp [eq, he]
      · obtain ⟨q, eq⟩ := Multiset.exists_cons_of_mem h
        simp [hRS, eq, he]
    have huv : U + V ∈ K + S := by simp [K]
    have hu {e : E} (he : e ∈ U) : e ∈ K.sum :=
      hleg huv (Multiset.mem_add.mpr (Or.inl he))
    have hv {e : E} (he : e ∈ V) : e ∈ K.sum :=
      hleg huv (Multiset.mem_add.mpr (Or.inr he))
    have stillSimple : ∀ r ∈ L, ∀ s ∈ T, Set.Subsingleton {e | e ∈ r ∧ e ∈ s} := by
      intro r hr s hs
      have alone : ¬ (x ∈ r ∧ y ∈ r) := by
        intro ⟨h1,h2⟩
        rcases Multiset.mem_cons.mp hr with rfl | hr
        · rcases Multiset.mem_cons.mp h2 with eq | hu'
          · exact hy.1 eq
          · exact hy.2 (hu hu')
        rcases Multiset.mem_cons.mp hr with rfl | hr
        · rcases Multiset.mem_cons.mp h1 with eq | hv'
          · exact hy.1 eq.symm
          · exact hx (hv hv')
        · exact hx (hleg (by simp [K, hr] : r ∈ K+S) h1)
      rcases Multiset.mem_cons.mp hs with rfl | hs
      · intro e he d hd
        have h1 := he.2
        have h2 := hd.2
        simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at h1 h2
        rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
        · rfl
        · exact False.elim (alone ⟨he.1,hd.1⟩)
        · exact False.elim (alone ⟨hd.1,he.1⟩)
        · rfl
      · have original {e : E} (he : e ∈ s) : e ≠ x ∧ e ≠ y := by
          have h := hleg (by simp [hs] : s ∈ K+S) he
          exact ⟨fun eq => hx (eq ▸ h), fun eq => hy.2 (eq ▸ h)⟩
        have contains : ∃ t ∈ K, ∀ e ∈ r, e ∈ s → e ∈ t := by
          rcases Multiset.mem_cons.mp hr with rfl | hr
          · refine ⟨U+V, by simp [K], ?_⟩
            intro e he h
            exact Multiset.mem_add.mpr (Or.inl ((Multiset.mem_cons.mp he).resolve_left (original h).1))
          rcases Multiset.mem_cons.mp hr with rfl | hr
          · refine ⟨U+V, by simp [K], ?_⟩
            intro e he h
            exact Multiset.mem_add.mpr (Or.inr ((Multiset.mem_cons.mp he).resolve_left (original h).2))
          · exact ⟨r, by simp [K,hr], fun _ he _ => he⟩
        obtain ⟨t, ht, inc⟩ := contains
        exact fun _ he _ hd => simple t ht s hs ⟨inc _ he.1 he.2,he.2⟩ ⟨inc _ hd.1 hd.2,hd.2⟩
    let ext (z : E → ℕ) (e : E) :=
      if e = x then (V.map z).sum else if e = y then (U.map z).sum else z e
    have ex (z : E → ℕ) : ext z x = (V.map z).sum := by simp [ext]
    have ey (z : E → ℕ) : ext z y = (U.map z).sum := by simp [ext, hy.1]
    have eo (z : E → ℕ) {e : E} (he : e ∈ K.sum) : ext z e = z e := by
      have hx' : e ≠ x := fun h => hx (h ▸ he)
      have hy' : e ≠ y := fun h => hy.2 (h ▸ he)
      simp [ext, hx', hy']
    have oldmap (z : E → ℕ) {t : Multiset E} (ht : ∀ e ∈ t, e ∈ K.sum) :
        t.map (ext z) = t.map z := Multiset.map_congr rfl fun e he => eo z (ht e he)
    have transport (z : E → ℕ) (m : ℕ) (hz : margin (K+S) z m) :
        margin (L+T) (ext z) m := by
      have hs := hz (U+V) huv
      simp only [Multiset.map_add, Multiset.sum_add] at hs
      intro t ht
      simp only [L, T, Multiset.mem_add, Multiset.mem_cons] at ht
      rcases ht with (rfl | rfl | hr) | (rfl | hc)
      · simpa [ex, oldmap z (fun _ he => hu he), add_comm] using hs
      · simpa [ey, oldmap z (fun _ he => hv he)] using hs
      · have h : t ∈ K+S := by simp [K, hr]
        rw [oldmap z (fun _ he => hleg h he)]
        exact hz t h
      · simpa [ex, ey, add_comm] using hs
      · have h : t ∈ K+S := by simp [hc]
        rw [oldmap z (fun _ he => hleg h he)]
        exact hz t h
    have sumle {u : Multiset E} (z : E → ℕ) (h : ∀ e ∈ u, z e ≤ b e) :
        (u.map z).sum ≤ (u.map b).sum := Multiset.sum_map_le_sum_map _ _ h
    have lifts (i : Ω) : legal L.sum (L+T) (ext b) (ext (f i)) := by
      obtain ⟨hm, hb⟩ := hf i
      refine ⟨transport _ _ hm, ?_⟩
      intro e he
      rw [hL] at he
      simp only [Multiset.mem_cons] at he
      rcases he with rfl | rfl | ho
      · simp only [ex]
        exact sumle _ fun e he => hb e (hv he)
      · simp only [ey]
        exact sumle _ fun e he => hb e (hu he)
      · simpa only [eo _ ho] using hb e ho
    have covers (z : E → ℕ) (hz : legal L.sum (L+T) (ext b) z) :
        ∃ i, ∀ e ∈ L.sum, ext (f i) e = z e := by
      obtain ⟨hm, hb⟩ := hz
      have h1 := hm (x ::ₘ U) (by simp [L])
      have h2 := hm (y ::ₘ V) (by simp [L])
      have h3 := hm (x ::ₘ y ::ₘ 0) (by simp [T])
      simp only [Multiset.map_cons, Multiset.map_zero, Multiset.sum_cons,
        Multiset.sum_zero, add_zero] at h1 h2 h3
      have old : legal K.sum (K+S) b z := by
        refine ⟨?_, ?_⟩
        · intro t ht
          simp only [K, Multiset.mem_add, Multiset.mem_cons] at ht
          rcases ht with (rfl | hr) | hc
          · rw [Multiset.map_add, Multiset.sum_add]
            omega
          · exact hm _ (by simp [L, hr])
          · exact hm _ (by simp [T, hc])
        · intro e he
          simpa only [eo _ he] using hb e (by simp [hL, he])
      obtain ⟨i, hi⟩ := hall z old
      refine ⟨i, ?_⟩
      intro e he
      simp only [hL, Multiset.mem_cons] at he
      rcases he with rfl | rfl | ho
      · rw [ex, Multiset.map_congr (s := V) rfl (fun e he => hi _ (hv he))]
        change (V.map z).sum = _
        omega
      · rw [ey, Multiset.map_congr (s := U) rfl (fun e he => hi _ (hu he))]
        change (U.map z).sum = _
        omega
      · exact (eo _ ho).trans (hi _ ho)
    have hw (i : Ω) : (L.sum.map (fun e => w (ext b e) (ext (f i) e))).prod =
        C ^ 2 * (K.sum.map fun e => w (b e) (f i e)).prod := by
      have h1 := hcap _ huv
      have h2 := (hf i).1 _ huv
      simp only [Multiset.map_add, Multiset.sum_add] at h1 h2
      have huv' := recip _ _ _ _ (by omega : (V.map b).sum + (U.map b).sum = N)
        (by omega : (V.map (f i)).sum + (U.map (f i)).sum = M)
        (sumle _ fun e he => (hf i).2 e (hv he))
        (sumle _ fun e he => (hf i).2 e (hu he))
      have htail : K.sum.map (fun e => w (ext b e) (ext (f i) e)) =
          K.sum.map (fun e => w (b e) (f i e)) :=
        Multiset.map_congr rfl fun e he => by simp only [eo _ he]
      simp only [hL, Multiset.map_cons, Multiset.prod_cons, ex, ey, htail, ← mul_assoc, huv']
    have lifted := ih x y (ext b) (fun i => ext (f i)) hT.symm hxys stillSimple
      (transport _ _ hcap) lifts covers
    change C ^ (L.card + T.card) ≤
      ∑ i, (L.sum.map fun e => w (ext b e) (ext (f i) e)).prod at lifted
    have count : L.card + T.card = 2 + (K.card + S.card) := by
      simp [L, T, K]
      omega
    rw [count, pow_add] at lifted
    simp_rw [hw, ← Finset.mul_sum] at lifted
    exact (le_of_mul_le_mul_left lifted (by positivity : 0 < C ^ 2))

private theorem locate_leg {E : Type} {R : Multiset (Multiset E)} {e : E} :
    e ∈ R.sum → ∃ t ∈ R, e ∈ t := by
  induction R using Multiset.induction with
  | empty => simp
  | cons r R ih =>
    rw [Multiset.sum_cons]
    intro he
    rcases Multiset.mem_add.mp he with h | h
    · exact ⟨r, by simp, h⟩
    · obtain ⟨t, ht, he⟩ := ih h
      exact ⟨t, by simp [ht], he⟩

/-- Complementing a legal assignment preserves its weight and interchanges
the two quotas. Every cell and its complement fit in the corresponding margins. -/
private theorem minority_suffices (half : H1) (other : H2) (M N : ℕ)
    (hM : 0 < M) (hMN : M < N) (E Ω : Type) [Fintype Ω] (R S : Multiset (Multiset E))
    (b : E → ℕ) (f : Ω → E → ℕ) :
    let margin (z : E → ℕ) (m : ℕ) := ∀ t ∈ R + S, (t.map z).sum = m
    let legal (m : ℕ) (z : E → ℕ) := margin z m ∧ ∀ e ∈ R.sum, z e ≤ b e
    R.sum = S.sum → R.sum.Nodup →
    (∀ r ∈ R, ∀ s ∈ S, Set.Subsingleton {e | e ∈ r ∧ e ∈ s}) → margin b N →
    (∀ t ∈ R + S, t.card ≤ 3) → (∀ i, legal M (f i)) →
    (∀ z, legal M z → ∃ i, ∀ e ∈ R.sum, f i e = z e) →
    (N.choose M : ℚ) ^ (R.card + S.card) ≤
      ∑ i, (R.sum.map fun e => (N.choose M : ℚ) *
        ((b e).choose (f i e) : ℚ) / ((N - b e).choose (M - f i e) : ℚ)).prod := by
  intro margin legal both nd simple cap small hf cover
  by_cases eq : 2*M=N
  · exact half M N hM hMN eq E Ω R S b f both nd simple cap small hf cover
  by_cases lt : 2*M<N
  · exact other M N hM hMN lt E Ω R S b f both nd simple cap small hf cover
  let flip (z : E → ℕ) := fun e => b e - z e
  have leg {t : Multiset E} (ht : t ∈ R+S) {e : E} (he : e ∈ t) : e ∈ R.sum := by
    rcases Multiset.mem_add.mp ht with h | h
    · obtain ⟨q, eq⟩ := Multiset.exists_cons_of_mem h
      simp [eq, he]
    · obtain ⟨q, eq⟩ := Multiset.exists_cons_of_mem h
      simp [both, eq, he]
  have flipLegal {m : ℕ} {z : E → ℕ} (hz : legal m z) : legal (N-m) (flip z) := by
    refine ⟨?_, fun _ _ => Nat.sub_le _ _⟩
    intro t ht
    exact (Multiset.sum_map_tsub t (fun _ he => hz.2 _ (leg ht he))).trans
      (by rw [cap _ ht, hz.1 _ ht])
  have bound_entry {m : ℕ} {z : E → ℕ} (hz : legal m z) {e : E} (he : e ∈ R.sum) : z e ≤ m := by
    obtain ⟨t, ht, he⟩ := locate_leg he
    obtain ⟨q, eq⟩ := Multiset.exists_cons_of_mem he
    have h := hz.1 t (Multiset.mem_add.mpr (Or.inl ht))
    simp [eq] at h
    omega
  have surj (z : E → ℕ) (hz : legal (N-M) z) : ∃ i, ∀ e ∈ R.sum, flip (f i) e = z e := by
    have inv := flipLegal hz
    rw [show N-(N-M)=M by omega] at inv
    obtain ⟨i,hi⟩ := cover _ inv
    refine ⟨i, fun e he => ?_⟩
    change b e - f i e = z e
    rw [hi e he]
    dsimp [flip]
    have := hz.2 _ he
    omega
  have result := other (N-M) N (by omega) (by omega) (by omega) E Ω R S b
    (fun i => flip (f i)) both nd simple cap small (fun i => flipLegal (hf i)) surj
  have term (i : Ω) :
      (R.sum.map fun e => (N.choose (N-M) : ℚ) * ((b e).choose (flip (f i) e) : ℚ) /
        ((N-b e).choose (N-M-flip (f i) e) : ℚ)) =
      (R.sum.map fun e => (N.choose M : ℚ) * ((b e).choose (f i e) : ℚ) /
        ((N-b e).choose (M-f i e) : ℚ)) := by
    apply Multiset.map_congr rfl
    intro e he
    have ha := bound_entry (hf i) he
    have hd := bound_entry (flipLegal (hf i)) he
    change b e - f i e ≤ N-M at hd
    have hb := (hf i).2 e he
    have den := Nat.choose_symm_of_eq_add (a := N-M-(b e-f i e)) (b := M-f i e)
      (n := N-b e) (by omega)
    simp only [flip, Nat.choose_symm hMN.le, Nat.choose_symm hb, den]
  simp_rw [term, Nat.choose_symm hMN.le] at result
  exact result

private theorem singleton_sum {α β : Type} [Fintype α] (g : α → β) :
    ((Finset.univ : Finset α).val.map g) = ∑ i, ({g i} : Multiset β) := by
  rw [← Multiset.sum_map_singleton ((Finset.univ : Finset α).val.map g), Multiset.map_map]
  rfl

open OMA.S_mo_198423

theorem main : H1 → H2 → type_of% @OMA.S_mo_198423.main := by
  classical
  intro half other k M N _ hM hMN B hB
  let E := (Fin k × Fin k) ⊕ ℕ
  let Ω := ↥(lowerMatrices M B)
  let edge : Fin k × Fin k → E := Sum.inl
  let row (i : Fin k) := (Finset.univ : Finset (Fin k)).val.map (fun j => edge (i,j))
  let col (j : Fin k) := (Finset.univ : Finset (Fin k)).val.map (fun i => edge (i,j))
  let R := (Finset.univ : Finset (Fin k)).val.map row
  let S := (Finset.univ : Finset (Fin k)).val.map col
  let b : E → ℕ := Sum.elim (fun p => B p.1 p.2) (fun _ => 0)
  let f (a : Ω) : E → ℕ := Sum.elim (fun p => (a.val p.1 p.2).val) (fun _ => 0)
  let C : ℚ := N.choose M
  let w (u s : ℕ) := C * (u.choose s : ℚ) / ((N-u).choose (M-s) : ℚ)
  have hC : 0 < C := by
    dsimp [C]
    exact_mod_cast Nat.choose_pos hMN.le
  have grid : R.sum = (Finset.univ : Finset (Fin k × Fin k)).val.map edge := by
    change (∑ i, row i) = _
    simp_rw [row, singleton_sum]
    rw [Fintype.sum_prod_type]
  have both : R.sum = S.sum := by
    change (∑ i, row i) = ∑ j, col j
    simp_rw [row, col, singleton_sum]
    exact Finset.sum_comm
  have nd : R.sum.Nodup := by
    rw [grid]
    exact Finset.univ.nodup.map (Sum.inl_injective)
  have member (i j : Fin k) : edge (i,j) ∈ R.sum := by simp [grid]
  have simple : ∀ r ∈ R, ∀ s ∈ S, Set.Subsingleton {e | e ∈ r ∧ e ∈ s} := by
    intro r hr s hs
    obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp hr
    obtain ⟨j,_,rfl⟩ := Multiset.mem_map.mp hs
    have cell {e : E} (h1 : e ∈ row i) (h2 : e ∈ col j) : e = edge (i,j) := by
      obtain ⟨l,_,rfl⟩ := Multiset.mem_map.mp h1
      obtain ⟨v,_,h⟩ := Multiset.mem_map.mp h2
      have eq : (v,j) = (i,l) := Sum.inl_injective h
      exact congrArg (fun q => edge (i,q)) (show l=j from (congrArg Prod.snd eq).symm)
    exact fun _ he _ hd => (cell he.1 he.2).trans (cell hd.1 hd.2).symm
  have margin_iff (z : E → ℕ) (m : ℕ) :
      (∀ t ∈ R + S, (t.map z).sum = m) ↔
      hasMargins m (fun i j => z (edge (i,j))) := by
    have rr (i : Fin k) : ((row i).map z).sum = ∑ j, z (edge (i,j)) := by
      simp only [row, Multiset.map_map, Finset.sum_map_val, Function.comp_apply]
    have cc (j : Fin k) : ((col j).map z).sum = ∑ i, z (edge (i,j)) := by
      simp only [col, Multiset.map_map, Finset.sum_map_val, Function.comp_apply]
    constructor
    · intro h
      exact ⟨fun i => (rr i).symm.trans (h _ (by simp [R])),
        fun j => (cc j).symm.trans (h _ (by simp [S]))⟩
    · rintro ⟨hr,hc⟩ t ht
      rcases Multiset.mem_add.mp ht with h | h
      · obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp h
        exact (rr i).trans (hr i)
      · obtain ⟨j,_,rfl⟩ := Multiset.mem_map.mp h
        exact (cc j).trans (hc j)
  have memA (A : Ω) : hasMargins M (fun i j => (A.val i j).val) ∧
      ∀ i j, (A.val i j).val ≤ B i j := by
    simpa [lowerMatrices] using A.property
  have collapse := subcubic_suffices (E := E) (Ω := Ω) M N C hC w
    (fun _ _ _ _ h1 h2 h3 h4 => complementary_weights h1 h2 h3 h4 C)
  have bound := collapse (by
    intro r s small bb ff hrs hn hs hm hleg hsur
    exact minority_suffices half other M N hM hMN E Ω r s bb ff hrs hn hs hm small hleg hsur)
    R S b f both nd simple ((margin_iff b N).mpr hB)
    (by
      intro A
      refine ⟨(margin_iff _ _).mpr (memA A).1, ?_⟩
      intro e he
      rw [grid] at he
      obtain ⟨⟨i,j⟩,_,rfl⟩ := Multiset.mem_map.mp he
      exact (memA A).2 i j)
    (by
      rintro z ⟨hm,hb⟩
      have hm' := (margin_iff _ _).mp hm
      have zle (i j : Fin k) : z (edge (i,j)) ≤ M := by
        rw [← hm'.1 i]
        exact Finset.single_le_sum (f := fun l => z (edge (i,l)))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      let A (i j : Fin k) : Fin (M+1) := ⟨_,Nat.lt_succ_of_le (zle i j)⟩
      have hA : A ∈ lowerMatrices M B := by
        simp only [lowerMatrices, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hm', fun i j => hb _ (member i j)⟩
      refine ⟨⟨A,hA⟩, ?_⟩
      intro e he
      rw [grid] at he
      obtain ⟨⟨i,j⟩,_,rfl⟩ := Multiset.mem_map.mp he
      rfl)
  let wt (A : Fin k → Fin k → Fin (M+1)) :=
    ∏ i, ∏ j, ((B i j).choose (A i j).val : ℚ) /
      ((N-B i j).choose (M-(A i j).val) : ℚ)
  have weights (A : Ω) : (R.sum.map fun e => w (b e) (f A e)).prod =
      C ^ (k*k) * wt A.val := by
    rw [grid, Multiset.map_map, Finset.prod_map_val, Fintype.prod_prod_type]
    simp [w, b, f, edge, wt, mul_div_assoc, Finset.prod_mul_distrib,
      pow_mul]
  have rc : R.card + S.card = 2*k := by simp [R, S, two_mul]
  change C ^ (R.card + S.card) ≤ ∑ A : Ω, (R.sum.map fun e => w (b e) (f A e)).prod at bound
  simp_rw [rc, weights, ← Finset.mul_sum] at bound
  have total : (∑ A : Ω, wt A.val) = ∑ A ∈ lowerMatrices M B, wt A :=
    Finset.sum_coe_sort _ _
  change C ^ (2 * (k : ℤ) - (k : ℤ)^2) ≤ ∑ A ∈ lowerMatrices M B, wt A
  rw [← total, zpow_sub₀ hC.ne', show (2:ℤ) * (k:ℤ) = ((2*k : ℕ) : ℤ) by push_cast; ring,
    show (k:ℤ)^2 = ((k*k : ℕ) : ℤ) by push_cast; ring, zpow_natCast, zpow_natCast]
  exact (div_le_iff₀ (pow_pos hC _)).mpr (by simpa [mul_comm] using bound)

end OMA.R_mo_198423_R1
