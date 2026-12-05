import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-!
A finite certificate for the branch beginning at 67 with residual factors {5, 11, 13, 61, 67}.
The certificate verifies 250 states, with at most 30 successor steps along any path.
Each nonterminal state records a cutoff, horizon, rational charges and proper divisors.
The subset-doubling argument follows @itsrainingmani's proof of
Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H2.
-/

namespace OMA.Residue67

open Finset

private def composite (ds : List ℕ) (q : ℕ) : Bool :=
  decide (q < 2) || ds.any (fun d => decide (1 < d ∧ d < q ∧ q % d = 0))

private theorem composite_not_prime {ds : List ℕ} {q : ℕ} (h : composite ds q = true) :
    ¬ q.Prime := by
  intro hp
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact (not_lt_of_ge hp.two_le) (of_decide_eq_true h)
  · obtain ⟨d, _, hd⟩ := List.any_eq_true.mp h
    obtain ⟨hlo, hhi, hmod⟩ := of_decide_eq_true hd
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega

private def mersenneExponents : Finset ℕ := {2, 3, 5, 7, 13, 17, 19, 31}

private theorem other_mersennes (k : Fin 61) (hk : k.val ∉ mersenneExponents) :
    composite [3, 7, 23, 47, 31, 233, 223, 13367, 431, 2351, 127, 6361, 179951]
      (2 ^ k.val - 1) = true := by
  revert k
  decide +kernel

private def excluded : Finset ℕ := {23, 137, 547}

private def candidate (k : ℕ) (U : Finset ℕ) : ℕ :=
  2 ^ k * (∏ f ∈ U, f) - 1

private def cost (H : ℕ) (weights : List (ℕ × ℚ)) (f : ℕ) : ℚ :=
  (weights.lookup f).getD (2 / ((H : ℚ) - 1))

private def obligations (ds : List ℕ) (b z H : ℕ) (U : Finset ℕ) (price : ℚ)
    (keys : List (ℕ × Finset ℕ)) (k q : ℕ) : Prop :=
  (q < z ∨ H < q ∨ U = ∅ ∨ 2 / ((q : ℚ) - 1) ≤ price ∨ composite ds q = true) ∧
  (q ≤ b ∨ z ≤ q ∨ q ∈ excluded ∨ (k, U) ∈ keys ∨ composite ds q = true)

private instance (ds : List ℕ) (b z H : ℕ) (U : Finset ℕ) (price : ℚ)
    (keys : List (ℕ × Finset ℕ)) (k q : ℕ) : Decidable (obligations ds b z H U price keys k q) := by
  unfold obligations
  infer_instance

/-- After a candidate exceeds the horizon or satisfies the charge bound above the cutoff,
all later doublings satisfy the same condition. -/
private def scan (ds : List ℕ) (b z H : ℕ) (U : Finset ℕ) (price : ℚ)
    (keys : List (ℕ × Finset ℕ)) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | fuel + 1, k, a =>
    let q := a - 1
    if H < q then true
    else if z ≤ q ∧ (U = ∅ ∨ 1 < q ∧ 2 / ((q : ℚ) - 1) ≤ price) then true
    else decide (obligations ds b z H U price keys k q) &&
      scan ds b z H U price keys fuel (k + 1) (2 * a)

private theorem scan_sound (ds : List ℕ) (b z H : ℕ) (U : Finset ℕ) (price : ℚ)
    (keys : List (ℕ × Finset ℕ)) (fuel k a j : ℕ)
    (hs : scan ds b z H U price keys fuel k a = true)
    (hj : j < fuel) (hhigh : 2 ^ j * a - 1 ≤ H) :
    obligations ds b z H U price keys (k + j) (2 ^ j * a - 1) := by
  induction fuel generalizing k a j with
  | zero => omega
  | succ fuel ih =>
    have hle : a - 1 ≤ 2 ^ j * a - 1 := Nat.sub_le_sub_right
      (by simpa using Nat.mul_le_mul_right a (Nat.one_le_pow j 2 (by decide))) 1
    simp only [scan] at hs
    split at hs
    · omega
    split at hs
    · rename_i h
      refine ⟨?_, Or.inr (Or.inl (h.1.trans hle))⟩
      rcases h.2 with hempty | ⟨hp, hcost⟩
      · exact Or.inr (Or.inr (Or.inl hempty))
      · apply Or.inr
        apply Or.inr
        apply Or.inr
        apply Or.inl
        apply le_trans _ hcost
        apply div_le_div_of_nonneg_left (by norm_num)
        · have hq : (1 : ℚ) < (a - 1 : ℕ) := by exact_mod_cast hp
          linarith
        · exact sub_le_sub_right (by exact_mod_cast hle) _
    · simp only [Bool.and_eq_true] at hs
      obtain ⟨hh, hn⟩ := hs
      cases j with
      | zero => simpa using of_decide_eq_true hh
      | succ j =>
        have hpow : 2 ^ (j + 1) * a = 2 ^ j * (2 * a) := by rw [pow_succ, Nat.mul_assoc]
        rw [hpow] at hhigh ⊢
        have h := ih (k + 1) (2 * a) j hn (by omega) hhigh
        simpa only [Nat.add_assoc, Nat.add_comm 1 j] using h

private def sortFactors (s : Multiset ℕ) : List ℕ :=
  Quot.liftOn s (List.insertionSort (· ≥ ·)) fun a b h =>
    ((List.perm_insertionSort (· ≥ ·) a).trans
      (h.trans (List.perm_insertionSort (· ≥ ·) b).symm)).eq_of_pairwise' (r := (· ≥ ·))
        (List.pairwise_insertionSort _ a) (List.pairwise_insertionSort _ b)

private theorem sortFactors_eq (s : Multiset ℕ) : sortFactors s = s.sort (· ≥ ·) :=
  Quot.inductionOn s fun xs => (List.mergeSort_eq_insertionSort (· ≥ ·) xs).symm

/-- All extensions of a partial product above the horizon can be skipped. -/
private def scanSubsets (H : ℕ) (check : Finset ℕ → ℕ → Bool) :
    List ℕ → Finset ℕ → ℕ → Bool
  | [], V, p => if H < 2 * p - 1 then true else check V p
  | f :: fs, V, p =>
    if H < 2 * p - 1 then true
    else scanSubsets H check fs V p && scanSubsets H check fs (insert f V) (f * p)

private theorem scanSubsets_sound (H : ℕ) (check : Finset ℕ → ℕ → Bool)
    (xs : List ℕ) (hnodup : xs.Nodup) (hpos : ∀ f ∈ xs, 1 ≤ f)
    (U V : Finset ℕ) (hU : U ⊆ xs.toFinset) (hd : Disjoint xs.toFinset V)
    (hbound : 2 * (∏ f ∈ U ∪ V, f) - 1 ≤ H)
    (hc : scanSubsets H check xs V (∏ f ∈ V, f) = true) :
    check (U ∪ V) (∏ f ∈ U ∪ V, f) = true := by
  induction xs generalizing U V with
  | nil =>
    have : U = ∅ := by simpa using hU
    subst U
    simp only [empty_union] at hbound ⊢
    simpa only [scanSubsets, if_neg (not_lt_of_ge hbound)] using hc
  | cons f fs ih =>
    obtain ⟨hf, hfs⟩ := List.nodup_cons.mp hnodup
    have hprod : (∏ f ∈ V, f) ≤ ∏ f ∈ U ∪ V, f := by
      apply Finset.prod_le_prod_of_subset_of_one_le' subset_union_right
      intro i hi hnot
      exact hpos _ (List.mem_toFinset.mp (hU ((mem_union.mp hi).resolve_right hnot)))
    have hV : 2 * (∏ f ∈ V, f) - 1 ≤ H :=
      (Nat.sub_le_sub_right (Nat.mul_le_mul_left 2 hprod) 1).trans hbound
    simp only [scanSubsets, if_neg (not_lt_of_ge hV), Bool.and_eq_true] at hc
    have hpos' : ∀ i ∈ fs, 1 ≤ i := fun i hi => hpos i (List.mem_cons_of_mem _ hi)
    have htaild : Disjoint fs.toFinset V := Finset.disjoint_left.mpr fun i hi =>
      Finset.disjoint_left.mp hd (List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_toFinset.mp hi)))
    by_cases hmem : f ∈ U
    · have hnotV : f ∉ V := Finset.disjoint_left.mp hd (by simp)
      have hd' : Disjoint fs.toFinset (insert f V) := Finset.disjoint_left.mpr fun i hi => by
        simp only [mem_insert, not_or]
        refine ⟨?_, Finset.disjoint_left.mp htaild hi⟩
        rintro rfl
        exact hf (List.mem_toFinset.mp hi)
      have hU' : U.erase f ⊆ fs.toFinset := by
        intro i hi
        obtain ⟨hne, hiU⟩ := mem_erase.mp hi
        exact List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hU hiU))).resolve_left hne)
      have hset : U.erase f ∪ insert f V = U ∪ V := by
        rw [union_insert, ← insert_union, insert_erase hmem]
      have hresult := ih hfs hpos' (U.erase f) (insert f V) hU' hd'
        (by rwa [hset]) (by simpa only [prod_insert hnotV] using hc.2)
      simpa only [hset] using hresult
    · have hU' : U ⊆ fs.toFinset := by
        intro i hi
        exact List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hU hi))).resolve_left
          (fun heq => hmem (heq ▸ hi)))
      exact ih hfs hpos' U V hU' htaild hbound hc.1

private theorem scanFinset_sound (H : ℕ) (check : Finset ℕ → ℕ → Bool)
    (X : Finset ℕ) (hpos : ∀ f ∈ X, 1 ≤ f) (U : Finset ℕ) (hU : U ∈ X.powerset)
    (hbound : 2 * (∏ f ∈ U, f) - 1 ≤ H)
    (hc : scanSubsets H check (sortFactors X.val) ∅ 1 = true) :
    check U (∏ f ∈ U, f) = true := by
  have h := scanSubsets_sound H check (X.sort (· ≥ ·)) (sort_nodup _ _)
    (fun f hf => hpos f (by simpa only [mem_sort] using hf)) U ∅
    (by simpa only [sort_toFinset] using mem_powerset.mp hU) (by simp)
    (by simpa only [union_empty] using hbound) (by simpa only [sortFactors_eq, sort_val, prod_empty] using hc)
  simpa only [union_empty] using h

private def subsetObligations (ds : List ℕ) (b z H : ℕ) (w : ℕ → ℚ)
    (keys : List (ℕ × Finset ℕ)) (U : Finset ℕ) (p : ℕ) : Prop :=
  (let q := 6 * p - 1
   q < min (b+1) z ∨ max (z-1) H < q ∨ q % 2097152 ≠ 1 ∨ composite ds q = true) ∧
  scan ds b z H U (∑ f ∈ U, w f) keys ((H+1).log2+1) 1 (2 * p) = true

private instance (ds : List ℕ) (b z H : ℕ) (w : ℕ → ℚ)
    (keys : List (ℕ × Finset ℕ)) (U : Finset ℕ) (p : ℕ) :
    Decidable (subsetObligations ds b z H w keys U p) := by
  unfold subsetObligations
  infer_instance

private structure State where
  level : ℕ
  lower : ℕ
  D : ℕ
  factors : Finset ℕ

private inductive Tree where
  | link
  | tip
  | node (z H e : ℕ) (weights : List (ℕ × ℚ)) (divisors : List ℕ)
      (children : List (ℕ × Finset ℕ × Tree))

set_option synthInstance.maxSize 8192 in
private def localCheck (b D : ℕ) (X : Finset ℕ) (z H e : ℕ) (weights : List (ℕ × ℚ))
    (ds : List ℕ) (keys : List (ℕ × Finset ℕ)) : Bool :=
  let w := cost H weights
  let K := 3 * (∏ f ∈ X, f)
  decide (2 ≤ e ∧ 2 ≤ H ∧ z ≤ H ∧ e ≤ 61 ∧ ((D : ℚ) / K) / 2 ≤ 1 ∧
    (∀ f ∈ X, 1 ≤ f ∧ 2 / ((H : ℚ) - 1) ≤ w f) ∧
    (∀ k ∈ mersenneExponents, k < e → 2 ^ k - 1 < z) ∧
    scanSubsets H (fun U p => decide (subsetObligations ds b z H w keys U p))
      (sortFactors X.val) ∅ 1 = true ∧
    1 / (max 2097153 (min H (6*z-1)) : ℕ) + 8 / (3*((2:ℚ)^e-2)) +
      (∑ f ∈ X, w f) < 1 - ((D : ℚ) / K) / 2 - 1 / (2:ℚ)^100)

private def proper : Tree → Bool
  | .link => false
  | _ => true

private def verify (roots : List State) : ℕ → ℕ → ℕ → Finset ℕ → Tree → Bool
  | 0, _, _, _, _ => false
  | l + 1, b, D, X, .link =>
    roots.any (fun s => decide (l + 1 = s.level ∧ b = s.lower ∧ D = s.D ∧ X = s.factors))
  | _ + 1, _, D, X, .tip => decide (2 * (3 * (∏ f ∈ X, f)) ≤ D)
  | l + 1, b, D, X, .node z H e weights ds children =>
    localCheck b D X z H e weights ds (children.map fun t => (t.1, t.2.1)) &&
      children.all (fun ⟨k, U, subtree⟩ =>
        let y := candidate k U
        verify roots l y (D * 2 ^ k) (insert y (X \ U)) subtree)

private def covered (roots : List State) (s : State) : Prop :=
  ∃ t, proper t = true ∧ verify roots s.level s.lower s.D s.factors t = true

private theorem cutoff_from_certificate (roots : List State)
    (ready : ∀ s ∈ roots, covered roots s) (t : Tree) (htop : proper t = true)
    (ht : verify roots 45 67 16777216 {5, 11, 13, 61, 67} t = true) :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1_H1_R1.H3 := by
  have recover (l b D : ℕ) (X : Finset ℕ) (t : Tree)
      (ht : verify roots l b D X t = true) : covered roots ⟨l, b, D, X⟩ := by
    cases t with
    | tip => exact ⟨_, rfl, ht⟩
    | node => exact ⟨_, rfl, ht⟩
    | link =>
      cases l with
      | zero => simp [verify] at ht
      | succ l =>
        obtain ⟨⟨l', b', D', X'⟩, hs, heq⟩ := List.any_eq_true.mp ht
        change decide (l + 1 = l' ∧ b = b' ∧ D = D' ∧ X = X') = true at heq
        obtain ⟨rfl, rfl, rfl, rfl⟩ := of_decide_eq_true heq
        exact ready _ hs
  let W (l b c D : ℕ) (X : Finset ℕ) := c = 0 ∧ covered roots ⟨l, b, D, X⟩
  refine ⟨W, ⟨rfl, t, htop, ht⟩, ?_, ?_⟩
  · rintro b c D X ⟨_, t, _, h⟩
    simp [verify] at h
  intro l b c D X hW
  obtain ⟨rfl, t, htop, ht⟩ := hW
  cases t with
  | link => simp [proper] at htop
  | tip => exact Or.inl (by simpa [verify] using ht)
  | node z H e weights ds children =>
    simp only [verify, Bool.and_eq_true, localCheck, decide_eq_true_eq] at ht
    obtain ⟨⟨he, hH, hzH, hemax, hr, hfactors, hm, hscan, htail⟩, hchildren⟩ := ht
    have hsubset (U : Finset ℕ) (hU : U ∈ X.powerset)
        (hbound : 2 * (∏ f ∈ U, f) - 1 ≤ H) :
        subsetObligations ds b z H (cost H weights)
          (children.map fun t => (t.1, t.2.1)) U (∏ f ∈ U, f) :=
      of_decide_eq_true (scanFinset_sound H _ X (fun f hf => (hfactors f hf).1) U hU hbound hscan)
    have lookupCase (k : ℕ) (U : Finset ℕ) (hU : U ∈ X.powerset) (hk : 1 ≤ k)
        (hlog : k < (H+1).log2+1) (hwithin : candidate k U ≤ H) :
        obligations ds b z H U (∑ f ∈ U, cost H weights f)
          (children.map fun t => (t.1, t.2.1)) k (candidate k U) := by
      have hpow : 2 ≤ 2 ^ k := by
        simpa using Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hk
      have hbound : 2 * (∏ f ∈ U, f) - 1 ≤ H :=
        (Nat.sub_le_sub_right (Nat.mul_le_mul_right _ hpow) 1).trans hwithin
      have hq := (hsubset U hU hbound).2
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      have hy : 2 ^ j * (2 * (∏ f ∈ U, f)) - 1 ≤ H := by
        simpa only [candidate, pow_succ, Nat.mul_assoc] using hwithin
      have h := scan_sound ds b z H U (∑ f ∈ U, cost H weights f)
        (children.map fun t => (t.1, t.2.1)) _ 1 (2 * (∏ f ∈ U, f)) j
        hq (by omega) hy
      simpa only [candidate, pow_succ, Nat.mul_assoc, Nat.add_comm 1 j] using h
    refine Or.inr ⟨z, H, e, cost H weights, 2/((H:ℚ)-1), he, hH, ?_, le_rfl, (fun f hf => (hfactors f hf).2),
      ?_, ?_, ?_, ?_, ?_⟩
    · simpa using hr
    · intro k
      by_cases hk : k.val ∈ mersenneExponents
      · exact Or.inl (hm k.val hk k.isLt)
      · exact Or.inr (Or.inl (composite_not_prime
          (other_mersennes ⟨k.val, k.isLt.trans_le hemax⟩ hk)))
    · intro j U hU
      dsimp only
      intro hj hlo hhi hmod hprime
      have hj1 : j.val = 1 := by omega
      simp only [hj1, pow_one] at hlo hhi hmod hprime
      have hbound : 2 * (∏ f ∈ U, f) - 1 ≤ H := by
        calc
          _ ≤ 6 * (∏ f ∈ U, f) - 1 :=
            Nat.sub_le_sub_right (Nat.mul_le_mul_right _ (by decide)) _
          _ ≤ H := by simpa only [max_eq_right (show z - 1 ≤ H by omega)] using hhi
      rcases (hsubset U hU hbound).1 with h | h | h | h
      · exact (not_lt_of_ge hlo) h
      · exact (not_lt_of_ge hhi) h
      · exact h hmod
      · exact composite_not_prime h hprime
    · intro k j U hU
      dsimp only
      intro hk hlo hhi hp hn
      have hj : j.val = 0 := by omega
      simp only [hj, pow_zero, Nat.mul_one, Nat.cast_zero, zero_mul, zero_add, ne_eq,
        not_true_eq_false, false_or] at hlo hhi hp hn ⊢
      rcases (lookupCase k.val U hU hk k.isLt hhi).1 with h | h | h | h | h
      · exact False.elim ((not_lt_of_ge hlo) h)
      · exact False.elim ((not_lt_of_ge hhi) h)
      · exact False.elim (hn.ne_empty h)
      · exact h
      · exact False.elim (composite_not_prime h hp)
    · simpa using htail
    · intro k j U hU
      dsimp only
      intro hk hlo hhi hp hn
      have hj : j.val = 0 := by omega
      simp only [hj, pow_zero, Nat.mul_one, Nat.sub_zero] at hlo hhi hp hn ⊢
      have hlog : k.val < (H+1).log2+1 := lt_of_lt_of_le k.isLt (by
        simp only [Nat.log2_eq_log_two]
        exact Nat.succ_le_succ (Nat.log_mono_right (Nat.succ_le_succ hzH)))
      have hwithin : candidate k.val U ≤ H := (le_of_lt hhi).trans hzH
      rcases (lookupCase k.val U hU hk hlog hwithin).2 with h | h | h | h | h
      · exact False.elim ((not_le_of_gt hlo) h)
      · exact False.elim ((not_le_of_gt hhi) h)
      · exact False.elim (hn h)
      · obtain ⟨⟨k', U', subtree⟩, hsub, heq⟩ := List.mem_map.mp h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        exact ⟨rfl, recover _ _ _ _ subtree (List.all_eq_true.mp hchildren _ hsub)⟩
      · exact False.elim (composite_not_prime h hp)

/-- Each reference points to a subtree at the same level, lower bound, power of two and factors. -/
private def state1 : State :=
  ⟨44, 79, 268435456,
    {11, 13, 61, 67, 79}⟩

private def state2 : State :=
  ⟨38, 823, 70368744177664,
    {11, 67, 127, 313, 487, 823}⟩

private def state3 : State :=
  ⟨34, 15583, 4722366482869645213696,
    {11, 127, 823, 2143, 2503, 8191, 15583}⟩

private def state4 : State :=
  ⟨33, 20023, 37778931862957161709568,
    {11, 127, 823, 2143, 8191, 15583, 20023}⟩

private def state5 : State :=
  ⟨31, 94291, 302231454903657293676544,
    {127, 823, 15583, 16381, 20023, 94291}⟩

private def state6 : State :=
  ⟨30, 160183, 2417851639229258349412352,
    {127, 823, 15583, 16381, 94291, 160183}⟩

private def state7 : State :=
  ⟨30, 160183, 79228162514264337593543950336,
    {11, 127, 823, 2143, 15583, 16381, 131071, 160183}⟩

private def state8 : State :=
  ⟨28, 524287, 664613997892457936451903530140172288,
    {127, 2143, 15583, 16381, 131071, 144847, 160183, 524287}⟩

private def state9 : State :=
  ⟨27, 1281463, 5316911983139663491615228241121378304,
    {127, 2143, 15583, 16381, 131071, 144847, 524287, 1281463}⟩

private def state10 : State :=
  ⟨26, 1281463, 10633823966279326983230456482242756608,
    {127, 2143, 15583, 16381, 131071, 144847, 1048573, 1281463}⟩

private def state11 : State :=
  ⟨25, 4194271, 5444517870735015415413993718908291383296,
    {127, 2143, 16381, 144847, 160183, 1048573, 1994623, 4194271}⟩

private def state12 : State :=
  ⟨25, 33292033, 21267647932558653966460912964485513216,
    {2143, 15583, 16381, 144847, 1048573, 1281463, 33292033}⟩

private def state13 : State :=
  ⟨25, 33548287, 21778071482940061661655974875633165533184,
    {127, 2143, 15583, 131071, 144847, 1048573, 1281463, 33548287}⟩

private def state14 : State :=
  ⟨25, 67108351, 5444517870735015415413993718908291383296,
    {127, 2143, 15583, 16381, 144847, 1048573, 1281463, 67108351}⟩

private def state15 : State :=
  ⟨25, 74161663, 5444517870735015415413993718908291383296,
    {127, 2143, 15583, 16381, 131071, 1048573, 1281463, 74161663}⟩

private def state16 : State :=
  ⟨24, 67108351, 174224571863520493293247799005065324265472,
    {2143, 15583, 144847, 1048573, 1281463, 66572383, 67108351}⟩

private def state17 : State :=
  ⟨24, 164027263, 696898287454081973172991196020261297061888,
    {127, 2143, 15583, 16381, 144847, 1048573, 67108351, 164027263}⟩

private def state18 : State :=
  ⟨24, 164027263, 2787593149816327892691964784081045188247552,
    {127, 2143, 15583, 131071, 144847, 1048573, 33548287, 164027263}⟩

private def state19 : State :=
  ⟨24, 557385727, 44601490397061246283071436545296723011960832,
    {15583, 131071, 144847, 1048573, 1281463, 33548287, 557385727}⟩

private def state20 : State :=
  ⟨23, 33554167, 89202980794122492566142873090593446023921664,
    {127, 2143, 144847, 160183, 1048573, 1994623, 33548287, 33554167}⟩

private def state21 : State :=
  ⟨23, 164027263, 356811923176489970264571492362373784095686656,
    {127, 2143, 15583, 16381, 1048573, 67108351, 74161663, 164027263}⟩

private def state22 : State :=
  ⟨23, 1123549183, 1461501637330902918203684832716283019655932542976,
    {127, 15583, 131071, 144847, 1048573, 33548287, 164027263, 1123549183}⟩

private def state23 : State :=
  ⟨23, 2147477503, 5575186299632655785383929568162090376495104,
    {2143, 15583, 16381, 144847, 33292033, 164027263, 2147477503}⟩

private def state24 : State :=
  ⟨23, 2147477503, 5708990770823839524233143877797980545530986496,
    {127, 2143, 15583, 131071, 144847, 33548287, 164027263, 2147477503}⟩

private def state25 : State :=
  ⟨23, 2147483647, 5846006549323611672814739330865132078623730171904,
    {2143, 15583, 16381, 144847, 1048573, 33292033, 164027263, 2147483647}⟩

private def state26 : State :=
  ⟨23, 2147483647, 5986310706507378352962293074805895248510699696029696,
    {127, 2143, 15583, 131071, 144847, 1048573, 33548287, 164027263, 2147483647}⟩

private def state27 : State :=
  ⟨22, 147164551, 713623846352979940529142984724747568191373312,
    {2143, 160183, 1048573, 1994623, 33548287, 33554167, 147164551}⟩

private def state28 : State :=
  ⟨22, 255311743, 11417981541647679048466287755595961091061972992,
    {127, 2143, 144847, 160183, 1048573, 33548287, 33554167, 255311743}⟩

private def state29 : State :=
  ⟨22, 557385727, 730750818665451459101842416358141509827966271488,
    {15583, 16381, 1048573, 67108351, 74161663, 164027263, 557385727}⟩

private def state30 : State :=
  ⟨22, 1123549183, 11692013098647223345629478661730264157247460343808,
    {15583, 144847, 1048573, 66572383, 67108351, 164027263, 1123549183}⟩

private def state31 : State :=
  ⟨22, 1123549183, 187072209578355573530071658587684226515959365500928,
    {127, 15583, 16381, 1048573, 67108351, 74161663, 164027263, 1123549183}⟩

private def state32 : State :=
  ⟨22, 1186586623, 182687704666362864775460604089535377456991567872,
    {2143, 15583, 1048573, 66572383, 67108351, 164027263, 1186586623}⟩

private def state33 : State :=
  ⟨22, 2147477503, 730750818665451459101842416358141509827966271488,
    {127, 2143, 15583, 16381, 67108351, 74161663, 164027263, 2147477503}⟩

private def state34 : State :=
  ⟨22, 2147477503, 46768052394588893382517914646921056628989841375232,
    {127, 2143, 15583, 131071, 33548287, 164027263, 1186586623, 2147477503}⟩

private def state35 : State :=
  ⟨22, 2147483647, 49039857307708443467467104868809893875799651909875269632,
    {127, 2143, 15583, 131071, 1048573, 33548287, 164027263, 1186586623, 2147483647}⟩

private def state36 : State :=
  ⟨22, 2147483647, 3138550867693340381917894711603833208051177722232017256448,
    {127, 15583, 131071, 144847, 1048573, 33548287, 164027263, 1123549183, 2147483647}⟩

private def state37 : State :=
  ⟨21, 255311743, 5846006549323611672814739330865132078623730171904,
    {127, 2143, 160183, 1048573, 33548287, 33554167, 74161663, 255311743}⟩

private def state38 : State :=
  ⟨21, 557385727, 93536104789177786765035829293842113257979682750464,
    {160183, 1048573, 1994623, 33548287, 33554167, 74161663, 557385727}⟩

private def state39 : State :=
  ⟨21, 2147477503, 5846006549323611672814739330865132078623730171904,
    {127, 2143, 15583, 16381, 74161663, 164027263, 536866807, 2147477503}⟩

private def state40 : State :=
  ⟨21, 2147483647, 6129982163463555433433388108601236734474956488734408704,
    {127, 2143, 15583, 16381, 1048573, 74161663, 164027263, 536866807, 2147483647}⟩

private def state41 : State :=
  ⟨21, 4261412863, 1645504557321206042154969182557350504982735865633579863348609024,
    {2143, 15583, 131071, 1048573, 33548287, 164027263, 1186586623, 2147483647, 4261412863}⟩

private def state42 : State :=
  ⟨21, 9418531327, 1606938044258990275541962092341162602522202993782792835301376,
    {15583, 131071, 1048573, 33548287, 164027263, 1123549183, 2147483647, 9418531327}⟩

private def state43 : State :=
  ⟨21, 9492692983, 374144419156711147060143317175368453031918731001856,
    {127, 2143, 15583, 131071, 33548287, 164027263, 2147477503, 9492692983}⟩

private def state44 : State :=
  ⟨21, 9492692983, 392318858461667547739736838950479151006397215279002157056,
    {127, 2143, 15583, 131071, 1048573, 33548287, 164027263, 2147483647, 9492692983}⟩

private def state45 : State :=
  ⟨20, 1114771453, 187072209578355573530071658587684226515959365500928,
    {160183, 1048573, 1994623, 33548287, 33554167, 74161663, 1114771453}⟩

private def state46 : State :=
  ⟨20, 1123549183, 766247770432944429179173513575154591809369561091801088,
    {127, 160183, 1048573, 1994623, 33548287, 74161663, 1073733343, 1123549183}⟩

private def state47 : State :=
  ⟨20, 1123549183, 3064991081731777716716694054300618367237478244367204352,
    {127, 160183, 1048573, 33548287, 33554167, 74161663, 255311743, 1123549183}⟩

private def state48 : State :=
  ⟨20, 2147477503, 11972621413014756705924586149611790497021399392059392,
    {127, 2143, 160183, 33548287, 33554167, 74161663, 255311743, 2147477503}⟩

private def state49 : State :=
  ⟨20, 2147483647, 12554203470773361527671578846415332832204710888928069025792,
    {127, 2143, 160183, 1048573, 33548287, 33554167, 74161663, 255311743, 2147483647}⟩

private def state50 : State :=
  ⟨20, 4261412863, 196159429230833773869868419475239575503198607639501078528,
    {2143, 15583, 16381, 74161663, 164027263, 536866807, 2147477503, 4261412863}⟩

private def state51 : State :=
  ⟨20, 4261412863, 205688069665150755269371147819668813122841983204197482918576128,
    {2143, 15583, 16381, 1048573, 74161663, 164027263, 536866807, 2147483647, 4261412863}⟩

private def state52 : State :=
  ⟨19, 2147477503, 6129982163463555433433388108601236734474956488734408704,
    {160183, 1994623, 33548287, 74161663, 557385727, 1073733343, 2147477503}⟩

private def state53 : State :=
  ⟨19, 4261412863, 401734511064747568885490523085290650630550748445698208825344,
    {2143, 160183, 33548287, 33554167, 74161663, 255311743, 2147477503, 4261412863}⟩

private def state54 : State :=
  ⟨19, 4261412863, 421249166674228746791672110734681729275580381602196445017243910144,
    {2143, 160183, 1048573, 33548287, 33554167, 74161663, 255311743, 2147483647, 4261412863}⟩

private def state55 : State :=
  ⟨19, 5248876543, 392318858461667547739736838950479151006397215279002157056,
    {127, 2143, 33548287, 33554167, 74161663, 255311743, 2147477503, 5248876543}⟩

private def state56 : State :=
  ⟨18, 2147477503, 12259964326927110866866776217202473468949912977468817408,
    {160183, 1994623, 33548287, 74161663, 1073733343, 1114771453, 2147477503}⟩

private def state57 : State :=
  ⟨18, 32679903103, 3291009114642412084309938365114701009965471731267159726697218048,
    {127, 2143, 160183, 33548287, 33554167, 74161663, 2147477503, 2147483647, 32679903103}⟩

private def state58 : State :=
  ⟨17, 4084987903, 25108406941546723055343157692830665664409421777856138051584,
    {160183, 33548287, 74161663, 1073733343, 1114771453, 2147477503, 4084987903}⟩

private def roots : List State := [
  state1, state2, state3, state4, state5, state6, state7, state8,
  state9, state10, state11, state12, state13, state14, state15, state16,
  state17, state18, state19, state20, state21, state22, state23, state24,
  state25, state26, state27, state28, state29, state30, state31, state32,
  state33, state34, state35, state36, state37, state38, state39, state40,
  state41, state42, state43, state44, state45, state46, state47, state48,
  state49, state50, state51, state52, state53, state54, state55, state56,
  state57, state58]

private def subtree1 : Tree :=
  .node 128 512 13 [(61, 1 / 243), (79, 1 / 78)] [3, 5, 11, 7]
    [
      (3, {13}, .node 128 2700 13
        [(61, 1 / 243), (67, 1 / 1071), (79, 1 / 78), (103, 1 / 411)]
        [3, 5, 19, 11, 7]
        [
          (7, ∅, .node 158 1800 13 [(61, 1 / 243), (79, 1 / 315), (103, 1 / 411)] [3, 5, 19, 7, 11]
            [
              (1, {79}, .node 488 2700 13 [(61, 1 / 975), (67, 1 / 1071), (103, 1 / 411)] [3, 5, 19, 11]
                [
                  (1, {157}, .node 824 6000 13
                    [(61, 1 / 975), (67, 1 / 1071), (313, 1 / 1251)]
                    [3, 5, 7, 19, 17]
                    [
                      (3, {61}, .node 824 100000 13
                        [(67, 1 / 1071), (103, 1 / 6591), (313, 1 / 1251), (487, 1 / 7791)]
                        [3, 5, 7, 19, 17, 23, 37]
                        [(3, {103}, .link)]),
                      (3, {103}, .node 824 65536 13
                        [(61, 1 / 975), (67, 1 / 1071), (313, 1 / 1251)]
                        [3, 5, 7, 17, 29, 37] [])
                    ]),
                  (3, {61}, .node 488 6000 13
                    [(67, 1 / 1071), (103, 1 / 411), (157, 1 / 2511)]
                    [3, 5, 19, 17, 7] [])
                ])
            ])
        ]),
      (7, ∅, .node 128 1800 13 [(13, 1229 / 512715), (61, 1 / 243), (79, 1 / 78)] [3, 5, 19, 7, 11] [])
    ]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private theorem subtree1_valid : covered roots state1 := by
  refine ⟨subtree1, rfl, ?_⟩
  decide +kernel

private def subtree2 : Tree :=
  .node 2504 16000 13 [(487, 1 / 7791)] [3, 5, 7, 23, 17, 29, 37]
    [
      (5, {67}, .node 2504 40000 13 [(487, 1 / 7791)] [3, 5, 7, 17, 29, 37, 47]
        [
          (3, {313}, .node 8192 180000 17 [(487, 1 / 7791), (2503, 1 / 10011)] [3, 5, 7, 29, 17, 37]
            [
              (13, ∅, .node 16382 180000 17 [(11, 1 / 85710), (487, 1 / 85710), (2503, 1 / 10011)] [3, 7, 5]
                [
                  (5, {487}, .link),
                  (1, {8191}, .node 20024 180000 17 [(11, 1 / 85710), (487, 1 / 85710)] [3, 7, 5, 181]
                    [
                      (3, {2503}, .node 20024 300000 17
                        [(11, 214289 / 12856457145), (20023, 1 / 80091)]
                        [3, 7, 5, 23, 19, 181] [])
                    ])
                ])
            ])
        ]),
      (3, {313}, .node 2504 40000 13
        [(67, 1 / 17151), (487, 1 / 7791), (2503, 1 / 10011)]
        [3, 5, 7, 17, 29, 13, 37] [])
    ]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private theorem subtree2_valid : covered roots state2 := by
  refine ⟨subtree2, rfl, ?_⟩
  decide +kernel

private def subtree3 : Tree :=
  .node 20024 180000 17 [] [3, 7, 5, 29]
    [
      (1, {8191}, .node 20024 600000 17 [(11, 1 / 94290), (2143, 1 / 94290)] [3, 7, 5, 229, 181, 19, 29]
        [
          (3, {2503}, .node 144848 3000000 19
            [(11, 1 / 720762), (823, 1 / 842751), (15583, 1 / 997311), (16381, 1 / 720762), (20023, 1 / 80091)]
            [3, 5, 7, 19, 29, 229, 17, 181, 43, 773, 71, 113]
            [
              (2, {11, 2143}, .link),
              (17, ∅, .node 160184 2000000 19
                [(11, 1 / 720762), (823, 1 / 842751), (15583, 1 / 997311), (16381, 1 / 720762)]
                [3, 5, 19, 7, 229, 17, 11, 13, 43, 29, 773, 71, 113]
                [
                  (4, {11, 823}, .node 160184 5000000 19
                    [(15583, 1 / 997311), (20023, 1 / 1281471), (131071, 1 / 2097135)]
                    [3, 5, 19, 11, 17, 223, 233, 13, 113, 7]
                    [
                      (3, {20023}, .node 524288 40000000 31
                        [(15583, 1 / 997311), (16381, 1 / 16774143), (131071, 1 / 2097135), (160183, 1 / 640731)]
                        [3, 5, 113, 19, 11, 7, 17, 223, 233, 13]
                        [(19, ∅, .link)])
                    ]),
                  (3, {20023}, .link)
                ]),
              (4, {11, 823}, .node 160184 2000000 19 [(15583, 1 / 997311)] [3, 5, 19, 17, 113]
                [
                  (3, {20023}, .node 160184 3000000 19
                    [(15583, 1 / 997311), (160183, 1 / 640731)]
                    [3, 5, 19, 17, 233, 113] [])
                ])
            ])
        ]),
      (3, {2503}, .link)
    ]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private theorem subtree3_valid : covered roots state3 := by
  refine ⟨subtree3, rfl, ?_⟩
  decide +kernel

private def subtree4 : Tree :=
  .node 20024 300000 17
    [(11, 1 / 94290), (2143, 1 / 94290), (8191, 1 / 131055), (20023, 1 / 80091)]
    [3, 5, 7, 229, 29] []

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private theorem subtree4_valid : covered roots state4 := by
  refine ⟨subtree4, rfl, ?_⟩
  decide +kernel

private def subtree5 : Tree :=
  .node 160184 2000000 19 [(823, 1 / 842751), (15583, 1 / 997311)] [3, 7, 5, 17, 19, 71]
    [
      (17, ∅, .node 524288 3000000 31
        [(823, 1 / 842751), (15583, 1 / 997311), (20023, 1 / 1281471)]
        [3, 5, 17, 7, 19, 233, 11, 13, 71]
        [
          (3, {20023}, .tip),
          (19, ∅, .node 1048574 12000000 31
            [(823, 1 / 842751), (15583, 1 / 997311), (20023, 1 / 1281471), (131071, 1 / 2097135)]
            [3, 5, 7, 17, 233, 11, 13, 71, 113]
            [
              (1, {524287}, .node 1685504 12000000 31
                [(15583, 1 / 997311), (20023, 1 / 1281471), (131071, 1 / 2097135)]
                [3, 5, 7, 11, 233, 113]
                [
                  (11, {823}, .node 1685504 40000000 31
                    [(15583, 1 / 997311), (16381, 1 / 16774143), (20023, 1 / 1281471), (131071, 1 / 2097135)]
                    [3, 5, 7, 113, 233, 11, 1109] [])
                ])
            ])
        ]),
      (3, {20023}, .link)
    ]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private theorem subtree5_valid : covered roots state5 := by
  refine ⟨subtree5, rfl, ?_⟩
  decide +kernel

private def subtree6 : Tree :=
  .node 524288 2000000 31
    [(823, 1 / 842751), (15583, 1 / 997311), (160183, 1 / 640731)]
    [3, 5, 17, 7, 19, 71]
    [
      (19, ∅, .node 1048574 5000000 31
        [(823, 1 / 842751), (15583, 1 / 997311), (160183, 1 / 640731)]
        [3, 5, 17, 233, 7, 11, 71]
        [
          (1, {524287}, .node 1048574 12000000 31
            [(823, 1 / 842751), (15583, 1 / 997311), (160183, 1 / 640731)]
            [3, 5, 7, 233, 11, 113] [])
        ])
    ]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private theorem subtree6_valid : covered roots state6 := by
  refine ⟨subtree6, rfl, ?_⟩
  decide +kernel

private def subtree7 : Tree :=
  .node 524288 2000000 31
    [(11, 1 / 720762), (823, 1 / 842751), (15583, 1 / 997311), (16381, 1 / 720762), (160183, 1 / 640731)]
    [3, 5, 19, 7, 229, 17, 11, 13, 43, 29, 773, 71, 113]
    [
      (19, ∅, .node 720764 5000000 31
        [(11, 1 / 1508670), (823, 1 / 842751), (2143, 1 / 1508670), (15583, 1 / 997311), (131071, 1 / 2097135), (160183, 1 / 640731), (524287, 1 / 524286)]
        [3, 5, 743, 17, 233, 13, 7, 29, 773, 71, 113]
        [
          (2, {11, 16381}, .node 720764 8000000 31
            [(823, 1 / 842751), (15583, 1 / 997311), (131071, 1 / 2097135), (160183, 1 / 640731), (524287, 1 / 524286)]
            [3, 5, 7, 17, 223, 13, 71] [])
        ])
    ]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private theorem subtree7_valid : covered roots state7 := by
  refine ⟨subtree7, rfl, ?_⟩
  decide +kernel

private def subtree8 : Tree :=
  .node 1994624 12000000 31 [(131071, 1 / 2097135)] [3, 5, 7, 113, 17, 223, 233, 13, 11, 1249]
    [
      (1, {524287}, .node 1994624 80000000 31
        [(16381, 1 / 16774143), (131071, 1 / 2097135), (144847, 1 / 37080831)]
        [3, 5, 7, 113, 11, 223, 139, 233, 79, 13, 1249, 2383]
        [
          (3, {160183}, .link),
          (7, {15583}, .node 4194272 80000000 31
            [(16381, 1 / 16774143), (131071, 46707967 / 1331681263353984), (144847, 1 / 37080831)]
            [3, 5, 7, 113, 11, 223, 233, 71, 79, 13, 2383]
            [(5, {131071}, .link)])
        ]),
      (3, {160183}, .link),
      (7, {15583}, .node 1994624 40000000 31
        [(16381, 1 / 16774143), (131071, 1 / 2097135), (524287, 1 / 8388591)]
        [3, 5, 7, 113, 11, 223, 233, 79] [])
    ]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private theorem subtree8_valid : covered roots state8 := by
  refine ⟨subtree8, rfl, ?_⟩
  decide +kernel

private def subtree9 : Tree :=
  .node 1994624 40000000 31
    [(16381, 1 / 16774143), (131071, 1 / 2097135), (524287, 1 / 8388591)]
    [3, 5, 7, 113, 11, 223, 139, 233, 1249]
    [
      (7, {15583}, .node 4194272 80000000 31
        [(16381, 1 / 16774143), (131071, 46707967 / 1331681263353984), (144847, 1 / 37080831), (524287, 1 / 8388591)]
        [3, 5, 7, 113, 11, 223, 233, 71, 13, 2383]
        [
          (5, {131071}, .node 16777184 150000000 31
            [(16381, 1 / 16774143), (144847, 1 / 37080831), (4194271, 1 / 16777083)]
            [3, 5, 7, 11, 47, 113, 223, 13, 2383]
            [
              (5, {524287}, .node 16777184 500000000 31
                [(16381, 1 / 16774143), (144847, 1 / 37080831), (1281463, 1 / 82013631), (1994623, 1 / 127655871), (4194271, 1 / 16777083)]
                [3, 5, 7, 19, 13, 2383] [])
            ])
        ])
    ]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private theorem subtree9_valid : covered roots state9 := by
  refine ⟨subtree9, rfl, ?_⟩
  decide +kernel

private def subtree10 : Tree :=
  .node 74161664 2000000000 31
    [(127, 13325924 / 1119381322196475), (2143, 1 / 561774591), (144847, 1 / 593293311), (1281463, 1 / 82013631)]
    [3, 5, 7, 11, 31, 113, 13, 47, 223, 139, 233, 1381, 71, 8941, 1249, 2383, 37]
    [
      (7, {15583}, .tip),
      (5, {131071}, .tip),
      (1, {127, 131071}, .link),
      (11, {16381}, .link),
      (5, {127, 16381}, .node 74161664 3000000000 31
        [(2143, 1 / 561774591), (144847, 1 / 593293311), (1048573, 1 / 1073738751), (1281463, 1 / 82013631)]
        [3, 5, 7, 11, 8941, 13, 19, 37]
        [
          (9, {131071}, .link),
          (9, {144847}, .node 164027264 3000000000 31
            [(2143, 1 / 561774591), (1048573, 1 / 1073738751)]
            [3, 5, 7, 11, 8941, 13, 31, 19, 23]
            [
              (7, {1281463}, .node 1123549184 30000000000 31
                [(1048573, 1 / 1073738751)]
                [3, 5, 7, 11, 233, 31, 89, 8941, 13, 61, 19, 191, 23, 2677, 59, 79, 2851]
                [
                  (19, {2143}, .node 2147477504 30000000000 31 [] [3, 5, 7, 89, 13, 61, 191, 2677, 59]
                    [
                      (11, {1048573}, .node 2147477504 80000000000 31
                        [(131071, 1 / 34359476223)]
                        [3, 5, 89, 13, 61, 191, 2677, 59, 7, 29, 113] [])
                    ])
                ])
            ])
        ]),
      (9, {131071}, .link),
      (9, {144847}, .link)
    ]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private theorem subtree10_valid : covered roots state10 := by
  refine ⟨subtree10, rfl, ?_⟩
  decide +kernel

private def subtree11 : Tree :=
  .node 33554168 1200000000 31
    [(127, 1 / 66572382), (2143, 1 / 561774591), (16381, 1 / 66572382), (144847, 1 / 37080831), (1994623, 1 / 127655871)]
    [3, 5, 7, 11, 13, 47, 113, 223, 79, 229, 2383]
    [
      (11, {16381}, .node 33554168 3000000000 31
        [(2143, 2442614273 / 836078588721307137), (144847, 1 / 37080831), (1048573, 1 / 1073738751), (1994623, 1 / 127655871)]
        [3, 5, 7, 13, 229, 31, 397, 1483, 2383, 11, 43, 131]
        [(3, {4194271}, .link)]),
      (3, {4194271}, .node 66572384 2000000000 31
        [(2143, 1442614273 / 557385725721307137), (144847, 1 / 37080831), (1994623, 1 / 127655871), (33554167, 1 / 536866671)]
        [3, 5, 7, 13, 31, 1381, 17, 2383, 11, 43, 131]
        [
          (5, {127, 16381}, .node 74161664 800000000 31 [(1994623, 1 / 127655871)] [3, 5, 7, 13, 17, 19]
            [
              (9, {144847}, .node 74161664 2000000000 31
                [(2143, 1 / 561774591), (1994623, 1 / 127655871), (33554167, 1 / 536866671)]
                [3, 5, 7, 13, 19, 23, 17] [])
            ])
        ])
    ]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private theorem subtree11_valid : covered roots state11 := by
  refine ⟨subtree11, rfl, ?_⟩
  decide +kernel

private def subtree12 : Tree :=
  .node 164027264 30000000000 31
    [(2143, 1 / 561774591), (144847, 1 / 593293311), (1048573, 1 / 1073738751)]
    [3, 5, 7, 31, 89, 1381, 7247, 11, 13, 17, 23, 37, 79]
    [
      (11, {16381}, .tip),
      (9, {144847}, .tip),
      (7, {1281463}, .node 2147483648 30000000000 61
        [(2143, 1 / 4493373822), (16381, 1 / 4493373822)]
        [3, 5, 7, 11, 17, 23, 233, 89, 7247, 151, 59, 79, 2161, 967, 179]
        [
          (19, {2143}, .node 2147483648 50000000000 61 [] [3, 5, 7, 89, 7247, 11, 151, 23, 59, 17, 47, 179]
            [(13, {144847}, .tip), (11, {1048573}, .tip), (31, ∅, .tip)]),
          (13, {144847}, .node 4493373824 80000000000 61
            [(15583, 1 / 32673935742), (16381, 1 / 32673935742), (1186586623, 1 / 4746346491)]
            [3, 5, 7, 11, 23, 31, 89, 7247, 17, 59, 173]
            [
              (11, {1048573}, .node 32673935744 3000000000000 61
                [(164027263, 1 / 167963917311)]
                [3, 5, 7, 11, 17, 89, 53, 31, 19, 18719, 23, 163, 59, 277, 29, 1511, 57839, 2999, 13]
                [
                  (31, ∅, .tip),
                  (7, {2143, 16381}, .tip),
                  (3, {1186586623}, .tip),
                  (7, {15583, 16381}, .tip)
                ]),
              (31, ∅, .node 32673935744 3000000000000 61
                [(164027263, 1 / 167963917311)]
                [3, 5, 7, 17, 11, 19, 89, 13, 23, 53, 31, 18719, 163, 59, 277, 9241, 57839, 67, 2999, 173]
                [
                  (7, {2143, 16381}, .tip),
                  (3, {1186586623}, .tip),
                  (7, {15583, 16381}, .tip)
                ]),
              (7, {2143, 16381}, .node 4493373824 3000000000000 61
                [(164027263, 1 / 167963917311), (1186586623, 1 / 4746346491)]
                [3, 5, 7, 13, 89, 11, 17, 163, 59, 263, 173, 19] [])
            ]),
          (11, {1048573}, .link),
          (31, ∅, .link)
        ])
    ]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private theorem subtree12_valid : covered roots state12 := by
  refine ⟨subtree12, rfl, ?_⟩
  decide +kernel

private def subtree13 : Tree :=
  .node 588658208 8000000000 31
    [(127, 1 / 2130706431), (2143, 1 / 561774591), (144847, 1 / 593293311), (1048573, 1 / 1073738751)]
    [3, 5, 7, 13, 31, 233, 11, 8941, 397, 1483, 137, 2383, 131, 89, 37]
    [
      (9, {131071}, .tip),
      (9, {144847}, .tip),
      (3, {127, 144847}, .node 2147483648 30000000000 61
        []
        [3, 5, 7, 11, 31, 23, 79, 233, 89, 8941, 13, 61, 1483, 24611, 461, 2851]
        [
          (7, {1281463}, .tip),
          (19, {2143}, .tip),
          (11, {1048573}, .node 2147483648 50000000000 61
            []
            [3, 5, 7, 31, 89, 13, 61, 23, 461, 29, 11, 2851, 79, 113]
            [(31, ∅, .tip)]),
          (31, ∅, .node 2147483648 80000000000 61
            [(131071, 1 / 34359476223)]
            [3, 5, 7, 31, 23, 89, 13, 61, 461, 269, 9241, 17, 11, 2851, 103, 79, 113, 173, 317] [])
        ]),
      (7, {1281463}, .link),
      (11, {127, 2143}, .link),
      (5, {127, 144847}, .node 588658208 8000000000 31
        [(2143, 1 / 561774591), (1048573, 1 / 1073738751)]
        [3, 5, 8941, 13, 31, 1483, 7] [])
    ]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private theorem subtree13_valid : covered roots state13 := by
  refine ⟨subtree13, rfl, ?_⟩
  decide +kernel

private def subtree14 : Tree :=
  .node 164027264 1200000000 31
    [(127, 94360576 / 52187523042148011), (2143, 1 / 561774591), (144847, 1 / 593293311), (67108351, 1 / 268433403)]
    [3, 5, 7, 1381, 13, 31, 137, 131, 89]
    [
      (9, {144847}, .node 536866808 5000000000 31
        [(127, 94360576 / 52187523042148011), (2143, 1 / 561774591), (1048573, 1 / 1073738751)]
        [3, 5, 7, 31, 1381, 7247, 13, 23, 137, 131, 89]
        [
          (7, {1281463}, .link),
          (3, {67108351}, .node 536866808 30000000000 31
            [(127, 94360576 / 52187523042148011), (2143, 1 / 561774591), (1048573, 1 / 1073738751)]
            [3, 5, 7, 89, 7247, 11, 31, 23, 2677, 29, 59, 79] [])
        ]),
      (3, {127, 144847}, .node 164027264 2000000000 31
        [(2143, 1 / 561774591), (67108351, 1 / 268433403)]
        [3, 5, 7, 11, 24611]
        [
          (7, {1281463}, .node 164027264 30000000000 31
            [(2143, 1 / 561774591), (1048573, 1 / 1073738751), (67108351, 1 / 268433403)]
            [3, 5, 7, 11, 89, 7247, 24611, 461, 59, 79] [])
        ]),
      (7, {1281463}, .link)
    ]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private theorem subtree14_valid : covered roots state14 := by
  refine ⟨subtree14, rfl, ?_⟩
  decide +kernel

private def subtree15 : Tree :=
  .node 74161664 3000000000 31
    [(2143, 2442614273 / 836078588721307137), (1048573, 1 / 1073738751), (1281463, 1 / 82013631)]
    [3, 5, 7, 13, 1381, 7247, 11, 8941, 23, 137, 131] []

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private theorem subtree15_valid : covered roots state15 := by
  refine ⟨subtree15, rfl, ?_⟩
  decide +kernel

private def subtree16 : Tree :=
  .node 536866808 8000000000 31
    [(2143, 1 / 561774591), (144847, 1 / 593293311), (1048573, 1 / 1073738751)]
    [3, 5, 7, 31, 13, 19]
    [
      (9, {144847}, .tip),
      (7, {1281463}, .node 2147477504 300000000000 31
        []
        [3, 5, 7, 11, 233, 31, 89, 151, 19, 191, 34883, 761, 59, 79, 57839, 2161, 967, 13, 37, 23, 67, 17, 47, 149, 173]
        [
          (3, {67108351}, .tip),
          (19, {2143}, .link),
          (13, {144847}, .link),
          (11, {1048573}, .node 2147483648 30000000000 61
            []
            [3, 5, 31, 89, 151, 191, 761, 59, 29, 11, 967, 13, 17]
            [
              (31, ∅, .node 2147483648 50000000000 61
                []
                [3, 5, 11, 31, 89, 151, 191, 761, 59, 29, 9241, 7, 967, 13, 17, 47] [])
            ])
        ]),
      (3, {67108351}, .node 1123549184 8000000000 31
        [(144847, 1 / 593293311), (1048573, 1 / 1073738751)]
        [3, 5, 233, 31, 29, 79, 2161]
        [
          (19, {2143}, .node 1123549184 30000000000 31
            [(144847, 1 / 593293311), (1048573, 1 / 1073738751)]
            [3, 5, 89, 31, 191, 59, 7] [])
        ])
    ]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private theorem subtree16_valid : covered roots state16 := by
  refine ⟨subtree16, rfl, ?_⟩
  decide +kernel

private def subtree17 : Tree :=
  .node 164027264 2000000000 31
    [(127, 94360576 / 52187523042148011), (2143, 1 / 561774591), (144847, 1 / 593293311), (67108351, 1 / 268433403)]
    [3, 5, 7, 137, 131] []

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private theorem subtree17_valid : covered roots state17 := by
  refine ⟨subtree17, rfl, ?_⟩
  decide +kernel

private def subtree18 : Tree :=
  .node 2147483648 30000000000 61
    [(127, 27645367169 / 35319492448822683585)]
    [3, 5, 7, 13, 11, 23, 17, 233, 31, 89, 8941, 61, 151, 1483, 59, 137, 131, 79, 2851, 2161, 967]
    [
      (11, {127, 2143}, .tip),
      (5, {127, 144847}, .tip),
      (19, {2143}, .link),
      (13, {144847}, .node 4261412864 50000000000 61
        [(127, 1 / 8522760702), (131071, 1 / 8522760702), (1186586623, 1 / 4746346491)]
        [3, 5, 7, 23, 11, 31, 89, 13, 59, 17, 71, 3079, 2851]
        [
          (11, {1048573}, .link),
          (31, ∅, .link),
          (25, {127}, .node 4261412864 80000000000 61
            [(131071, 1 / 34359476223), (1186586623, 1 / 4746346491)]
            [3, 5, 7, 23, 31, 89, 13, 61, 59, 11, 103, 113, 173] [])
        ]),
      (11, {1048573}, .link),
      (31, ∅, .link)
    ]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private theorem subtree18_valid : covered roots state18 := by
  refine ⟨subtree18, rfl, ?_⟩
  decide +kernel

private def subtree19 : Tree :=
  .node 1114771454 8000000000 31
    [(144847, 1 / 593293311), (1048573, 1 / 1073738751)]
    [3, 5, 8941, 13, 31, 1483]
    [
      (1, {557385727}, .node 1114771454 30000000000 31
        [(144847, 1 / 593293311), (1048573, 1 / 1073738751)]
        [3, 5, 89, 13, 61, 31, 23, 223] [])
    ]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private theorem subtree19_valid : covered roots state19 := by
  refine ⟨subtree19, rfl, ?_⟩
  decide +kernel

private def subtree20 : Tree :=
  .node 255311744 1200000000 31
    [(127, 94360576 / 52187523042148011), (2143, 1 / 561774591), (144847, 1 / 593293311), (33554167, 1 / 536866671)]
    [3, 5, 7, 13, 31, 397, 1483, 17, 2383, 11, 43, 131, 83]
    [
      (9, {144847}, .node 1123549184 8000000000 31
        [(127, 1 / 2130706431), (160183, 1 / 2624438271), (1048573, 1 / 1073738751), (1994623, 1 / 2042493951)]
        [3, 5, 7, 17, 233, 13, 1483, 23, 43, 131, 83, 53]
        [
          (7, {1994623}, .link),
          (11, {127, 2143}, .link),
          (5, {33554167}, .node 1123549184 30000000000 31
            [(127, 1 / 2130706431), (160183, 1 / 2624438271), (1048573, 1 / 1073738751), (1994623, 1 / 2042493951)]
            [3, 5, 17, 31, 23, 2677, 7, 53]
            [(19, {2143}, .link)]),
          (19, {2143}, .node 1123549184 30000000000 31
            [(127, 1 / 2130706431), (160183, 1 / 2624438271), (1048573, 1 / 1073738751), (1994623, 1 / 2042493951)]
            [3, 5, 7, 23, 17, 2677] [])
        ]),
      (3, {127, 144847}, .link),
      (7, {1994623}, .link)
    ]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private theorem subtree20_valid : covered roots state20 := by
  refine ⟨subtree20, rfl, ?_⟩
  decide +kernel

private def subtree21 : Tree :=
  .node 2147477504 30000000000 31
    [(127, 1 / 2130706431), (2143, 1 / 4493373822), (16381, 1 / 4493373822)]
    [3, 5, 7, 11, 23, 233, 89, 7247, 761, 2677, 59, 17, 137, 131, 79]
    [
      (3, {67108351}, .node 2147483648 300000000000 61
        [(127, 1 / 2130706431), (2143, 1 / 4493373822), (16381, 1 / 4493373822)]
        [3, 5, 7, 11, 23, 59, 233, 89, 7247, 2677, 29, 17, 71, 79, 173]
        [
          (11, {127, 2143}, .tip),
          (19, {2143}, .node 4261412864 300000000000 61
            [(127, 1 / 17042530302), (16381, 1 / 17042530302), (1123549183, 1 / 71907147711)]
            [3, 5, 7, 11, 59, 89, 7247, 2677, 71, 23, 17, 701, 173]
            [(11, {1048573}, .tip), (31, ∅, .tip), (25, {127}, .tip)]),
          (11, {1048573}, .link),
          (31, ∅, .link)
        ]),
      (11, {127, 2143}, .link),
      (19, {2143}, .link),
      (11, {1048573}, .link)
    ]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private theorem subtree21_valid : covered roots state21 := by
  refine ⟨subtree21, rfl, ?_⟩
  decide +kernel

private def subtree22 : Tree :=
  .node 2354632832 300000000000 61
    [(127, 1 / 2130706431), (131071, 1 / 34359476223), (1123549183, 1 / 71907147711)]
    [3, 5, 7, 89, 11, 13, 61, 151, 23, 677, 59, 71, 113, 17, 47, 149, 173, 509]
    [
      (13, {144847}, .tip),
      (11, {1048573}, .node 9418531328 300000000000 61
        [(131071, 1 / 34359476223), (1123549183, 1 / 71907147711)]
        [3, 5, 7, 17, 11, 23, 89, 13, 61, 151, 677, 59, 29, 1511, 71, 37, 3079, 210437, 809, 113, 47, 149, 509]
        [
          (31, ∅, .tip),
          (7, {127, 144847}, .tip),
          (25, {127}, .tip),
          (9, {127, 131071}, .node 8522760704 300000000000 61
            [(1123549183, 1 / 71907147711)]
            [3, 5, 11, 151, 23, 677, 59, 7, 29, 1511, 17, 47, 149] []),
          (9, {127, 144847}, .node 9418531328 300000000000 61
            [(131071, 1 / 34359476223), (1123549183, 1 / 71907147711)]
            [3, 5, 11, 61, 23, 677, 59, 29, 1511, 17, 113] [])
        ]),
      (31, ∅, .link),
      (7, {127, 144847}, .node 2354632832 300000000000 61
        [(131071, 1 / 34359476223), (1123549183, 1 / 71907147711)]
        [3, 5, 7, 13, 89, 11, 61, 23, 677, 59, 5233, 157, 113, 173] [])
    ]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private theorem subtree22_valid : covered roots state22 := by
  refine ⟨subtree22, rfl, ?_⟩
  decide +kernel

private def subtree23 : Tree :=
  .node 2147483648 30000000000 61
    [(2143, 1 / 4493373822), (16381, 1 / 4493373822)]
    [3, 5, 11, 89, 151, 23, 59, 29, 967, 17, 179]
    [
      (31, ∅, .node 4493373824 50000000000 61
        []
        [3, 5, 11, 7, 31, 89, 151, 23, 59, 29, 9241, 967, 13, 17, 47, 179]
        [
          (7, {2143, 16381}, .node 4493373824 300000000000 61
            []
            [3, 5, 17, 89, 11, 151, 59, 29, 1511, 7, 47, 149] [])
        ])
    ]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private theorem subtree23_valid : covered roots state23 := by
  refine ⟨subtree23, rfl, ?_⟩
  decide +kernel

private def subtree24 : Tree :=
  .node 2147483648 80000000000 61
    [(127, 77645367169 / 94185313198822683585), (131071, 1 / 34359476223)]
    [3, 5, 13, 17, 31, 89, 61, 151, 23, 59, 29, 11, 7, 2851, 103, 967, 37, 113, 47]
    [
      (31, ∅, .node 2354632832 300000000000 61
        [(127, 1 / 2130706431), (131071, 1 / 34359476223)]
        [3, 5, 17, 7, 11, 13, 31, 89, 61, 151, 23, 677, 59, 29, 1511, 9241, 71, 57839, 2851, 103, 967, 37, 11839, 113, 47, 149, 509]
        [
          (7, {127, 144847}, .node 2354632832 300000000000 61
            [(131071, 1 / 34359476223)]
            [3, 5, 7, 11, 13, 31, 89, 61, 23, 677, 59, 29, 1511, 9241, 17, 5233, 157, 57839, 103, 11839, 113] [])
        ])
    ]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private theorem subtree24_valid : covered roots state24 := by
  refine ⟨subtree24, rfl, ?_⟩
  decide +kernel

private def subtree25 : Tree :=
  .node 2147483648 50000000000 61
    [(2143, 1 / 4493373822), (16381, 1 / 4493373822)]
    [3, 5, 11, 23, 89, 151, 7, 59, 9241, 967, 17, 47, 179] []

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private theorem subtree25_valid : covered roots state25 := by
  refine ⟨subtree25, rfl, ?_⟩
  decide +kernel

private def subtree26 : Tree :=
  .node 2147483648 300000000000 61
    [(127, 297645367169 / 353194924498822683585), (131071, 1 / 34359476223)]
    [3, 5, 7, 17, 11, 13, 23, 31, 89, 61, 151, 677, 59, 9241, 57839, 2851, 103, 967, 37, 67, 11839, 113, 47, 149, 173, 509] []

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private theorem subtree26_valid : covered roots state26 := by
  refine ⟨subtree26, rfl, ?_⟩
  decide +kernel

private def subtree27 : Tree :=
  .node 255311744 2000000000 31
    [(2143, 1 / 561774591), (33554167, 1 / 536866671)]
    [3, 5, 7, 1483, 11, 24611, 17]
    [
      (7, {1994623}, .node 255311744 8000000000 31
        [(2143, 1 / 561774591), (160183, 1 / 2624438271), (1048573, 1 / 1073738751), (33554167, 1 / 536866671)]
        [3, 5, 7, 1483, 11, 24611, 17] [])
    ]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private theorem subtree27_valid : covered roots state27 := by
  refine ⟨subtree27, rfl, ?_⟩
  decide +kernel

private def subtree28 : Tree :=
  .node 255311744 2000000000 31
    [(127, 94360576 / 52187523042148011), (2143, 1 / 561774591), (144847, 1 / 593293311), (33554167, 1 / 536866671)]
    [3, 5, 7, 1483, 131, 17] []

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private theorem subtree28_valid : covered roots state28 := by
  refine ⟨subtree28, rfl, ?_⟩
  decide +kernel

private def subtree29 : Tree :=
  .node 2147483648 30000000000 61 [] [3, 5, 7, 89, 7247, 11, 761, 23, 2677, 59, 79]
    [
      (1, {557385727}, .node 2147483648 80000000000 61
        [(15583, 1 / 32673935742), (16381, 1 / 32673935742)]
        [3, 5, 7, 11, 89, 7247, 761, 2677, 59, 223, 173]
        [(11, {1048573}, .tip), (31, ∅, .tip)]),
      (11, {1048573}, .node 2147483648 30000000000 61 [] [3, 5, 89, 11, 761, 2677, 59, 79, 29]
        [
          (31, ∅, .node 2147483648 300000000000 61
            [(15583, 1 / 32673935742), (16381, 1 / 32673935742)]
            [3, 5, 7, 11, 89, 761, 2677, 59, 79, 431, 29, 1511, 9241, 17] [])
        ]),
      (31, ∅, .node 2147483648 30000000000 61 [] [3, 5, 89, 11, 761, 2677, 59, 79, 9241] [])
    ]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private theorem subtree29_valid : covered roots state29 := by
  refine ⟨subtree29, rfl, ?_⟩
  decide +kernel

private def subtree30 : Tree :=
  .node 2147483648 30000000000 61 [] [3, 5, 7, 89, 151, 191, 761, 59, 17]
    [
      (13, {144847}, .tip),
      (11, {1048573}, .node 143814295424 300000000000 61
        []
        [3, 5, 7, 11, 31, 223, 89, 151, 191, 34883, 761, 59, 29, 1511, 17, 47, 149]
        [
          (31, ∅, .tip),
          (7, {1123549183}, .node 143814295424 300000000000 61 [] [3, 1511, 5] [])
        ]),
      (31, ∅, .node 143814295424 300000000000 61
        []
        [3, 5, 7, 11, 17, 31, 223, 89, 151, 191, 34883, 761, 59, 9241, 47, 149, 173]
        [(7, {1123549183}, .node 143814295424 300000000000 61 [] [3, 5] [])])
    ]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private theorem subtree30_valid : covered roots state30 := by
  refine ⟨subtree30, rfl, ?_⟩
  decide +kernel

private def subtree31 : Tree :=
  .node 2147477504 50000000000 31 [(127, 1 / 2130706431)] [3, 5, 7, 11, 89, 7247, 761, 2677, 59]
    [
      (11, {1048573}, .node 2147483648 30000000000 61
        [(127, 1 / 2130706431)]
        [3, 5, 89, 11, 761, 2677, 59, 7, 29]
        [
          (31, ∅, .node 2147483648 30000000000 61
            [(127, 1 / 2130706431)]
            [3, 5, 89, 11, 761, 2677, 59, 7, 29, 9241] [])
        ])
    ]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private theorem subtree31_valid : covered roots state31 := by
  refine ⟨subtree31, rfl, ?_⟩
  decide +kernel

private def subtree32 : Tree :=
  .node 2147483648 50000000000 61 [(1186586623, 1 / 4746346491)] [3, 5, 7, 11, 31, 89, 191, 761, 59, 23]
    [
      (11, {1048573}, .node 9492692984 300000000000 61
        []
        [3, 5, 7, 11, 31, 89, 191, 34883, 761, 59, 17, 29, 1511, 57839]
        [
          (31, ∅, .tip),
          (3, {1186586623}, .node 9492692984 3000000000000 61
            [(67108351, 1 / 1099503222783), (164027263, 1 / 167963917311)]
            [3, 5, 7, 11, 17, 31, 34883, 2393, 18583, 59, 29, 1511, 57839, 53, 127] [])
        ]),
      (31, ∅, .node 9492692984 300000000000 61
        []
        [3, 5, 7, 11, 17, 31, 89, 191, 34883, 761, 59, 9241, 57839, 23, 67, 173]
        [
          (3, {1186586623}, .node 9492692984 3000000000000 61
            [(67108351, 1 / 1099503222783), (164027263, 1 / 167963917311)]
            [3, 5, 7, 11, 17, 19, 31, 13, 34883, 2393, 18583, 59, 57839, 53, 67, 127, 173] [])
        ])
    ]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private theorem subtree32_valid : covered roots state32 := by
  refine ⟨subtree32, rfl, ?_⟩
  decide +kernel

private def subtree33 : Tree :=
  .node 2147477504 50000000000 31
    [(127, 1 / 2130706431), (2143, 1 / 4493373822), (16381, 1 / 4493373822)]
    [3, 5, 11, 89, 761, 2677, 59, 29, 17] []

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private theorem subtree33_valid : covered roots state33 := by
  refine ⟨subtree33, rfl, ?_⟩
  decide +kernel

private def subtree34 : Tree :=
  .node 9492692984 80000000000 61
    [(127, 1 / 35672686590), (2143, 1 / 35672686590), (131071, 1 / 34359476223)]
    [3, 5, 7, 17, 23, 11, 31, 89, 13, 61, 59, 29, 71, 3079, 2851, 113]
    [
      (31, ∅, .tip),
      (25, {127}, .node 68718952448 5000000000000 61
        [(15583, 1 / 1045565912640), (131071, 1 / 549751619583), (33548287, 1 / 1045565912640), (164027263, 1 / 167963917311)]
        [3, 5, 7, 11, 13, 31, 23, 89, 61, 677, 59, 17, 277, 29, 1511, 57839, 53, 103, 3727, 11839, 1087, 113]
        [(3, {1186586623}, .tip), (19, {131071}, .tip)]),
      (9, {127, 131071}, .node 9492692984 300000000000 61
        []
        [3, 5, 7, 17, 31, 11, 23, 677, 59, 29, 1511, 57839, 11839]
        [
          (3, {1186586623}, .node 9492692984 30000000000000 61
            [(15583, 1 / 1045565912640), (33548287, 1 / 1045565912640), (164027263, 1 / 167963917311)]
            [3, 5, 7, 17, 23, 11, 31, 677, 59, 29, 1511, 19, 57839, 53, 11839, 1087, 1231] [])
        ]),
      (3, {1186586623}, .link)
    ]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private theorem subtree34_valid : covered roots state34 := by
  refine ⟨subtree34, rfl, ?_⟩
  decide +kernel

private def subtree35 : Tree :=
  .node 9492692984 300000000000 61
    [(127, 1 / 35672686590), (2143, 1 / 35672686590), (131071, 1 / 34359476223)]
    [3, 5, 7, 17, 11, 23, 31, 89, 13, 61, 677, 59, 9241, 71, 3079, 809, 2851, 113, 173]
    [
      (25, {127}, .link),
      (9, {127, 131071}, .node 9492692984 300000000000 61
        []
        [3, 5, 7, 17, 31, 11, 23, 677, 59, 57839, 67, 11839, 173]
        [
          (3, {1186586623}, .node 9492692984 30000000000000 61
            [(15583, 1 / 1045565912640), (1048573, 1 / 4398033928191), (33548287, 1 / 1045565912640), (164027263, 1 / 167963917311)]
            [3, 5, 7, 17, 19, 23, 31, 11, 13, 677, 59, 57839, 53, 67, 1847, 11839, 1087, 983579, 173] [])
        ]),
      (3, {1186586623}, .link)
    ]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private theorem subtree35_valid : covered roots state35 := by
  refine ⟨subtree35, rfl, ?_⟩
  decide +kernel

private def subtree36 : Tree :=
  .node 9418531328 300000000000 61
    [(131071, 1 / 34359476223), (1123549183, 1 / 71907147711)]
    [3, 5, 7, 17, 11, 23, 89, 13, 61, 151, 677, 59, 9241, 71, 37, 3079, 210437, 809, 113, 47, 149, 173, 509]
    [
      (7, {127, 144847}, .tip),
      (25, {127}, .tip),
      (9, {127, 131071}, .node 8522760704 300000000000 61
        [(1123549183, 1 / 71907147711)]
        [3, 5, 7, 17, 11, 151, 23, 677, 59, 47, 149, 173] []),
      (9, {127, 144847}, .link)
    ]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private theorem subtree36_valid : covered roots state36 := by
  refine ⟨subtree36, rfl, ?_⟩
  decide +kernel

private def subtree37 : Tree :=
  .node 2147483648 300000000000 61
    [(127, 1 / 2130706431), (160183, 1 / 2624438271), (255311743, 1 / 16339951551)]
    [3, 5, 7, 17, 23, 233, 31, 1483, 677, 79, 2677, 131, 53, 67, 11839]
    [
      (11, {127, 2143}, .tip),
      (5, {33554167}, .node 32679903104 300000000000 61
        [(127, 1 / 35672686590), (2143, 1 / 35672686590)]
        [3, 5, 7, 17, 23, 11, 31, 967, 677, 2677, 83, 131, 3079, 701, 53, 13]
        [
          (19, {2143}, .tip),
          (11, {1048573}, .tip),
          (31, ∅, .tip),
          (25, {127}, .tip),
          (15, {160183}, .tip),
          (7, {255311743}, .node 32679903104 800000000000 61
            [(127, 1 / 35672686590), (2143, 1 / 35672686590), (160183, 1 / 335927137716), (1048573, 1 / 335927137716)]
            [3, 5, 7, 13, 17, 967, 677, 11] [])
        ]),
      (19, {2143}, .link),
      (11, {1048573}, .link),
      (31, ∅, .link)
    ]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private theorem subtree37_valid : covered roots state37 := by
  refine ⟨subtree37, rfl, ?_⟩
  decide +kernel

private def subtree38 : Tree :=
  .node 2147477504 30000000000 31
    [(160183, 1 / 2624438271), (1994623, 1 / 2042493951)]
    [3, 5, 23, 1483, 17, 2677, 79]
    [
      (5, {33554167}, .node 2147477504 300000000000 31
        [(160183, 1 / 2624438271), (1994623, 1 / 2042493951)]
        [3, 5, 7, 23, 677, 2677, 79, 431, 17]
        [
          (1, {557385727}, .node 2147483648 30000000000 61
            [(160183, 1 / 2624438271), (1994623, 1 / 2042493951)]
            [3, 5, 23, 2677, 17, 223]
            [
              (11, {1048573}, .link),
              (31, ∅, .node 4084987904 50000000000 61
                [(160183, 1 / 2624438271)]
                [3, 5, 7, 23, 2677, 17, 223, 9241]
                [
                  (11, {1994623}, .node 4084987904 80000000000 61
                    [(160183, 1 / 2624438271)]
                    [3, 5, 17, 7, 23, 2677, 223, 9241, 11] [])
                ])
            ]),
          (11, {1048573}, .link)
        ]),
      (1, {557385727}, .link),
      (11, {1048573}, .node 2147477504 30000000000 31
        [(160183, 1 / 2624438271), (1994623, 1 / 2042493951)]
        [3, 5, 23, 17, 2677, 79, 29] [])
    ]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private theorem subtree38_valid : covered roots state38 := by
  refine ⟨subtree38, rfl, ?_⟩
  decide +kernel

private def subtree39 : Tree :=
  .node 4261412864 80000000000 61
    [(2143, 1 / 4493373822), (16381, 1 / 4493373822)]
    [3, 5, 17, 11, 59, 89, 2677, 29, 71, 23, 701]
    [
      (31, ∅, .node 8916538682 300000000000 61
        [(127, 1 / 17042530302), (16381, 1 / 17042530302)]
        [3, 5, 7, 11, 59, 17, 31, 89, 2677, 29, 1511, 9241, 71, 23, 701, 57839]
        [
          (25, {127}, .tip),
          (7, {2143, 16381}, .tip),
          (1, {127, 2143, 16381}, .node 8916538682 300000000000 61
            []
            [3, 5, 7, 11, 59, 2677, 29, 1511, 17, 13] [])
        ]),
      (25, {127}, .link)
    ]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private theorem subtree39_valid : covered roots state39 := by
  refine ⟨subtree39, rfl, ?_⟩
  decide +kernel

private def subtree40 : Tree :=
  .node 4261412864 300000000000 61
    [(2143, 1 / 4493373822), (16381, 1 / 4493373822)]
    [3, 5, 7, 17, 11, 59, 23, 89, 2677, 9241, 71, 701, 31, 809, 569, 173]
    [(25, {127}, .link)]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private theorem subtree40_valid : covered roots state40 := by
  refine ⟨subtree40, rfl, ?_⟩
  decide +kernel

private def subtree41 : Tree :=
  .node 68718952448 8000000000000 61
    [(15583, 1 / 1045565912640), (131071, 1 / 549751619583), (33548287, 1 / 1045565912640), (164027263, 1 / 167963917311)]
    [3, 5, 7, 13, 23, 11, 31, 17, 19, 89, 61, 677, 59, 277, 9241, 57839, 53, 103, 3727, 67, 11839, 1087, 113, 173]
    [(3, {1186586623}, .tip), (19, {131071}, .tip)]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private theorem subtree41_valid : covered roots state41 := by
  refine ⟨subtree41, rfl, ?_⟩
  decide +kernel

private def subtree42 : Tree :=
  .node 9418531328 500000000000 61
    [(131071, 1 / 34359476223), (164027263, 1 / 167963917311), (1123549183, 1 / 71907147711)]
    [3, 5, 7, 17, 11, 61, 23, 677, 59, 113, 173] []

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private theorem subtree42_valid : covered roots state42 := by
  refine ⟨subtree42, rfl, ?_⟩
  decide +kernel

private def subtree43 : Tree :=
  .node 9492692984 300000000000 61
    [(127, 1 / 35672686590), (2143, 1 / 35672686590), (131071, 1 / 34359476223)]
    [3, 5, 17, 11, 23, 31, 61, 677, 59, 29, 1511, 809, 7, 113] []

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private theorem subtree43_valid : covered roots state43 := by
  refine ⟨subtree43, rfl, ?_⟩
  decide +kernel

private def subtree44 : Tree :=
  .node 9492692984 300000000000 61
    [(127, 1 / 35672686590), (2143, 1 / 35672686590), (131071, 1 / 34359476223)]
    [3, 5, 17, 7, 11, 23, 31, 61, 677, 59, 809, 113, 173] []

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private theorem subtree44_valid : covered roots state44 := by
  refine ⟨subtree44, rfl, ?_⟩
  decide +kernel

private def subtree45 : Tree :=
  .node 2147477504 300000000000 31
    [(160183, 1 / 2624438271), (1994623, 1 / 2042493951)]
    [3, 5, 7, 23, 677, 17, 79, 2677, 223, 30431]
    [
      (11, {1048573}, .node 2147483648 30000000000 61
        [(160183, 1 / 2624438271), (1994623, 1 / 2042493951)]
        [3, 5, 23, 17, 2677, 223, 29]
        [
          (31, ∅, .node 2147483648 50000000000 61
            [(160183, 1 / 2624438271), (1994623, 1 / 2042493951)]
            [3, 5, 23, 17, 2677, 223, 29, 9241] [])
        ])
    ]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private theorem subtree45_valid : covered roots state45 := by
  refine ⟨subtree45, rfl, ?_⟩
  decide +kernel

private def subtree46 : Tree :=
  .node 2147477504 30000000000 31
    [(127, 1 / 2130706431), (160183, 1 / 2624438271), (1994623, 1 / 2042493951)]
    [3, 5, 7, 23, 2677, 17]
    [
      (11, {1048573}, .node 2147483648 30000000000 61
        [(127, 1 / 2130706431), (160183, 1 / 2624438271), (1994623, 1 / 2042493951)]
        [3, 5, 23, 2677, 17, 7, 29]
        [
          (31, ∅, .node 2147483648 30000000000 61
            [(127, 1 / 2130706431), (160183, 1 / 2624438271), (1994623, 1 / 2042493951)]
            [3, 5, 23, 2677, 17, 7, 29, 9241] [])
        ])
    ]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private theorem subtree46_valid : covered roots state46 := by
  refine ⟨subtree46, rfl, ?_⟩
  decide +kernel

private def subtree47 : Tree :=
  .node 8522758418 300000000000 61
    [(255311743, 1 / 16339951551), (1123549183, 1 / 71907147711)]
    [3, 5, 7, 17, 11, 967, 23, 677, 79, 2677, 83, 131, 3079, 210437, 74887, 701, 31]
    [
      (11, {1048573}, .tip),
      (31, ∅, .tip),
      (25, {127}, .tip),
      (15, {160183}, .tip),
      (1, {127, 33554167}, .node 32679903104 3000000000000 61
        [(160183, 1 / 335927137716), (1048573, 1 / 335927137716), (1123549183, 1 / 71907147711)]
        [3, 5, 7, 23, 967, 13, 677, 2677, 19, 679961, 41]
        [
          (7, {255311743}, .node 335927137718 30000000000000 61
            [(1048573, 1 / 4398033928191), (32679903103, 1 / 2091513798591)]
            [3, 5, 7, 31, 223, 967, 2333, 13, 677, 401, 19, 326147, 23, 2293, 17, 1823]
            [(7, {1123549183}, .tip), (1, {160183, 1048573}, .tip)])
        ])
    ]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private theorem subtree47_valid : covered roots state47 := by
  refine ⟨subtree47, rfl, ?_⟩
  decide +kernel

private def subtree48 : Tree :=
  .node 5248876544 50000000000 61
    [(127, 1 / 8522758416), (33554167, 1 / 8522758416), (255311743, 1 / 16339951551)]
    [3, 5, 7, 31, 23, 2677, 29, 17, 83, 131, 3079, 53]
    [
      (31, ∅, .node 32679903104 300000000000 61
        [(127, 1 / 35672686590), (2143, 1 / 35672686590)]
        [3, 5, 7, 17, 31, 967, 23, 677, 79, 2677, 29, 1511, 9241, 83, 131, 3079, 11, 74887, 701, 53, 13]
        [
          (25, {127}, .tip),
          (15, {160183}, .tip),
          (1, {127, 33554167}, .tip),
          (7, {255311743}, .link)
        ]),
      (25, {127}, .link),
      (15, {160183}, .link)
    ]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private theorem subtree48_valid : covered roots state48 := by
  refine ⟨subtree48, rfl, ?_⟩
  decide +kernel

private def subtree49 : Tree :=
  .node 5248876544 50000000000 61
    [(127, 1 / 8522758416), (33554167, 1 / 8522758416), (255311743, 1 / 16339951551)]
    [3, 5, 7, 23, 31, 2677, 9241, 17, 83, 131, 11, 3079, 53]
    [
      (25, {127}, .link),
      (15, {160183}, .node 5248876544 300000000000 61
        [(127, 1 / 8522758416), (33554167, 1 / 8522758416), (255311743, 1 / 16339951551)]
        [3, 5, 7, 31, 23, 677, 2677, 17, 3079, 67, 11839] [])
    ]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private theorem subtree49_valid : covered roots state49 := by
  refine ⟨subtree49, rfl, ?_⟩
  decide +kernel

private def subtree50 : Tree :=
  .node 4493373824 50000000000 61 [] [3, 5, 7, 11, 59, 31, 89, 2677, 29]
    [
      (7, {2143, 16381}, .node 4493373824 300000000000 61 [] [3, 5, 7, 59, 89, 11, 2677, 29, 1511] [])
    ]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private theorem subtree50_valid : covered roots state50 := by
  refine ⟨subtree50, rfl, ?_⟩
  decide +kernel

private def subtree51 : Tree :=
  .node 4493373824 50000000000 61 [] [3, 5, 7, 11, 59, 31, 89, 2677, 9241, 23]
    [
      (7, {2143, 16381}, .node 4493373824 300000000000 61 [] [3, 5, 7, 59, 89, 11, 2677, 17, 173] [])
    ]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private theorem subtree51_valid : covered roots state51 := by
  refine ⟨subtree51, rfl, ?_⟩
  decide +kernel

private def subtree52 : Tree :=
  .node 2147483648 30000000000 61
    [(160183, 1 / 2624438271), (1994623, 1 / 2042493951)]
    [3, 5, 23, 2677, 79, 17, 29]
    [
      (31, ∅, .node 2147483648 50000000000 61
        [(160183, 1 / 2624438271), (1994623, 1 / 2042493951)]
        [3, 5, 23, 2677, 79, 17, 29, 9241] [])
    ]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private theorem subtree52_valid : covered roots state52 := by
  refine ⟨subtree52, rfl, ?_⟩
  decide +kernel

private def subtree53 : Tree :=
  .node 5248876544 80000000000 61 [(255311743, 1 / 16339951551)] [3, 5, 7, 31, 23, 17, 2677, 29]
    [
      (15, {160183}, .node 5248876544 300000000000 61
        [(255311743, 1 / 16339951551)]
        [3, 5, 7, 17, 31, 23, 677, 79, 2677, 29, 1511, 11839] [])
    ]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private theorem subtree53_valid : covered roots state53 := by
  refine ⟨subtree53, rfl, ?_⟩
  decide +kernel

private def subtree54 : Tree :=
  .node 5248876544 80000000000 61 [(255311743, 1 / 16339951551)] [3, 5, 7, 23, 17, 31, 2677, 9241]
    [
      (15, {160183}, .node 5248876544 300000000000 61
        [(255311743, 1 / 16339951551)]
        [3, 5, 7, 17, 31, 23, 677, 79, 2677, 67, 11839] [])
    ]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private theorem subtree54_valid : covered roots state54 := by
  refine ⟨subtree54, rfl, ?_⟩
  decide +kernel

private def subtree55 : Tree :=
  .node 5248876544 300000000000 61
    [(127, 1 / 8522758416), (33554167, 1 / 8522758416), (255311743, 1 / 16339951551)]
    [3, 5, 7, 31, 23, 677, 2677, 29, 1511, 3079, 11839] []

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private theorem subtree55_valid : covered roots state55 := by
  refine ⟨subtree55, rfl, ?_⟩
  decide +kernel

private def subtree56 : Tree :=
  .node 4084987904 30000000000 61 [(160183, 1 / 2624438271)] [3, 5, 23, 2677, 17, 223, 29]
    [
      (31, ∅, .node 5248876544 50000000000 61 [] [3, 5, 23, 2677, 17, 223, 29, 9241]
        [
          (11, {1994623}, .node 5248876544 300000000000 61
            []
            [3, 5, 7, 17, 967, 23, 677, 2677, 223, 30431, 29, 1511, 9241, 11]
            [(15, {160183}, .tip)]),
          (15, {160183}, .node 5248876544 300000000000 61
            []
            [3, 5, 7, 17, 23, 677, 2677, 223, 30431, 29, 1511] [])
        ]),
      (11, {1994623}, .link)
    ]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private theorem subtree56_valid : covered roots state56 := by
  refine ⟨subtree56, rfl, ?_⟩
  decide +kernel

private def subtree57 : Tree :=
  .node 32679903104 3000000000000 61
    [(127, 1 / 35672686590), (2143, 1 / 35672686590)]
    [3, 5, 7, 17, 967, 677, 79, 19, 1511, 11, 74887, 13] []

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private theorem subtree57_valid : covered roots state57 := by
  refine ⟨subtree57, rfl, ?_⟩
  decide +kernel

private def subtree58 : Tree :=
  .node 4084987904 80000000000 61 [(160183, 1 / 2624438271)] [3, 5, 23, 2677, 17, 223, 29, 11] []

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private theorem subtree58_valid : covered roots state58 := by
  refine ⟨subtree58, rfl, ?_⟩
  decide +kernel

private def certificate : Tree :=
  .node 110 512 7 [(61, 1 / 243)] [3, 11, 5, 7]
    [
      (4, {5}, .link),
      (3, {13}, .node 110 1800 7 [(5, 1361 / 393981), (61, 1 / 243), (103, 1 / 411)] [3, 5, 11, 19, 7]
        [
          (1, {5, 11}, .node 128 512 13 [(61, 1 / 243)] [3, 7, 11, 5]
            [(7, ∅, .node 128 800 13 [(61, 1 / 243)] [3, 7, 5, 11] [])])
        ]),
      (1, {5, 11}, .node 110 800 7 [(61, 1 / 243)] [3, 5, 7, 11] [])
    ]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private theorem certificate_valid :
    verify roots 45 67 16777216 {5, 11, 13, 61, 67} certificate = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem roots_covered : ∀ s ∈ roots, covered roots s := by
  refine List.forall_mem_cons.mpr ⟨subtree1_valid, ?_⟩
  refine List.forall_mem_cons.mpr ⟨subtree2_valid, ?_⟩
  refine List.forall_mem_cons.mpr ⟨subtree3_valid, ?_⟩
  refine List.forall_mem_cons.mpr ⟨subtree4_valid, ?_⟩
  refine List.forall_mem_cons.mpr ⟨subtree5_valid, ?_⟩
  refine List.forall_mem_cons.mpr ⟨subtree6_valid, ?_⟩
  refine List.forall_mem_cons.mpr ⟨subtree7_valid, ?_⟩
  refine List.forall_mem_cons.mpr ⟨subtree8_valid, ?_⟩
  refine List.forall_mem_cons.mpr ⟨subtree9_valid, ?_⟩
  refine List.forall_mem_cons.mpr ⟨subtree10_valid, ?_⟩
  refine List.forall_mem_cons.mpr ⟨subtree11_valid, ?_⟩
  refine List.forall_mem_cons.mpr ⟨subtree12_valid, ?_⟩
  refine List.forall_mem_cons.mpr ⟨subtree13_valid, ?_⟩
  refine List.forall_mem_cons.mpr ⟨subtree14_valid, ?_⟩
  refine List.forall_mem_cons.mpr ⟨subtree15_valid, ?_⟩
  refine List.forall_mem_cons.mpr ⟨subtree16_valid, ?_⟩
  refine List.forall_mem_cons.mpr ⟨subtree17_valid, ?_⟩
  refine List.forall_mem_cons.mpr ⟨subtree18_valid, ?_⟩
  refine List.forall_mem_cons.mpr ⟨subtree19_valid, ?_⟩
  refine List.forall_mem_cons.mpr ⟨subtree20_valid, ?_⟩
  refine List.forall_mem_cons.mpr ⟨subtree21_valid, ?_⟩
  refine List.forall_mem_cons.mpr ⟨subtree22_valid, ?_⟩
  refine List.forall_mem_cons.mpr ⟨subtree23_valid, ?_⟩
  refine List.forall_mem_cons.mpr ⟨subtree24_valid, ?_⟩
  refine List.forall_mem_cons.mpr ⟨subtree25_valid, ?_⟩
  refine List.forall_mem_cons.mpr ⟨subtree26_valid, ?_⟩
  refine List.forall_mem_cons.mpr ⟨subtree27_valid, ?_⟩
  refine List.forall_mem_cons.mpr ⟨subtree28_valid, ?_⟩
  refine List.forall_mem_cons.mpr ⟨subtree29_valid, ?_⟩
  refine List.forall_mem_cons.mpr ⟨subtree30_valid, ?_⟩
  refine List.forall_mem_cons.mpr ⟨subtree31_valid, ?_⟩
  refine List.forall_mem_cons.mpr ⟨subtree32_valid, ?_⟩
  refine List.forall_mem_cons.mpr ⟨subtree33_valid, ?_⟩
  refine List.forall_mem_cons.mpr ⟨subtree34_valid, ?_⟩
  refine List.forall_mem_cons.mpr ⟨subtree35_valid, ?_⟩
  refine List.forall_mem_cons.mpr ⟨subtree36_valid, ?_⟩
  refine List.forall_mem_cons.mpr ⟨subtree37_valid, ?_⟩
  refine List.forall_mem_cons.mpr ⟨subtree38_valid, ?_⟩
  refine List.forall_mem_cons.mpr ⟨subtree39_valid, ?_⟩
  refine List.forall_mem_cons.mpr ⟨subtree40_valid, ?_⟩
  refine List.forall_mem_cons.mpr ⟨subtree41_valid, ?_⟩
  refine List.forall_mem_cons.mpr ⟨subtree42_valid, ?_⟩
  refine List.forall_mem_cons.mpr ⟨subtree43_valid, ?_⟩
  refine List.forall_mem_cons.mpr ⟨subtree44_valid, ?_⟩
  refine List.forall_mem_cons.mpr ⟨subtree45_valid, ?_⟩
  refine List.forall_mem_cons.mpr ⟨subtree46_valid, ?_⟩
  refine List.forall_mem_cons.mpr ⟨subtree47_valid, ?_⟩
  refine List.forall_mem_cons.mpr ⟨subtree48_valid, ?_⟩
  refine List.forall_mem_cons.mpr ⟨subtree49_valid, ?_⟩
  refine List.forall_mem_cons.mpr ⟨subtree50_valid, ?_⟩
  refine List.forall_mem_cons.mpr ⟨subtree51_valid, ?_⟩
  refine List.forall_mem_cons.mpr ⟨subtree52_valid, ?_⟩
  refine List.forall_mem_cons.mpr ⟨subtree53_valid, ?_⟩
  refine List.forall_mem_cons.mpr ⟨subtree54_valid, ?_⟩
  refine List.forall_mem_cons.mpr ⟨subtree55_valid, ?_⟩
  refine List.forall_mem_cons.mpr ⟨subtree56_valid, ?_⟩
  refine List.forall_mem_cons.mpr ⟨subtree57_valid, ?_⟩
  refine List.forall_mem_cons.mpr ⟨subtree58_valid, ?_⟩

  intro s hs
  cases hs

end OMA.Residue67

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1_H1_R1.H3 := by
  exact OMA.Residue67.cutoff_from_certificate _ OMA.Residue67.roots_covered _
    rfl OMA.Residue67.certificate_valid
