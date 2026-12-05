import OMAStatements.S_mo_277981

open Finset

namespace OMA.S_mo_277981

/-- Number of individual pools giving identical observations for each pair in E. -/
private def agreeingPools {n : ℕ} (E : Finset (State n × State n)) : ℕ :=
  (univ.filter fun r : Pool n => ∀ e ∈ E, positive r e.1 ↔ positive r e.2).card

private def weight {n : ℕ} (P A r : Pool n) : ℤ :=
  if P ⊆ r ∧ A ⊆ rᶜ then 1 else 0

private def rowAgreement {n : ℕ} (es : List (State n × State n)) (r : Pool n) : ℤ :=
  if ∀ e ∈ es, positive r e.1 ↔ positive r e.2 then 1 else 0

private theorem weight_insert {n : ℕ} (P A r : Pool n) (x : State n) :
    weight (insert x.1 P) (insert x.2 A) r =
      weight P A r * (if positive r x then 1 else 0) := by
  by_cases hP : P ⊆ r <;> by_cases hA : A ⊆ rᶜ <;>
    by_cases hp : x.1 ∈ r <;> by_cases ha : x.2 ∈ r <;>
    simp [weight, positive, Finset.insert_subset_iff, *]

private theorem base_weight {n : ℕ} (P A : Pool n) :
    (∑ r : Pool n, weight P A r) =
    if P ⊆ Aᶜ then (2 : ℤ) ^ (n - A.card - P.card) else 0 := by
  classical
  have hc (r : Pool n) : A ⊆ rᶜ ↔ r ⊆ Aᶜ := by
    constructor <;> intro h i hi <;> apply Finset.mem_compl.mpr <;> intro hz <;> exact (Finset.mem_compl.mp (h hz)) hi
  have hweight (r : Pool n) : weight P A r = if r ∈ Finset.Icc P Aᶜ then 1 else 0 := by
    simp [weight, hc, Finset.mem_Icc]
  simp_rw [hweight]
  have aux : (∑ r : Pool n, if r ∈ Finset.Icc P Aᶜ then (1 : ℤ) else 0) =
      ((Finset.Icc P Aᶜ).card : ℤ) := by
    rw [← Finset.sum_filter]
    have he : univ.filter (fun r : Pool n => r ∈ Finset.Icc P Aᶜ) = Finset.Icc P Aᶜ := by
      ext r; exact ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨mem_univ _,h⟩⟩
    rw [he]; simp
  rw [aux]
  split_ifs with h
  · rw [Finset.card_Icc_finset h, Finset.card_compl]
    simp
  · have hz : Finset.Icc P Aᶜ = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro r hr
      exact h ((Finset.mem_Icc.mp hr).1.trans (Finset.mem_Icc.mp hr).2)
    simp [hz]

private theorem rowAgreement_cons {n : ℕ} (e : State n × State n)
    (es : List (State n × State n)) (r : Pool n) :
    rowAgreement (e::es) r =
    (if positive r e.1 ↔ positive r e.2 then 1 else 0) * rowAgreement es r := by
  by_cases h : positive r e.1 ↔ positive r e.2 <;>
    simp [rowAgreement, h]

private theorem expansion_sum {n : ℕ} (es : List (State n × State n)) (P A : Pool n) :
    poolExpansion es P A = ∑ r : Pool n, weight P A r * rowAgreement es r := by
  induction es generalizing P A with
  | nil => simpa [poolExpansion, rowAgreement] using (base_weight P A).symm
  | cons e es ih =>
    rcases e with ⟨x,y⟩
    simp only [poolExpansion, ih]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r _
    simp only [weight_insert, rowAgreement_cons]
    by_cases hx : positive r x <;> by_cases hy : positive r y <;> simp [hx, hy]
    all_goals ring

private theorem expansion_count {n : ℕ} (E : Finset (State n × State n)) :
    poolExpansion (orderedPairs E) ∅ ∅ = (agreeingPools E : ℤ) := by
  classical
  rw [expansion_sum]
  simp only [weight, Finset.empty_subset, and_self, if_true, one_mul, rowAgreement,
    orderedPairs, Finset.mem_sort]
  rw [← Finset.sum_filter]
  simp [agreeingPools]

private theorem onePoolCount {n k : ℕ} (E : Finset (State n × State n)) :
    (E.inf (fun e => univ.filter (fun r : Fin k → Pool n =>
      ∀ i, positive (r i) e.1 ↔ positive (r i) e.2))).card = (agreeingPools E) ^ k := by
  classical
  let P := univ.filter (fun r : Pool n => ∀ e ∈ E, positive r e.1 ↔ positive r e.2)
  have heq : E.inf (fun e => univ.filter (fun r : Fin k → Pool n =>
      ∀ i, positive (r i) e.1 ↔ positive (r i) e.2)) =
      Fintype.piFinset (fun _ : Fin k => P) := by
    ext r
    simp only [Finset.mem_inf, Fintype.mem_piFinset, mem_filter, mem_univ, true_and, P]
    exact ⟨fun h i e he => h e he i, fun h e he i => h i e he⟩
  rw [heq, Fintype.card_piFinset]
  simp [P, agreeingPools]

private theorem designs {n k : ℕ} (both : Bool) :
    ((univ.filter (fun r : Fin k → Pool n => Identifies both r)).card : ℤ) =
      designCount n k both := by
  classical
  let bad := fun e : State n × State n => univ.filter (fun r : Fin k → Pool n =>
    ∀ i, positive (r i) e.1 ↔ positive (r i) e.2)
  have hg : univ.filter (fun r : Fin k → Pool n => Identifies both r) =
      (conflicts n both).inf (fun e => (bad e)ᶜ) := by
    ext r
    rw [Finset.mem_filter]
    simp only [mem_univ, true_and, Identifies, Finset.mem_inf, mem_compl, bad, mem_filter, not_forall]
  rw [hg, Finset.inclusion_exclusion_card_inf_compl]
  unfold designCount
  apply Finset.sum_congr rfl
  intro E _
  rw [onePoolCount, expansion_count]
  simp

private theorem works_iff {n k : ℕ} (r : Fin k → Pool n) :
    Works r ↔ Identifies false r := by
  classical
  constructor
  · intro hw ⟨⟨p,a⟩,q,b⟩ he
    simp [conflicts] at he
    by_contra! h
    exact he.2.2 (hw p a q b he.1 he.2.1 h)
  · intro h p a q b hpa hqb hobs
    by_contra hne
    have he : (((p,a),(q,b)) : State n × State n) ∈ conflicts n false := by
      simpa [conflicts] using And.intro hpa (And.intro hqb hne)
    obtain ⟨i,hi⟩ := h _ he
    exact hi (hobs i)

private theorem available_mono {n k l : ℕ} {both : Bool} (hkl : k ≤ l)
    (h : ∃ r : Fin k → Pool n, Identifies both r) :
    ∃ r : Fin l → Pool n, Identifies both r := by
  obtain ⟨r,hr⟩ := h
  refine ⟨fun i => if hi : i.val < k then r ⟨i.val,hi⟩ else ∅, ?_⟩
  intro e he
  obtain ⟨i,hi⟩ := hr e he
  exact ⟨i.castLE hkl, by simpa [i.isLt] using hi⟩

private theorem individual_tests (n : ℕ) (both : Bool) :
    ∃ r : Fin (2*n) → Pool n, Identifies both r := by
  classical
  let rows : Fin (n+n) → Pool n := Fin.addCases (fun i => {i}) (fun i => ({i} : Pool n)ᶜ)
  suffices h : ∃ r : Fin (n+n) → Pool n, Identifies both r by rwa [two_mul]
  refine ⟨rows, ?_⟩
  intro ⟨⟨p,a⟩,q,b⟩ he
  simp only [conflicts, mem_filter, mem_univ, true_and] at he
  obtain ⟨hpa,hqb,hne⟩ := he
  by_cases hpq : p = q
  · subst q
    have hab : a ≠ b := by
      cases both <;> simp_all
    refine ⟨Fin.natAdd n a, ?_⟩
    simp only [rows, Fin.addCases_right, positive, Finset.mem_compl, Finset.mem_singleton]
    tauto
  · refine ⟨Fin.castAdd n p, ?_⟩
    simp [positive, rows, Ne.symm hpq, Ne.symm hpa]

private theorem count_zero_iff {n k : ℕ} {both : Bool} :
    designCount n k both = 0 ↔ ¬ ∃ r : Fin k → Pool n, Identifies both r := by
  classical
  rw [← designs]
  simp [Finset.filter_eq_empty_iff]

private theorem minimum_formula (n : ℕ) (both : Bool) :
    IsLeast {k | ∃ r : Fin k → Pool n, Identifies both r} (testNumber n both) := by
  classical
  let P := fun k => ∃ r : Fin k → Pool n, Identifies both r
  have hex : ∃ k, P k := ⟨2*n, individual_tests n both⟩
  let d := Nat.find hex
  have hd : P d := Nat.find_spec hex
  have hle : d ≤ 2*n := Nat.find_min' hex (individual_tests n both)
  have allowed (k : ℕ) : P k ↔ d ≤ k :=
    ⟨Nat.find_min' hex, fun hk => available_mono hk hd⟩
  have h : (range (2*n)).filter (fun k => designCount n k both = 0) = range d := by
    ext k
    simp only [mem_filter, mem_range, count_zero_iff]
    change (k < 2*n ∧ ¬ P k) ↔ k < d
    rw [allowed]; omega
  have hnum : testNumber n both = d := by simp [testNumber, h]
  rw [hnum]
  exact ⟨hd, fun k hk => (allowed k).1 hk⟩

private theorem symmetric_impossible (n : ℕ) (hn : 2 ≤ n) (k : ℕ)
    (r : Fin k → Pool n) :
    ∃ p a : Fin n, p ≠ a ∧
      ∀ i, symmetricPositive (r i) p a ↔ symmetricPositive (r i) a p := by
  refine ⟨⟨0,by omega⟩,⟨1,by omega⟩,by simp,fun i => ?_⟩
  exact or_comm


private theorem pgPoints_lower {q : ℕ} (hq : 1 ≤ q) (m : ℕ) :
    m + 1 ≤ pgPoints q m := by
  induction m with
  | zero => simp [pgPoints]
  | succ m ih =>
    rw [pgPoints]
    have h := Nat.mul_le_mul_right (pgPoints q m) hq
    simp only [one_mul] at h
    omega

private theorem pgPoints_mono {q : ℕ} (hq : 1 ≤ q) : Monotone (pgPoints q) := by
  apply monotone_nat_of_le_succ
  intro m
  rw [pgPoints]
  have h := Nat.mul_le_mul_right (pgPoints q m) hq
  simp only [one_mul] at h
  omega

private theorem pgBinary_near (v : ℕ) (hv : 1 ≤ v) :
    ∃ m : ℕ, pgPoints 2 m ≤ v ∧ v ≤ 2 * pgPoints 2 m := by
  induction v with
  | zero => omega
  | succ v ih =>
    by_cases hz : v = 0
    · subst v
      exact ⟨0, by decide, by decide⟩
    obtain ⟨m, h₁, h₂⟩ := ih (by omega)
    by_cases h : v + 1 ≤ 2 * pgPoints 2 m
    · exact ⟨m, by omega, h⟩
    · exact ⟨m+1, by rw [pgPoints]; omega, by rw [pgPoints]; omega⟩

private theorem pgFour_binary (m : ℕ) :
    4 * pgPoints 2 (2*m+1) + 3 = 3 * pgPoints 4 (m+1) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have he : 2 * (m+1) + 1 = (2*m+1)+1+1 := by omega
    rw [he]
    change 4 * (2 * (2 * pgPoints 2 (2*m+1) + 1) + 1) + 3 =
      3 * (4 * pgPoints 4 (m+1) + 1)
    omega

private theorem pgLines_compare (v b d : ℕ) (hd : 0 < d)
    (h : 6 * (v * (v-1)) ≤ d * (b * (b-1))) :
    v * (v-1) / d ≤ b * (b-1) / 6 := by
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 6)).2
  have he := Nat.div_mul_le_self (v * (v-1)) d
  have h' := Nat.mul_le_mul_left 6 he
  have hh : (v * (v-1) / d * 6) * d ≤ (b * (b-1)) * d := by
    calc
      _ = 6 * ((v * (v-1) / d) * d) := by ring
      _ ≤ 6 * (v * (v-1)) := h'
      _ ≤ d * (b * (b-1)) := h
      _ = _ := Nat.mul_comm _ _
  exact Nat.le_of_mul_le_mul_right hh hd

private theorem pgDominate (q m : ℕ) (hq : 2 ≤ q) :
    ∃ p k : ℕ, (p = 2 ∨ p = 3) ∧ pgPoints p k ≤ pgPoints q m ∧
      pgLines q m ≤ pgLines p k := by
  by_cases h : q = 2 ∨ q = 3
  · exact ⟨q,m,h,le_rfl,le_rfl⟩
  cases m with
  | zero => exact ⟨2, 0, Or.inl rfl, le_rfl, by simp [pgLines, pgPoints]⟩
  | succ m =>
    by_cases h4 : q = 4
    · subst q
      let v := pgPoints 4 (m+1)
      let b := pgPoints 2 (2*m+1)
      have he : 4*b+3=3*v := pgFour_binary m
      have hv : 5 ≤ v := by
        dsimp [v]
        rw [pgPoints]
        have ht := pgPoints_lower (q := 4) (by decide) m
        omega
      have hb : 3 ≤ b := by omega
      refine ⟨2, 2*m+1, Or.inl rfl, ?_, ?_⟩
      · change b ≤ v
        omega
      · change v*(v-1)/20 ≤ b*(b-1)/6
        apply pgLines_compare _ _ _ (by decide)
        zify [show 1 ≤ v by omega, show 1 ≤ b by omega] at *
        nlinarith [mul_nonneg (show (0:ℤ) ≤ v-1 by omega) (show (0:ℤ) ≤ v-5 by omega),
          congrArg (fun x : ℤ => x*x) he]
    · have hq5 : 5 ≤ q := by omega
      let v := pgPoints q (m+1)
      have hv : 6 ≤ v := by
        dsimp [v]
        rw [pgPoints]
        have ht := pgPoints_lower (q := q) (by omega) m
        have hu := Nat.mul_le_mul_left q (show 1 ≤ pgPoints q m by omega)
        omega
      obtain ⟨k, hbv, hvb⟩ := pgBinary_near v (by omega)
      let b := pgPoints 2 k
      change b ≤ v at hbv
      change v ≤ 2*b at hvb
      have hb : 3 ≤ b := by omega
      refine ⟨2,k,Or.inl rfl,hbv,?_⟩
      change v*(v-1)/(q*(q+1)) ≤ b*(b-1)/6
      apply pgLines_compare _ _ _ (by positivity)
      have hsq : v*(v-1) ≤ (2*b)*(2*b-1) := Nat.mul_le_mul hvb (by omega)
      have hden : 30 ≤ q*(q+1) := Nat.mul_le_mul hq5 (by omega : 6 ≤ q+1)
      calc
        _ ≤ 6 * ((2*b)*(2*b-1)) := Nat.mul_le_mul_left _ hsq
        _ ≤ 30 * (b*(b-1)) := by
          zify [show 1 ≤ 2*b by omega, show 1 ≤ b by omega] at *
          nlinarith [mul_nonneg (show (0:ℤ) ≤ b by omega) (show (0:ℤ) ≤ b-3 by omega)]
        _ ≤ _ := Nat.mul_le_mul_right _ hden

private theorem pgFeasible {q : ℕ} (hq : 2 ≤ q) (n : ℕ) :
    n ≤ pgLines q (pgDimension q n) := by
  let m := n*(q*(q+1))
  have hl := pgPoints_lower (q := q) (by omega) m
  have hv : 1 ≤ pgPoints q m := by omega
  have h : n ≤ pgLines q m := by
    apply (Nat.le_div_iff_mul_le (by positivity : 0 < q*(q+1))).2
    change m ≤ pgPoints q m * (pgPoints q m - 1)
    have ht := Nat.mul_le_mul_right (pgPoints q m-1) hv
    omega
  exact Nat.sInf_mem (s := {k : ℕ | n ≤ pgLines q k}) ⟨m,h⟩

theorem projective_proof : ProjectiveAnswer := by
  intro n
  let b := pgPoints 2 (pgDimension 2 n)
  let t := pgPoints 3 (pgDimension 3 n)
  have minimal : ∀ q m : ℕ, 2 ≤ q → n ≤ pgLines q m → min b t ≤ pgPoints q m := by
    intro q m hq hl
    obtain ⟨p,k,hp,hv,hl'⟩ := pgDominate q m hq
    have hd : pgDimension p n ≤ k :=
      Nat.sInf_le (s := {j : ℕ | n ≤ pgLines p j}) (hl.trans hl')
    rcases hp with rfl | rfl
    · exact (min_le_left b t).trans ((pgPoints_mono (by decide : 1 ≤ 2) hd).trans hv)
    · exact (min_le_right b t).trans ((pgPoints_mono (by decide : 1 ≤ 3) hd).trans hv)
  by_cases h : b ≤ t
  · exact ⟨2,Or.inl rfl,pgFeasible (by decide) n, by simpa [min_eq_left h, b] using minimal⟩
  · exact ⟨3,Or.inr rfl,pgFeasible (by decide) n, by simpa [min_eq_right (by omega : t ≤ b), t] using minimal⟩

private theorem pgLines_mono {q : ℕ} (hq : 1 ≤ q) : Monotone (pgLines q) := by
  intro i j hij
  have h := pgPoints_mono hq hij
  apply Nat.div_le_div_right
  exact Nat.mul_le_mul h (Nat.sub_le_sub_right h 1)

theorem projectiveThousand_proof : ProjectiveThousand := by
  refine ⟨by decide, by decide, ?_⟩
  intro q m hq hl
  obtain ⟨p,k,hp,hv,hL⟩ := pgDominate q m hq
  apply le_trans _ hv
  rcases hp with rfl | rfl
  · have hk : 6 ≤ k := by
      by_contra! h
      have hsmall := pgLines_mono (q := 2) (by decide) (show k ≤ 5 by omega)
      have hcount : pgLines 2 5 = 651 := by decide
      omega
    exact le_trans (by decide : 121 ≤ pgPoints 2 6) (pgPoints_mono (by decide) hk)
  · have hk : 4 ≤ k := by
      by_contra! h
      have hsmall := pgLines_mono (q := 3) (by decide) (show k ≤ 3 by omega)
      have hcount : pgLines 3 3 = 130 := by decide
      omega
    exact le_trans (by decide : 121 ≤ pgPoints 3 4) (pgPoints_mono (by decide) hk)

private def testerLabel {m : ℕ} : Option (Fin m) → Finset (Fin m)
  | none => ∅
  | some i => {i}

private theorem label_of_small {m : ℕ} (s : Finset (Fin m)) (hs : s.card ≤ 1) :
    ∃ o : Option (Fin m), testerLabel o = s := by
  rcases s.eq_empty_or_nonempty with h | ⟨i, hi⟩
  · exact ⟨none, h.symm⟩
  · refine ⟨some i, ?_⟩
    ext j
    change j ∈ ({i} : Finset (Fin m)) ↔ j ∈ s
    simpa only [Finset.mem_singleton] using
      (show j = i ↔ j ∈ s from ⟨fun e => e ▸ hi, fun h => Finset.card_le_one.mp hs j h i hi⟩)

private theorem small_certificates {n m r : ℕ} (rows : Fin m → Pool n) (works : Works rows)
    (hweight : ∀ p : Fin n, (Finset.univ.filter fun i => p ∈ rows i).card ≤ 2*r) :
    ∃ f : Fin n → Finset (Fin m), Function.Injective f ∧ ∀ p, (f p).card ≤ r := by
  classical
  let C (p : Fin n) : Finset (Fin m) := Finset.univ.filter fun i => p ∈ rows i
  have label (p : Fin n) : ∃ S : Finset (Fin m), S.card ≤ r ∧ S ⊆ C p ∧
      ((∃ a : Fin n, p ≠ a ∧ S = C p \ C a) ∨
       ∀ q : Fin n, q ≠ p → ¬ S ⊆ C q) := by
    obtain ⟨T, hT, hc⟩ := Finset.exists_subset_card_eq (min_le_right r (C p).card)
    by_cases shared : ∃ a : Fin n, p ≠ a ∧ T ⊆ C a
    · obtain ⟨a,hpa,hsub⟩ := shared
      have hrest : (C p \ T).card ≤ r := by
        rw [Finset.card_sdiff_of_subset hT, hc]
        have hw : (C p).card ≤ 2*r := hweight p
        omega
      exact ⟨C p \ C a,(Finset.card_le_card (Finset.sdiff_subset_sdiff_right (C p) hsub)).trans hrest,
        Finset.sdiff_subset,Or.inl ⟨a,hpa,rfl⟩⟩
    · refine ⟨T,hc.trans_le (min_le_left _ _),hT,Or.inr ?_⟩
      exact fun q hqp hsub => shared ⟨q,hqp.symm,hsub⟩
  choose f small sub witness using label
  refine ⟨f,?_,small⟩
  intro p q heq
  by_contra hpq
  have hsubp : f q ⊆ C p := heq ▸ sub p
  have hsubq : f p ⊆ C q := heq.symm ▸ sub q
  rcases witness p with ⟨a,hpa,hA⟩ | private_p
  · rcases witness q with ⟨b,hqb,hB⟩ | private_q
    · apply hpq
      apply works p a q b hpa hqb
      have hs : C p \ C a = C q \ C b := hA.symm.trans (heq.trans hB)
      intro i
      simpa [C] using (show i ∈ C p \ C a ↔ i ∈ C q \ C b from hs ▸ Iff.rfl)
    · exact private_q p hpq hsubp
  · exact private_p q (Ne.symm hpq) hsubq

theorem boundedWeight_proof : BoundedWeightCount := by
  classical
  intro n m r rows works hweight
  obtain ⟨f, inj, hs⟩ := small_certificates rows works hweight
  let B := Finset.univ.filter fun S : Finset (Fin m) => S.card ≤ r
  let g (p : Fin n) : B := ⟨f p, by simpa [B] using hs p⟩
  have h : Function.Injective g := fun _ _ he => inj (congrArg Subtype.val he)
  change n ≤ B.card
  simpa only [Fintype.card_fin, Fintype.card_coe] using Fintype.card_le_of_injective g h

theorem lowWeight_proof : LowWeightBound := by
  classical
  intro n m rows works hweight
  obtain ⟨f,inj,hs⟩ := small_certificates (r := 1) rows works (by simpa using hweight)
  choose g hg using fun p => label_of_small (f p) (hs p)
  have h : Function.Injective g := by
    intro p q eq
    exact inj ((hg p).symm.trans ((congrArg testerLabel eq).trans (hg q)))
  simpa using Fintype.card_le_of_injective g h

theorem fixed_inhibitor_bound {n k : ℕ} (rows : Fin k → Finset (Fin n))
    (hw : Works rows) (a : Fin n) :
    n - 1 ≤ 2 ^ (k - (Finset.univ.filter fun i => a ∈ rows i).card) := by
  let blocked := Finset.univ.filter (fun i : Fin k => a ∈ rows i)
  let available : Finset (Fin k) := Finset.univ \ blocked
  let obs (p : Fin n) := available.filter (fun i => p ∈ rows i)
  let S := (Finset.univ : Finset (Fin n)).erase a
  have hm (i : Fin k) (p : Fin n) : i ∈ obs p ↔ p ∈ rows i ∧ a ∉ rows i := by
    simp [obs, available, blocked, and_comm]
  have hinj : Set.InjOn obs S := by
    intro p hp q hq he
    apply hw p a q a (Finset.ne_of_mem_erase hp) (Finset.ne_of_mem_erase hq)
    intro i
    rw [← hm i p, ← hm i q, he]
  have hsub : S.image obs ⊆ available.powerset := by
    intro y hy
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_powerset.mpr (Finset.filter_subset _ _)
  have H := Finset.card_le_card hsub
  rw [Finset.card_image_iff.mpr hinj, Finset.card_powerset] at H
  simpa [S,available,blocked,Finset.card_sdiff_of_subset (Finset.subset_univ _)] using H

private theorem eight_suffice : ∃ rows : Fin 6 → Pool 8, Works rows := by
  let masks : Fin 8 → ℕ := ![0, 3, 12, 21, 26, 38, 41, 48]
  refine ⟨fun i => univ.filter (fun p => (masks p).testBit i.val), ?_⟩
  unfold Works
  dsimp only [masks]
  decide +kernel

private theorem small_capacity {n k : ℕ} (hk : k ≤ 5) (rows : Fin k → Pool n)
    (h : Works rows) : n ≤ k + 1 := by
  by_contra! big
  apply (Nat.not_le_of_lt big)
  apply lowWeight_proof n k rows h
  intro a
  have C := fixed_inhibitor_bound rows h a
  have hc := Finset.card_le_univ (univ.filter fun i : Fin k => a ∈ rows i)
  simp only [Fintype.card_fin] at hc
  by_contra! hw
  have aux : 2 ^ (k - (univ.filter fun i : Fin k => a ∈ rows i).card) ≤ 2 ^ (k - 3) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  interval_cases k <;> norm_num at aux C ⊢ <;> omega

/-- One bottle may be omitted from individual tests. -/
private theorem singleton_design (n : ℕ) : ∃ rows : Fin (n-1) → Pool n, Works rows := by
  let row (i : Fin (n-1)) : Pool n := {⟨i, by omega⟩}
  refine ⟨row, ?_⟩
  intro p a q b hpa hqb hobs
  by_contra he
  have test {p q a b : Fin n} (hp : (p : ℕ) < n-1) (hpa : p ≠ a) (hpq : p ≠ q)
      (obs : ∀ i, (p ∈ row i ∧ a ∉ row i) ↔ (q ∈ row i ∧ b ∉ row i)) : False := by
    let i : Fin (n-1) := ⟨p,hp⟩
    have hi : row i = {p} := rfl
    have H := obs i
    rw [hi] at H
    simp [Ne.symm hpa, Ne.symm hpq] at H
  by_cases hp : (p : ℕ) < n-1
  · exact test hp hpa he hobs
  · have hq : (q : ℕ) < n-1 := by
      have hval : (p : ℕ) ≠ q.val := fun h => he (Fin.ext h)
      omega
    exact test hq hqb (Ne.symm he) (fun i => (hobs i).symm)

private theorem small_minima (n : ℕ) (hn : n ≤ 7) :
    IsLeast {k | ∃ rows : Fin k → Pool n, Works rows} (n-1) := by
  refine ⟨singleton_design n, ?_⟩
  rintro k ⟨rows,h⟩
  by_contra! hk
  have hcap := small_capacity (n := n) (k := k) (by omega) rows h
  omega

private theorem eight_minimum (hu : ∃ rows : Fin 6 → Pool 8, Works rows) :
    IsLeast {k | ∃ rows : Fin k → Pool 8, Works rows} 6 := by
  refine ⟨hu, ?_⟩
  rintro k ⟨rows,h⟩
  by_contra! hk
  have hcap := small_capacity (n := 8) (k := k) (by omega) rows h
  omega

private theorem sixteen_small_sets :
    (univ.filter fun S : Finset (Fin 16) => S.card ≤ 3).card ≤ 697 := by
  let pieces := fun d : ℕ => (univ : Finset (Fin 16)).powersetCard d
  have hs : (univ.filter fun S : Finset (Fin 16) => S.card ≤ 3) ⊆
      (range 4).biUnion pieces := by
    intro S hS
    refine mem_biUnion.mpr ⟨S.card, mem_range.mpr (by have := (mem_filter.mp hS).2; omega), ?_⟩
    exact mem_powersetCard.mpr ⟨subset_univ _,rfl⟩
  refine (card_le_card hs).trans ((Finset.card_biUnion_le).trans ?_)
  simp only [pieces, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  decide

private theorem thousand_bound {k : ℕ} (rows : Fin k → Pool 1000) (h : Works rows) :
    17 ≤ k := by
  by_contra! hk
  obtain ⟨r,hr⟩ := available_mono (show k ≤ 16 by omega) ⟨rows,(works_iff rows).1 h⟩
  have hw := (works_iff r).2 hr
  have hweight (a : Fin 1000) : (univ.filter fun i : Fin 16 => a ∈ r i).card ≤ 2*3 := by
    by_contra! hbig
    have H := fixed_inhibitor_bound r hw a
    have Q : 2 ^ (16 - (univ.filter fun i : Fin 16 => a ∈ r i).card) ≤ (2:ℕ) ^ 9 :=
      Nat.pow_le_pow_right (by decide) (by omega)
    norm_num at H Q
    omega
  have hcap := (boundedWeight_proof 1000 16 3 r hw hweight).trans sixteen_small_sets
  omega

private theorem nine_weights (rows : Fin 6 → Finset (Fin 9)) (hw : Works rows) :
    ∀ p : Fin 9, (Finset.univ.filter fun i => p ∈ rows i).card ≤ 2 := by
  let C (p : Fin 9) := Finset.univ.filter fun i : Fin 6 => p ∈ rows i
  have bound (p : Fin 9) : (C p).card ≤ 3 := by
    have H := fixed_inhibitor_bound rows hw p
    change 8 ≤ 2 ^ (6 - (C p).card) at H
    by_contra! h
    have h' : 6 - (C p).card ≤ 2 := by omega
    have := Nat.pow_le_pow_right (by decide : 0 < 2) h'
    omega
  have inject (p a q b : Fin 9) (hpa : p ≠ a) (hqb : q ≠ b)
      (h : C p \ C a = C q \ C b) : p = q := by
    apply hw p a q b hpa hqb
    intro i
    simpa [C] using (show i ∈ C p \ C a ↔ i ∈ C q \ C b from h ▸ Iff.rfl)
  have cover (p : Fin 9) (hp : (C p).card = 3) (T : Finset (Fin 6)) (hT : T ⊆ (C p)ᶜ) :
      ∃ q : Fin 9, q ≠ p ∧ C q \ C p = T := by
    let S := (Finset.univ : Finset (Fin 9)).erase p
    let f (q : Fin 9) := C q \ C p
    have hi : Set.InjOn f S := fun i hi j hj e =>
      inject i p j p (Finset.ne_of_mem_erase hi) (Finset.ne_of_mem_erase hj) e
    have hsub : S.image f ⊆ ((C p)ᶜ).powerset := by
      intro y hy
      obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hy
      apply Finset.mem_powerset.mpr
      intro i hi
      exact Finset.mem_compl.mpr (Finset.mem_sdiff.mp hi).2
    have heq : S.image f = ((C p)ᶜ).powerset := by
      apply Finset.eq_of_subset_of_card_le hsub
      rw [Finset.card_image_iff.mpr hi, Finset.card_powerset, Finset.card_compl, hp]
      norm_num [S]
    have hm : T ∈ S.image f := heq ▸ Finset.mem_powerset.mpr hT
    obtain ⟨q,hq,hf⟩ := Finset.mem_image.mp hm
    exact ⟨q, Finset.ne_of_mem_erase hq, hf⟩
  intro a
  change (C a).card ≤ 2
  by_contra! ha
  have hA : (C a).card = 3 := le_antisymm (bound a) ha
  have hcA : (C a)ᶜ.card = 3 := by simp [Finset.card_compl,hA]
  obtain ⟨b, _, hb⟩ := cover a hA (C a)ᶜ (by rfl)
  have H : (C a)ᶜ ⊆ C b := by rw [← hb]; exact Finset.sdiff_subset
  have hB : C b = (C a)ᶜ :=
    (Finset.eq_of_subset_of_card_le H (by rw [hcA]; exact bound b)).symm
  have hCB : (C b)ᶜ = C a := by simp [hB]
  have hcb : (C b).card = 3 := hB ▸ hcA
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < (C a).card)
  obtain ⟨c,hcb',hc⟩ := cover b hcb {i} (by simpa [hCB] using hi)
  obtain ⟨e,_,he⟩ := cover b hcb ((C a).erase i) (by rw [hCB]; exact Finset.erase_subset _ _)
  have ha_obs : C a \ C b = C a := by simp [hB]
  have hae : a ≠ e := by
    rintro rfl
    rw [ha_obs] at he
    exact (Finset.notMem_erase i (C a)) (he ▸ hi)
  have hac : a ≠ c := by
    rintro rfl
    rw [ha_obs] at hc
    rw [hc] at hA
    simp at hA
  apply hac
  apply inject a e c b hae hcb'
  rw [hc]
  ext j
  have Hj : j ∈ C e \ C b ↔ j ∈ (C a).erase i := he ▸ Iff.rfl
  simp [hB] at Hj
  simp only [Finset.mem_sdiff, Finset.mem_singleton]
  by_cases h : j = i
  · subst j
    tauto
  · tauto

theorem nine_exact :
    (∃ rows : Fin 7 → Finset (Fin 9), Works rows) ∧
      ¬ ∃ rows : Fin 6 → Finset (Fin 9), Works rows := by
  constructor
  · let masks : Fin 9 → ℕ := ![0, 3, 12, 21, 26, 38, 41, 48, 64]
    refine ⟨fun i => Finset.univ.filter (fun p => (masks p).testBit i.val), ?_⟩
    unfold Works
    dsimp only [masks]
    decide +kernel
  · rintro ⟨rows,hw⟩
    have h := lowWeight_proof 9 6 rows hw (nine_weights rows hw)
    omega


private theorem nine_minimum :
    IsLeast {k | ∃ r : Fin k → Pool 9, Works r} 7 := by
  refine ⟨nine_exact.1, ?_⟩
  rintro k ⟨r,hr⟩
  by_contra! hk
  obtain ⟨s,hs⟩ := available_mono (show k ≤ 6 by omega) ⟨r,(works_iff r).1 hr⟩
  exact nine_exact.2 ⟨s,(works_iff s).2 hs⟩

end OMA.S_mo_277981

open OMA.S_mo_277981

theorem OMA.solution : type_of% @OMA.S_mo_277981.main := by
  refine ⟨?_, fun n => minimum_formula n true, small_minima, eight_minimum eight_suffice,
    nine_minimum,
    fun _ => thousand_bound, boundedWeight_proof, projective_proof, projectiveThousand_proof,
    symmetric_impossible⟩
  intro n
  have h := minimum_formula n false
  have he : {k | ∃ r : Fin k → Pool n, Works r} =
      {k | ∃ r : Fin k → Pool n, Identifies false r} := by
    ext k
    simp only [Set.mem_ofPred_eq, works_iff]
  rw [he]
  exact h
