import OMAStatements.S_mo_179443

open scoped BigOperators
open Finset

namespace OMA.S_mo_179443

private abbrev Mask (n : ℕ) := Fin n → Bool
private abbrev Block (n : ℕ) := Mask n × Mask n
private abbrev Slice (n : ℕ) := (Fin n × Mask n) × Mask n

private lemma card_mask (n : ℕ) : Fintype.card (Mask n) = 2 ^ n := by
  simp [Mask]

private lemma card_block (n : ℕ) : Fintype.card (Block n) = 4 ^ n := by
  rw [Fintype.card_prod, card_mask, ← mul_pow]
  rfl

private lemma stage_cost_le {α β : Type} [Fintype β] (gate : β → Gate α) (k : ℕ)
    (h : ∀ i, (gate i).cost ≤ k) :
    (Circuit.stage inferInstance gate).cost ≤ Fintype.card β * k := by
  change (∑ i : β, (gate i).cost) ≤ _
  simpa using (Finset.sum_le_sum (s := (univ : Finset β)) fun i _ => h i)

private def subsetStep (n : ℕ) : Circuit (Unit ⊕ Mask n) (Mask (n + 1)) :=
  .stage inferInstance fun s =>
    if s 0 then .add (.inl ()) (.inr (Fin.tail s)) else .copy (.inr (Fin.tail s))

/-- For each successive input register, append the table with that input added. -/
private def subsetSums : (n : ℕ) → Circuit (Fin n) (Mask n)
  | 0 => .stage inferInstance (fun _ => .zero)
  | n + 1 =>
      .seq (.wire (Sum.elim (fun _ : Unit => 0) Fin.succ))
        (.seq (.keep (subsetSums n)) (subsetStep n))

private lemma subsetSums_eval (n : ℕ) (x : Fin n → ℂ) (s : Mask n) :
    (subsetSums n).eval x s = ∑ i : Fin n, if s i then x i else 0 := by
  induction n with
  | zero => simp [subsetSums, Circuit.eval, Gate.eval]
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    simp only [subsetSums, subsetStep, Circuit.eval, Sum.elim_inl, Sum.elim_inr]
    cases s 0 <;> simp [Gate.eval, ih, Fin.tail] <;> rfl

private lemma subsetStep_cost (n : ℕ) : (subsetStep n).cost ≤ 2 ^ (n + 1) := by
  have h := stage_cost_le (fun s : Mask (n + 1) =>
    if s 0 then Gate.add (Sum.inl ()) (Sum.inr (Fin.tail s))
    else Gate.copy (Sum.inr (Fin.tail s))) 1 (fun s => by split <;> simp [Gate.cost])
  simpa [subsetStep, card_mask] using h

private lemma subsetSums_cost (n : ℕ) : (subsetSums n).cost ≤ 2 * 2 ^ n := by
  induction n with
  | zero => simp [subsetSums, Circuit.cost, Gate.cost]
  | succ n ih =>
    simp only [subsetSums, Circuit.cost, zero_add]
    rw [pow_succ]
    have h := subsetStep_cost n
    rw [pow_succ] at h
    omega

private def conjugates (n : ℕ) : Circuit (Input n) (Input n ⊕ Entry n) :=
  .stage inferInstance (Sum.elim Gate.copy (fun ij => .conj (.inl ij)))

private def entries (n : ℕ) : Circuit (Input n ⊕ Entry n) ((Fin n × Fin n) × Fin n) :=
  .stage inferInstance fun ((l, j), k) =>
    .prod [.inl (.inl (j, l)), .inr (k, l), .inl (.inr (k, j))]

private def rectangle (n : ℕ) : Circuit (Input n) (Slice n) :=
  .seq (conjugates n) <| .seq (entries n) <|
    .seq (.batch (ι := Fin n × Fin n) inferInstance (subsetSums n)) <|
    .seq (.wire (fun ((l, r), j) => ((l, j), r)))
      (.batch (ι := Fin n × Mask n) inferInstance (subsetSums n))

private noncomputable def weight {n : ℕ} (M T : Matrix (Fin n) (Fin n) ℂ) (j k l : Fin n) : ℂ :=
  M j l * star (M k l) * T k j

private noncomputable def restricted {n : ℕ} (M T : Matrix (Fin n) (Fin n) ℂ)
    (l : Fin n) (s r : Mask n) : ℂ :=
  ∑ j : Fin n, ∑ k : Fin n, if s j && r k then weight M T j k l else 0

private lemma rectangle_eval {n : ℕ} (M T : Matrix (Fin n) (Fin n) ℂ)
    (l : Fin n) (s r : Mask n) :
    (rectangle n).eval (inputs M T) ((l, r), s) = restricted M T l s r := by
  simp only [rectangle, Circuit.eval, subsetSums_eval, restricted]
  apply sum_congr rfl
  intro j _
  cases s j
  · simp
  · simp only [Bool.true_and, if_true]
    apply sum_congr rfl
    intro k _
    simp [entries, conjugates, Circuit.eval, Gate.eval, inputs, weight, mul_assoc]

private lemma rectangle_cost (n : ℕ) :
    (rectangle n).cost ≤ 3 * n ^ 2 + 3 * n ^ 3 + 2 * n ^ 2 * 2 ^ n + 2 * n * 4 ^ n := by
  have hc : (conjugates n).cost ≤ 3 * n ^ 2 := by
    change (∑ i : Input n ⊕ Entry n, (Sum.elim Gate.copy (fun ij : Entry n =>
      Gate.conj (Sum.inl ij : Input n)) i).cost) ≤ _
    rw [Fintype.sum_sum_type]
    simp [Gate.cost, Entry, pow_two]
    omega
  have he : (entries n).cost ≤ 3 * n ^ 3 := by
    have h := stage_cost_le (fun (((l, j), k) : (Fin n × Fin n) × Fin n) =>
      Gate.prod ([.inl (.inl (j, l)), .inr (k, l), .inl (.inr (k, j))] :
        List (Input n ⊕ Entry n))) 3 (fun _ => le_rfl)
    simpa [entries, Fintype.card_prod, pow_succ, mul_comm] using h
  simp only [rectangle, Circuit.cost, zero_add]
  change (conjugates n).cost + ((entries n).cost +
    (Fintype.card (Fin n × Fin n) * (subsetSums n).cost +
      Fintype.card (Fin n × Mask n) * (subsetSums n).cost)) ≤ _
  have h1 := Nat.mul_le_mul_left (Fintype.card (Fin n × Fin n)) (subsetSums_cost n)
  have h2 := Nat.mul_le_mul_left (Fintype.card (Fin n × Mask n)) (subsetSums_cost n)
  have h1' : Fintype.card (Fin n × Fin n) * (subsetSums n).cost ≤ 2 * n ^ 2 * 2 ^ n := by
    convert h1 using 1
    simp [Fintype.card_prod, pow_two]
    ring
  have h2' : Fintype.card (Fin n × Mask n) * (subsetSums n).cost ≤ 2 * n * 4 ^ n := by
    convert h2 using 1
    rw [Fintype.card_prod, card_mask, Fintype.card_fin, ← show 2 ^ n * 2 ^ n = 4 ^ n by
      rw [← mul_pow]; rfl]
    ring
  omega

private def maskCode : (n : ℕ) → Mask n → ℕ
  | 0, _ => 0
  | n + 1, s => 2 * maskCode n (Fin.tail s) + if s 0 then 1 else 0

private lemma maskCode_injective (n : ℕ) : Function.Injective (maskCode n) := by
  induction n with
  | zero => intro a b _; exact Subsingleton.elim a b
  | succ n ih =>
    intro a b h
    simp only [maskCode] at h
    have hzero : a 0 = b 0 := by
      cases ha : a 0 <;> cases hb : b 0 <;> simp_all <;> omega
    have htail : Fin.tail a = Fin.tail b := by
      apply ih
      rw [hzero] at h
      omega
    funext i
    refine Fin.cases hzero (fun j => congrFun htail j) i

private def positive {n : ℕ} (s : Mask n) : Bool :=
  ((univ.filter fun i => s i = false).card % 2 == 0)

private noncomputable def sign {n : ℕ} (s : Mask n) : ℂ :=
  if positive s then 1 else -1

private def maskList : (n : ℕ) → List (Mask n)
  | 0 => [Fin.elim0]
  | n + 1 => (maskList n).map (Fin.cons false) ++ (maskList n).map (Fin.cons true)

private lemma mem_maskList (n : ℕ) (s : Mask n) : s ∈ maskList n := by
  induction n with
  | zero => simp [maskList, Subsingleton.elim s Fin.elim0]
  | succ n ih =>
    have h := Fin.cons_self_tail s
    simp only [maskList, List.mem_append, List.mem_map]
    cases hb : s 0
    · exact Or.inl ⟨Fin.tail s, ih _, hb ▸ h⟩
    · exact Or.inr ⟨Fin.tail s, ih _, hb ▸ h⟩

private lemma maskList_nodup (n : ℕ) : (maskList n).Nodup := by
  induction n with
  | zero => simp [maskList]
  | succ n ih =>
    have hinj (b : Bool) : Function.Injective (Fin.cons (α := fun _ : Fin (n + 1) => Bool) b) := by
      intro s r h
      simpa using congrArg Fin.tail h
    rw [maskList]
    apply List.Nodup.append (ih.map (hinj false)) (ih.map (hinj true))
    intro s hs hr
    obtain ⟨u, _, hu⟩ := List.mem_map.mp hs
    obtain ⟨v, _, hv⟩ := List.mem_map.mp hr
    have h := congrFun (hu.trans hv.symm) 0
    simp at h

private def blockList (n : ℕ) : List (Block n) := (maskList n).product (maskList n)

private def blockFinset (n : ℕ) : Finset (Block n) :=
  ⟨blockList n, (maskList_nodup n).product (maskList_nodup n)⟩

private lemma blockFinset_eq_univ (n : ℕ) : blockFinset n = univ := by
  ext sr
  rcases sr with ⟨s, r⟩
  change (s, r) ∈ blockList n ↔ (s, r) ∈ (univ : Finset (Block n))
  simp [blockList, mem_maskList]

private lemma sum_blockList {n : ℕ} (f : Block n → ℂ) :
    ((blockList n).map f).sum = ∑ sr, f sr := by
  change (blockFinset n).sum f = _
  rw [blockFinset_eq_univ]

private lemma prod_finRange {n : ℕ} (f : Fin n → ℂ) :
    ((List.finRange n).map f).prod = ∏ l, f l := by
  change (⟨List.finRange n, List.nodup_finRange n⟩ : Finset (Fin n)).prod f = _
  rw [← Fin.univ_def]

private lemma length_blockList (n : ℕ) : (blockList n).length = 4 ^ n := by
  change (blockFinset n).card = _
  rw [blockFinset_eq_univ, Finset.card_univ, card_block]

private def products (n : ℕ) : Circuit (Slice n) (Block n) :=
  .stage inferInstance fun (s, r) =>
    if maskCode n s ≤ maskCode n r then
      .prod ((List.finRange n).map fun l => ((l, r), s))
    else .zero

private def complete (n : ℕ) : Circuit (Block n) (Block n) :=
  .stage inferInstance fun (s, r) =>
    if maskCode n s ≤ maskCode n r then .copy (s, r) else .conj (r, s)

private def applySigns (n : ℕ) : Circuit (Block n) (Block n) :=
  .stage inferInstance fun (s, r) =>
    if positive s == positive r then .copy (s, r) else .neg (s, r)

private def total (n : ℕ) : Circuit (Block n) Unit :=
  .stage inferInstance fun _ => .sum (blockList n)

private def algorithm (n : ℕ) : Circuit (Input n) Unit :=
  .seq (rectangle n) <| .seq (products n) <|
    .seq (complete n) <| .seq (applySigns n) (total n)

private noncomputable def term {n : ℕ} (M T : Matrix (Fin n) (Fin n) ℂ)
    (s r : Mask n) : ℂ :=
  ∏ l : Fin n, restricted M T l s r

private lemma restricted_swap {n : ℕ} (M T : Matrix (Fin n) (Fin n) ℂ)
    (hT : ∀ j k, T k j = star (T j k)) (l : Fin n) (s r : Mask n) :
    star (restricted M T l r s) = restricted M T l s r := by
  rw [restricted, restricted, star_sum, sum_comm]
  apply sum_congr rfl
  intro j _
  rw [star_sum]
  apply sum_congr rfl
  intro k _
  rw [Bool.and_comm (s k) (r j)]
  split
  · rw [weight, weight, star_mul, star_mul, star_star, ← hT k j]
    ring
  · exact star_zero _

private lemma products_eval {n : ℕ} (M T : Matrix (Fin n) (Fin n) ℂ)
    (s r : Mask n) (h : maskCode n s ≤ maskCode n r) :
    (products n).eval ((rectangle n).eval (inputs M T)) (s, r) = term M T s r := by
  simp only [products, Circuit.eval, if_pos h, Gate.eval, List.map_map,
    Function.comp_def, rectangle_eval, term, prod_finRange]

private lemma complete_eval {n : ℕ} (M T : Matrix (Fin n) (Fin n) ℂ)
    (hT : ∀ j k, T k j = star (T j k)) (s r : Mask n) :
    (complete n).eval ((products n).eval ((rectangle n).eval (inputs M T))) (s, r) =
      term M T s r := by
  by_cases h : maskCode n s ≤ maskCode n r
  · simpa [complete, Circuit.eval, Gate.eval, h] using products_eval M T s r h
  · simp only [complete, Circuit.eval, if_neg h, Gate.eval,
      products_eval M T r s (le_of_not_ge h), term, star_prod]
    simp only [restricted_swap M T hT]

private lemma algorithm_eval {n : ℕ} (M T : Matrix (Fin n) (Fin n) ℂ)
    (hT : ∀ j k, T k j = star (T j k)) :
    (algorithm n).eval (inputs M T) () =
      ∑ s : Mask n, ∑ r : Mask n, (sign s * sign r) * term M T s r := by
  simp only [algorithm, Circuit.eval, total, Gate.eval, sum_blockList,
    Fintype.sum_prod_type]
  apply sum_congr rfl
  intro s _
  apply sum_congr rfl
  intro r _
  simp only [applySigns, Circuit.eval]
  cases hs : positive s <;> cases hr : positive r <;>
    simp [hs, hr, Gate.eval, sign, complete_eval M T hT]

/-- The mask sign is the product of one factor of minus one per omitted coordinate. -/
private lemma sign_eq_prod {n : ℕ} (s : Mask n) :
    sign s = ∏ i : Fin n, if s i = false then (-1 : ℂ) else 1 := by
  rw [← Finset.prod_filter, Finset.prod_const]
  unfold sign positive
  simp only [beq_iff_eq]
  split_ifs with h
  · exact (Even.neg_one_pow (α := ℂ) (Nat.even_iff.mpr h)).symm
  · exact (Odd.neg_one_pow (α := ℂ) (Nat.odd_iff.mpr (by omega))).symm

private abbrev covers {n : ℕ} (s : Mask n) (f : Fin n → Fin n) : Prop :=
  ∀ l, s (f l) = true

/-- Inclusion–exclusion cancels every choice of indices that omits a coordinate. -/
private lemma cover_sum {n : ℕ} (f : Fin n → Fin n) :
    (∑ s : Mask n, sign s * (if covers s f then (1 : ℂ) else 0)) =
      if Function.Surjective f then 1 else 0 := by
  classical
  let covered (j : Fin n) := ∃ l, f l = j
  have hcover (s : Mask n) : covers s f ↔ ∀ j, covered j → s j = true := by
    constructor
    · rintro h j ⟨l, rfl⟩
      exact h l
    · intro h l
      exact h (f l) ⟨l, rfl⟩
  let localWeight (j : Fin n) (b : Bool) : ℂ :=
    (if b = false then -1 else 1) * (if covered j → b = true then 1 else 0)
  calc
    _ = ∑ s : Mask n, ∏ j : Fin n, localWeight j (s j) := by
      apply sum_congr rfl
      intro s _
      have hprod : (∏ j : Fin n, if covered j → s j = true then (1 : ℂ) else 0) =
          if ∀ j, covered j → s j = true then 1 else 0 := by
        rw [Fintype.prod_ite_zero]
        simp
      rw [sign_eq_prod, if_congr (hcover s) rfl rfl, ← hprod, ← Finset.prod_mul_distrib]
    _ = ∏ j : Fin n, ∑ b : Bool, localWeight j b := (Fintype.prod_sum localWeight).symm
    _ = ∏ j : Fin n, if covered j then (1 : ℂ) else 0 := by
      apply prod_congr rfl
      intro j _
      by_cases hj : covered j <;> simp [localWeight, hj]
    _ = _ := by
      rw [Fintype.prod_ite_zero]
      by_cases hf : Function.Surjective f
      · have hh : ∀ j, covered j := hf
        simp [hf, hh]
      · have hh : ¬ ∀ j, covered j := hf
        simp [hf, hh]

private lemma term_expansion {n : ℕ} (M T : Matrix (Fin n) (Fin n) ℂ) (s r : Mask n) :
    term M T s r = ∑ f : Fin n → Entry n,
      if covers s (fun l => (f l).1) ∧ covers r (fun l => (f l).2) then
        ∏ l : Fin n, weight M T (f l).1 (f l).2 l
      else 0 := by
  classical
  simp only [term, restricted, ← Fintype.sum_prod_type']
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro f _
  rw [Fintype.prod_ite_zero]
  congr 1
  simp only [Bool.and_eq_true, forall_and, covers]

private lemma sum_perm {n : ℕ} (g : (Fin n → Fin n) → ℂ) :
    (∑ f : Fin n → Fin n, if Function.Surjective f then g f else 0) =
      ∑ e : Equiv.Perm (Fin n), g e := by
  classical
  rw [← Finset.sum_filter, ← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]
  let e : {f : Fin n → Fin n // Function.Surjective f} ≃ Equiv.Perm (Fin n) :=
    { toFun := fun f => Equiv.ofBijective f.1
        ⟨Finite.injective_iff_surjective.mpr f.2, f.2⟩
      invFun := fun p => ⟨p, p.surjective⟩
      left_inv := fun _ => rfl
      right_inv := fun p => Equiv.ext fun _ => rfl }
  exact Fintype.sum_equiv e (fun f => g f.1) (fun p => g p) (fun _ => rfl)

private lemma fixed_last {n : ℕ} (M T : Matrix (Fin n) (Fin n) ℂ) :
    (∑ f : Equiv.Perm (Fin n), ∑ g : Equiv.Perm (Fin n),
      ∏ l : Fin n, weight M T (f l) (g l) l) = tensorPermanent M T := by
  classical
  unfold tensorPermanent
  conv_rhs => rw [sum_comm]
  refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin n))) _ _ (fun f => ?_)
  let relabel : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) :=
    { toFun := fun g => f.symm.trans g
      invFun := fun s => f.trans s
      left_inv := fun g => Equiv.ext fun i => by simp
      right_inv := fun s => Equiv.ext fun i => by simp }
  refine Fintype.sum_equiv relabel _ _ (fun g => ?_)
  exact Fintype.prod_equiv f _ _ (fun l => by simp [relabel, weight])

private lemma ryser {n : ℕ} (M T : Matrix (Fin n) (Fin n) ℂ) :
    (∑ s : Mask n, ∑ r : Mask n, (sign s * sign r) * term M T s r) =
      tensorPermanent M T := by
  classical
  calc
    _ = ∑ sr : Block n, (sign sr.1 * sign sr.2) * term M T sr.1 sr.2 :=
      (Fintype.sum_prod_type (fun sr : Block n =>
        (sign sr.1 * sign sr.2) * term M T sr.1 sr.2)).symm
    _ = ∑ f : Fin n → Entry n,
        if Function.Surjective (fun l => (f l).1) ∧ Function.Surjective (fun l => (f l).2)
        then ∏ l : Fin n, weight M T (f l).1 (f l).2 l else 0 := by
      simp_rw [term_expansion, mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro f _
      let w := ∏ l : Fin n, weight M T (f l).1 (f l).2 l
      let first (s : Mask n) := sign s * (if covers s (fun l => (f l).1) then (1 : ℂ) else 0)
      let second (r : Mask n) := sign r * (if covers r (fun l => (f l).2) then (1 : ℂ) else 0)
      calc
        _ = ∑ sr : Block n, (first sr.1 * second sr.2) * w := by
          apply sum_congr rfl
          intro sr _
          dsimp [first, second, w]
          split_ifs <;> simp_all
        _ = ((∑ s, first s) * (∑ r, second r)) * w := by
          simp only [← sum_mul, Fintype.sum_prod_type, ← mul_sum]
        _ = _ := by
          dsimp [first, second]
          rw [cover_sum, cover_sum]
          by_cases hs : Function.Surjective (fun l => (f l).1) <;>
            by_cases hr : Function.Surjective (fun l => (f l).2) <;> simp [hs, hr, w]
    _ = ∑ f : Equiv.Perm (Fin n), ∑ g : Equiv.Perm (Fin n),
        ∏ l : Fin n, weight M T (f l) (g l) l := by
      let e := Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => Fin n) (fun _ => Fin n)
      let pairWeight (fg : (Fin n → Fin n) × (Fin n → Fin n)) : ℂ :=
        if Function.Surjective fg.1 ∧ Function.Surjective fg.2 then
          ∏ l : Fin n, weight M T (fg.1 l) (fg.2 l) l else 0
      calc
        _ = ∑ fg, pairWeight fg := by
          refine Fintype.sum_equiv e _ _ (fun f => ?_)
          dsimp [pairWeight, e, Equiv.arrowProdEquivProdArrow]
        _ = ∑ f : Fin n → Fin n, if Function.Surjective f then
              ∑ g : Fin n → Fin n, if Function.Surjective g then
                ∏ l : Fin n, weight M T (f l) (g l) l else 0 else 0 := by
          rw [Fintype.sum_prod_type]
          apply sum_congr rfl
          intro f _
          by_cases hf : Function.Surjective f <;> simp [pairWeight, hf]
        _ = _ := by simp_rw [sum_perm]
    _ = _ := fixed_last M T

/-- One product is evaluated for each diagonal pair and one for each swapped pair. -/
private lemma products_cost_twice (n : ℕ) :
    (products n).cost + (products n).cost = n * (4 ^ n + 2 ^ n) := by
  let costAt (sr : Block n) := if maskCode n sr.1 ≤ maskCode n sr.2 then n else 0
  let swap := Equiv.prodComm (Mask n) (Mask n)
  have hcost : (products n).cost = ∑ sr, costAt sr := by
    unfold products
    apply sum_congr rfl
    rintro ⟨s, r⟩ _
    by_cases h : maskCode n s ≤ maskCode n r <;> simp [costAt, h, Gate.cost]
  have hswap : (∑ sr, costAt sr) = ∑ sr, costAt (swap sr) :=
    Fintype.sum_equiv swap.symm costAt (fun sr => costAt (swap sr)) (fun sr => by simp)
  classical
  have hpair (sr : Block n) : costAt sr + costAt (swap sr) =
      n + (if sr.1 = sr.2 then n else 0) := by
    obtain ⟨s, r⟩ := sr
    by_cases h : s = r
    · subst r
      simp [costAt, swap]
    · have hne : maskCode n s ≠ maskCode n r := fun he => h (maskCode_injective n he)
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · simp [costAt, swap, h, hlt.le, not_le_of_gt hlt]
      · simp [costAt, swap, h, hlt.le, not_le_of_gt hlt]
  have hdiag : (∑ sr : Block n, if sr.1 = sr.2 then n else 0) = 2 ^ n * n := by
    rw [Fintype.sum_prod_type]
    simp
  calc
    _ = ∑ sr, (costAt sr + costAt (swap sr)) := by rw [sum_add_distrib, ← hswap, hcost]
    _ = ∑ sr : Block n, (n + if sr.1 = sr.2 then n else 0) :=
      sum_congr rfl (fun sr _ => hpair sr)
    _ = _ := by
      rw [sum_add_distrib, hdiag]
      simp only [sum_const, nsmul_eq_mul, Finset.card_univ, card_block]
      change 4 ^ n * n + 2 ^ n * n = n * (4 ^ n + 2 ^ n)
      ring

private lemma algorithm_cost (n : ℕ) : (algorithm n).cost ≤ 16 * (n + 1) * 4 ^ n := by
  have hpow : 2 ^ n * 2 ^ n = 4 ^ n := by rw [← mul_pow]; rfl
  have hp : (products n).cost ≤ 4 ^ n * n := by
    have hmask : 2 ^ n ≤ 4 ^ n := by
      rw [← hpow]
      have hpos : 1 ≤ (2 : ℕ) ^ n := Nat.one_le_pow n 2 (by decide)
      calc
        _ = 2 ^ n * 1 := (mul_one _).symm
        _ ≤ _ := Nat.mul_le_mul_left _ hpos
    have hcmp := Nat.mul_le_mul_left n (Nat.add_le_add_left hmask (4 ^ n))
    rw [← products_cost_twice, Nat.mul_add, mul_comm n (4 ^ n)] at hcmp
    omega
  have hc : (complete n).cost ≤ 4 ^ n := by
    unfold complete
    rw [← card_block, ← Nat.mul_one (Fintype.card (Block n))]
    apply stage_cost_le
    rintro ⟨s, r⟩
    by_cases h : maskCode n s ≤ maskCode n r <;> simp [h, Gate.cost]
  have hs : (applySigns n).cost ≤ 4 ^ n := by
    unfold applySigns
    rw [← card_block, ← Nat.mul_one (Fintype.card (Block n))]
    apply stage_cost_le
    rintro ⟨s, r⟩
    by_cases h : positive s = positive r <;> simp [h, Gate.cost]
  have ht : (total n).cost = 4 ^ n := by
    change (∑ _ : Unit, (blockList n).length) = _
    simp only [Fintype.sum_unique, length_blockList]
  have hdim : n ≤ 2 ^ n := (Nat.lt_two_pow_self (n := n)).le
  have hquad : n ^ 2 ≤ 4 ^ n := by
    rw [pow_two, ← hpow]
    exact Nat.mul_le_mul hdim hdim
  have hcubic : n ^ 3 ≤ n * 4 ^ n := by
    rw [pow_succ, mul_comm]
    exact Nat.mul_le_mul_left n hquad
  have hcross : n ^ 2 * 2 ^ n ≤ n * 4 ^ n := by
    rw [pow_two, mul_assoc, ← hpow]
    exact Nat.mul_le_mul_left n (Nat.mul_le_mul_right (2 ^ n) hdim)
  have hr := rectangle_cost n
  simp only [algorithm, Circuit.cost]
  calc
    _ ≤ 3 * n ^ 2 + 3 * n ^ 3 + 2 * (n ^ 2 * 2 ^ n) + 2 * n * 4 ^ n +
        4 ^ n * n + 4 ^ n + 4 ^ n + 4 ^ n := by rw [← mul_assoc]; omega
    _ ≤ 3 * 4 ^ n + 3 * (n * 4 ^ n) + 2 * (n * 4 ^ n) + 2 * n * 4 ^ n +
        4 ^ n * n + 4 ^ n + 4 ^ n + 4 ^ n := by gcongr
    _ = (8 * n + 6) * 4 ^ n := by ring
    _ ≤ _ := by gcongr; omega

end OMA.S_mo_179443

open OMA.S_mo_179443 in
theorem OMA.solution : type_of% @OMA.S_mo_179443.main := by
  refine ⟨algorithm, ?_, ?_⟩
  · intro n M T hT _
    rw [algorithm_eval M T hT, ryser]
  · intro multiplier
    refine ⟨32 * multiplier + 1, ?_⟩
    intro n hn
    have hlin : n + 1 ≤ 2 * n := by omega
    have hmult : 32 * multiplier ≤ n := by omega
    calc
      _ ≤ multiplier * (16 * (n + 1) * 4 ^ n) := Nat.mul_le_mul_left _ (algorithm_cost n)
      _ ≤ multiplier * (16 * (2 * n) * 4 ^ n) := by gcongr
      _ = (32 * multiplier) * n * 4 ^ n := by ring
      _ ≤ n ^ 2 * 4 ^ n := by rw [pow_two]; gcongr
