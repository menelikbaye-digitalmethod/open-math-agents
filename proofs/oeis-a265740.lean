import OMAStatements.S_oeis_a265740

-- Problem: oeis-a265740
-- Upstream: formal-conjectures :0 (declaration OMA.S_oeis_a265740.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace A265740

open OMA.S_oeis_a265740

def Q : ℕ := 101234567890

def D : ℕ := Q * (Q + 1)

theorem scale_to {x B : ℕ} (hx : 0 < x) (hB : x ≤ B) :
    ∃ t : ℕ, B ≤ 10 ^ t * x ∧ 10 ^ t * x < 10 * B := by
  have hex : ∃ t : ℕ, B ≤ 10 ^ t * x := by
    refine ⟨B, (Nat.lt_pow_self (n := B) (a := 10) (by decide)).le.trans ?_⟩
    simpa using Nat.mul_le_mul_left (10 ^ B) (show 1 ≤ x by omega)
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  cases he : Nat.find hex with
  | zero => simp only [pow_zero, one_mul]; omega
  | succ t =>
    have hlt : t < Nat.find hex := by omega
    have h := Nat.find_min hex hlt
    rw [pow_succ]
    nlinarith

theorem quotient_digits {x y t : ℕ} (h : 10 ^ (t + 10) * x / y = Q) : Ok x y := by
  intro d hd
  have hd' : d < 10 := hd.elim (Nat.digits_lt_base (by decide)) (Nat.digits_lt_base (by decide))
  have full : ∀ e : Fin 10, ∃ r : Fin 10, (Q / 10 ^ (r : ℕ)) % 10 = (e : ℕ) := by decide
  obtain ⟨r, hr⟩ := full ⟨d, hd'⟩
  let k := t + 10 - (r : ℕ)
  have hk : 1 ≤ k := by dsimp [k]; omega
  have hkr : k + (r : ℕ) = t + 10 := by dsimp [k]; omega
  have heq : 10 ^ (t + 10) * x = 10 ^ (r : ℕ) * (10 ^ k * x) := by
    rw [← hkr, pow_add]; ring
  refine Or.inr (Or.inr ⟨k, hk, ?_⟩)
  change (Q / 10 ^ (r : ℕ)) % 10 = d at hr
  rw [← h, heq] at hr
  rw [Nat.div_div_eq_div_mul, mul_comm y (10 ^ (r : ℕ)),
    ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel_left _ (by positivity : 0 < 10 ^ (r : ℕ))] at hr
  exact hr

theorem interval {x L : ℕ} (hx : 0 < x) (hB : x ≤ D * L) :
    ∃ u : ℕ, ∀ y ∈ Finset.Ioc u (u + L), 1 ≤ y ∧ y ≤ D * L ∧ Ok x y := by
  obtain ⟨t, hlo, hhi⟩ := scale_to hx hB
  let P := 10 ^ (t + 10) * x
  have hp : P = 10 ^ 10 * (10 ^ t * x) := by dsimp [P]; rw [pow_add]; ring
  let u := P / (Q + 1)
  have hbase : (Q + 1) * (Q * L) ≤ P := by
    calc
      (Q + 1) * (Q * L) = D * L := by unfold D; ring
      _ ≤ 10 ^ t * x := hlo
      _ ≤ P := by rw [hp]; omega
  have hu : Q * L ≤ u := (Nat.le_div_iff_mul_le (by omega : 0 < Q + 1)).2
    (by simpa [mul_comm] using hbase)
  have hfloor : (Q + 1) * u ≤ P := by
    simpa [u, Nat.mul_comm] using Nat.div_mul_le_self P (Q + 1)
  have hceil : P < (Q + 1) * (u + 1) := by
    simpa [mul_comm] using (Nat.lt_mul_div_succ P (by omega : 0 < Q + 1))
  refine ⟨u, ?_⟩
  intro y hy
  obtain ⟨hy₁, hy₂⟩ := Finset.mem_Ioc.mp hy
  have hleft : Q * y ≤ P := calc
    Q * y ≤ Q * (u + L) := Nat.mul_le_mul_left _ hy₂
    _ ≤ (Q + 1) * u := by nlinarith only [hu]
    _ ≤ P := hfloor
  have hright : P < (Q + 1) * y := hceil.trans_le (Nat.mul_le_mul_left _ hy₁)
  have hbound : P ≤ Q * (D * L) := by
    rw [hp]
    change 10 ^ 10 * (10 ^ t * x) ≤ 101234567890 * (D * L)
    omega
  refine ⟨by omega, ?_, quotient_digits (Nat.div_eq_of_lt_le hleft hright)⟩
  exact (Nat.le_of_mul_le_mul_left (hleft.trans hbound) (by decide : 0 < Q))

theorem candidates (l : List ℕ) (hx : 0 < l.headD 0) (hB : l.headD 0 ≤ D * l.length) :
    1 ≤ OMA.S_oeis_a265740.next l ∧ OMA.S_oeis_a265740.next l ∉ l ∧
      OMA.S_oeis_a265740.next l ≤ D * (l.length + 1) := by
  classical
  obtain ⟨u, hu⟩ := interval (L := l.length + 1) hx
    (hB.trans (Nat.mul_le_mul_left D (by omega)))
  have hnot : ¬ Finset.Ioc u (u + (l.length + 1)) ⊆ l.toFinset := by
    intro hs
    have hcard := Finset.card_le_card hs
    have hlen := List.toFinset_card_le l
    rw [Nat.card_Ioc] at hcard
    omega
  obtain ⟨y, hy, hn⟩ := Finset.not_subset.mp hnot
  obtain ⟨hypos, hyle, hyok⟩ := hu y hy
  have hmem : y ∈ {m : ℕ | 1 ≤ m ∧ m ∉ l ∧ Ok (l.headD 0) m} :=
    ⟨hypos, by simpa using hn, hyok⟩
  have hmin := csInf_mem (Set.nonempty_of_mem hmem)
  exact ⟨hmin.1, hmin.2.1, (csInf_le (OrderBot.bddBelow _) hmem).trans hyle⟩


noncomputable def term (k : ℕ) : ℕ := (terms k).headD 0

theorem length_terms (k : ℕ) : (terms k).length = k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [terms, ih]

theorem term_succ (k : ℕ) : term (k + 1) = OMA.S_oeis_a265740.next (terms k) := rfl

theorem term_bounds (k : ℕ) : 1 ≤ term k ∧ term k ≤ D * (k + 1) := by
  induction k with
  | zero => decide
  | succ k ih =>
    obtain ⟨hp, _, hb⟩ := candidates (terms k) ih.1 (by simpa only [length_terms, term] using ih.2)
    exact ⟨hp, by simpa only [term_succ, length_terms] using hb⟩

theorem term_fresh (k : ℕ) : term (k + 1) ∉ terms k := by
  have h := term_bounds k
  exact (candidates (terms k) h.1 (by simpa only [length_terms, term] using h.2)).2.1

theorem mem_history {y k : ℕ} : y ∈ terms k ↔ ∃ i ≤ k, term i = y := by
  induction k with
  | zero => simp [terms, term, eq_comm]
  | succ k ih =>
    change y ∈ term (k + 1) :: terms k ↔ _
    rw [List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact ⟨_, le_rfl, rfl⟩
      · exact ⟨i, by omega, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      by_cases he : i = k + 1
      · exact Or.inl (congrArg term he)
      · exact Or.inr ⟨i, by omega, rfl⟩

theorem term_ne_of_lt {i j : ℕ} (hij : i < j) : term i ≠ term j := by
  intro h
  cases j with
  | zero => omega
  | succ j =>
    exact term_fresh j (mem_history.mpr ⟨i, by omega, h⟩)

theorem term_injective : Function.Injective term := by
  intro i j he
  exact le_antisymm (le_of_not_gt (fun h => term_ne_of_lt h he.symm))
    (le_of_not_gt (fun h => term_ne_of_lt h he))

theorem small_successor {m : ℕ} (hm : 0 < m) (hmiss : ∀ i, term i ≠ m)
    (i : ℕ) (hok : Ok (term i) m) : term (i + 1) < m := by
  have hn : m ∉ terms i := by
    rintro h
    obtain ⟨j, _, hj⟩ := mem_history.mp h
    exact hmiss j hj
  have hmem : m ∈ {v : ℕ | 1 ≤ v ∧ v ∉ terms i ∧ Ok ((terms i).headD 0) v} := ⟨hm, hn, hok⟩
  exact lt_of_le_of_ne (csInf_le (OrderBot.bddBelow _) hmem) (hmiss _)

private def avoidWords (a : ℕ) : ℕ → Finset ℕ
  | 0 => {0}
  | k + 1 => insert 0 (((avoidWords a k) ×ˢ ((Finset.range 10).erase a)).image
      (fun p => 10 * p.1 + p.2))

private theorem avoidWords_mem (a k q : ℕ) (hq : q < 10 ^ k)
    (ha : a ∉ Nat.digits 10 q) : q ∈ avoidWords a k := by
  induction k generalizing q with
  | zero =>
    have hz : q = 0 := by simpa using hq
    simp [avoidWords, hz]
  | succ k ih =>
    by_cases hz : q = 0
    · simp [avoidWords, hz]
    rw [Nat.digits_def' (by decide : 1 < (10 : ℕ)) (Nat.pos_of_ne_zero hz)] at ha
    simp only [List.mem_cons, not_or] at ha
    have hq' : q / 10 < 10 ^ k := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by
      simpa [pow_succ] using hq)
    apply Finset.mem_insert_of_mem
    apply Finset.mem_image.mpr
    refine ⟨(q / 10, q % 10), Finset.mem_product.mpr ⟨ih (q / 10) hq' ha.2, ?_⟩, ?_⟩
    · exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (Nat.mod_lt _ (by decide))⟩
    · exact Nat.div_add_mod q 10

private theorem avoidWords_card (a k : ℕ) (ha : a < 10) :
    (avoidWords a k).card + 1 ≤ 2 * 9 ^ k := by
  induction k with
  | zero => simp [avoidWords]
  | succ k ih =>
    have herase : ((Finset.range 10).erase a).card = 9 := by
      rw [Finset.card_erase_of_mem (Finset.mem_range.mpr ha), Finset.card_range]
    have hstep : (avoidWords a (k + 1)).card ≤ (avoidWords a k).card * 9 + 1 := calc
      _ ≤ _ := Finset.card_insert_le 0 _
      _ ≤ _ := Nat.add_le_add_right Finset.card_image_le 1
      _ = _ := by rw [Finset.card_product, herase]
    rw [pow_succ]
    omega

private def sparseQuotients (d : ℕ) : Finset ℕ :=
  (Finset.range 10).biUnion (fun a => avoidWords a d)

private theorem sparseQuotients_card (d : ℕ) : (sparseQuotients d).card ≤ 20 * 9 ^ d := calc
  _ ≤ ∑ a ∈ Finset.range 10, (avoidWords a d).card := Finset.card_biUnion_le
  _ ≤ ∑ _a ∈ Finset.range 10, 2 * 9 ^ d := Finset.sum_le_sum (fun a ha => by
    have h := avoidWords_card a d (Finset.mem_range.mp ha)
    omega)
  _ = _ := by simp [← Nat.mul_assoc]

theorem sparse_card {m d : ℕ} (hm : 0 < m) (s : Finset ℕ)
    (hs : ∀ x ∈ s, x < 10 ^ d ∧ ¬ Ok x m) : s.card ≤ 20 * m * 9 ^ d := by
  let t := ((sparseQuotients d) ×ˢ (Finset.range m)).image (fun p => m * p.1 + p.2)
  have hsub : s ⊆ t := by
    intro x hx
    obtain ⟨hxlt, hbad⟩ := hs x hx
    have hex : ∃ a < 10, a ∉ Nat.digits 10 (x / m) := by
      by_contra! h
      apply hbad
      intro a ha
      have halt : a < 10 := ha.elim (Nat.digits_lt_base (by decide)) (Nat.digits_lt_base (by decide))
      exact Or.inr (Or.inl (h a halt))
    obtain ⟨a, ha, hmiss⟩ := hex
    apply Finset.mem_image.mpr
    refine ⟨(x / m, x % m), Finset.mem_product.mpr ⟨?_, Finset.mem_range.mpr (Nat.mod_lt _ hm)⟩,
      Nat.div_add_mod x m⟩
    exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_range.mpr ha, avoidWords_mem a d (x / m)
      (lt_of_le_of_lt (Nat.div_le_self x m) hxlt) hmiss⟩
  calc
    s.card ≤ t.card := Finset.card_le_card hsub
    _ ≤ ((sparseQuotients d) ×ˢ (Finset.range m)).card := Finset.card_image_le
    _ = (sparseQuotients d).card * m := by rw [Finset.card_product, Finset.card_range]
    _ ≤ (20 * 9 ^ d) * m := Nat.mul_le_mul_right m (sparseQuotients_card d)
    _ = _ := by ac_rfl

private theorem power_separation (k : ℕ) : (k + 9) * 9 ^ k ≤ 9 * 10 ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ, pow_succ]
    have h := Nat.mul_le_mul_left 10 ih
    nlinarith only [h, Nat.zero_le (k * 9 ^ k)]

theorem exists_sparse_cut (D m : ℕ) : ∃ d : ℕ, D * (20 * m * 9 ^ d + m + 1) < 10 ^ d := by
  let C := D * (21 * m + 1)
  let d := 9 * C
  have hp : 0 < 9 ^ d := by positivity
  have hlarge : C * 9 ^ d < 10 ^ d := by
    have h : (9 * C + 9) * 9 ^ d ≤ 9 * 10 ^ d := power_separation d
    nlinarith only [h, hp]
  refine ⟨d, lt_of_le_of_lt ?_ hlarge⟩
  dsimp only [C]
  rw [Nat.mul_assoc D]
  apply Nat.mul_le_mul_left
  have hmul : m + 1 ≤ (m + 1) * 9 ^ d := by
    simpa using Nat.mul_le_mul_left (m + 1) hp
  nlinarith only [hmul]

theorem hits {m : ℕ} (hm : 0 < m) : ∃ i, term i = m := by
  classical
  by_contra! hmiss
  obtain ⟨d, hd⟩ := exists_sparse_cut D m
  let s := 20 * m * 9 ^ d + m + 1
  let good := (Finset.range s).filter (fun i => Ok (term i) m)
  let bad := (Finset.range s).filter (fun i => ¬ Ok (term i) m)
  have hg : good.card ≤ m := by
    have hsub : good.image (fun i => term (i + 1)) ⊆ Finset.range m := by
      intro y hy
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_range.mpr (small_successor hm hmiss i (Finset.mem_filter.mp hi).2)
    have hinj : Function.Injective (fun i => term (i + 1)) := fun _ _ e =>
      Nat.succ.inj (term_injective e)
    simpa only [Finset.card_image_of_injective _ hinj, Finset.card_range] using
      Finset.card_le_card hsub
  have hb : bad.card ≤ 20 * m * 9 ^ d := by
    rw [← Finset.card_image_of_injective bad term_injective]
    apply sparse_card hm
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hir, hno⟩ := Finset.mem_filter.mp hi
    have hi' : i < s := Finset.mem_range.mp hir
    exact ⟨((term_bounds i).2.trans (Nat.mul_le_mul_left D hi')).trans_lt hd, hno⟩
  have hc : good.card + bad.card = s := by
    simpa only [good, bad, Finset.card_range] using
      (Finset.card_filter_add_card_filter_not (s := Finset.range s) (fun i => Ok (term i) m))
  dsimp only [s] at hc
  omega

theorem bijective :
    Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  refine ⟨fun n _ => (term_bounds (n - 1)).1, ?_, ?_⟩
  · intro i hi j hj e
    change 1 ≤ i at hi
    change 1 ≤ j at hj
    have h := term_injective (show term (i - 1) = term (j - 1) from e)
    omega
  · intro m hm
    obtain ⟨i, he⟩ := hits hm
    refine ⟨i + 1, Nat.le_add_left 1 i, ?_⟩
    simpa only [a, Nat.add_sub_cancel, term] using he

end A265740

theorem OMA.solution : type_of% @OMA.S_oeis_a265740.main :=
  A265740.bijective
