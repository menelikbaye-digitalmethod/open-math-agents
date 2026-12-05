import OMAStatements.S_mo_337003

-- Problem: mo-337003, a bijection f : ℤ × ℤ → ℤ with f(x,y) + f(x,y-1) + f(x-1,y) = 0.
-- Credit: @GarnetCullet
-- Answer: yes. Idea (with e(x,y) = (-1)^y X^(x+y) (1+X)^(-y) in ℤ[X, X⁻¹, (1+X)⁻¹], whose
-- partial-fraction basis is {Xⁿ} ∪ {(1+X)^(-j-1)}): `κ (x,y)` below are the coordinates of
-- e(x,y) in that basis, written with generalized binomial coefficients. They satisfy the
-- recurrence coordinatewise (Pascal's rule), so f = φ ∘ κ works for every φ : basis → ℤ.
-- φ is built by a back-and-forth construction. Two coordinate lemmas keep the obstructions
-- finite: (H1) for a finite set J of basis indices only finitely many pairs p ≠ q have
-- κ p - κ q supported in J (compare extreme coordinates "at 0, -1 and ∞"); (H2) a far
-- index Xᵏ meets only the point (k,0), whose coordinate vector is the unit vector at Xᵏ.
-- So each new integer n can be hit by setting φ(Xᵏ) := n.


namespace OMA.P_mo_337003.Abs


variable {P I : Type} [DecidableEq I] (κ : P → I →₀ ℤ)

noncomputable def val (φ : I → ℤ) (v : I →₀ ℤ) : ℤ := Finsupp.linearCombination ℤ φ v

lemma val_add (φ : I → ℤ) (v w : I →₀ ℤ) : val φ (v + w) = val φ v + val φ w := by
  simp [val]

lemma val_sub (φ : I → ℤ) (v w : I →₀ ℤ) : val φ (v - w) = val φ v - val φ w := by
  simp [val]

lemma val_single (φ : I → ℤ) (i : I) (c : ℤ) : val φ (Finsupp.single i c) = c * φ i := by
  simp [val, Finsupp.linearCombination_single]

lemma val_congr {φ ψ : I → ℤ} {v : I →₀ ℤ} (h : ∀ i ∈ v.support, φ i = ψ i) :
    val φ v = val ψ v := by
  simp only [val, Finsupp.linearCombination_apply]
  exact Finsupp.sum_congr fun i hi => by rw [h i hi]

def Inv (J : Finset I) (φ : I → ℤ) : Prop :=
  ∀ p q, p ≠ q → (κ p - κ q).support ⊆ J → val φ (κ p - κ q) ≠ 0

lemma extend_one
    (H1 : ∀ J : Finset I, {pq : P × P | pq.1 ≠ pq.2 ∧ (κ pq.1 - κ pq.2).support ⊆ J}.Finite)
    {J : Finset I} {φ : I → ℤ} (hinv : Inv κ J φ) (i : I) (hi : i ∉ J) :
    ∃ v : ℤ, Inv κ (insert i J) (Function.update φ i v) := by
  set S := {pq : P × P | pq.1 ≠ pq.2 ∧ (κ pq.1 - κ pq.2).support ⊆ insert i J}
  have hS : S.Finite := H1 _
  let g : P × P → ℤ := fun pq =>
    -val φ ((κ pq.1 - κ pq.2).erase i) / (κ pq.1 - κ pq.2) i
  obtain ⟨v, hv⟩ := Infinite.exists_notMem_finset ((hS.image g).toFinset)
  refine ⟨v, fun p q hpq hsub => ?_⟩
  set d := κ p - κ q
  have hd : d = d.erase i + Finsupp.single i (d i) := (Finsupp.erase_add_single i d).symm
  have hagree : val (Function.update φ i v) (d.erase i) = val φ (d.erase i) := by
    apply val_congr
    intro j hj
    have : j ≠ i := by
      intro h; subst h; simp at hj
    simp [Function.update_of_ne this]
  have hval : val (Function.update φ i v) d = val φ (d.erase i) + d i * v := by
    conv_lhs => rw [hd]
    rw [val_add, hagree, val_single, Function.update_self]
  by_cases h0 : d i = 0
  · have hsubJ : d.support ⊆ J := by
      intro j hj
      have hji : j ≠ i := by rintro rfl; exact (Finsupp.mem_support_iff.mp hj) h0
      exact Finset.mem_of_mem_insert_of_ne (hsub hj) hji
    have herase : d.erase i = d := by
      ext j
      by_cases hj : j = i
      · subst hj; simp [h0]
      · simp [Finsupp.erase_ne hj]
    rw [hval, h0, zero_mul, add_zero, herase]
    exact hinv p q hpq hsubJ
  · intro hz
    rw [hval] at hz
    apply hv
    simp only [Set.Finite.mem_toFinset, Set.mem_image]
    refine ⟨(p, q), ⟨hpq, hsub⟩, ?_⟩
    simp only [g]
    have : d i * v = -val φ (d.erase i) := by linarith
    exact (Int.eq_ediv_of_mul_eq_right h0 this).symm

lemma extend_finset
    (H1 : ∀ J : Finset I, {pq : P × P | pq.1 ≠ pq.2 ∧ (κ pq.1 - κ pq.2).support ⊆ J}.Finite)
    (K : Finset I) : ∀ {J : Finset I} {φ : I → ℤ}, Inv κ J φ →
    ∃ ψ : I → ℤ, Inv κ (J ∪ K) ψ ∧ ∀ i ∈ J, ψ i = φ i := by
  induction K using Finset.induction_on with
  | empty => intro J φ h; exact ⟨φ, by simpa using h, fun _ _ => rfl⟩
  | insert a K _ ih =>
    intro J φ h
    obtain ⟨ψ, hψ, hagree⟩ := ih h
    by_cases ha : a ∈ J ∪ K
    · refine ⟨ψ, ?_, hagree⟩
      have : J ∪ insert a K = J ∪ K := by
        ext x; simp only [Finset.mem_union, Finset.mem_insert]
        constructor
        · rintro (h | rfl | h)
          · exact Or.inl h
          · exact Finset.mem_union.mp ha
          · exact Or.inr h
        · rintro (h | h)
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
      rw [this]; exact hψ
    · obtain ⟨v, hv⟩ := extend_one κ H1 hψ a ha
      refine ⟨Function.update ψ a v, ?_, fun i hi => ?_⟩
      · have : J ∪ insert a K = insert a (J ∪ K) := by
          ext x; simp only [Finset.mem_union, Finset.mem_insert]; tauto
        rw [this]; exact hv
      · have : i ≠ a := by rintro rfl; exact ha (Finset.mem_union_left _ hi)
        rw [Function.update_of_ne this, hagree i hi]

lemma int_step
    (H2 : ∀ J : Finset I, ∃ i ∉ J, ∃ p0, κ p0 = Finsupp.single i 1 ∧
      (∀ q, (κ q).support ⊆ insert i J → (κ q).support ⊆ J ∨ q = p0) ∧
      (∀ q r, q ≠ r → q ≠ p0 → r ≠ p0 → (κ q - κ r).support ⊆ insert i J →
        (κ q - κ r).support ⊆ J))
    {J : Finset I} {φ : I → ℤ} (hinv : Inv κ J φ) (n : ℤ) :
    ∃ J' : Finset I, ∃ ψ : I → ℤ, J ⊆ J' ∧ Inv κ J' ψ ∧ (∀ i ∈ J, ψ i = φ i) ∧
      ∃ p, (κ p).support ⊆ J' ∧ val ψ (κ p) = n := by
  by_cases h : ∃ p, (κ p).support ⊆ J ∧ val φ (κ p) = n
  · exact ⟨J, φ, subset_rfl, hinv, fun _ _ => rfl, h⟩
  push Not at h
  obtain ⟨i, hi, p0, hp0, hA, hB⟩ := H2 J
  have hupd : ∀ v : I →₀ ℤ, v.support ⊆ J → val (Function.update φ i n) v = val φ v := by
    intro v hv
    apply val_congr
    intro j hj
    have : j ≠ i := by rintro rfl; exact hi (hv hj)
    rw [Function.update_of_ne this]
  have hsingle : val (Function.update φ i n) (κ p0) = n := by
    rw [hp0, val_single, Function.update_self, one_mul]
  -- key: for q ≠ p0 with κ p0 - κ q supported in insert i J, the value is nonzero
  have key : ∀ q, q ≠ p0 → (κ p0 - κ q).support ⊆ insert i J →
      val (Function.update φ i n) (κ p0 - κ q) ≠ 0 := by
    intro q hq hsub
    have hq' : (κ q).support ⊆ insert i J := by
      intro j hj
      have : κ q = κ p0 - (κ p0 - κ q) := by abel
      rw [this] at hj
      rcases Finset.mem_union.mp (Finsupp.support_sub hj) with h1 | h1
      · rw [hp0] at h1
        have := Finsupp.support_single_subset h1
        rw [Finset.mem_singleton] at this
        rw [this]; exact Finset.mem_insert_self _ _
      · exact hsub h1
    rcases hA q hq' with hJ | rfl
    · rw [val_sub, hsingle, hupd _ hJ]
      intro hz
      exact h q hJ (by linarith)
    · exact absurd rfl hq
  refine ⟨insert i J, Function.update φ i n, Finset.subset_insert _ _, ?_, ?_,
    ⟨p0, ?_, hsingle⟩⟩
  · intro q r hqr hsub
    by_cases hq : q = p0
    · subst hq; exact key r (Ne.symm hqr) hsub
    by_cases hr : r = p0
    · subst hr
      have hsub' : (κ r - κ q).support ⊆ insert i J := by
        rw [← neg_sub, Finsupp.support_neg]; exact hsub
      have := key q hq hsub'
      rw [val_sub] at this ⊢
      intro hz; apply this; linarith
    have hJ := hB q r hqr hq hr hsub
    rw [hupd _ hJ]
    exact hinv q r hqr hJ
  · intro j hj
    have : j ≠ i := by rintro rfl; exact hi hj
    rw [Function.update_of_ne this]
  · rw [hp0]; intro j hj
    have := Finsupp.support_single_subset hj
    rw [Finset.mem_singleton] at this
    rw [this]; exact Finset.mem_insert_self _ _


abbrev St := {s : Finset I × (I → ℤ) // Inv κ s.1 s.2}

noncomputable def seqS (st : St κ → ℕ → St κ) (s0 : St κ) : ℕ → St κ
  | 0 => s0
  | m + 1 => st (seqS st s0 m) m

theorem abstract [Nonempty P]
    (hP : ∃ pt : ℕ → P, Function.Surjective pt)
    (Hinj : Function.Injective κ)
    (H1 : ∀ J : Finset I, {pq : P × P | pq.1 ≠ pq.2 ∧ (κ pq.1 - κ pq.2).support ⊆ J}.Finite)
    (H2 : ∀ J : Finset I, ∃ i ∉ J, ∃ p0, κ p0 = Finsupp.single i 1 ∧
      (∀ q, (κ q).support ⊆ insert i J → (κ q).support ⊆ J ∨ q = p0) ∧
      (∀ q r, q ≠ r → q ≠ p0 → r ≠ p0 → (κ q - κ r).support ⊆ insert i J →
        (κ q - κ r).support ⊆ J)) :
    ∃ φ : I → ℤ, Function.Bijective (fun p => val φ (κ p)) := by
  obtain ⟨pt, hpt⟩ := hP
  obtain ⟨nt, hnt⟩ : ∃ nt : ℕ → ℤ, Function.Surjective nt := exists_surjective_nat ℤ
  have h0 : Inv κ ∅ (fun _ => 0) := by
    intro p q hpq hsub
    exfalso; apply hpq; apply Hinj
    have : κ p - κ q = 0 := by
      rw [← Finsupp.support_eq_empty]; exact Finset.subset_empty.mp hsub
    exact sub_eq_zero.mp this
  have step : ∀ s : St κ, ∀ m : ℕ, ∃ t : Finset I × (I → ℤ), Inv κ t.1 t.2 ∧ s.1.1 ⊆ t.1 ∧
      (∀ i ∈ s.1.1, t.2 i = s.1.2 i) ∧ (κ (pt m)).support ⊆ t.1 ∧
      ∃ p, (κ p).support ⊆ t.1 ∧ val t.2 (κ p) = nt m := by
    intro s m
    obtain ⟨ψ, hψ, hag⟩ := extend_finset κ H1 (κ (pt m)).support s.2
    obtain ⟨J', ψ', hJJ', hinv', hag', hp⟩ := int_step κ H2 hψ (nt m)
    refine ⟨(J', ψ'), hinv', fun i hi => hJJ' (Finset.mem_union_left _ hi), fun i hi => ?_,
      fun i hi => hJJ' (Finset.mem_union_right _ hi), hp⟩
    simp only
    rw [hag' i (Finset.mem_union_left _ hi), hag i hi]
  let st : St κ → ℕ → St κ := fun s m => ⟨Classical.choose (step s m),
    (Classical.choose_spec (step s m)).1⟩
  have hst : ∀ s m, s.1.1 ⊆ (st s m).1.1 ∧ (∀ i ∈ s.1.1, (st s m).1.2 i = s.1.2 i) ∧
      (κ (pt m)).support ⊆ (st s m).1.1 ∧
      ∃ p, (κ p).support ⊆ (st s m).1.1 ∧ val (st s m).1.2 (κ p) = nt m :=
    fun s m => (Classical.choose_spec (step s m)).2
  let sq := seqS κ st ⟨(∅, fun _ => 0), h0⟩
  have hsucc : ∀ m, sq (m + 1) = st (sq m) m := fun m => rfl
  have mono : ∀ m m', m ≤ m' → (sq m).1.1 ⊆ (sq m').1.1 ∧
      ∀ i ∈ (sq m).1.1, (sq m').1.2 i = (sq m).1.2 i := by
    intro m m' hle
    induction m', hle using Nat.le_induction with
    | base => exact ⟨subset_rfl, fun _ _ => rfl⟩
    | succ k _ ih =>
      rw [hsucc]
      obtain ⟨h1, h2, -, -⟩ := hst (sq k) k
      exact ⟨ih.1.trans h1, fun i hi => by rw [h2 i (ih.1 hi), ih.2 i hi]⟩
  classical
  let φf : I → ℤ := fun i => if h : ∃ m, i ∈ (sq m).1.1 then (sq (Nat.find h)).1.2 i else 0
  have hφf : ∀ m, ∀ i ∈ (sq m).1.1, φf i = (sq m).1.2 i := by
    intro m i hi
    have h : ∃ m, i ∈ (sq m).1.1 := ⟨m, hi⟩
    simp only [φf, dif_pos h]
    exact ((mono _ _ (Nat.find_min' h hi)).2 i (Nat.find_spec h)).symm
  have hval : ∀ m (v : I →₀ ℤ), v.support ⊆ (sq m).1.1 → val φf v = val (sq m).1.2 v :=
    fun m v hv => val_congr fun i hi => hφf m i (hv hi)
  have hsupp : ∀ m, (κ (pt m)).support ⊆ (sq (m + 1)).1.1 := fun m => by
    rw [hsucc]; exact (hst (sq m) m).2.2.1
  refine ⟨φf, fun p q hpq => ?_, fun n => ?_⟩
  · by_contra hne
    obtain ⟨m1, rfl⟩ := hpt p
    obtain ⟨m2, rfl⟩ := hpt q
    set m := max m1 m2 + 1
    have s1 : (κ (pt m1)).support ⊆ (sq m).1.1 :=
      (hsupp m1).trans (mono _ _ (by omega)).1
    have s2 : (κ (pt m2)).support ⊆ (sq m).1.1 :=
      (hsupp m2).trans (mono _ _ (by omega)).1
    have sd : (κ (pt m1) - κ (pt m2)).support ⊆ (sq m).1.1 := fun i hi =>
      (Finset.mem_union.mp (Finsupp.support_sub hi)).elim (fun h => s1 h) (fun h => s2 h)
    apply (sq m).2 _ _ hne sd
    rw [← hval m _ sd, val_sub]
    simp only at hpq
    rw [hpq, sub_self]
  · obtain ⟨m, rfl⟩ := hnt n
    obtain ⟨p, hp, hpv⟩ := (hst (sq m) m).2.2.2
    refine ⟨p, ?_⟩
    simp only
    rw [← hsucc] at hp hpv
    rw [hval (m + 1) _ hp, hpv]

end OMA.P_mo_337003.Abs


namespace OMA.P_mo_337003

/-- sign `(-1)^z` for an integer `z` -/
def sg (z : ℤ) : ℤ := if Even z then 1 else -1

lemma sg_sub_one (z : ℤ) : sg (z - 1) = - sg z := by
  unfold sg
  by_cases h : Even z
  · have : ¬ Even (z - 1) := by rw [Int.even_sub_one]; exact not_not.mpr h
    simp [h, this]
  · have : Even (z - 1) := by rw [Int.even_sub_one]; exact h
    simp [h, this]

lemma sg_ne (z : ℤ) : sg z ≠ 0 := by unfold sg; split_ifs <;> norm_num

lemma sg_cases (z : ℤ) : sg z = 1 ∨ sg z = -1 := by unfold sg; split_ifs <;> simp

lemma sg_zero : sg 0 = 1 := by simp [sg]

/-- integer binomial coefficient `C r m`, zero for `m < 0` -/
def C (r m : ℤ) : ℤ := if 0 ≤ m then Ring.choose r m.toNat else 0

lemma C_neg {r m : ℤ} (h : m < 0) : C r m = 0 := by simp [C, not_le.mpr h]

lemma C_zero (r : ℤ) : C r 0 = 1 := by simp [C]

lemma C_one (r : ℤ) : C r 1 = r := by simp [C]

lemma C_pascal (r m : ℤ) : C (r + 1) m = C r m + C r (m - 1) := by
  rcases lt_trichotomy m 0 with h | h | h
  · rw [C_neg h, C_neg h, C_neg (by omega)]; ring
  · subst h; rw [C_zero, C_zero, C_neg (by norm_num)]; ring
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k + 1 := ⟨(m - 1).toNat, by omega⟩
    have e1 : ((k : ℤ) + 1).toNat = k + 1 := by omega
    have e2 : ((k : ℤ) + 1 - 1).toNat = k := by omega
    simp only [C, e1, e2, show (0:ℤ) ≤ k + 1 by omega, show (0:ℤ) ≤ k + 1 - 1 by omega, if_true]
    rw [Ring.choose_succ_succ]; ring

lemma C_two (r : ℤ) : 2 * C r 2 = r * (r - 1) := by
  induction r using Int.induction_on with
  | zero => simp [C]
  | succ n ih =>
    have := C_pascal (n : ℤ) 2
    rw [this, show (2:ℤ) - 1 = 1 by norm_num, C_one]; linear_combination ih
  | pred n ih =>
    have := C_pascal (-(n : ℤ) - 1) 2
    rw [show -(n:ℤ) - 1 + 1 = -n by ring, show (2:ℤ) - 1 = 1 by norm_num, C_one] at this
    linear_combination ih - 2 * this

lemma C_zero_left (m : ℤ) : C 0 m = if m = 0 then 1 else 0 := by
  rcases lt_trichotomy m 0 with h | h | h
  · rw [C_neg h, if_neg (by omega)]
  · subst h; simp [C_zero]
  · rw [if_neg (by omega)]
    simp only [C, show (0:ℤ) ≤ m by omega, if_true]
    exact Ring.choose_zero_pos ℤ (by omega)


abbrev I := ℤ ⊕ ℕ

/-- coordinates of the point `p` -/
def kf (p : ℤ × ℤ) : I → ℤ
  | Sum.inl n => sg p.2 * (if 0 ≤ n then C (-p.2) (p.1 - n) else C (-p.2) (n - p.1 - p.2))
  | Sum.inr j => sg (p.1 + p.2) * C (p.1 + p.2) (p.2 - j - 1)

lemma kf_finite (p : ℤ × ℤ) : (Function.support (kf p)).Finite := by
  apply Set.Finite.subset ((((Finset.Icc (min (p.1 + p.2) 0) (max p.1 0)).image Sum.inl) ∪
    ((Finset.range p.2.toNat).image Sum.inr) : Finset I).finite_toSet)
  intro i hi
  simp only [Function.mem_support] at hi
  rcases i with n | j
  · simp only [kf] at hi
    simp only [Finset.coe_union, Finset.coe_image, Finset.coe_Icc, Set.mem_union, Set.mem_image,
      Set.mem_Icc, Sum.inl.injEq, exists_eq_right, reduceCtorEq, and_false, exists_false, or_false]
    split_ifs at hi with h
    · by_cases h2 : p.1 - n < 0
      · rw [C_neg h2] at hi; simp at hi
      · omega
    · by_cases h2 : n - p.1 - p.2 < 0
      · rw [C_neg h2] at hi; simp at hi
      · omega
  · simp only [kf] at hi
    simp only [Finset.coe_union, Finset.coe_image, Finset.coe_range, Set.mem_union, Set.mem_image,
      Set.mem_Iio, Sum.inr.injEq, exists_eq_right, reduceCtorEq, and_false, exists_false, false_or]
    by_cases h2 : p.2 - j - 1 < 0
    · rw [C_neg h2] at hi; simp at hi
    · omega

noncomputable def κ (p : ℤ × ℤ) : I →₀ ℤ := Finsupp.ofSupportFinite (kf p) (kf_finite p)

lemma κ_apply (p : ℤ × ℤ) (i : I) : κ p i = kf p i := rfl

lemma κ_rec (x y : ℤ) : κ (x, y) + κ (x, y - 1) + κ (x - 1, y) = 0 := by
  ext i
  simp only [Finsupp.coe_add, Pi.add_apply, κ_apply, Finsupp.coe_zero, Pi.zero_apply]
  rcases i with n | j
  · simp only [kf, sg_sub_one]
    split_ifs with h
    · have := C_pascal (-y) (x - n)
      rw [show -(y - 1) = -y + 1 by ring, show x - 1 - n = x - n - 1 by ring]
      linear_combination (-sg y) * this
    · have := C_pascal (-y) (n - x - y + 1)
      rw [show -(y - 1) = -y + 1 by ring, show n - x - (y - 1) = n - x - y + 1 by ring,
        show n - (x - 1) - y = n - x - y + 1 by ring,
        show n - x - y + 1 - 1 = n - x - y by ring] at *
      linear_combination (-sg y) * this
  · simp only [kf]
    rw [show x + (y - 1) = x + y - 1 by ring, show x - 1 + y = x + y - 1 by ring, sg_sub_one]
    have := C_pascal (x + y - 1) (y - j - 1)
    rw [show x + y - 1 + 1 = x + y by ring] at this
    rw [show y - 1 - j - 1 = y - j - 1 - 1 by ring]
    linear_combination (sg (x + y)) * this


lemma kpos (x y n : ℤ) (h : 0 ≤ n) : κ (x, y) (Sum.inl n) = sg y * C (-y) (x - n) := by
  simp [κ_apply, kf, h]

lemma kneg (x y n : ℤ) (h : n < 0) : κ (x, y) (Sum.inl n) = sg y * C (-y) (n - x - y) := by
  simp [κ_apply, kf, not_le.mpr h]

lemma kr (x y : ℤ) (j : ℕ) : κ (x, y) (Sum.inr j) = sg (x + y) * C (x + y) (y - j - 1) := by
  simp [κ_apply, kf]

lemma sg_eq_of {y y' : ℤ} (h1 : sg y = sg y') (h2 : -(sg y * y) + sg y' * y' = 0) : y = y' := by
  rw [h1] at h2
  have : sg y' * (y' - y) = 0 := by linarith
  rcases mul_eq_zero.mp this with h | h
  · exact absurd h (sg_ne _)
  · linarith

lemma Linf (x y x' y' N : ℤ) (hN : 0 ≤ N) (hne : (x, y) ≠ (x', y'))
    (hz : ∀ n, N ≤ n → κ (x, y) (Sum.inl n) - κ (x', y') (Sum.inl n) = 0) :
    (x = x' ∧ x ≤ N) ∨ (x < N ∧ x' < N) := by
  rcases lt_trichotomy x x' with h | rfl | h
  · right
    by_contra hc
    have := hz x' (by omega)
    rw [kpos _ _ _ (by omega), kpos _ _ _ (by omega), C_neg (by omega), sub_self, C_zero] at this
    exact sg_ne y' (by linarith)
  · left
    refine ⟨rfl, ?_⟩
    by_contra hc
    have e1 := hz x (by omega)
    have e2 := hz (x - 1) (by omega)
    rw [kpos _ _ _ (by omega), kpos _ _ _ (by omega), sub_self, C_zero, C_zero] at e1
    rw [kpos _ _ _ (by omega), kpos _ _ _ (by omega), show x - (x - 1) = 1 by ring, C_one,
      C_one] at e2
    have hy := sg_eq_of (y := y) (y' := y') (by linarith) (by linarith)
    exact hne (by rw [hy])
  · right
    by_contra hc
    have := hz x (by omega)
    rw [kpos _ _ _ (by omega), kpos _ _ _ (by omega), C_neg (show x' - x < 0 by omega), sub_self,
      C_zero] at this
    exact sg_ne y (by linarith)

lemma L0 (x y x' y' N : ℤ) (hN : N ≤ -1) (hne : (x, y) ≠ (x', y'))
    (hz : ∀ n, n ≤ N → κ (x, y) (Sum.inl n) - κ (x', y') (Sum.inl n) = 0) :
    (x + y = x' + y' ∧ N ≤ x + y) ∨ (N < x + y ∧ N < x' + y') := by
  rcases lt_trichotomy (x + y) (x' + y') with h | h | h
  · right
    by_contra hc
    have := hz (x + y) (by omega)
    rw [kneg _ _ _ (by omega), kneg _ _ _ (by omega), C_neg (show x + y - x' - y' < 0 by omega),
      show x + y - x - y = 0 by ring, C_zero] at this
    exact sg_ne y (by linarith)
  · left
    refine ⟨h, ?_⟩
    by_contra hc
    have e1 := hz (x + y) (by omega)
    have e2 := hz (x + y + 1) (by omega)
    rw [kneg _ _ _ (by omega), kneg _ _ _ (by omega), show x + y - x - y = 0 by ring,
      show x + y - x' - y' = 0 by omega, C_zero, C_zero] at e1
    rw [kneg _ _ _ (by omega), kneg _ _ _ (by omega), show x + y + 1 - x - y = 1 by ring,
      show x + y + 1 - x' - y' = 1 by omega, C_one, C_one] at e2
    have hy := sg_eq_of (y := y) (y' := y') (by linarith) (by linarith)
    exact hne (Prod.ext (by simp only; omega) (by simpa using hy))
  · right
    by_contra hc
    have := hz (x' + y') (by omega)
    rw [kneg _ _ _ (by omega), kneg _ _ _ (by omega), C_neg (show x' + y' - x - y < 0 by omega),
      show x' + y' - x' - y' = 0 by ring, C_zero] at this
    exact sg_ne y' (by linarith)

lemma Lm1 (x y x' y' : ℤ) (N : ℕ) (hne : (x, y) ≠ (x', y'))
    (hz : ∀ j : ℕ, N ≤ j → κ (x, y) (Sum.inr j) - κ (x', y') (Sum.inr j) = 0) :
    (y = y' ∧ y ≤ N + 1) ∨ (y ≤ N ∧ y' ≤ N) := by
  rcases lt_trichotomy y y' with h | rfl | h
  · right
    by_contra hc
    have := hz (y' - 1).toNat (by omega)
    rw [kr, kr, show y' - ((y' - 1).toNat : ℤ) - 1 = 0 by omega,
      C_neg (show y - ((y' - 1).toNat : ℤ) - 1 < 0 by omega), C_zero] at this
    exact sg_ne (x' + y') (by linarith)
  · left
    refine ⟨rfl, ?_⟩
    by_contra hc
    have e1 := hz (y - 1).toNat (by omega)
    have e2 := hz (y - 2).toNat (by omega)
    rw [kr, kr, show y - ((y - 1).toNat : ℤ) - 1 = 0 by omega, C_zero, C_zero] at e1
    rw [kr, kr, show y - ((y - 2).toNat : ℤ) - 1 = 1 by omega, C_one, C_one] at e2
    have ha := sg_eq_of (y := x + y) (y' := x' + y) (by linarith) (by linarith)
    exact hne (by rw [show x = x' by omega])
  · right
    by_contra hc
    have := hz (y - 1).toNat (by omega)
    rw [kr, kr, show y - ((y - 1).toNat : ℤ) - 1 = 0 by omega,
      C_neg (show y' - ((y - 1).toNat : ℤ) - 1 < 0 by omega), C_zero] at this
    exact sg_ne (x + y) (by linarith)

lemma κ_inj : Function.Injective κ := by
  rintro ⟨x, y⟩ ⟨x', y'⟩ h
  by_contra hne
  have hz : ∀ i, κ (x, y) i - κ (x', y') i = 0 := fun i => by rw [h, sub_self]
  have A := Linf x y x' y' 0 le_rfl hne (fun n _ => hz _)
  have B := L0 x y x' y' (-1) le_rfl hne (fun n _ => hz _)
  have D := Lm1 x y x' y' 0 hne (fun j _ => hz _)
  apply hne
  simp only [Prod.mk.injEq]
  omega


lemma sg_m1 : sg (-1) = -1 := by norm_num [sg, Int.even_iff]
lemma sg_p1 : sg 1 = -1 := by norm_num [sg, Int.even_iff]

lemma sg_neg_one_sub (y : ℤ) : sg (-1 - y) = - sg y := by
  rw [show -1 - y = -y - 1 by ring, sg_sub_one]
  simp [sg, even_neg]

lemma coreB (x y x' y' k : ℤ) (hk : 3 ≤ k) (hle : x' ≤ x) (hne : (x, y) ≠ (x', y'))
    (h1 : (x, y) ≠ (k, 0))
    (hz : ∀ n, k - 2 ≤ n → n ≠ k → κ (x, y) (Sum.inl n) - κ (x', y') (Sum.inl n) = 0)
    (hk0 : κ (x, y) (Sum.inl k) - κ (x', y') (Sum.inl k) ≠ 0) : False := by
  have ev : ∀ n, 0 ≤ n → κ (x, y) (Sum.inl n) - κ (x', y') (Sum.inl n) =
      sg y * C (-y) (x - n) - sg y' * C (-y') (x' - n) := fun n hn => by
    rw [kpos _ _ _ hn, kpos _ _ _ hn]
  rcases lt_or_ge (k + 1) x with hx | hx
  · -- x > k + 1
    rcases lt_or_eq_of_le hle with hlt | heq
    · have := hz x (by omega) (by omega)
      rw [ev _ (by omega), sub_self, C_zero, C_neg (show x' - x < 0 by omega)] at this
      exact sg_ne y (by linarith)
    · subst heq
      have e1 := hz x' (by omega) (by omega)
      have e2 := hz (x' - 1) (by omega) (by omega)
      rw [ev _ (by omega), sub_self, C_zero, C_zero] at e1
      rw [ev _ (by omega), show x' - (x' - 1) = 1 by ring, C_one, C_one] at e2
      have := sg_eq_of (y := y) (y' := y') (by linarith) (by linarith)
      exact hne (by rw [this])
  rcases lt_or_eq_of_le hx with hx | hx
  swap
  · -- x = k + 1
    rcases lt_or_eq_of_le hle with hlt | heq
    · have := hz x (by omega) (by omega)
      rw [ev _ (by omega), sub_self, C_zero, C_neg (show x' - x < 0 by omega)] at this
      exact sg_ne y (by linarith)
    · subst heq
      have e1 := hz x' (by omega) (by omega)
      have e2 := hz (k - 1) (by omega) (by omega)
      have e0 := hk0
      rw [ev _ (by omega), sub_self, C_zero, C_zero] at e1
      rw [ev _ (by omega), show x' - (k - 1) = 2 by omega] at e2
      rw [ev _ (by omega), show x' - k = 1 by omega, C_one, C_one] at e0
      have hs : sg y = sg y' := by linarith
      rw [hs] at e0 e2
      have hc : C (-y) 2 = C (-y') 2 := by
        have : sg y' * (C (-y) 2 - C (-y') 2) = 0 := by linarith
        rcases mul_eq_zero.mp this with h | h
        · exact absurd h (sg_ne _)
        · linarith
      have t1 := C_two (-y)
      have t2 := C_two (-y')
      have hyy : y ≠ y' := by rintro rfl; apply e0; ring
      have hsum : y + y' + 1 = 0 := by
        have : (y - y') * (y + y' + 1) = 0 := by nlinarith
        rcases mul_eq_zero.mp this with h | h
        · exact absurd (by linarith) hyy
        · exact h
      have := sg_neg_one_sub y
      rw [show -1 - y = y' by linarith, ← hs] at this
      exact sg_ne y (by linarith)
  rcases lt_or_ge x k with hx2 | hx2
  · -- x < k
    apply hk0
    rw [ev _ (by omega), C_neg (by omega), C_neg (by omega)]; ring
  have hxk : x = k := by omega
  subst hxk
  rcases lt_or_ge x' (x - 1) with h3 | h3
  · have := hz (x - 1) (by omega) (by omega)
    rw [ev _ (by omega), show x - (x - 1) = 1 by ring, C_one,
      C_neg (show x' - (x - 1) < 0 by omega)] at this
    have hy : y = 0 := by
      rcases sg_cases y with h | h <;> rw [h] at this <;> linarith
    exact h1 (by rw [hy])
  rcases lt_or_eq_of_le h3 with h4 | h4
  swap
  · -- x' = x - 1
    subst h4
    have e1 := hz (x - 1) (by omega) (by omega)
    have e2 := hz (x - 2) (by omega) (by omega)
    rw [ev _ (by omega), show x - (x - 1) = 1 by ring, sub_self, C_one, C_zero] at e1
    rw [ev _ (by omega), show x - (x - 2) = 2 by ring, show x - 1 - (x - 2) = 1 by ring,
      C_one] at e2
    rcases sg_cases y with hy | hy <;> rcases sg_cases y' with hy' | hy' <;>
      rw [hy, hy'] at e1 e2
    · have : y = -1 := by linarith
      subst this; rw [sg_m1] at hy; norm_num at hy
    · have : y = 1 := by linarith
      subst this; rw [sg_p1] at hy; norm_num at hy
    · have : y = 1 := by linarith
      subst this
      have t := C_two (-1)
      have : y' = 1 := by linarith
      subst this; rw [sg_p1] at hy'; norm_num at hy'
    · have : y = -1 := by linarith
      subst this
      have t := C_two (- -1)
      norm_num at t e2
      have : y' = 0 := by linarith
      subst this; rw [sg_zero] at hy'; norm_num at hy'
  · -- x' = x
    have h5 : x' = x := by omega
    subst h5
    have e0 := hk0
    have e1 := hz (x' - 1) (by omega) (by omega)
    have e2 := hz (x' - 2) (by omega) (by omega)
    rw [ev _ (by omega), sub_self, C_zero, C_zero] at e0
    rw [ev _ (by omega), show x' - (x' - 1) = 1 by ring, C_one, C_one] at e1
    rw [ev _ (by omega), show x' - (x' - 2) = 2 by ring] at e2
    have t1 := C_two (-y)
    have t2 := C_two (-y')
    rcases sg_cases y with hy | hy <;> rcases sg_cases y' with hy' | hy' <;>
      rw [hy, hy'] at e0 e1 e2
    · exact e0 (by ring)
    · have : y' = -y := by linarith
      subst this
      have : y = 0 := by nlinarith
      subst this; exact h1 rfl
    · have : y' = -y := by linarith
      subst this
      have : y = 0 := by nlinarith
      subst this; exact h1 rfl
    · exact e0 (by ring)


def bt : I → ℕ
  | Sum.inl n => n.natAbs
  | Sum.inr j => j + 1

def bnd (J : Finset I) : ℕ := J.sum bt

lemma bt_le {J : Finset I} {i : I} (h : i ∈ J) : bt i ≤ bnd J :=
  Finset.single_le_sum (fun _ _ => Nat.zero_le _) h

lemma inl_notin {J : Finset I} {n : ℤ} (h : (bnd J : ℤ) < |n|) : Sum.inl n ∉ J := by
  intro hm
  have := bt_le hm
  simp only [bt] at this
  rw [Int.abs_eq_natAbs] at h
  omega

lemma inr_notin {J : Finset I} {j : ℕ} (h : bnd J ≤ j) : Sum.inr j ∉ J := by
  intro hm
  have := bt_le hm
  simp only [bt] at this
  omega

lemma zero_of_notin {v : I →₀ ℤ} {S : Finset I} (hv : v.support ⊆ S) {i : I} (hi : i ∉ S) :
    v i = 0 := by
  by_contra h
  exact hi (hv (Finsupp.mem_support_iff.mpr h))

lemma H1 (J : Finset I) :
    {pq : (ℤ × ℤ) × (ℤ × ℤ) | pq.1 ≠ pq.2 ∧ (κ pq.1 - κ pq.2).support ⊆ J}.Finite := by
  set M : ℤ := (bnd J : ℤ)
  have hM : 0 ≤ M := Int.natCast_nonneg _
  let S : Set (ℤ × ℤ) := Set.Icc (-2 * M - 2) (M + 1) ×ˢ Set.Icc (-2 * M - 2) (M + 1)
  have hS : S.Finite := (Set.finite_Icc _ _).prod (Set.finite_Icc _ _)
  apply (hS.prod hS).subset
  rintro ⟨⟨x, y⟩, ⟨x', y'⟩⟩ ⟨hne, hsub⟩
  have hz : ∀ i, i ∉ J → κ (x, y) i - κ (x', y') i = 0 := fun i hi => by
    have := zero_of_notin hsub hi
    simpa using this
  have A := Linf x y x' y' (M + 1) (by omega) hne
    (fun n hn => hz _ (inl_notin (by rw [abs_of_nonneg (by omega)]; omega)))
  have B := L0 x y x' y' (-M - 1) (by omega) hne
    (fun n hn => hz _ (inl_notin (by rw [abs_of_neg (by omega)]; omega)))
  have D := Lm1 x y x' y' (bnd J) hne (fun j hj => hz _ (inr_notin hj))
  simp only [S, Set.mem_prod, Set.mem_Icc]
  omega

lemma κ_p0 (k : ℤ) (hk : 0 ≤ k) : κ (k, 0) = Finsupp.single (Sum.inl k) 1 := by
  ext i
  rcases i with n | j
  · rw [Finsupp.single_apply]
    by_cases hn : 0 ≤ n
    · rw [kpos _ _ _ hn, sg_zero, neg_zero, C_zero_left]
      by_cases h : n = k
      · subst h; simp
      · rw [if_neg (by omega), if_neg (by intro h'; exact h (Sum.inl_injective h').symm)]; ring
    · rw [kneg _ _ _ (by omega), C_neg (by omega),
        if_neg (by intro h'; have := Sum.inl_injective h'; omega)]; ring
  · rw [kr, C_neg (by omega)]; simp

lemma H2 (J : Finset I) : ∃ i ∉ J, ∃ p0, κ p0 = Finsupp.single i 1 ∧
      (∀ q, (κ q).support ⊆ insert i J → (κ q).support ⊆ J ∨ q = p0) ∧
      (∀ q r, q ≠ r → q ≠ p0 → r ≠ p0 → (κ q - κ r).support ⊆ insert i J →
        (κ q - κ r).support ⊆ J) := by
  set M : ℤ := (bnd J : ℤ)
  have hM : 0 ≤ M := Int.natCast_nonneg _
  set k : ℤ := M + 3
  have hiJ : Sum.inl k ∉ J := inl_notin (by rw [abs_of_nonneg (by omega)]; omega)
  -- outside coordinates vanish
  have outs : ∀ v : I →₀ ℤ, v.support ⊆ insert (Sum.inl k) J →
      ∀ n, M < |n| → n ≠ k → v (Sum.inl n) = 0 := by
    intro v hv n hn hnk
    apply zero_of_notin hv
    rw [Finset.mem_insert, not_or]
    exact ⟨fun h => hnk (Sum.inl_injective h), inl_notin hn⟩
  have toJ : ∀ v : I →₀ ℤ, v.support ⊆ insert (Sum.inl k) J → v (Sum.inl k) = 0 →
      v.support ⊆ J := by
    intro v hv h0 j hj
    rcases Finset.mem_insert.mp (hv hj) with h | h
    · subst h; exact absurd h0 (Finsupp.mem_support_iff.mp hj)
    · exact h
  refine ⟨Sum.inl k, hiJ, (k, 0), κ_p0 k (by omega), ?_, ?_⟩
  · rintro ⟨x, y⟩ hq
    by_cases h0 : κ (x, y) (Sum.inl k) = 0
    · exact Or.inl (toJ _ hq h0)
    right
    have hxk : k ≤ x := by
      by_contra hc
      rw [kpos _ _ _ (by omega), C_neg (by omega), mul_zero] at h0
      exact h0 rfl
    have hx : x = k := by
      by_contra hc
      have := outs _ hq x (by rw [abs_of_nonneg (by omega)]; omega) hc
      rw [kpos _ _ _ (by omega), sub_self, C_zero, mul_one] at this
      exact sg_ne y this
    subst hx
    have := outs _ hq (k - 1) (by rw [abs_of_nonneg (by omega)]; omega) (by omega)
    rw [kpos _ _ _ (by omega), show k - (k - 1) = 1 by ring, C_one] at this
    have hy : y = 0 := by
      rcases sg_cases y with h | h <;> rw [h] at this <;> linarith
    rw [hy]
  · rintro ⟨x, y⟩ ⟨x', y'⟩ hqr hq hr hsub
    by_cases h0 : (κ (x, y) - κ (x', y')) (Sum.inl k) = 0
    · exact toJ _ hsub h0
    exfalso
    have hz : ∀ n, k - 2 ≤ n → n ≠ k →
        κ (x, y) (Sum.inl n) - κ (x', y') (Sum.inl n) = 0 := fun n hn hnk => by
      have := outs _ hsub n (by rw [abs_of_nonneg (by omega)]; omega) hnk
      simpa using this
    simp only [Finsupp.coe_sub, Pi.sub_apply] at h0
    rcases le_total x' x with hle | hle
    · exact coreB x y x' y' k (by omega) hle hqr hq hz h0
    · exact coreB x' y' x y k (by omega) hle (Ne.symm hqr) hr
        (fun n hn hnk => by rw [← neg_sub, hz n hn hnk, neg_zero])
        (by rw [← neg_sub]; exact neg_ne_zero.mpr h0)

end OMA.P_mo_337003

open OMA.P_mo_337003 in
theorem OMA.solution : type_of% @OMA.S_mo_337003.main := by
  obtain ⟨φ, hφ⟩ := OMA.P_mo_337003.Abs.abstract κ (exists_surjective_nat _) κ_inj H1 H2
  refine ⟨fun p => OMA.P_mo_337003.Abs.val φ (κ p), hφ, fun x y => ?_⟩
  simp only
  rw [← OMA.P_mo_337003.Abs.val_add, ← OMA.P_mo_337003.Abs.val_add, κ_rec]
  simp [OMA.P_mo_337003.Abs.val]
