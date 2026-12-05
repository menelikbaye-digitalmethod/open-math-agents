import OMAStatements.S_mo_140854

/- References:
James A. Nickerson, Ultraproducts in commutative algebra, 1983. https://trace.tennessee.edu/handle/20.500.14382/36566
D_S, What is known about the Krull dimension of an ultrapower ring?, 2013. https://mathoverflow.net/questions/140854
-/

namespace OMA.Mo140854

open Filter

universe u v
variable {X : Type u} {R : Type v} [CommRing R] (F : Ultrafilter X)

private def liftedIdeal (I : Ideal R) : Ideal (Germ (F : Filter X) R) where
  carrier := {g | g.liftOn (fun f => ∀ᶠ x in (F : Filter X), f x ∈ I)
    (fun _ _ h => propext ⟨fun hf => (h.and hf).mono fun _ ⟨e, hm⟩ => e ▸ hm,
      fun hg => (h.and hg).mono fun _ ⟨e, hm⟩ => e.symm ▸ hm⟩)}
  zero_mem' := Filter.Eventually.of_forall fun _ => I.zero_mem
  add_mem' := fun {a b} => Germ.inductionOn₂ a b fun _ _ hf hg =>
    (hf.and hg).mono fun _ h => I.add_mem h.1 h.2
  smul_mem' := fun a b => Germ.inductionOn₂ a b fun _ _ hg =>
    hg.mono fun _ h => I.mul_mem_left _ h

private theorem mem_liftedIdeal (I : Ideal R) (f : X → R) :
    (f : Germ (F : Filter X) R) ∈ liftedIdeal F I ↔
      ∀ᶠ x in (F : Filter X), f x ∈ I := Iff.rfl

private theorem const_mem_liftedIdeal (I : Ideal R) (a : R) :
    Germ.const (l := (F : Filter X)) a ∈ liftedIdeal F I ↔ a ∈ I := by
  change (∀ᶠ _ : X in (F : Filter X), a ∈ I) ↔ a ∈ I
  simp

private theorem liftedIdeal_prime (I : Ideal R) (hI : I.IsPrime) :
    (liftedIdeal F I).IsPrime := by
  refine ⟨?_, ?_⟩
  · intro h
    exact hI.ne_top (I.eq_top_of_isUnit_mem
      ((const_mem_liftedIdeal F I 1).mp (by simp [h])) isUnit_one)
  · intro a b
    induction a, b using Germ.inductionOn₂ with
    | h f g =>
      intro h
      exact Ultrafilter.eventually_or.mp (h.mono fun _ hx => hI.mem_or_mem hx)

private def liftPrime : PrimeSpectrum R ↪o PrimeSpectrum (Germ (F : Filter X) R) where
  toFun p := ⟨liftedIdeal F p.asIdeal, liftedIdeal_prime F _ p.isPrime⟩
  inj' := by
    intro p q h
    have he := congrArg PrimeSpectrum.asIdeal h
    apply PrimeSpectrum.ext
    ext a
    rw [← const_mem_liftedIdeal F p.asIdeal a, ← const_mem_liftedIdeal F q.asIdeal a]
    change liftedIdeal F p.asIdeal = liftedIdeal F q.asIdeal at he
    rw [he]
  map_rel_iff' := by
    intro p q
    constructor
    · intro h a ha
      exact (const_mem_liftedIdeal F q.asIdeal a).mp
        (h ((const_mem_liftedIdeal F p.asIdeal a).mpr ha))
    · intro h g
      exact Germ.inductionOn g fun f hf => hf.mono fun _ hx => h hx

private theorem exists_large_exponent
    (hF : ∃ A : ℕ → Set X, (∀ k : ℕ, A k ∈ F) ∧ (⋂ k : ℕ, A k) = ∅) :
    ∃ t : X → ℕ, ∀ k, ∀ᶠ x in (F : Filter X), k ≤ t x := by
  classical
  obtain ⟨A, hA, he⟩ := hF
  have hx (x : X) : ∃ n, x ∉ A n := by
    by_contra! hn
    have hm := Set.mem_iInter.mpr hn
    rw [he] at hm
    exact hm
  refine ⟨fun x => Nat.find (hx x), ?_⟩
  have hprefix (k : ℕ) : ∀ᶠ x in (F : Filter X), ∀ i < k, x ∈ A i := by
    induction k with
    | zero => simp
    | succ k ih =>
      filter_upwards [ih, show ∀ᶠ x in (F : Filter X), x ∈ A k from hA k] with x h₁ h₂ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hil | rfl
      · exact h₁ i hil
      · exact h₂
  intro k
  filter_upwards [hprefix k] with x h
  exact Nat.le_of_not_gt fun hk => Nat.find_spec (hx x) (h _ hk)

private theorem prime_between_lifts
    (hF : ∃ A : ℕ → Set X, (∀ k : ℕ, A k ∈ F) ∧ (⋂ k : ℕ, A k) = ∅)
    {p q : PrimeSpectrum R} (hpq : p < q) :
    ∃ r, liftPrime F p < r ∧ r < liftPrime F q := by
  obtain ⟨a, haq, hap⟩ := SetLike.exists_of_lt (show p.asIdeal < q.asIdeal from hpq)
  obtain ⟨t, ht⟩ := exists_large_exponent F hF
  let P := (liftPrime F p).asIdeal
  let Q := (liftPrime F q).asIdeal
  let hP : P.IsPrime := (liftPrime F p).isPrime
  let hQ : Q.IsPrime := (liftPrime F q).isPrime
  let c : Germ (F : Filter X) R := Germ.const a
  let b : Germ (F : Filter X) R := (fun x => a ^ t x : X → R)
  have hcP : c ∉ P := fun h => hap ((const_mem_liftedIdeal F _ a).mp h)
  have hcQ : c ∈ Q := (const_mem_liftedIdeal F _ a).mpr haq
  have hbP : b ∉ P := by
    intro h
    have he := (mem_liftedIdeal F p.asIdeal (fun x => a ^ t x)).mp h
    obtain ⟨x, hx⟩ := he.exists
    exact hap (p.isPrime.mem_of_pow_mem (t x) hx)
  -- The varying power is divisible by every fixed positive power of c.
  have hb (k : ℕ) : ∃ d, b = c ^ (k + 1) * d := by
    refine ⟨((fun x => a ^ (t x - (k + 1)) : X → R) : Germ (F : Filter X) R), ?_⟩
    change b = ((fun _ : X => a) : Germ (F : Filter X) R) ^ (k + 1) * _
    rw [← Germ.coe_pow, ← Germ.coe_mul]
    apply Germ.coe_eq.mpr
    filter_upwards [ht (k + 1)] with x hx
    change a ^ t x = a ^ (k + 1) * a ^ (t x - (k + 1))
    rw [← pow_add, Nat.add_sub_of_le hx]
  -- A prime avoiding M is contained in Q and omits c.
  let M := Submonoid.powers c ⊔ Q.primeCompl
  let J := P ⊔ Ideal.span {b}
  have hdis : Disjoint (↑J : Set (Germ (F : Filter X) R)) (↑M : Set (Germ (F : Filter X) R)) := by
    apply Set.disjoint_left.mpr
    intro y hy hyM
    change y ∈ J at hy
    change y ∈ M at hyM
    obtain ⟨_, hu, s, hs, rfl⟩ := Submonoid.mem_sup.mp hyM
    obtain ⟨k, rfl⟩ := (Submonoid.mem_powers_iff _ _).mp hu
    obtain ⟨w, hw, z, hz, he⟩ := Submodule.mem_sup.mp hy
    obtain ⟨v, rfl⟩ := Ideal.mem_span_singleton.mp hz
    obtain ⟨d, hd⟩ := hb k
    rw [hd, pow_succ] at he
    have hprod : c ^ k * (s - c * d * v) ∈ P := by
      convert hw using 1
      linear_combination -he
    have hsub := (hP.mem_or_mem hprod).resolve_left
      (fun h => hcP (hP.mem_of_pow_mem k h))
    have hPQ : P ≤ Q := (liftPrime F).monotone hpq.le
    have hmul : c * d * v ∈ Q := by
      exact Q.mul_mem_right v (Q.mul_mem_right d hcQ)
    apply Ideal.mem_primeCompl_iff.mp hs
    simpa only [sub_add_cancel] using Q.add_mem (hPQ hsub) hmul
  obtain ⟨I, hI, hJI, hIM⟩ := J.exists_le_prime_disjoint M hdis
  have hspan : Ideal.span {b} ≤ J := le_sup_right
  have hbI : b ∈ I := hJI (hspan (Ideal.subset_span (Set.mem_singleton b)))
  have hpowers : Submonoid.powers c ≤ M := le_sup_left
  have hcompl : Q.primeCompl ≤ M := le_sup_right
  have hcI : c ∉ I := fun h =>
    Set.disjoint_left.mp hIM h (hpowers (Submonoid.mem_powers c))
  have hIQ : I ≤ Q := by
    intro y hy
    by_contra hn
    exact Set.disjoint_left.mp hIM hy
      (hcompl (Ideal.mem_primeCompl_iff.mpr hn))
  exact ⟨⟨I, hI⟩, lt_of_le_not_ge (le_sup_left.trans hJI) (fun h => hbP (h hbI)),
    lt_of_le_not_ge hIQ (fun h => hcI (h hcQ))⟩

private theorem lifted_dimension_succ
    (hF : ∃ A : ℕ → Set X, (∀ k : ℕ, A k ∈ F) ∧ (⋂ k : ℕ, A k) = ∅)
    {n : ℕ} (hn : n ≠ 0) (hnR : ((n : ℕ∞) : WithBot ℕ∞) ≤ ringKrullDim R) :
    (((n + 1 : ℕ) : ℕ∞) : WithBot ℕ∞) ≤ ringKrullDim (Germ (F : Filter X) R) := by
  obtain ⟨s, hs⟩ := Order.le_krullDim_iff.mp hnR
  have hs₀ : s.length ≠ 0 := hs.symm ▸ hn
  let tail := s.tail hs₀
  have hstep : s.head < tail.head := by
    rw [RelSeries.head_tail]
    let i : Fin s.length := ⟨0, Nat.pos_of_ne_zero hs₀⟩
    have hzero : i.castSucc = 0 := Fin.ext (by simp [i])
    have hi : 1 < s.length + 1 := by omega
    have hone : i.succ = 1 := (Fin.one_eq_mk_of_lt hi).trans (Fin.ext rfl) |>.symm
    have h : s.toFun i.castSucc < s.toFun i.succ := s.step i
    simpa only [RelSeries.head, hzero, hone] using h
  obtain ⟨q, hq₁, hq₂⟩ := prime_between_lifts F hF hstep
  let lifted : LTSeries (PrimeSpectrum (Germ (F : Filter X) R)) :=
    tail.map ⟨liftPrime F, fun h => (liftPrime F).strictMono h⟩
  have h₂ : (q, lifted.head) ∈ ({ab | ab.1 < ab.2} : SetRel _ _) := hq₂
  let middle := lifted.cons q h₂
  have hmid : middle.head = q := RelSeries.head_cons lifted q h₂
  let extended := middle.cons (liftPrime F s.head) (by
    change liftPrime F s.head < middle.head
    rw [hmid]
    exact hq₁)
  have hlen : extended.length = n + 1 := by
    simp [extended, middle, lifted, tail, RelSeries.cons, RelSeries.append, RelSeries.singleton,
      RelSeries.tail, RelSeries.map]
    omega
  exact Order.le_krullDim_iff.mpr ⟨extended, hlen⟩

private theorem lifted_dimension_gt
    (hF : ∃ A : ℕ → Set X, (∀ k : ℕ, A k ∈ F) ∧ (⋂ k : ℕ, A k) = ∅)
    (h₁ : 1 ≤ ringKrullDim R) (ht : ringKrullDim R < ⊤) :
    ringKrullDim R < ringKrullDim (Germ (F : Filter X) R) := by
  obtain ⟨d, hd⟩ := WithBot.ne_bot_iff_exists.mp
    (ne_of_gt (lt_of_lt_of_le (by decide : (⊥ : WithBot ℕ∞) < 1) h₁))
  have hdt : d ≠ ⊤ := by
    intro he
    exact ht.ne (hd.symm.trans (congrArg (fun a : ℕ∞ => (a : WithBot ℕ∞)) he))
  obtain ⟨n, rfl⟩ := ENat.ne_top_iff_exists.mp hdt
  have hn : n ≠ 0 := by
    rintro rfl
    rw [← hd] at h₁
    exact (not_le_of_gt (by decide : (0 : WithBot ℕ∞) < 1)) h₁
  have hle := lifted_dimension_succ F hF hn (le_of_eq hd)
  rw [← hd]
  exact lt_of_lt_of_le (WithBot.coe_lt_coe.mpr (ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self n))) hle

private theorem germ_domain [IsDomain R] : IsDomain (Germ (F : Filter X) R) := by
  let noZeroDivisors : NoZeroDivisors (Germ (F : Filter X) R) := ⟨by
    intro a b
    induction a, b using Germ.inductionOn₂ with
    | h f g =>
      intro h
      have he : (f * g : X → R) =ᶠ[(F : Filter X)] (0 : X → R) :=
        Germ.coe_eq.mp h
      rcases Ultrafilter.eventually_or.mp
          (he.mono fun x hx => mul_eq_zero.mp (show f x * g x = 0 from hx)) with hf | hg
      · exact Or.inl (Germ.coe_eq.mpr hf)
      · exact Or.inr (Germ.coe_eq.mpr hg)⟩
  exact NoZeroDivisors.to_isDomain _

private theorem germ_isUnit (f : X → R) (hf : ∀ᶠ x in (F : Filter X), IsUnit (f x)) :
    IsUnit (f : Germ (F : Filter X) R) := by
  classical
  have hex (x : X) : ∃ y, IsUnit (f x) → f x * y = 1 := by
    by_cases h : IsUnit (f x)
    · obtain ⟨y, hy⟩ := h.exists_right_inv
      exact ⟨y, fun _ => hy⟩
    · exact ⟨0, fun hu => (h hu).elim⟩
  choose g hg using hex
  refine isUnit_iff_exists_inv.mpr ⟨(g : Germ (F : Filter X) R), ?_⟩
  exact Germ.coe_eq.mpr (show (f * g : X → R) =ᶠ[(F : Filter X)] 1 from
    hf.mono fun x hx => hg x hx)

private theorem germ_local [IsLocalRing R] :
    IsLocalRing (Germ (F : Filter X) R) := by
  apply IsLocalRing.of_isUnit_or_isUnit_one_sub_self
  intro a
  refine Germ.inductionOn a fun f => ?_
  rcases Ultrafilter.eventually_or.mp
      (Filter.Eventually.of_forall (f := (F : Filter X))
        fun x => IsLocalRing.isUnit_or_isUnit_one_sub_self (f x)) with h | h
  · exact Or.inl (germ_isUnit F f h)
  · right
    have he : ((1 - f : X → R) : Germ (F : Filter X) R) =
        1 - (f : Germ (F : Filter X) R) :=
      (Germ.coe_sub (1 : X → R) f).trans
        (congrArg (fun g : Germ (F : Filter X) R => g - (f : Germ (F : Filter X) R))
          Germ.coe_one)
    rw [← he]
    exact germ_isUnit F (1 - f) h

end OMA.Mo140854

open OMA.Mo140854

theorem OMA.solution : type_of% @OMA.S_mo_140854.main := by
  constructor
  · intro X F hF R _ _ _ h
    refine ⟨germ_domain F, germ_local F, ?_⟩
    exact lifted_dimension_succ F hF (n := 1) Nat.one_ne_zero (le_of_eq h.symm)
  · intro X F hF R _ h₁ ht
    exact lifted_dimension_gt F hF h₁ ht
