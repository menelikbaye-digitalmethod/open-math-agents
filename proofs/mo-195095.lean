import OMAStatements.S_mo_195095

open CategoryTheory OMA.S_mo_195095

namespace ProcyclicWitness

abbrev G := freeProfinite 2
abbrev C (p : Nat.Primes) := Multiplicative (ZMod (p.val ^ 2))
local instance nonzeroModulus (p : Nat.Primes) : NeZero (p.val ^ 2) := ⟨pow_ne_zero _ p.property.ne_zero⟩

abbrev T (p : Nat.Primes) : ProfiniteGrp := ProfiniteGrp.ofFiniteGrp (FiniteGrp.of (C p))

def a : G := ProfiniteGrp.ProfiniteCompletion.etaFn _ (FreeGroup.of (0 : Fin 2))

def onWords (p : Nat.Primes) : FreeGroup (Fin 2) →* C p :=
  FreeGroup.lift (fun _ ↦ Multiplicative.ofAdd 1)

noncomputable def project (p : Nat.Primes) : G ⟶ T p :=
  ProfiniteGrp.ProfiniteCompletion.lift (GrpCat.ofHom (onWords p))

noncomputable def q (p : Nat.Primes) : G →* C p := (project p).hom.toMonoidHom

private theorem project_a (p : Nat.Primes) : q p a = Multiplicative.ofAdd 1 := by
  have h := ProfiniteGrp.ProfiniteCompletion.lift_eta (P := T p) (GrpCat.ofHom (onWords p))
  have hh := ConcreteCategory.congr_hom h (FreeGroup.of (0 : Fin 2))
  change q p a = onWords p (FreeGroup.of (0 : Fin 2)) at hh
  simpa [onWords] using hh

private theorem order_a (p : Nat.Primes) : orderOf (q p a) = p.val ^ 2 := by
  rw [project_a, orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]

def conditions (p : Nat.Primes) : Set G :=
  Set.range (fun y : G ↦ y ^ p.val) ∩ {x | orderOf (q p x) = p.val}

private theorem conditions_closed (p : Nat.Primes) : IsClosed (conditions p) := by
  haveI : NeZero (p.val ^ 2) := ⟨pow_ne_zero _ p.property.ne_zero⟩
  haveI : Finite (T p) := inferInstanceAs (Finite (C p))
  have hc : IsClosed {b : T p | orderOf b = p.val} :=
    Set.Finite.isClosed (Set.toFinite _)
  exact (isCompact_range (continuous_id.pow p.val : Continuous (fun x : G ↦ x ^ p.val))).isClosed.inter
    (hc.preimage (project p).hom.continuous)

private theorem exists_witness : ∃ h : G, ∀ p, h ∈ conditions p := by
  classical
  suffices (⋂ p, conditions p).Nonempty by simpa using this
  apply CompactSpace.iInter_nonempty conditions_closed
  intro S
  let m := ∏ p ∈ S, p.val
  refine ⟨a ^ m, Set.mem_iInter.mpr (fun p ↦ Set.mem_iInter.mpr fun hp ↦ ?_)⟩
  let t := ∏ r ∈ S.erase p, r.val
  have hm : p.val * t = m := Finset.mul_prod_erase S (fun r : Nat.Primes ↦ r.val) hp
  have hpt : ¬ p.val ∣ t := by
    intro ht
    obtain ⟨r,hr,hd⟩ := p.property.prime.exists_mem_finset_dvd ht
    exact (Finset.mem_erase.mp hr).1 (Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.property r.property).mp hd).symm)
  refine ⟨⟨a ^ t, by change (a ^ t) ^ p.val = a ^ m; rw [← pow_mul, mul_comm, hm]⟩, ?_⟩
  change orderOf (q p (a ^ m)) = p.val
  rw [map_pow]
  haveI : Fact p.val.Prime := ⟨p.property⟩
  apply orderOf_eq_prime
  · rw [← pow_mul, ← orderOf_dvd_iff_pow_eq_one, order_a, ← hm, pow_two]
    exact ⟨t, by ring⟩
  · intro h
    have hd := orderOf_dvd_iff_pow_eq_one.mpr h
    rw [order_a, ← hm, pow_two] at hd
    exact hpt (Nat.dvd_of_mul_dvd_mul_left p.property.pos hd)

end ProcyclicWitness

open ProcyclicWitness

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_195095.main) := by
  classical
  intro hclaim
  obtain ⟨h, hh⟩ := ProcyclicWitness.exists_witness
  let S : Finset G := {h}
  let H := (Subgroup.closure (S : Set G)).topologicalClosure
  have hhH : h ∈ H := (Subgroup.closure (S : Set G)).le_topologicalClosure
    (Subgroup.subset_closure (by simp [S]))
  obtain ⟨U,inc,N,hN,hclosed,hbij⟩ :=
    hclaim 2 (by decide) H (Subgroup.isClosed_topologicalClosure _) ⟨S,rfl⟩
  let e := MulEquiv.ofBijective ((QuotientGroup.mk' N).comp (Subgroup.inclusion inc)) hbij
  let r : U →* H := e.symm.toMonoidHom.comp (QuotientGroup.mk' N)
  have fixes (x : H) : r (Subgroup.inclusion inc x) = x := e.symm_apply_apply x
  haveI : U.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  let k := U.toSubgroup.normalCore.index
  have hk : 0 < k := Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero
  obtain ⟨p, hlarge, hp⟩ := Nat.exists_infinite_primes (k + 1)
  let P : Nat.Primes := ⟨p,hp⟩
  obtain ⟨⟨y, hy⟩, ho⟩ := hh P
  change y ^ p = h at hy
  change orderOf (q P h) = p at ho
  let z : U := ⟨y ^ k, U.toSubgroup.normalCore_le (U.toSubgroup.normalCore.pow_index_mem y)⟩
  let h' : H := ⟨h,hhH⟩
  have heq : z ^ p = Subgroup.inclusion inc (h' ^ k) := by
    apply Subtype.ext
    change (y ^ k) ^ p = h ^ k
    rw [pow_right_comm,hy]
  have hr : r z ^ p = h' ^ k := by rw [← map_pow, heq, fixes]
  let L := ((powMonoidHom (α := C P) p).comp (q P)).ker
  have hL : H ≤ L := by
    apply Subgroup.topologicalClosure_minimal
    · apply (Subgroup.closure_le L).mpr
      intro x hx
      have hx' : x = h := by simpa [S] using hx
      subst x
      change (q P h) ^ p = 1
      rw [← ho, pow_orderOf_eq_one]
    · haveI : NeZero (p ^ 2) := ⟨pow_ne_zero _ hp.ne_zero⟩
      haveI : Finite (T P) := inferInstanceAs (Finite (Multiplicative (ZMod (p ^ 2))))
      have hc : IsClosed {b : T P | b ^ p = 1} := Set.Finite.isClosed (Set.toFinite _)
      exact hc.preimage (project P).hom.continuous
  have kills : (q P ((r z : H) : G)) ^ p = 1 := hL (r z).property
  have bad : (q P h) ^ k = 1 := by
    have h'':= congrArg (fun v : H ↦ q P (v : G)) hr
    simpa [map_pow, h'] using h''.symm.trans (by simpa using kills)
  have hd := orderOf_dvd_iff_pow_eq_one.mpr bad
  rw [ho] at hd
  have := Nat.le_of_dvd hk hd
  omega
