import OMAStatements.S_mo_395612
import Mathlib

namespace OMA.MO395612

private lemma pow_reduce {R : Type*} [Ring R] {n : ℕ} (hn : 1 < n)
    (hpow : ∀ x : R, x ^ n = x) (x : R) :
    ∀ k : ℕ, ∃ r : Fin n, x ^ k = x ^ (r : ℕ) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : k < n
    · exact ⟨⟨k, hk⟩, rfl⟩
    · have hkn : n ≤ k := Nat.le_of_not_lt hk
      have hlt : k - n + 1 < k := by omega
      obtain ⟨r, hr⟩ := ih (k - n + 1) hlt
      refine ⟨r, ?_⟩
      have hsplit : k = (k - n) + n := by omega
      conv_lhs => rw [hsplit, pow_add, hpow x, ← pow_succ]
      exact hr

private def idealGen {D : Type*} [Ring D] (z₀ : D) : AddSubgroup D :=
  AddSubgroup.closure { z : D | ∃ r s : D, z = r * z₀ * s }

private lemma mem_idealGen_self {D : Type*} [Ring D] (z₀ : D) : z₀ ∈ idealGen z₀ :=
  AddSubgroup.subset_closure ⟨1, 1, by simp⟩

private lemma idealGen_mul_left {D : Type*} [Ring D] {z₀ : D} (r : D) {u : D}
    (hu : u ∈ idealGen z₀) : r * u ∈ idealGen z₀ := by
  refine AddSubgroup.closure_induction (p := fun u _ => r * u ∈ idealGen z₀) ?_ ?_ ?_ ?_ hu
  · rintro z ⟨a, b, rfl⟩
    exact AddSubgroup.subset_closure ⟨r * a, b, by simp [mul_assoc]⟩
  · simp
  · intro x y _ _ hx hy
    rw [mul_add]
    exact AddSubgroup.add_mem _ hx hy
  · intro x _ hx
    rw [mul_neg]
    exact AddSubgroup.neg_mem _ hx

private lemma idealGen_mul_right {D : Type*} [Ring D] {z₀ : D} {u : D}
    (hu : u ∈ idealGen z₀) (s : D) : u * s ∈ idealGen z₀ := by
  refine AddSubgroup.closure_induction (p := fun u _ => u * s ∈ idealGen z₀) ?_ ?_ ?_ ?_ hu
  · rintro z ⟨a, b, rfl⟩
    exact AddSubgroup.subset_closure ⟨a, b * s, by simp [mul_assoc]⟩
  · simp
  · intro x y _ _ hx hy
    rw [add_mul]
    exact AddSubgroup.add_mem _ hx hy
  · intro x _ hx
    rw [neg_mul]
    exact AddSubgroup.neg_mem _ hx

private lemma idealGen_mul_eq_zero {D : Type*} [Ring D] {x y : D}
    (h : ∀ r : D, x * r * y = 0) {u v : D}
    (hu : u ∈ idealGen x) (hv : v ∈ idealGen y) : u * v = 0 := by
  refine AddSubgroup.closure_induction (p := fun u _ => u * v = 0) ?_ ?_ ?_ ?_ hu
  · rintro z ⟨r₁, s₁, rfl⟩
    refine AddSubgroup.closure_induction (p := fun v _ => r₁ * x * s₁ * v = 0) ?_ ?_ ?_ ?_ hv
    · rintro w ⟨r₂, s₂, rfl⟩
      have h0 : x * (s₁ * r₂) * y = 0 := h (s₁ * r₂)
      calc
        r₁ * x * s₁ * (r₂ * y * s₂) = r₁ * (x * (s₁ * r₂) * y) * s₂ := by
          simp only [mul_assoc]
        _ = 0 := by rw [h0, mul_zero, zero_mul]
    · simp
    · intro a b _ _ ha hb
      rw [mul_add, ha, hb, add_zero]
    · intro a _ ha
      rw [mul_neg, ha, neg_zero]
  · simp
  · intro a b _ _ ha hb
    rw [add_mul, ha, hb, add_zero]
  · intro a _ ha
    rw [neg_mul, ha, neg_zero]

private def liftRingCon {R D : Type*} [Ring R] [Ring D] (q : R →+* D) (z₀ : D) : RingCon R where
  r u v := q u - q v ∈ idealGen z₀
  iseqv :=
    { refl := fun u => by simp
      symm := fun {u v} h => by
        have : q v - q u = -(q u - q v) := by abel
        rw [this]
        exact AddSubgroup.neg_mem _ h
      trans := fun {u v w} h₁ h₂ => by
        have : q u - q w = (q u - q v) + (q v - q w) := by abel
        rw [this]
        exact AddSubgroup.add_mem _ h₁ h₂ }
  add' := fun {u₁ v₁ u₂ v₂} h₁ h₂ => by
    have : q (u₁ + u₂) - q (v₁ + v₂) = (q u₁ - q v₁) + (q u₂ - q v₂) := by
      simp only [map_add]
      abel
    rw [this]
    exact AddSubgroup.add_mem _ h₁ h₂
  mul' := fun {u₁ v₁ u₂ v₂} h₁ h₂ => by
    have : q (u₁ * u₂) - q (v₁ * v₂) =
        (q u₁ - q v₁) * q u₂ + q v₁ * (q u₂ - q v₂) := by
      simp only [map_mul]
      noncomm_ring
    rw [this]
    exact AddSubgroup.add_mem _ (idealGen_mul_right h₁ (q u₂)) (idealGen_mul_left (q v₁) h₂)

private lemma eval₂_mul_comm {F E : Type*} [CommRing F] [Ring E]
    (f : F →+* E) (x : E) (hx : ∀ c : F, x * f c = f c * x)
    (p q : Polynomial F) :
    Polynomial.eval₂ f x (p * q) = Polynomial.eval₂ f x p * Polynomial.eval₂ f x q := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ =>
    rw [add_mul, Polynomial.eval₂_add, Polynomial.eval₂_add, add_mul, hp₁, hp₂]
  | monomial k c =>
    induction q using Polynomial.induction_on' with
    | add q₁ q₂ hq₁ hq₂ =>
      rw [mul_add, Polynomial.eval₂_add, Polynomial.eval₂_add, mul_add, hq₁, hq₂]
    | monomial m d =>
      rw [Polynomial.monomial_mul_monomial, Polynomial.eval₂_monomial,
        Polynomial.eval₂_monomial, Polynomial.eval₂_monomial, map_mul, pow_add]
      have hcomm : Commute (x ^ k) (f d) := Commute.pow_left (hx d) k
      calc
        f c * f d * (x ^ k * x ^ m) = f c * (f d * x ^ k) * x ^ m := by
          simp only [mul_assoc]
        _ = f c * (x ^ k * f d) * x ^ m := by rw [← hcomm.eq]
        _ = f c * x ^ k * (f d * x ^ m) := by simp only [mul_assoc]

private lemma eval₂_finset_prod_comm {ι F E : Type*} [CommRing F] [Ring E]
    (f : F →+* E) (x : E) (hx : ∀ c : F, x * f c = f c * x)
    (s : Finset ι) (g : ι → Polynomial F)
    (hcomm : Set.Pairwise (s : Set ι) (Function.onFun Commute fun i => Polynomial.eval₂ f x (g i))) :
    Polynomial.eval₂ f x (∏ i ∈ s, g i) =
      s.noncommProd (fun i => Polynomial.eval₂ f x (g i)) hcomm := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Polynomial.eval₂_one, Finset.noncommProd_empty]
  | insert a s ha ih =>
    have hcomm' : Set.Pairwise (s : Set ι)
        (Function.onFun Commute fun i => Polynomial.eval₂ f x (g i)) :=
      hcomm.mono (by simp)
    rw [Finset.prod_insert ha, eval₂_mul_comm f x hx, ih hcomm',
      ← Finset.noncommProd_insert_of_notMem s a (fun i => Polynomial.eval₂ f x (g i)) hcomm ha]

private lemma exists_zero_of_noncommProd_apply_eq_zero {ι D : Type*} [Ring D]
    (s : Finset ι) (g : ι → AddMonoid.End D)
    (hcomm : Set.Pairwise (s : Set ι) (Function.onFun Commute g))
    {w : D} (hw : w ≠ 0)
    (hzero : (s.noncommProd g hcomm) w = 0) :
    ∃ i ∈ s, ∃ x : D, x ≠ 0 ∧ g i x = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.noncommProd_empty] at hzero
    exact absurd hzero hw
  | insert a s ha ih =>
    rw [Finset.noncommProd_insert_of_notMem s a g hcomm ha] at hzero
    have hcomm' : Set.Pairwise (s : Set ι) (Function.onFun Commute g) :=
      hcomm.mono (by simp)
    set y := (s.noncommProd g hcomm') w
    change g a y = 0 at hzero
    by_cases hy : y = 0
    · obtain ⟨i, hi, x, hx, hgx⟩ := ih hcomm' hy
      exact ⟨i, Finset.mem_insert_of_mem hi, x, hx, hgx⟩
    · exact ⟨a, Finset.mem_insert_self a s, y, hy, hzero⟩

private lemma domain_comm_of_pow_eq_self {D : Type*} [Ring D] [IsDomain D] {n : ℕ}
    (hn : 1 < n) (hpow : ∀ x : D, x ^ n = x) : ∀ a b : D, a * b = b * a := by
  classical
  intro a b
  by_contra hab
  -- Step 1: characteristic of D is a prime p
  have h2pow : ((2 ^ n - 2 : ℕ) : D) = 0 := by
    have hle : 2 ≤ 2 ^ n := by
      have : 2 ^ 1 ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) (by omega)
      simpa using this
    rw [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_ofNat]
    have h2 := hpow (2 : D)
    rw [h2, sub_self]
  have h2pos : 0 < 2 ^ n - 2 := by
    have : 2 ^ 2 ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  set p := ringChar D
  have hp_dvd : p ∣ 2 ^ n - 2 := (ringChar.spec D (2 ^ n - 2)).mp h2pow
  have hp_ne : p ≠ 0 := by
    intro h0
    rw [h0, zero_dvd_iff] at hp_dvd
    omega
  have hp : Nat.Prime p := by
    rcases CharP.char_is_prime_or_zero D p with h | h
    · exact h
    · exact absurd h hp_ne
  have hp_cast : (p : D) = 0 := (ringChar.spec D p).mpr dvd_rfl
  -- Step 2: F := Subring.closure {a} is a finite subring of D
  let F : Subring D := Subring.closure {a}
  have haF : a ∈ F := Subring.subset_closure (Set.mem_singleton a)
  let spanA : Set D :=
    Set.range (fun c : Fin n → Fin p => ∑ j : Fin n, ((c j : ℕ) : D) * a ^ (j : ℕ))
  have hspanA_zero : (0 : D) ∈ spanA := by
    refine ⟨fun _ => ⟨0, hp.pos⟩, ?_⟩
    simp
  have hspanA_add : ∀ x ∈ spanA, ∀ y ∈ spanA, x + y ∈ spanA := by
    rintro _ ⟨c₁, rfl⟩ _ ⟨c₂, rfl⟩
    refine ⟨fun j => ⟨((c₁ j : ℕ) + (c₂ j : ℕ)) % p, Nat.mod_lt _ hp.pos⟩, ?_⟩
    dsimp only
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← add_mul]
    congr 1
    have hdiv := Nat.div_add_mod ((c₁ j : ℕ) + (c₂ j : ℕ)) p
    have hcast : (((c₁ j : ℕ) + (c₂ j : ℕ) : ℕ) : D) =
        (((c₁ j : ℕ) + (c₂ j : ℕ)) % p : ℕ) := by
      conv_lhs => rw [← hdiv]
      push_cast
      rw [hp_cast, zero_mul, zero_add]
    simpa [Nat.cast_add] using hcast.symm
  have hspanA_neg : ∀ x ∈ spanA, -x ∈ spanA := by
    rintro _ ⟨c, rfl⟩
    refine ⟨fun j => ⟨(p - (c j : ℕ)) % p, Nat.mod_lt _ hp.pos⟩, ?_⟩
    dsimp only
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← neg_mul]
    congr 1
    have hle : (c j : ℕ) ≤ p := le_of_lt (c j).2
    have hadd : ((p - (c j : ℕ) : ℕ) : D) + ((c j : ℕ) : D) = 0 := by
      rw [← Nat.cast_add, Nat.sub_add_cancel hle, hp_cast]
    have hneg : ((p - (c j : ℕ) : ℕ) : D) = -((c j : ℕ) : D) := eq_neg_of_add_eq_zero_left hadd
    have hdiv := Nat.div_add_mod (p - (c j : ℕ)) p
    have hcast : ((p - (c j : ℕ) : ℕ) : D) = (((p - (c j : ℕ)) % p : ℕ) : D) := by
      conv_lhs => rw [← hdiv]
      push_cast
      rw [hp_cast, zero_mul, zero_add]
    rw [← hcast, hneg]
  have hspanA_term : ∀ (m : ℕ) (k : ℕ), (m : D) * a ^ k ∈ spanA := by
    intro m k
    obtain ⟨r, hr⟩ := pow_reduce hn hpow a k
    refine ⟨fun j => if j = r then ⟨m % p, Nat.mod_lt _ hp.pos⟩ else ⟨0, hp.pos⟩, ?_⟩
    dsimp only
    rw [Finset.sum_eq_single r]
    · simp only [↓reduceIte, hr]
      congr 1
      have hdiv := Nat.div_add_mod m p
      conv_rhs => rw [← hdiv]
      push_cast
      rw [hp_cast, zero_mul, zero_add]
    · intro j _ hj
      simp [hj]
    · intro hr'
      exact absurd (Finset.mem_univ r) hr'
  have hspanA_one : (1 : D) ∈ spanA := by
    simpa using hspanA_term 1 0
  have hspanA_mul : ∀ x ∈ spanA, ∀ y ∈ spanA, x * y ∈ spanA := by
    rintro _ ⟨c₁, rfl⟩ _ ⟨c₂, rfl⟩
    dsimp only
    rw [Finset.sum_mul]
    refine Finset.sum_induction (p := fun z => z ∈ spanA) _
      (fun _ _ hx hy => hspanA_add _ hx _ hy) hspanA_zero fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_induction (p := fun z => z ∈ spanA) _
      (fun _ _ hx hy => hspanA_add _ hx _ hy) hspanA_zero fun j _ => ?_
    have hmul : (((c₁ i : ℕ) : D) * a ^ (i : ℕ)) * (((c₂ j : ℕ) : D) * a ^ (j : ℕ)) =
        (((c₁ i : ℕ) * (c₂ j : ℕ) : ℕ) : D) * a ^ ((i : ℕ) + (j : ℕ)) := by
      rw [Nat.cast_mul, pow_add]
      have hcomm : a ^ (i : ℕ) * ((c₂ j : ℕ) : D) = ((c₂ j : ℕ) : D) * a ^ (i : ℕ) :=
        (Nat.cast_commute (c₂ j : ℕ) (a ^ (i : ℕ))).symm
      calc
        ((c₁ i : ℕ) : D) * a ^ (i : ℕ) * (((c₂ j : ℕ) : D) * a ^ (j : ℕ))
            = ((c₁ i : ℕ) : D) * (a ^ (i : ℕ) * ((c₂ j : ℕ) : D)) * a ^ (j : ℕ) := by
              simp only [mul_assoc]
        _ = ((c₁ i : ℕ) : D) * (((c₂ j : ℕ) : D) * a ^ (i : ℕ)) * a ^ (j : ℕ) := by rw [hcomm]
        _ = ((c₁ i : ℕ) : D) * ((c₂ j : ℕ) : D) * (a ^ (i : ℕ) * a ^ (j : ℕ)) := by
              simp only [mul_assoc]
    rw [hmul]
    exact hspanA_term ((c₁ i : ℕ) * (c₂ j : ℕ)) ((i : ℕ) + (j : ℕ))
  let S_sub : Subring D :=
    { carrier := spanA
      mul_mem' := fun hx hy => hspanA_mul _ hx _ hy
      one_mem' := hspanA_one
      add_mem' := fun hx hy => hspanA_add _ hx _ hy
      zero_mem' := hspanA_zero
      neg_mem' := fun hx => hspanA_neg _ hx }
  have hF_le : F ≤ S_sub := by
    rw [Subring.closure_le]
    rintro z rfl
    change z ∈ spanA
    simpa using hspanA_term 1 1
  have hspanA_fin : spanA.Finite := Set.finite_range _
  have hF_fin_set : (F : Set D).Finite := hspanA_fin.subset hF_le
  have : Finite F := hF_fin_set.to_subtype
  let : Fintype F := Fintype.ofFinite F
  -- F is a finite field via Wedderburn's little theorem
  let : Field F := (Finite.isDomain_to_isField F).toField
  -- Step 3: Polynomial identity ∏ u : F, (X - C u) = X ^ q - X in F[X]
  set q := Fintype.card F
  have hpoly_eq : (∏ u : F, (Polynomial.X - Polynomial.C u)) =
      (Polynomial.X ^ q - Polynomial.X : Polynomial F) := by
    have hmonic : (Polynomial.X ^ q - Polynomial.X : Polynomial F).Monic := by
      have hq1 : 1 < q := Fintype.one_lt_card
      have hdeg : (Polynomial.X : Polynomial F).degree < (Polynomial.X ^ q : Polynomial F).degree := by
        rw [Polynomial.degree_X, Polynomial.degree_X_pow]
        exact_mod_cast hq1
      exact (Polynomial.monic_X_pow q).sub_of_left hdeg
    have hroots : (Polynomial.X ^ q - Polynomial.X : Polynomial F).roots = Finset.univ.val :=
      FiniteField.roots_X_pow_card_sub_X F
    have hcard : (Polynomial.X ^ q - Polynomial.X : Polynomial F).roots.card =
        (Polynomial.X ^ q - Polynomial.X : Polynomial F).natDegree := by
      rw [hroots, Finset.card_val, Finset.card_univ,
        FiniteField.X_pow_card_sub_X_natDegree_eq F Fintype.one_lt_card]
    have hprod := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmonic hcard
    rw [hroots] at hprod
    exact hprod
  -- Step 4: Evaluate in AddMonoid.End D using L_a and R_u
  let L : D →+* AddMonoid.End D :=
    { toFun := AddMonoidHom.mulLeft
      map_one' := by ext z; exact one_mul z
      map_mul' := fun x y => by ext z; exact mul_assoc x y z
      map_zero' := by ext z; exact zero_mul z
      map_add' := fun x y => by ext z; exact add_mul x y z }
  let R_F : F →+* AddMonoid.End D :=
    { toFun := fun u => AddMonoidHom.mulRight (u : D)
      map_one' := by ext z; exact mul_one z
      map_mul' := fun u v => by
        ext z
        have hcomm : (u : D) * (v : D) = (v : D) * (u : D) := by
          have := congrArg Subtype.val (mul_comm u v)
          simpa using this
        change z * ((u : D) * (v : D)) = (z * (v : D)) * (u : D)
        rw [hcomm, mul_assoc]
      map_zero' := by ext z; exact mul_zero z
      map_add' := fun u v => by ext z; exact mul_add z (u : D) (v : D) }
  have hLR_comm : ∀ u : F, L a * R_F u = R_F u * L a := by
    intro u
    ext z
    change a * (z * (u : D)) = (a * z) * (u : D)
    exact (mul_assoc a z (u : D)).symm
  let aF : F := ⟨a, haF⟩
  have hLa_pow : (L a) ^ q - L a = 0 := by
    have haq : aF ^ q = aF := FiniteField.pow_card aF
    have haqD : a ^ q = a := by
      have := congrArg Subtype.val haq
      simpa [aF] using this
    rw [← map_pow, haqD, sub_self]
  let g : F → AddMonoid.End D := fun u => L a - R_F u
  have hg_comm : ∀ u v : F, Commute (g u) (g v) := by
    intro u v
    have hRR : R_F u * R_F v = R_F v * R_F u := by rw [← map_mul, mul_comm, map_mul]
    change (L a - R_F u) * (L a - R_F v) = (L a - R_F v) * (L a - R_F u)
    rw [sub_mul, mul_sub, mul_sub, sub_mul, mul_sub, mul_sub, hLR_comm u, hLR_comm v, hRR]
    abel
  have heval_lin : ∀ u : F,
      Polynomial.eval₂ R_F (L a) (Polynomial.X - Polynomial.C u) = g u := by
    intro u
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C]
  have hpw_univ : Set.Pairwise ((Finset.univ : Finset F) : Set F) (Function.onFun Commute g) :=
    fun u _ v _ _ => hg_comm u v
  have hpw_eval : Set.Pairwise ((Finset.univ : Finset F) : Set F)
      (Function.onFun Commute fun u => Polynomial.eval₂ R_F (L a) (Polynomial.X - Polynomial.C u)) := by
    intro u _ v _ _
    dsimp only [Function.onFun]
    rw [heval_lin u, heval_lin v]
    exact hg_comm u v
  have hprod_zero : (Finset.univ : Finset F).noncommProd g hpw_univ = 0 := by
    have h1 := eval₂_finset_prod_comm R_F (L a) hLR_comm Finset.univ
      (fun u => Polynomial.X - Polynomial.C u) hpw_eval
    have h2 : Polynomial.eval₂ R_F (L a) (Polynomial.X ^ q - Polynomial.X : Polynomial F) = 0 := by
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_X, hLa_pow]
    rw [hpoly_eq, h2] at h1
    have h3 : (Finset.univ : Finset F).noncommProd
        (fun u => Polynomial.eval₂ R_F (L a) (Polynomial.X - Polynomial.C u)) hpw_eval =
        (Finset.univ : Finset F).noncommProd g hpw_univ :=
      Finset.noncommProd_congr rfl (fun u _ => heval_lin u) _
    rw [← h3, ← h1]
  -- Peel off the factor u = aF and apply to b
  let s : Finset F := Finset.univ.erase aF
  have hs_ins : insert aF s = Finset.univ := Finset.insert_erase (Finset.mem_univ aF)
  have haF_not_s : aF ∉ s := Finset.notMem_erase aF Finset.univ
  have hpw_s : Set.Pairwise (s : Set F) (Function.onFun Commute g) :=
    fun u _ v _ _ => hg_comm u v
  have hpw_ins : Set.Pairwise ((insert aF s : Finset F) : Set F) (Function.onFun Commute g) :=
    fun u _ v _ _ => hg_comm u v
  have hprod_split : s.noncommProd g hpw_s * g aF = 0 := by
    have hcomm_a : Commute (g aF) (s.noncommProd g hpw_s) :=
      Finset.noncommProd_commute _ _ _ _ (fun i _ => hg_comm aF i)
    rw [← hcomm_a.eq]
    have hstep := Finset.noncommProd_insert_of_notMem s aF g hpw_ins haF_not_s
    rw [← hstep]
    have hcongr : (insert aF s).noncommProd g hpw_ins =
        (Finset.univ : Finset F).noncommProd g hpw_univ :=
      Finset.noncommProd_congr hs_ins (fun _ _ => rfl) _
    rw [hcongr, hprod_zero]
  have hw_ne : g aF b ≠ 0 := by
    intro h0
    change a * b - b * a = 0 at h0
    exact hab (sub_eq_zero.mp h0)
  have hsw_zero : (s.noncommProd g hpw_s) (g aF b) = 0 := by
    have := congrArg (fun f : AddMonoid.End D => f b) hprod_split
    simpa using this
  obtain ⟨u, hu_s, x, hx_ne, hgx⟩ :=
    exists_zero_of_noncommProd_apply_eq_zero s g hpw_s hw_ne hsw_zero
  have hu_ne : u ≠ aF := (Finset.mem_erase.mp hu_s).1
  have hax : a * x = x * (u : D) := by
    change a * x - x * (u : D) = 0 at hgx
    exact sub_eq_zero.mp hgx
  -- Step 5: ∀ f ∈ F, ∃ f' ∈ F, f * x = x * f'
  have hFx : ∀ f : D, f ∈ F → ∃ f' : D, f' ∈ F ∧ f * x = x * f' := by
    let T_norm : Subring D :=
      { carrier := { f : D | ∃ f' : D, f' ∈ F ∧ f * x = x * f' }
        mul_mem' := by
          rintro f₁ f₂ ⟨g₁, hg₁, h₁⟩ ⟨g₂, hg₂, h₂⟩
          refine ⟨g₁ * g₂, F.mul_mem hg₁ hg₂, ?_⟩
          rw [mul_assoc, h₂, ← mul_assoc, h₁, mul_assoc]
        one_mem' := ⟨1, F.one_mem, by simp⟩
        add_mem' := by
          rintro f₁ f₂ ⟨g₁, hg₁, h₁⟩ ⟨g₂, hg₂, h₂⟩
          refine ⟨g₁ + g₂, F.add_mem hg₁ hg₂, ?_⟩
          rw [add_mul, h₁, h₂, mul_add]
        zero_mem' := ⟨0, F.zero_mem, by simp⟩
        neg_mem' := by
          rintro f₁ ⟨g₁, hg₁, h₁⟩
          refine ⟨-g₁, F.neg_mem hg₁, ?_⟩
          rw [neg_mul, h₁, mul_neg] }
    have hle : F ≤ T_norm := by
      rw [Subring.closure_le]
      rintro z rfl
      exact ⟨(u : D), u.2, hax⟩
    exact fun f hf => hle hf
  have hFx_pow : ∀ (j : ℕ) (f : F), ∃ f' : F, (f : D) * x ^ j = x ^ j * (f' : D) := by
    intro j
    induction j with
    | zero => intro f; exact ⟨f, by simp⟩
    | succ j ih =>
      intro f
      obtain ⟨f₁, hf₁⟩ := ih f
      obtain ⟨g₁, hg₁F, hg₁⟩ := hFx (f₁ : D) f₁.2
      refine ⟨⟨g₁, hg₁F⟩, ?_⟩
      rw [pow_succ, ← mul_assoc, hf₁, mul_assoc, hg₁, ← mul_assoc]
  -- Step 6: Build finite subring D₀ = ∑_{j < n} x^j * F containing a and x
  let spanFx : Set D :=
    Set.range (fun c : Fin n → F => ∑ j : Fin n, x ^ (j : ℕ) * (c j : D))
  have hD0_zero : (0 : D) ∈ spanFx := ⟨fun _ => 0, by simp⟩
  have hD0_add : ∀ y₁ ∈ spanFx, ∀ y₂ ∈ spanFx, y₁ + y₂ ∈ spanFx := by
    rintro _ ⟨c₁, rfl⟩ _ ⟨c₂, rfl⟩
    refine ⟨fun j => c₁ j + c₂ j, ?_⟩
    dsimp only
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [mul_add]
  have hD0_neg : ∀ y₁ ∈ spanFx, -y₁ ∈ spanFx := by
    rintro _ ⟨c, rfl⟩
    refine ⟨fun j => -c j, ?_⟩
    dsimp only
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [mul_neg]
  have hD0_term : ∀ (k : ℕ) (f : F), x ^ k * (f : D) ∈ spanFx := by
    intro k f
    obtain ⟨r, hr⟩ := pow_reduce hn hpow x k
    refine ⟨fun j => if j = r then f else 0, ?_⟩
    dsimp only
    rw [Finset.sum_eq_single r]
    · simp [hr]
    · intro j _ hj; simp [hj]
    · intro hr'; exact absurd (Finset.mem_univ r) hr'
  have hD0_one : (1 : D) ∈ spanFx := by
    simpa using hD0_term 0 1
  have hD0_mul : ∀ y₁ ∈ spanFx, ∀ y₂ ∈ spanFx, y₁ * y₂ ∈ spanFx := by
    rintro _ ⟨c₁, rfl⟩ _ ⟨c₂, rfl⟩
    dsimp only
    rw [Finset.sum_mul]
    refine Finset.sum_induction (p := fun z => z ∈ spanFx) _
      (fun _ _ hy₁ hy₂ => hD0_add _ hy₁ _ hy₂) hD0_zero fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_induction (p := fun z => z ∈ spanFx) _
      (fun _ _ hy₁ hy₂ => hD0_add _ hy₁ _ hy₂) hD0_zero fun j _ => ?_
    obtain ⟨f', hf'⟩ := hFx_pow (j : ℕ) (c₁ i)
    have hmul : (x ^ (i : ℕ) * (c₁ i : D)) * (x ^ (j : ℕ) * (c₂ j : D)) =
        x ^ ((i : ℕ) + (j : ℕ)) * ((f' * c₂ j : F) : D) := by
      calc
        x ^ (i : ℕ) * (c₁ i : D) * (x ^ (j : ℕ) * (c₂ j : D))
            = x ^ (i : ℕ) * ((c₁ i : D) * x ^ (j : ℕ)) * (c₂ j : D) := by
              simp only [mul_assoc]
        _ = x ^ (i : ℕ) * (x ^ (j : ℕ) * (f' : D)) * (c₂ j : D) := by rw [hf']
        _ = x ^ ((i : ℕ) + (j : ℕ)) * ((f' * c₂ j : F) : D) := by
              rw [pow_add, Subring.coe_mul]
              simp only [mul_assoc]
    rw [hmul]
    exact hD0_term ((i : ℕ) + (j : ℕ)) (f' * c₂ j)
  let D₀ : Subring D :=
    { carrier := spanFx
      mul_mem' := fun hx hy => hD0_mul _ hx _ hy
      one_mem' := hD0_one
      add_mem' := fun hx hy => hD0_add _ hx _ hy
      zero_mem' := hD0_zero
      neg_mem' := fun hx => hD0_neg _ hx }
  have hD0_fin : (D₀ : Set D).Finite := Set.finite_range _
  have : Finite D₀ := hD0_fin.to_subtype
  have hD0_comm := (Finite.isDomain_to_isField D₀).mul_comm
  have ha_D0 : a ∈ D₀ := by
    change a ∈ spanFx
    simpa [aF] using hD0_term 0 aF
  have hx_D0 : x ∈ D₀ := by
    change x ∈ spanFx
    simpa using hD0_term 1 1
  have hax_comm : a * x = x * a := by
    have := congrArg Subtype.val (hD0_comm ⟨a, ha_D0⟩ ⟨x, hx_D0⟩)
    simpa using this
  have hxu : x * (a - (u : D)) = 0 := by
    rw [mul_sub, ← hax_comm, hax, sub_self]
  have hau : a - (u : D) = 0 := (mul_eq_zero.mp hxu).resolve_left hx_ne
  have ha_eq_u : aF = u := Subtype.ext (sub_eq_zero.mp hau)
  exact hu_ne ha_eq_u.symm

end OMA.MO395612

theorem OMA.solution : type_of% @OMA.S_mo_395612.main := by
  intro R _ n hn hpow a b
  by_contra hab
  let S : Set (RingCon R) := { C : RingCon R | ¬ C (a * b) (b * a) }
  have hbot : (⊥ : RingCon R) ∈ S := by
    change ¬ (a * b = b * a)
    exact hab
  have hchain : ∀ T ⊆ S, IsChain (· ≤ ·) T → ∀ C₀ ∈ T, ∃ ub ∈ S, ∀ C ∈ T, C ≤ ub := by
    intro T hTS hT C₀ hC₀
    let U : RingCon R :=
      { r := fun x y => ∃ C ∈ T, C x y
        iseqv :=
          { refl := fun x => ⟨C₀, hC₀, C₀.refl x⟩
            symm := fun ⟨C, hC, hxy⟩ => ⟨C, hC, C.symm hxy⟩
            trans := fun ⟨C₁, hC₁, hxy⟩ ⟨C₂, hC₂, hyz⟩ => by
              rcases hT.total hC₁ hC₂ with h | h
              · exact ⟨C₂, hC₂, C₂.trans (h hxy) hyz⟩
              · exact ⟨C₁, hC₁, C₁.trans hxy (h hyz)⟩ }
        add' := fun ⟨C₁, hC₁, h₁⟩ ⟨C₂, hC₂, h₂⟩ => by
          rcases hT.total hC₁ hC₂ with h | h
          · exact ⟨C₂, hC₂, C₂.add (h h₁) h₂⟩
          · exact ⟨C₁, hC₁, C₁.add h₁ (h h₂)⟩
        mul' := fun ⟨C₁, hC₁, h₁⟩ ⟨C₂, hC₂, h₂⟩ => by
          rcases hT.total hC₁ hC₂ with h | h
          · exact ⟨C₂, hC₂, C₂.mul (h h₁) h₂⟩
          · exact ⟨C₁, hC₁, C₁.mul h₁ (h h₂)⟩ }
    refine ⟨U, ?_, fun C hC x y hxy => ⟨C, hC, hxy⟩⟩
    rintro ⟨C, hC, h⟩
    exact hTS hC h
  obtain ⟨P, _, hP_max⟩ := zorn_le_nonempty₀ S hchain ⊥ hbot
  have hP_mem : ¬ P (a * b) (b * a) := hP_max.prop
  let D := P.Quotient
  let q : R →+* D := P.mk'
  have hq_surj : Function.Surjective q := fun x => Quotient.inductionOn' x fun r => ⟨r, rfl⟩
  have hD_pow : ∀ x : D, x ^ n = x := by
    intro x
    obtain ⟨r, rfl⟩ := hq_surj x
    rw [← map_pow, hpow r]
  have hD_noncomm : q a * q b ≠ q b * q a := by
    intro h
    rw [← map_mul, ← map_mul] at h
    exact hP_mem ((RingCon.eq P).mp h)
  have hD_red : ∀ u : D, u ^ 2 = 0 → u = 0 := by
    intro u hu
    have hsplit : n = (n - 2) + 2 := by omega
    calc
      u = u ^ n := (hD_pow u).symm
      _ = u ^ (n - 2) * u ^ 2 := by conv_lhs => rw [hsplit, pow_add]
      _ = 0 := by rw [hu, mul_zero]
  have hD_nontriv : Nontrivial D := ⟨⟨q a * q b, q b * q a, hD_noncomm⟩⟩
  have hD_nozero : NoZeroDivisors D := by
    refine ⟨fun {x y} hxy => ?_⟩
    by_contra hne
    obtain ⟨hx, hy⟩ := not_or.mp hne
    have hyx : y * x = 0 := by
      apply hD_red
      calc
        (y * x) ^ 2 = y * (x * y) * x := by simp only [sq, mul_assoc]
        _ = 0 := by rw [hxy, mul_zero, zero_mul]
    have hxry : ∀ r : D, x * r * y = 0 := by
      intro r
      apply hD_red
      calc
        (x * r * y) ^ 2 = x * r * (y * x) * r * y := by simp only [sq, mul_assoc]
        _ = 0 := by rw [hyx, mul_zero, zero_mul, zero_mul]
    have hmem_c : ∀ z₀ : D, z₀ ≠ 0 → q (a * b) - q (b * a) ∈ OMA.MO395612.idealGen z₀ := by
      intro z₀ hz₀
      let C := OMA.MO395612.liftRingCon q z₀
      have hP_le : P ≤ C := by
        intro u v huv
        change q u - q v ∈ OMA.MO395612.idealGen z₀
        have : q u = q v := (RingCon.eq P).mpr huv
        rw [this, sub_self]
        exact AddSubgroup.zero_mem _
      have hnot_le : ¬ C ≤ P := by
        intro hle
        obtain ⟨r₀, hr₀⟩ := hq_surj z₀
        have hC0 : C r₀ 0 := by
          change q r₀ - q 0 ∈ OMA.MO395612.idealGen z₀
          rw [hr₀, map_zero, sub_zero]
          exact OMA.MO395612.mem_idealGen_self z₀
        have hP0 : P r₀ 0 := hle hC0
        have : q r₀ = q 0 := (RingCon.eq P).mpr hP0
        rw [hr₀, map_zero] at this
        exact hz₀ this
      have hC_not_S : C ∉ S := fun hCS => hnot_le (hP_max.le_of_ge hCS hP_le)
      change ¬ ¬ C (a * b) (b * a) at hC_not_S
      exact not_not.mp hC_not_S
    have hcA : q (a * b) - q (b * a) ∈ OMA.MO395612.idealGen x := hmem_c x hx
    have hcB : q (a * b) - q (b * a) ∈ OMA.MO395612.idealGen y := hmem_c y hy
    have hcc : (q (a * b) - q (b * a)) ^ 2 = 0 := by
      rw [sq]
      exact OMA.MO395612.idealGen_mul_eq_zero hxry hcA hcB
    have hc0 : q (a * b) - q (b * a) = 0 := hD_red _ hcc
    have heq : q a * q b = q b * q a := by
      rw [← map_mul, ← map_mul]
      exact sub_eq_zero.mp hc0
    exact hD_noncomm heq
  have : IsDomain D := NoZeroDivisors.to_isDomain D
  exact hD_noncomm (OMA.MO395612.domain_comm_of_pow_eq_self hn hD_pow (q a) (q b))
