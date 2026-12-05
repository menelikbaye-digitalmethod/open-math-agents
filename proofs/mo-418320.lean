import OMAStatements.S_mo_418320

namespace OMA.X_mo_418320

open OMA.S_mo_418320
open scoped NumberField

private lemma join_zero {R : Type*} (v : ℕ → R) :
    joinVars (Fin.elim0 : Fin 0 → R) v = v := by funext i; simp [joinVars]

private lemma join_high {R : Type*} {g : ℕ} (b : Fin g → R) (v : ℕ → R) (i : ℕ) :
    joinVars b v (g+i) = v i := by simp [joinVars, Nat.not_lt.mpr (Nat.le_add_right g i)]

private lemma eval_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (p : Expr) (v : ℕ → R) : f (p.eval v) = p.eval (f ∘ v) := by
  induction p generalizing v with
  | c => simp [Expr.eval]
  | x => rfl
  | add p q hp hq => simp [Expr.eval, hp, hq]
  | mul p q hp hq => simp [Expr.eval, hp, hq]
  | shift n p hp => exact hp _

private lemma represent {R : Type*} [CommRing R] {g : ℕ}
    (p : MvPolynomial (Fin g) ℤ) :
    ∃ q : Expr, ∀ v : ℕ → R, q.eval v = MvPolynomial.aeval (fun i : Fin g => v i) p := by
  induction p using MvPolynomial.induction_on with
  | C z => exact ⟨.c z, fun v => by simp [Expr.eval]⟩
  | add p q hp hq =>
    obtain ⟨a,ha⟩ := hp
    obtain ⟨b,hb⟩ := hq
    exact ⟨.add a b, fun v => by simp [Expr.eval, ha, hb]⟩
  | mul_X p i hp =>
    obtain ⟨a,ha⟩ := hp
    exact ⟨.mul a (.x i), fun v => by simp [Expr.eval, ha]⟩

private lemma endo_bijective (K : Type*) [Field K] [NumberField K]
    (f : (𝓞 K) →ₐ[ℤ] (𝓞 K)) : Function.Bijective f := by
  have inj : Function.Injective f := by
    apply (RingHom.injective_iff_ker_eq_bot f.toRingHom).mpr
    apply Ideal.eq_bot_of_comap_eq_bot (R := ℤ)
    ext z
    change f ((z : ℤ) : 𝓞 K) = 0 ↔ z = 0
    simp
  refine ⟨inj, fun b => ?_⟩
  obtain ⟨p,hp,hb⟩ := Algebra.IsAlgebraic.isAlgebraic (R := ℤ) b
  let f' : p.rootSet (𝓞 K) → p.rootSet (𝓞 K) :=
    (Polynomial.rootSet_maps_to' (fun x => x) f).restrict f _ _
  have hsur : Function.Surjective f' := Finite.injective_iff_surjective.mp
    (fun _ _ h => Subtype.ext (inj (congrArg Subtype.val h)))
  obtain ⟨a,ha⟩ := hsur ⟨b,Polynomial.mem_rootSet.mpr ⟨hp,hb⟩⟩
  exact ⟨a.val,congrArg Subtype.val ha⟩

private lemma no_root (K : Type*) [Field K] [NumberField K] (r : K) :
    r ^ (Module.finrank ℚ K + 1) ≠ 2 := by
  intro h
  let d := Module.finrank ℚ K
  have hn : (Algebra.norm ℚ r) ^ (d+1) = (2 : ℚ)^d := by
    have h₂ : Algebra.norm ℚ (2 : K) = (2 : ℚ)^d := Algebra.norm_natCast ℚ 2
    simpa only [map_pow, h₂] using congrArg (Algebra.norm ℚ) h
  have hv := congrArg (padicValRat 2) hn
  have h2 : padicValRat 2 (2 : ℚ) = 1 := padicValRat.self (by decide : 1 < 2)
  simp only [padicValRat.pow, h2, mul_one, Nat.cast_add, Nat.cast_one] at hv
  have hd : (0 : ℤ) < d := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
  by_cases hpos : 0 < padicValRat 2 (Algebra.norm ℚ r)
  · have hge : (1 : ℤ) ≤ padicValRat 2 (Algebra.norm ℚ r) := hpos
    nlinarith
  · have hle := le_of_not_gt hpos
    nlinarith

private def ppower (p : Expr) : ℕ → Expr
  | 0 => .c 1
  | k+1 => .mul (ppower p k) p

private lemma eval_ppower {R : Type*} [CommRing R] (p : Expr) (v : ℕ → R) (k : ℕ) :
    (ppower p k).eval v = (p.eval v)^k := by
  induction k with
  | zero => simp [ppower, Expr.eval]
  | succ k ih => simp [ppower, Expr.eval, ih, pow_succ]

private def both (k : ℕ) (p q : Expr) : Expr :=
  .add (ppower p k) (.mul (.c (-2)) (ppower q k))

private lemma eval_both (K : Type*) [Field K] [NumberField K] (p q : Expr) (v : ℕ → 𝓞 K) :
    (both (Module.finrank ℚ K + 1) p q).eval v = 0 ↔ p.eval v = 0 ∧ q.eval v = 0 := by
  simp only [both, Expr.eval, eval_ppower, Int.cast_neg, Int.cast_ofNat]
  constructor
  · intro h
    by_cases he : q.eval v = 0
    · simp [he] at h
      exact ⟨h,he⟩
    · exfalso
      let a : K := ((p.eval v : 𝓞 K) : K)
      let b : K := ((q.eval v : 𝓞 K) : K)
      have hb : b ≠ 0 := fun hz => he (Subtype.ext hz)
      apply no_root K (a / b)
      rw [div_pow, div_eq_iff (pow_ne_zero _ hb)]
      have heq : (p.eval v) ^ (Module.finrank ℚ K+1) = 2 * (q.eval v) ^ (Module.finrank ℚ K+1) := by
        linear_combination h
      change ((p.eval v : 𝓞 K) : K) ^ _ = 2 * ((q.eval v : 𝓞 K) : K) ^ _
      exact (by simpa only [map_pow, map_mul, map_ofNat] using congrArg (algebraMap (𝓞 K) K) heq)
  · rintro ⟨ha,hb⟩
    simp [ha,hb]

private lemma code_power {f : ℕ → ℕ} (hf : Primrec f) (k : ℕ) :
    ∃ g : ℕ → ℕ, Primrec g ∧ ∀ p : Expr, f p.code = p.code →
      g p.code = (ppower p k).code := by
  induction k with
  | zero => exact ⟨_,Primrec.const ((Expr.c 1).code), fun _ _ => rfl⟩
  | succ k ih =>
    obtain ⟨g,hg,he⟩ := ih
    exact ⟨_, Primrec₂.natPair.comp (Primrec.const 3) (Primrec₂.natPair.comp hg hf),
      fun p h => by simp [ppower, Expr.code, he p h, h]⟩

private lemma code_both_fixed (k : ℕ) (q : Expr) :
    ∃ g : ℕ → ℕ, Computable g ∧ ∀ p : Expr, g p.code = (both k p q).code := by
  obtain ⟨g,hg,he⟩ := code_power (f := id) Primrec.id k
  exact ⟨_, (Primrec₂.natPair.comp (Primrec.const 2) (Primrec₂.natPair.comp hg
    (Primrec.const ((Expr.mul (.c (-2)) (ppower q k)).code)))).to_comp,
    fun p => by simp [both, Expr.code, he p rfl]⟩

private lemma finite_guard (K : Type*) [Field K] [NumberField K] {g : ℕ}
    (b : Fin g → 𝓞 K) (hb : Function.Surjective (MvPolynomial.aeval b :
      MvPolynomial (Fin g) ℤ →ₐ[ℤ] 𝓞 K)) :
    ∃ q : Expr, ∀ v : ℕ → 𝓞 K, q.eval v = 0 ↔
      ∃ e : (𝓞 K) ≃+* (𝓞 K), ∀ i : Fin g, e (b i) = v i := by
  classical
  let f := (MvPolynomial.aeval b : MvPolynomial (Fin g) ℤ →ₐ[ℤ] 𝓞 K)
  obtain ⟨rels,hrels⟩ := (RingHom.ker f.toRingHom).fg_of_isNoetherianRing
  have pack (s : Finset (MvPolynomial (Fin g) ℤ)) :
      ∃ q : Expr, ∀ v : ℕ → 𝓞 K, q.eval v = 0 ↔
        ∀ r ∈ s, MvPolynomial.aeval (fun i : Fin g => v i) r = 0 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨.c 0, fun v => by simp [Expr.eval]⟩
    | insert a s has ih =>
      obtain ⟨q,hq⟩ := ih
      obtain ⟨p,hp⟩ := represent (R := 𝓞 K) a
      exact ⟨both (Module.finrank ℚ K+1) p q, fun v => by
        rw [eval_both, hp, hq]; simp⟩
  obtain ⟨q,hq⟩ := pack rels
  refine ⟨q,fun v => (hq v).trans ?_⟩
  let t := (MvPolynomial.aeval (fun i : Fin g => v i) :
    MvPolynomial (Fin g) ℤ →ₐ[ℤ] 𝓞 K)
  constructor
  · intro hv
    have hker : RingHom.ker f.toRingHom ≤ RingHom.ker t.toRingHom := by
      rw [← hrels, Ideal.span_le]
      exact hv
    let l := AlgHom.liftOfSurjective f hb t hker
    refine ⟨RingEquiv.ofBijective l.toRingHom (endo_bijective K l), fun i => ?_⟩
    change l (b i) = v i
    simpa [l,f,t] using AlgHom.liftOfSurjective_apply f hb t hker (MvPolynomial.X i)
  · rintro ⟨e,he⟩ r hr
    have hmem : r ∈ RingHom.ker f.toRingHom := hrels ▸ Ideal.subset_span hr
    have hfr : f r = 0 := hmem
    let eA : (𝓞 K) →ₐ[ℤ] (𝓞 K) := e.toRingHom.toIntAlgHom
    have H : eA.comp f = t := by ext i; simp [eA, f, t, he]
    change t r = 0
    rw [← H, AlgHom.comp_apply, hfr, map_zero]

private lemma fibers (K : Type*) [Field K] [NumberField K] {g : ℕ}
    (b : Fin g → 𝓞 K) (q : Expr) (hq : ∀ v : ℕ → 𝓞 K, q.eval v = 0 ↔
      ∃ e : (𝓞 K) ≃+* (𝓞 K), ∀ i : Fin g, e (b i) = v i)
    (p : Expr) (j : ℕ) (a : 𝓞 K) :
    (∃ v : ℕ → 𝓞 K, v (g+j) = a ∧ (both (Module.finrank ℚ K+1) p q).eval v = 0) ↔
    ∃ (e : (𝓞 K) ≃+* (𝓞 K)) (u : ℕ → 𝓞 K),
      u j = e.symm a ∧ p.eval (joinVars b u) = 0 := by
  constructor
  · rintro ⟨v,hv,h⟩
    obtain ⟨hp,hqv⟩ := (eval_both K p q v).mp h
    obtain ⟨e,he⟩ := (hq v).mp hqv
    let u := fun i => e.symm (v (g+i))
    refine ⟨e,u,congrArg e.symm hv, e.injective ?_⟩
    have H : e.toRingHom ∘ joinVars b u = v := by
      funext i
      by_cases hi : i < g
      · exact (by simpa [Function.comp, joinVars, hi] using he ⟨i,hi⟩)
      · simp [Function.comp, joinVars, hi, u, Nat.add_sub_of_le (Nat.le_of_not_lt hi)]
    rw [map_zero]
    change e.toRingHom (p.eval (joinVars b u)) = 0
    rw [eval_map, H, hp]
  · rintro ⟨e,u,huj,hp⟩
    let v := e ∘ joinVars b u
    refine ⟨v,by simp [v, join_high, huj], (eval_both K p q v).mpr ⟨?_,(hq v).mpr ?_⟩⟩
    · change p.eval (e.toRingHom ∘ joinVars b u) = 0
      rw [← eval_map, hp, map_zero]
    · exact ⟨e,fun i => by simp [v,joinVars,i.isLt]⟩

end OMA.X_mo_418320

open OMA.S_mo_418320 OMA.X_mo_418320 in
open scoped NumberField in
theorem OMA.solution : type_of% @OMA.S_mo_418320.main := by
  classical
  intro K _ _
  let g := Module.finrank ℤ (𝓞 K)
  let b := Module.finBasis ℤ (𝓞 K)
  let z : Fin 0 → 𝓞 K := Fin.elim0
  change (hasAlgorithm z ↔ hasAlgorithm b) ∧ (definesIntegers b → definesIntegers z)
  have hs : Function.Surjective (MvPolynomial.aeval b : MvPolynomial (Fin g) ℤ →ₐ[ℤ] 𝓞 K) := by
    intro y
    refine ⟨∑ i, MvPolynomial.C (b.repr y i) * MvPolynomial.X i, ?_⟩
    simpa [zsmul_eq_mul] using b.sum_repr y
  obtain ⟨q,hq⟩ := finite_guard K b hs
  let k := Module.finrank ℚ K + 1
  have hf := fibers K b q hq
  have reduce (p : Expr) : solvable z (both k p q) ↔ solvable b p := by
    constructor
    · rintro ⟨v,hv⟩
      rw [show z = Fin.elim0 from rfl, join_zero] at hv
      obtain ⟨_,u,_,hu⟩ := (hf p 0 (v (g+0))).mp ⟨v,rfl,hv⟩
      exact ⟨u,hu⟩
    · rintro ⟨u,hu⟩
      obtain ⟨v,_,hv⟩ := (hf p 0 (u 0)).mpr ⟨RingEquiv.refl _,u,rfl,hu⟩
      exact ⟨v,by simpa [z,join_zero] using hv⟩
  constructor
  · constructor
    · rintro ⟨d,hd,hdp⟩
      obtain ⟨c,hc,he⟩ := code_both_fixed k q
      exact ⟨d ∘ c,hd.comp hc,fun p => by rw [Function.comp_apply,he,hdp,reduce]⟩
    · rintro ⟨d,hd,hdp⟩
      let shiftCode := fun n => Nat.pair 4 (Nat.pair g n)
      have hc : Primrec shiftCode := Primrec₂.natPair.comp (Primrec.const 4)
        (Primrec₂.natPair.comp (Primrec.const g) Primrec.id)
      refine ⟨d ∘ shiftCode,hd.comp hc.to_comp, fun p => ?_⟩
      change d (Expr.shift g p).code = true ↔ solvable z p
      rw [hdp]
      simp only [solvable,Expr.eval,z,join_zero]
      exact exists_congr fun u => by rw [show (fun i => joinVars b u (g+i)) = u from funext (join_high b u)]
  · rintro ⟨p,j,hp⟩
    refine ⟨both k p q,g+j,fun a => ?_⟩
    simp only [z,join_zero]
    rw [hf]
    constructor
    · rintro ⟨e,u,hu,he⟩
      obtain ⟨c,hc⟩ := (hp (e.symm a)).mp ⟨u,hu,he⟩
      exact ⟨c,by simpa using congrArg e hc⟩
    · intro ha
      obtain ⟨u,hu,he⟩ := (hp a).mpr ha
      exact ⟨RingEquiv.refl _,u,hu,he⟩

